From RelationalParsing Require Import ChainArena Indexed Parallel TierArena Specialize.
From Stdlib Require Import List Arith Bool Lia.
Import ListNotations.

Module ClefArenaPlan.
(**md Generalized 16-byte indexed AST arena plan for the full Clef grammar.
Each node occupies four 32-bit slots: `(header, token, left, right)`.
A single `(operand, operator)` pair is 8 32-bit cells — one 256-bit AVX2 store —
and a four-pair SIMD batch is four contiguous 256-bit stores with zero cross-row shuffling. *)

Record arena_node := ANode {
  n_header : nat;
  n_token  : nat;
  n_left   : option nat;
  n_right  : option nat
}.

Definition node_cells (n : arena_node) : list (option nat) :=
  [Some (n_header n); Some (n_token n); n_left n; n_right n].

Definition lift_row (leaf_hdr op_hdr : nat) (r : node) : arena_node :=
  match r with
  | Operand pos => ANode leaf_hdr pos None None
  | Operator tok l h => ANode op_hdr tok (Some l) (Some h)
  end.

Record affine := Affine { stride : nat; offset : nat }.
Definition at_lane (e : affine) (k : nat) := stride e * k + offset e.

Definition left_child  := Affine 2 0.
Definition right_child := Affine 2 1.

Inductive cell :=
  | Missing
  | LeafHeader
  | OpHeader
  | OpTok (j : nat)
  | ArgTok (j : nat)
  | Child (e : affine) (j : nat).

(**md One pair template covers exactly 8 cells = 1 Vector256<int> (32 bytes):
   [LeafHeader; ArgTok j; Missing; Missing; OpHeader; OpTok j; Child left_child j; Child right_child j] *)
Definition pair_vector (j : nat) : list cell :=
  [LeafHeader; ArgTok j; Missing; Missing;
   OpHeader; OpTok j; Child left_child j; Child right_child j].

Definition quad_vectors : list (list cell) :=
  [pair_vector 0; pair_vector 1; pair_vector 2; pair_vector 3].

Lemma quad_vector_widths : map (@length cell) quad_vectors = [8; 8; 8; 8].
Proof. reflexivity. Qed.

Definition eval_cell (leaf_hdr op_hdr k : nat) (op_tok arg_tok : nat -> nat) (c : cell) : option nat :=
  match c with
  | Missing    => None
  | LeafHeader => Some leaf_hdr
  | OpHeader   => Some op_hdr
  | OpTok j    => Some (op_tok j)
  | ArgTok j   => Some (arg_tok j)
  | Child e j  => Some (at_lane e (k + j))
  end.

Lemma vector_pair_exact leaf_hdr op_hdr k j op_tok arg_tok :
  map (eval_cell leaf_hdr op_hdr k op_tok arg_tok) (pair_vector j) =
  flat_map (fun r => node_cells (lift_row leaf_hdr op_hdr r))
           (ChainArena.lane (k + j, (op_tok j, arg_tok j))).
Proof.
  unfold pair_vector, eval_cell, ChainArena.lane, lift_row, node_cells, at_lane, left_child, right_child.
  cbn. repeat (f_equal; try lia).
Qed.

Theorem vector_quad_exact leaf_hdr op_hdr k op_tok arg_tok :
  concat (map (map (eval_cell leaf_hdr op_hdr k op_tok arg_tok)) quad_vectors) =
  flat_map (fun j =>
    flat_map (fun r => node_cells (lift_row leaf_hdr op_hdr r))
             (ChainArena.lane (k + j, (op_tok j, arg_tok j))))
    [0; 1; 2; 3].
Proof.
  cbn [quad_vectors map concat flat_map app].
  rewrite !vector_pair_exact.
  repeat rewrite <- app_assoc.
  reflexivity.
Qed.

(**md Canonical encoding lifted to 16-byte arena nodes preserves ChainArena's left-fold tree. *)
Definition emitted_nodes (leaf_hdr op_hdr head : nat) (pairs : list (nat * nat)) : list arena_node :=
  map (lift_row leaf_hdr op_hdr) (ChainArena.build 0 head pairs).

Theorem emitted_nodes_canonical leaf_hdr op_hdr head pairs :
  emitted_nodes leaf_hdr op_hdr head pairs =
  map (lift_row leaf_hdr op_hdr) (encode (fold_left ChainArena.extend pairs (Tip head))).
Proof.
  unfold emitted_nodes. f_equal. apply ChainArena.canonical.
Qed.

(**md Postorder acyclicity invariant for generalized arenas with an Extra[] N-ary child pool.
Binary nodes store direct child indices `< idx`; N-ary nodes store `(start, count)` into `extra`,
where every element `extra[start + i]` is strictly `< idx`. *)
Inductive node_arity := Binary | Nary.

Record general_arena := GArena {
  ga_nodes : list (node_arity * arena_node);
  ga_extra : list nat
}.

Definition child_bound (idx : nat) (c : option nat) : Prop :=
  match c with None => True | Some j => j < idx end.

Definition slice {A} (start count : nat) (xs : list A) : list A :=
  firstn count (skipn start xs).

Definition node_wf (extra : list nat) (idx : nat) (entry : node_arity * arena_node) : Prop :=
  match entry with
  | (Binary, n) => child_bound idx (n_left n) /\ child_bound idx (n_right n)
  | (Nary, n) =>
      match n_left n, n_right n with
      | Some start, Some count =>
          start + count <= length extra /\
          Forall (fun c => c < idx) (slice start count extra)
      | _, _ => False
      end
  end.

Definition arena_wf (g : general_arena) : Prop :=
  forall idx entry, nth_error (ga_nodes g) idx = Some entry -> node_wf (ga_extra g) idx entry.

Lemma slice_app_prefix {A} (xs ys : list A) start count :
  start + count <= length xs ->
  slice start count (xs ++ ys) = slice start count xs.
Proof.
  intros H. unfold slice.
  rewrite skipn_app.
  replace (start - length xs) with 0 by lia. cbn [skipn].
  rewrite firstn_app.
  rewrite length_skipn.
  replace (count - (length xs - start)) with 0 by lia.
  cbn [firstn]. rewrite app_nil_r. reflexivity.
Qed.

Lemma slice_app_suffix {A} (xs ys : list A) :
  slice (length xs) (length ys) (xs ++ ys) = ys.
Proof.
  unfold slice.
  rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
  apply firstn_all.
Qed.

Definition emit_nary (g : general_arena) (hdr tok : nat) (children : list nat) : general_arena :=
  let start := length (ga_extra g) in
  let count := length children in
  GArena
    (ga_nodes g ++ [(Nary, ANode hdr tok (Some start) (Some count))])
    (ga_extra g ++ children).

Theorem emit_nary_preserves_wf g hdr tok children :
  arena_wf g ->
  Forall (fun c => c < length (ga_nodes g)) children ->
  arena_wf (emit_nary g hdr tok children) /\
  slice (length (ga_extra g)) (length children) (ga_extra (emit_nary g hdr tok children)) = children.
Proof.
  intros Hwf Hch. split.
  - intros idx entry Hnth. unfold emit_nary in Hnth; cbn [ga_nodes] in Hnth.
    destruct (lt_dec idx (length (ga_nodes g))) as [Hlt | Hge].
    + rewrite nth_error_app1 in Hnth by exact Hlt.
      specialize (Hwf idx entry Hnth).
      destruct entry as [[|] n]; cbn [node_wf ga_extra] in *.
      * exact Hwf.
      * destruct (n_left n) as [s|], (n_right n) as [cnt|]; try contradiction.
        destruct Hwf as [Hlen Hfor].
        split.
        -- unfold emit_nary; cbn [ga_extra]; rewrite length_app; lia.
        -- unfold emit_nary; cbn [ga_extra]; rewrite slice_app_prefix by exact Hlen. exact Hfor.
    + rewrite nth_error_app2 in Hnth by lia.
      destruct (Nat.eq_dec idx (length (ga_nodes g))) as [Heq | Hneq].
      * subst idx. rewrite Nat.sub_diag in Hnth. cbn [nth_error] in Hnth.
        injection Hnth as <-. unfold emit_nary; cbn [node_wf ga_extra n_left n_right].
        split.
        -- rewrite length_app. lia.
        -- rewrite slice_app_suffix. exact Hch.
      * destruct (idx - length (ga_nodes g)) as [|k] eqn:E; [lia|].
        cbn [nth_error] in Hnth. destruct k; discriminate.
  - cbn [emit_nary ga_extra]. apply slice_app_suffix.
Qed.

(**md Complete Clef binary operator precedence lattice from pars.fsy (lowest to highest). *)
Record prec_entry := PrecEntry {
  pe_name  : nat;
  pe_level : nat;
  pe_assoc : Tiers.assoc
}.

(* Precedence tiers (1..11, lowest to highest):
   1: Right (<-, :=)
   2: Left  (||, or)
   3: Left  (&&, &)
   4: Left  (=, <, >, <>, <=, >=, |>, ||>, <|, $, :>, :?>, :?)
   5: Right (@, ^)
   6: Right (::)
   7: Left  (+, -)
   8: Left  (star, /, %, mod, land, lor, lxor)
   9: Right (star-star, lsl, lsr, asr)
  10: Left  (??)
  11: Left  (function application) *)
Definition clef_tier_assocs : list Tiers.assoc :=
  [Tiers.Right; Tiers.Left; Tiers.Left; Tiers.Left;
   Tiers.Right; Tiers.Right; Tiers.Left; Tiers.Left;
   Tiers.Right; Tiers.Left; Tiers.Left].

Theorem clef_tiers_canonical cuts s arena :
  TierArena.parse cuts clef_tier_assocs s = Some arena <->
  exists w, Tiers.phrase clef_tier_assocs s w /\ arena = encode w.
Proof.
  apply TierArena.grammar_iff.
Qed.

(**md Offside layout stack model: stack frames are ordered top-first with strictly
non-increasing columns from top to bottom (deepest column on top). *)
Inductive layout_event := LOpen | LSep | LClose.

Definition stack_monotone (st : list nat) : Prop :=
  match st with
  | [] => True
  | c :: rest => Forall (fun d => d <= c) rest
  end.

Fixpoint well_ordered (st : list nat) : Prop :=
  match st with
  | [] => True
  | c :: rest => Forall (fun d => d <= c) rest /\ well_ordered rest
  end.

Lemma push_well_ordered c st :
  well_ordered st ->
  (match st with [] => True | top :: _ => top <= c end) ->
  well_ordered (c :: st).
Proof.
  intros Hw Htop. cbn [well_ordered]. split; [|exact Hw].
  destruct st as [|top rest].
  - constructor.
  - cbn [well_ordered] in Hw. destruct Hw as [Hrest _].
    constructor; [exact Htop|].
    revert Hrest; apply Forall_impl; intros d Hd; lia.
Qed.

Fixpoint pop_deeper (col : nat) (st : list nat) : list nat * nat :=
  match st with
  | [] => ([], 0)
  | top :: rest =>
      if Nat.ltb col top then
        let '(st', closed) := pop_deeper col rest in
        (st', S closed)
      else
        (top :: rest, 0)
  end.

Theorem pop_deeper_preserves col st :
  well_ordered st ->
  let '(st', closed) := pop_deeper col st in
  well_ordered st' /\
  length st' + closed = length st /\
  (match st' with [] => True | top :: _ => top <= col end).
Proof.
  induction st as [|top rest IH]; intro Hw.
  - cbn. repeat split; lia.
  - cbn [well_ordered] in Hw. destruct Hw as [Hfor Hrest].
    cbn [pop_deeper].
    destruct (Nat.ltb col top) eqn:Hlt.
    + specialize (IH Hrest).
      destruct (pop_deeper col rest) as [st' closed].
      destruct IH as [Hw' [Hlen Htop]].
      split; [exact Hw' | split; [cbn [length]; lia | exact Htop]].
    + apply Nat.ltb_ge in Hlt.
      split; [cbn [well_ordered]; split; assumption | split; [lia | exact Hlt]].
Qed.

(**md Proved 256-entry lookup tables extracted directly into `GeneratedPlan.fs`:
  1. `tok_prec_level`: TokKind -> operator precedence tier (0..10), proved within `clef_tier_assocs`.
  2. `node_child_layout`: NodeKind -> child storage class (0..6):
       0 = LayoutNone (leaf or token-only Extra slice)
       1 = LayoutLeft (Left is child NodeId)
       2 = LayoutRight (Right is child NodeId)
       3 = LayoutBoth (Left and Right are child NodeIds)
       4 = LayoutSlice (Extra[Left .. Left + Right) are child NodeIds)
       5 = LayoutSliceFrom1 (Extra[Left] is token, Extra[Left+1 .. Left+Right) are child NodeIds)
       6 = LayoutCustom (flag-dependent: PatLongIdent, TypeParen, ValDecl, PatConst)
  3. `node_is_scope`: NodeKind -> lexical scope boundary flag for Fidelity.PHG. *)

Definition tok_prec_level (tok_kind : nat) : nat :=
  match tok_kind with
  | 49 | 41 => 1                                              (* LArrow, ColonEquals *)
  | 56 | 128 => 2                                             (* BarBar, KwOr *)
  | 55 | 54 => 3                                              (* AmpAmp, Amp *)
  | 57 | 58 | 59 | 63 | 71 | 77 | 78 | 42 | 44 | 43 => 4      (* Compare/Bar/Amp/Coerce *)
  | 72 | 66 => 5                                              (* OpAtHat, Caret *)
  | 40 => 6                                                   (* ColonColon *)
  | 60 | 61 | 73 => 7                                         (* Plus, Minus, OpPlusMinus *)
  | 62 | 64 | 74 => 8                                         (* Star, Percent, OpStarDivMod *)
  | 75 => 9                                                   (* OpStarStar *)
  | 51 => 10                                                  (* QMarkQMark *)
  | _ => 0
  end.

Theorem tok_prec_level_in_bounds k :
  tok_prec_level k <= 10 /\ tok_prec_level k <= length clef_tier_assocs.
Proof.
  unfold tok_prec_level, clef_tier_assocs.
  repeat (destruct k as [|k]; [cbn; lia |]).
  cbn; lia.
Qed.

Definition node_child_layout (nk : nat) : nat :=
  match nk with
  (* LayoutSlice (4): Extra[Left .. Left + Right) are child NodeIds *)
  | 0 | 1 | 2 | 4 | 5 | 7 | 8 | 9 | 16 | 18 | 19
  | 22 | 23 | 24 | 25 | 31
  | 47 | 48 | 50 | 52 | 53 | 56 | 58 | 59 | 60 | 65 | 77 | 79 | 95 | 99
  | 116 | 121 | 122 | 123
  | 141 | 144 | 149 | 153
  | 170 | 171 | 173 | 175 => 4
  (* LayoutSliceFrom1 (5): ExprFor *)
  | 64 => 5
  (* LayoutBoth (3): Left and Right are direct child NodeIds *)
  | 10 | 11 | 15 | 26 | 27 | 28 | 32 | 33 | 34 | 37
  | 44 | 45 | 49 | 51 | 55 | 57 | 61 | 62 | 63 | 66 | 67 | 68
  | 70 | 71 | 72 | 73 | 74 | 75 | 78 | 88 | 89 | 92 | 100 | 101
  | 115 | 117 | 118 | 119 | 120 | 124 | 125
  | 143 | 150 | 151 | 159 | 160
  | 183 => 3
  (* LayoutLeft (1): Left is direct child NodeId *)
  | 6 | 12 | 21 | 29 | 30 | 35 | 36 | 39
  | 43 | 46 | 54 | 69 | 76 | 80 | 81 | 82 | 83 | 84 | 85 | 86 | 87
  | 90 | 91 | 93 | 97 | 102
  | 114 | 128 | 145 | 152 | 154 | 155 | 158
  | 172 | 176 | 177
  | 180 | 181 | 182 | 184 | 185 => 1
  (* LayoutRight (2): ExprConstMeasure *)
  | 105 => 2
  (* LayoutCustom (6): flag-dispatched ValDecl, PatLongIdent, PatConst, TypeParen *)
  | 14 | 112 | 113 | 146 => 6
  (* LayoutNone (0): leaves and token-only Extra slices *)
  | _ => 0
  end.

Theorem node_child_layout_in_bounds nk :
  node_child_layout nk <= 6.
Proof.
  unfold node_child_layout.
  do 190 (destruct nk as [|nk]; [lia|]).
  lia.
Qed.

Definition node_is_scope (nk : nat) : bool :=
  match nk with
  | 0 | 1 | 2 | 5 | 9 | 18 | 19
  | 48 | 50 | 51 | 52 | 53 | 54 | 63 | 64 | 65 | 66 | 67 | 68
  | 99 | 100 | 101
  | 170 | 171 | 175 => true
  | _ => false
  end.

End ClefArenaPlan.
