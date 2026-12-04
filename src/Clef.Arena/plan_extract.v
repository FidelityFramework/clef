From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
From RelationalParsing Require Import ClefArenaPlan LocatedBinding Specialize.
Extraction "plan_desc.ml"
  ClefArenaPlan.pair_vector
  ClefArenaPlan.quad_vectors
  ClefArenaPlan.left_child
  ClefArenaPlan.right_child
  ClefArenaPlan.clef_tier_assocs
  ClefArenaPlan.tok_prec_level
  ClefArenaPlan.node_child_layout
  ClefArenaPlan.node_is_scope
  LocatedBinding.reserved.
