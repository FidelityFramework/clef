// Minimal zero-dependency VS Code LanguageClient shim for NativeAOT clef-lsp (stdio JSON-RPC).
const vscode = require("vscode");
const cp = require("child_process");

let serverProc = null;
let diagCollection = null;
let nextId = 1;
const pending = new Map();
let readBuf = Buffer.alloc(0);

function sendRpc(obj) {
  if (!serverProc || serverProc.killed) return;
  const body = Buffer.from(JSON.stringify(obj), "utf8");
  const header = Buffer.from(`Content-Length: ${body.length}\r\n\r\n`, "ascii");
  serverProc.stdin.write(Buffer.concat([header, body]));
}

function requestRpc(method, params) {
  const id = nextId++;
  return new Promise((resolve, reject) => {
    pending.set(id, { resolve, reject });
    sendRpc({ jsonrpc: "2.0", id, method, params });
  });
}

function handleMessage(msg) {
  if (msg.id !== undefined && pending.has(msg.id)) {
    const p = pending.get(msg.id);
    pending.delete(msg.id);
    if (msg.error) p.reject(new Error(msg.error.message || "LSP error"));
    else p.resolve(msg.result);
    return;
  }
  if (msg.method === "textDocument/publishDiagnostics" && msg.params && diagCollection) {
    const uri = vscode.Uri.parse(msg.params.uri);
    const diags = (msg.params.diagnostics || []).map((d) => {
      const r = new vscode.Range(
        d.range.start.line, d.range.start.character,
        d.range.end.line, d.range.end.character
      );
      const sev = d.severity === 1 ? vscode.DiagnosticSeverity.Error
        : d.severity === 2 ? vscode.DiagnosticSeverity.Warning
        : vscode.DiagnosticSeverity.Information;
      const diag = new vscode.Diagnostic(r, d.message, sev);
      if (d.code) diag.code = d.code;
      diag.source = d.source || "clef-lsp";
      return diag;
    });
    diagCollection.set(uri, diags);
  }
}

function pumpStdout(chunk) {
  readBuf = Buffer.concat([readBuf, chunk]);
  while (true) {
    const hdrEnd = readBuf.indexOf("\r\n\r\n");
    if (hdrEnd < 0) return;
    const hdr = readBuf.slice(0, hdrEnd).toString("ascii");
    const m = /Content-Length:\s*(\d+)/i.exec(hdr);
    if (!m) { readBuf = readBuf.slice(hdrEnd + 4); continue; }
    const len = parseInt(m[1], 10);
    const total = hdrEnd + 4 + len;
    if (readBuf.length < total) return;
    const body = readBuf.slice(hdrEnd + 4, total).toString("utf8");
    readBuf = readBuf.slice(total);
    try { handleMessage(JSON.parse(body)); } catch {}
  }
}

async function activate(context) {
  const cfg = vscode.workspace.getConfiguration("clef");
  const lspPath = cfg.get("lsp.path", "clef-lsp");
  diagCollection = vscode.languages.createDiagnosticCollection("clef");
  context.subscriptions.push(diagCollection);

  serverProc = cp.spawn(lspPath, [], { stdio: ["pipe", "pipe", "pipe"] });
  serverProc.stdout.on("data", pumpStdout);

  const rootUri = vscode.workspace.workspaceFolders?.[0]?.uri.toString() || null;
  await requestRpc("initialize", { processId: process.pid, rootUri, capabilities: {} });
  sendRpc({ jsonrpc: "2.0", method: "initialized", params: {} });

  const syncOpen = (doc) => {
    if (doc.languageId !== "clef") return;
    sendRpc({
      jsonrpc: "2.0",
      method: "textDocument/didOpen",
      params: { textDocument: { uri: doc.uri.toString(), languageId: "clef", version: doc.version, text: doc.getText() } }
    });
  };
  vscode.workspace.textDocuments.forEach(syncOpen);
  context.subscriptions.push(
    vscode.workspace.onDidOpenTextDocument(syncOpen),
    vscode.workspace.onDidChangeTextDocument((e) => {
      if (e.document.languageId !== "clef") return;
      sendRpc({
        jsonrpc: "2.0",
        method: "textDocument/didChange",
        params: { textDocument: { uri: e.document.uri.toString(), version: e.document.version }, contentChanges: [{ text: e.document.getText() }] }
      });
    }),
    vscode.workspace.onDidCloseTextDocument((doc) => {
      if (doc.languageId !== "clef") return;
      sendRpc({ jsonrpc: "2.0", method: "textDocument/didClose", params: { textDocument: { uri: doc.uri.toString() } } });
    }),
    vscode.languages.registerHoverProvider("clef", {
      async provideHover(doc, pos) {
        const res = await requestRpc("textDocument/hover", {
          textDocument: { uri: doc.uri.toString() },
          position: { line: pos.line, character: pos.character }
        }).catch(() => null);
        if (!res || !res.contents) return null;
        const val = typeof res.contents === "string" ? res.contents : res.contents.value;
        return new vscode.Hover(new vscode.MarkdownString(val));
      }
    }),
    vscode.languages.registerDefinitionProvider("clef", {
      async provideDefinition(doc, pos) {
        const res = await requestRpc("textDocument/definition", {
          textDocument: { uri: doc.uri.toString() },
          position: { line: pos.line, character: pos.character }
        }).catch(() => null);
        if (!res) return null;
        const locs = Array.isArray(res) ? res : [res];
        return locs.map((l) => new vscode.Location(
          vscode.Uri.parse(l.uri),
          new vscode.Range(l.range.start.line, l.range.start.character, l.range.end.line, l.range.end.character)
        ));
      }
    }),
    vscode.languages.registerCompletionItemProvider("clef", {
      async provideCompletionItems(doc, pos) {
        const res = await requestRpc("textDocument/completion", {
          textDocument: { uri: doc.uri.toString() },
          position: { line: pos.line, character: pos.character }
        }).catch(() => null);
        const items = Array.isArray(res) ? res : (res?.items || []);
        return items.map((it) => {
          const ci = new vscode.CompletionItem(it.label);
          if (it.detail) ci.detail = it.detail;
          return ci;
        });
      }
    }, ".")
  );
}

async function deactivate() {
  if (serverProc && !serverProc.killed) {
    try { await requestRpc("shutdown", null); } catch {}
    sendRpc({ jsonrpc: "2.0", method: "exit", params: null });
    serverProc.kill();
  }
}

module.exports = { activate, deactivate };
