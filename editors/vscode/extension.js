// Zero-dependency VS Code LanguageClient + CLI tooling for NativeAOT clef / clefx / clef-lsp.
const vscode = require("vscode");
const cp = require("child_process");
const path = require("path");

let serverProc = null;
let diagCollection = null;
let outputChannel = null;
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

function toVscodeRange(r) {
  return new vscode.Range(
    r.start.line, r.start.character,
    r.end.line, r.end.character
  );
}

function mapSymbolKind(k) {
  switch (k) {
    case 2: return vscode.SymbolKind.Module;
    case 5: return vscode.SymbolKind.Class;
    case 8: return vscode.SymbolKind.Field;
    case 11: return vscode.SymbolKind.Interface;
    case 12: return vscode.SymbolKind.Function;
    case 13: return vscode.SymbolKind.Variable;
    case 23: return vscode.SymbolKind.Struct;
    default: return vscode.SymbolKind.Variable;
  }
}

function toDocumentSymbol(sym) {
  const ds = new vscode.DocumentSymbol(
    sym.name || "",
    sym.detail || "",
    mapSymbolKind(sym.kind),
    toVscodeRange(sym.range),
    toVscodeRange(sym.selectionRange || sym.range)
  );
  if (Array.isArray(sym.children)) {
    ds.children = sym.children.map(toDocumentSymbol);
  }
  return ds;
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
      const sev = d.severity === 1 ? vscode.DiagnosticSeverity.Error
        : d.severity === 2 ? vscode.DiagnosticSeverity.Warning
        : vscode.DiagnosticSeverity.Information;
      const diag = new vscode.Diagnostic(toVscodeRange(d.range), d.message, sev);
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

function syncOpen(doc) {
  if (doc.languageId !== "clef") return;
  sendRpc({
    jsonrpc: "2.0",
    method: "textDocument/didOpen",
    params: {
      textDocument: {
        uri: doc.uri.toString(),
        languageId: "clef",
        version: doc.version,
        text: doc.getText()
      }
    }
  });
}

async function startLspServer() {
  await stopLspServer();
  const cfg = vscode.workspace.getConfiguration("clef");
  const lspPath = cfg.get("lsp.path", "clef-lsp");
  readBuf = Buffer.alloc(0);
  outputChannel.appendLine(`[clef-lsp] Starting: ${lspPath}`);
  serverProc = cp.spawn(lspPath, [], { stdio: ["pipe", "pipe", "pipe"] });
  serverProc.stdout.on("data", pumpStdout);
  serverProc.stderr.on("data", (d) => outputChannel.append(d.toString("utf8")));
  serverProc.on("error", (err) => {
    outputChannel.appendLine(`[clef-lsp] Spawn error: ${err.message}`);
    vscode.window.showErrorMessage(`Clef LSP failed to start (${lspPath}): ${err.message}`);
  });
  const rootUri = vscode.workspace.workspaceFolders?.[0]?.uri.toString() || null;
  await requestRpc("initialize", { processId: process.pid, rootUri, capabilities: {} });
  sendRpc({ jsonrpc: "2.0", method: "initialized", params: {} });
  vscode.workspace.textDocuments.forEach(syncOpen);
  outputChannel.appendLine("[clef-lsp] Ready.");
}

async function stopLspServer() {
  if (serverProc && !serverProc.killed) {
    try { await requestRpc("shutdown", null); } catch {}
    sendRpc({ jsonrpc: "2.0", method: "exit", params: null });
    serverProc.kill();
  }
  serverProc = null;
  pending.clear();
}

function getOrCreateClefTerminal() {
  const existing = vscode.window.terminals.find((t) => t.name === "Clef");
  if (existing) return existing;
  return vscode.window.createTerminal("Clef");
}

async function activate(context) {
  outputChannel = vscode.window.createOutputChannel("Clef Language Server");
  diagCollection = vscode.languages.createDiagnosticCollection("clef");
  context.subscriptions.push(outputChannel, diagCollection);

  try {
    await startLspServer();
  } catch (err) {
    outputChannel.appendLine(`[clef-lsp] Init error: ${err.message}`);
  }

  context.subscriptions.push(
    vscode.workspace.onDidOpenTextDocument(syncOpen),
    vscode.workspace.onDidChangeTextDocument((e) => {
      if (e.document.languageId !== "clef") return;
      sendRpc({
        jsonrpc: "2.0",
        method: "textDocument/didChange",
        params: {
          textDocument: { uri: e.document.uri.toString(), version: e.document.version },
          contentChanges: [{ text: e.document.getText() }]
        }
      });
    }),
    vscode.workspace.onDidCloseTextDocument((doc) => {
      if (doc.languageId !== "clef") return;
      sendRpc({
        jsonrpc: "2.0",
        method: "textDocument/didClose",
        params: { textDocument: { uri: doc.uri.toString() } }
      });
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
        return locs.map((l) => new vscode.Location(vscode.Uri.parse(l.uri), toVscodeRange(l.range)));
      }
    }),
    vscode.languages.registerDocumentSymbolProvider("clef", {
      async provideDocumentSymbols(doc) {
        const res = await requestRpc("textDocument/documentSymbol", {
          textDocument: { uri: doc.uri.toString() }
        }).catch(() => null);
        if (!Array.isArray(res)) return [];
        return res.map(toDocumentSymbol);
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
    }, "."),
    vscode.commands.registerCommand("clef.compileProject", () => {
      const cli = vscode.workspace.getConfiguration("clef").get("cli.path", "clef");
      const term = getOrCreateClefTerminal();
      term.show();
      term.sendText(`& "${cli}" compile`);
    }),
    vscode.commands.registerCommand("clef.runScript", () => {
      const clefx = vscode.workspace.getConfiguration("clef").get("clefx.path", "clefx");
      const active = vscode.window.activeTextEditor?.document.uri.fsPath;
      const term = getOrCreateClefTerminal();
      term.show();
      if (active) term.sendText(`& "${clefx}" "${active}"`);
      else term.sendText(`& "${clefx}"`);
    }),
    vscode.commands.registerCommand("clef.openRepl", () => {
      const clefx = vscode.workspace.getConfiguration("clef").get("clefx.path", "clefx");
      const term = getOrCreateClefTerminal();
      term.show();
      term.sendText(`& "${clefx}"`);
    }),
    vscode.commands.registerCommand("clef.doctor", () => {
      const cli = vscode.workspace.getConfiguration("clef").get("cli.path", "clef");
      const term = getOrCreateClefTerminal();
      term.show();
      term.sendText(`& "${cli}" doctor`);
    }),
    vscode.commands.registerCommand("clef.restartLsp", async () => {
      await startLspServer();
      vscode.window.showInformationMessage("Clef Language Server (clef-lsp) restarted.");
    })
  );
}

async function deactivate() {
  await stopLspServer();
}

module.exports = { activate, deactivate };
