-- Neovim 0.11+ native LSP configuration for Clef (NativeAOT clef-lsp)
-- Place in ~/.config/nvim/after/plugin/clef-lsp.lua or require("clef-lsp")

vim.filetype.add({
  extension = {
    clef = "clef",
    clefi = "clef",
  },
})

if vim.lsp and vim.lsp.config then
  vim.lsp.config("clef_lsp", {
    cmd = { "clef-lsp" },
    filetypes = { "clef" },
    root_markers = { "Fidproj.toml", ".git" },
  })
  vim.lsp.enable("clef_lsp")
else
  vim.api.nvim_create_autocmd("FileType", {
    pattern = "clef",
    callback = function(args)
      vim.lsp.start({
        name = "clef-lsp",
        cmd = { "clef-lsp" },
        root_dir = vim.fs.root(args.buf, { ".git" }) or vim.fn.getcwd(),
      })
    end,
  })
end
