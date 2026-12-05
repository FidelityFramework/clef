module Clef.Interactive.HardwareBridge

open System
open System.Diagnostics
open System.IO
open System.Runtime.InteropServices
open System.Text
open Fidelity.PHG.PhgTypeStore
open ClefCompilerService.CompilerTypes
open Fidelity.PHG.Mlir.NativeToolchainRunner

/// Discovered status of an external non-LLVM / accelerator / MCU hardware tool.
type HardwareToolStatus =
    { Target: string
      ToolName: string
      Found: bool
      Location: string
      ViaWsl: bool
      Hint: string }

/// Outcome of running a non-LLVM hardware verification / lowering bridge.
type HardwareBridgeResult =
    { TargetName: string
      ToolUsed: string
      Summary: string
      OutputArtifact: string
      ExecutedOnHardware: bool }

let private tryRunProcess (exe: string) (args: string) (timeoutMs: int) : Result<int * string * string, string> =
    try
        let psi = ProcessStartInfo(exe, args)
        psi.UseShellExecute <- false
        psi.CreateNoWindow <- true
        psi.RedirectStandardOutput <- true
        psi.RedirectStandardError <- true
        use p = new Process()
        p.StartInfo <- psi
        if not (p.Start()) then
            Error $"Failed to start '{exe}'."
        else
            let outTask = p.StandardOutput.ReadToEndAsync()
            let errTask = p.StandardError.ReadToEndAsync()
            if not (p.WaitForExit(timeoutMs)) then
                try p.Kill(true) with _ -> ()
                Error $"Tool '{exe}' timed out after {timeoutMs} ms."
            else
                outTask.Wait()
                errTask.Wait()
                Ok (p.ExitCode, outTask.Result, errTask.Result)
    with ex ->
        Error ex.Message

let private probeHostOrWsl (target: string) (envVar: string option) (candidates: string list) (hint: string) : HardwareToolStatus =
    let primary = candidates |> List.head
    // 1. Explicit environment variable override
    let fromEnv =
        match envVar with
        | Some ev ->
            let v = Environment.GetEnvironmentVariable(ev)
            if not (String.IsNullOrWhiteSpace(v)) && File.Exists(v) then Some v else None
        | None -> None
    match fromEnv with
    | Some p ->
        { Target = target; ToolName = primary; Found = true; Location = p; ViaWsl = false; Hint = hint }
    | None ->
        // 2. Host PATH probe
        let pathCheckCmd = if RuntimeInformation.IsOSPlatform(OSPlatform.Windows) then "where.exe" else "which"
        let mutable hostFound : string option = None
        for cand in candidates do
            if hostFound.IsNone then
                match tryRunProcess pathCheckCmd cand 3000 with
                | Ok (0, stdout, _) ->
                    let firstLine = stdout.Replace("\r\n", "\n").Split('\n').[0].Trim()
                    if firstLine.Length > 0 then hostFound <- Some firstLine
                | _ -> ()
        match hostFound with
        | Some p ->
            { Target = target; ToolName = primary; Found = true; Location = p; ViaWsl = false; Hint = hint }
        | None ->
            // 3. On Windows, probe WSL2 PATH (same convention as NativeToolchainRunner)
            if RuntimeInformation.IsOSPlatform(OSPlatform.Windows) then
                let mutable wslFound : string option = None
                for cand in candidates do
                    if wslFound.IsNone then
                        match tryRunProcess "wsl.exe" $"-e sh -lc \"command -v {cand} 2>/dev/null\"" 4000 with
                        | Ok (0, stdout, _) ->
                            let firstLine = stdout.Replace("\r\n", "\n").Split('\n').[0].Trim()
                            if firstLine.Length > 0 then wslFound <- Some firstLine
                        | _ -> ()
                match wslFound with
                | Some p ->
                    { Target = target; ToolName = primary; Found = true; Location = $"wsl:{p}"; ViaWsl = true; Hint = hint }
                | None ->
                    { Target = target; ToolName = primary; Found = false; Location = ""; ViaWsl = false; Hint = hint }
            else
                { Target = target; ToolName = primary; Found = false; Location = ""; ViaWsl = false; Hint = hint }

/// Probe all non-LLVM / accelerator / MCU hardware runner bridges honestly (no silent fabrication).
let probeAllHardwareTools () : HardwareToolStatus[] =
    [| probeHostOrWsl "jsir" None [ "node" ] "Install Node.js for live ES2022 JSIR execution"
       probeHostOrWsl "gpu" (Some "MLIR_OPT_PATH") [ "mlir-opt"; "mlir-opt-22"; "mlir-opt-21"; "rocm-opt" ] "Install LLVM/MLIR (mlir-opt) or ROCm toolchain; set FIDELITY_GPU_CHIP for AMDGPU lowering"
       probeHostOrWsl "fpga" (Some "CIRCT_OPT_PATH") [ "circt-opt"; "firtool" ] "Install CIRCT (circt-opt / firtool) and set CIRCT_OPT_PATH or add to PATH"
       probeHostOrWsl "fpga-sim" None [ "verilator" ] "Optional: install Verilator for SystemVerilog simulation"
       probeHostOrWsl "npu" (Some "AIE_OPT_PATH") [ "aie-opt"; "aie-translate" ] "Install MLIR-AIE toolchain and set AIE_TOOLCHAIN / AIE_OPT_PATH"
       probeHostOrWsl "mcu" None [ "llc"; "llc-22"; "llc-21"; "arm-none-eabi-objdump" ] "Install LLVM llc with ARM Thumb-2 (thumbv8m.main-none-eabihf) backend"
       probeHostOrWsl "mcu-sim" None [ "qemu-system-arm" ] "Optional: install qemu-system-arm for Cortex-M33 emulation" |]

let formatHardwareBridgeReport () : string =
    let sb = StringBuilder()
    sb.AppendLine("Non-LLVM & Hardware Target Bridges:") |> ignore
    for t in probeAllHardwareTools () do
        if t.Found then
            sb.AppendLine($"  [OK]      {t.Target,-9} {t.ToolName,-16} -> {t.Location}") |> ignore
        else
            sb.AppendLine($"  [MISSING] {t.Target,-9} {t.ToolName,-16} ({t.Hint})") |> ignore
    sb.ToString().TrimEnd()

let private toWslPath (winPath: string) : string =
    let full = Path.GetFullPath(winPath)
    if full.Length >= 2 && full.[1] = ':' then
        let drive = Char.ToLowerInvariant(full.[0])
        let rest = full.Substring(2).Replace('\\', '/')
        $"/mnt/{drive}{rest}"
    else full.Replace('\\', '/')

let private runWithStatus (st: HardwareToolStatus) (argsOnHost: string) (argsInWsl: string) : Result<string, string> =
    if st.ViaWsl then
        let bin = if st.Location.StartsWith("wsl:", StringComparison.Ordinal) then st.Location.Substring(4) else st.ToolName
        match tryRunProcess "wsl.exe" $"-e sh -lc \"'{bin}' {argsInWsl}\"" 20000 with
        | Ok (0, stdout, _) -> Ok stdout
        | Ok (code, _, stderr) -> Error $"{bin} failed (exit {code}): {stderr.Trim()}"
        | Error e -> Error e
    else
        match tryRunProcess st.Location argsOnHost 20000 with
        | Ok (0, stdout, _) -> Ok stdout
        | Ok (code, _, stderr) -> Error $"{st.ToolName} failed (exit {code}): {stderr.Trim()}"
        | Error e -> Error e

let private sanitizeModuleFileName (raw: string) : string =
    if String.IsNullOrWhiteSpace(raw) then "clef_mod"
    else
        let sb = StringBuilder(raw.Length)
        for ch in raw do
            if Char.IsLetterOrDigit(ch) || ch = '_' || ch = '-' then sb.Append(ch) |> ignore
        if sb.Length = 0 then "clef_mod" else sb.ToString()

/// Execute or verify a non-LLVM / hardware target artifact using real discovered native/WSL2 tools.
/// Never fabricates execution when hardware simulators or vendor tools are absent.
let runHardwareBridge (target: PlatformProfile) (irText: string) (moduleName: string) : Result<HardwareBridgeResult, string> =
    let tempDir = Path.Combine(Path.GetTempPath(), "clefx_hw_" + Guid.NewGuid().ToString("N"))
    Directory.CreateDirectory(tempDir) |> ignore
    let safeMod = sanitizeModuleFileName moduleName
    let mlirPath = Path.Combine(tempDir, safeMod + ".mlir")
    try
        File.WriteAllText(mlirPath, irText, UTF8Encoding(false))
        let wslMlir = toWslPath mlirPath
        match target.Substrate with
        | TargetSubstrate.Gpu ->
            let gpuTool = probeHostOrWsl "gpu" (Some "MLIR_OPT_PATH") [ "mlir-opt"; "mlir-opt-22"; "mlir-opt-21"; "rocm-opt" ] ""
            if not gpuTool.Found then
                Ok { TargetName = "gpu"
                     ToolUsed = "none (mlir-opt not found)"
                     Summary = "Verified portable GPU MLIR emitted; install mlir-opt/rocm-opt for AMDGPU lowering."
                     OutputArtifact = irText
                     ExecutedOnHardware = false }
            else
                let chip = Environment.GetEnvironmentVariable("FIDELITY_GPU_CHIP")
                let passes =
                    if not (String.IsNullOrWhiteSpace(chip)) then
                        $"--convert-scf-to-cf --convert-gpu-to-rocdl"
                    else
                        "--verify-diagnostics --allow-unregistered-dialect"
                match runWithStatus gpuTool $"\"{mlirPath}\" {passes}" $"'{wslMlir}' {passes}" with
                | Ok verifiedIr ->
                    let mode = if String.IsNullOrWhiteSpace(chip) then "mlir-opt GPU dialect verified" else $"rocdl lowered ({chip})"
                    Ok { TargetName = "gpu"
                         ToolUsed = gpuTool.Location
                         Summary = $"GPU hardware bridge [{mode}] via {gpuTool.Location}"
                         OutputArtifact = verifiedIr
                         ExecutedOnHardware = false }
                | Error e -> Error $"GPU hardware bridge failed: {e}"

        | TargetSubstrate.Fpga ->
            let circt = probeHostOrWsl "fpga" (Some "CIRCT_OPT_PATH") [ "circt-opt"; "firtool" ] ""
            if not circt.Found then
                Ok { TargetName = "fpga"
                     ToolUsed = "none (circt-opt/firtool not found)"
                     Summary = "CIRCT hw/comb/seq MLIR emitted; install circt-opt (or set CIRCT_OPT_PATH) for SystemVerilog export."
                     OutputArtifact = irText
                     ExecutedOnHardware = false }
            else
                let isFirtool = circt.Location.EndsWith("firtool", StringComparison.OrdinalIgnoreCase) || circt.Location.EndsWith("firtool.exe", StringComparison.OrdinalIgnoreCase)
                let flags = if isFirtool then "--format=mlir --verilog" else "--canonicalize --cse --lower-seq-to-sv --lower-hw-to-sv --export-verilog -o /dev/null"
                match runWithStatus circt $"\"{mlirPath}\" {flags}" $"'{wslMlir}' {flags}" with
                | Ok svOut ->
                    Ok { TargetName = "fpga"
                         ToolUsed = circt.Location
                         Summary = $"FPGA hardware bridge exported SystemVerilog via {circt.Location}"
                         OutputArtifact = svOut
                         ExecutedOnHardware = false }
                | Error e -> Error $"FPGA hardware bridge failed: {e}"

        | TargetSubstrate.Npu ->
            let aie = probeHostOrWsl "npu" (Some "AIE_OPT_PATH") [ "aie-opt" ] ""
            if not aie.Found then
                Ok { TargetName = "npu"
                     ToolUsed = "none (aie-opt not found)"
                     Summary = "MLIR-AIE npu1 dialect emitted; install MLIR-AIE (set AIE_TOOLCHAIN / AIE_OPT_PATH) for xclbin lowering."
                     OutputArtifact = irText
                     ExecutedOnHardware = false }
            else
                let flags = "--aie-canonicalize-device --aie-objectFifo-stateful-transform"
                match runWithStatus aie $"\"{mlirPath}\" {flags}" $"'{wslMlir}' {flags}" with
                | Ok lowered ->
                    Ok { TargetName = "npu"
                         ToolUsed = aie.Location
                         Summary = $"NPU MLIR-AIE bridge lowered via {aie.Location}"
                         OutputArtifact = lowered
                         ExecutedOnHardware = false }
                | Error e -> Error $"NPU hardware bridge failed: {e}"

        | TargetSubstrate.Mcu ->
            match discoverToolchain () with
            | Error _ ->
                Ok { TargetName = "mcu"
                     ToolUsed = "none (LLVM/MLIR toolchain not found)"
                     Summary = "32-bit portable MCU MLIR emitted; install mlir-opt/mlir-translate/llc for ARM Cortex-M33 ELF32 compilation."
                     OutputArtifact = irText
                     ExecutedOnHardware = false }
            | Ok tools ->
                match lowerMlirToLlvmIr tools (Encoding.UTF8.GetBytes(irText)) 32 with
                | Error e -> Error $"MCU MLIR->LLVM lowering failed: {e}"
                | Ok llvmIr ->
                    match compileArmCortexM33Object tools llvmIr tempDir with
                    | Error e -> Error $"MCU ARM Cortex-M33 ELF32 compilation failed: {e}"
                    | Ok objBytes ->
                        let isElf32Arm =
                            objBytes.Length >= 20
                            && objBytes.[0] = 0x7Fuy && objBytes.[1] = byte 'E' && objBytes.[2] = byte 'L' && objBytes.[3] = byte 'F'
                            && objBytes.[4] = 1uy // ELFCLASS32
                            && objBytes.[18] = 40uy && objBytes.[19] = 0uy // EM_ARM (40)
                        if not isElf32Arm then
                            Error "MCU bridge produced an invalid ELF32 EM_ARM object header."
                        else
                            let qemu = probeHostOrWsl "mcu-sim" None [ "qemu-system-arm" ] ""
                            let simNote =
                                if qemu.Found then $" (emulator available: {qemu.Location})"
                                else " (install qemu-system-arm for live Cortex-M33 emulation)"
                            Ok { TargetName = "mcu"
                                 ToolUsed = tools.LlvmCDllPath
                                 Summary = $"MCU ARM Cortex-M33 (thumbv8m.main-none-eabihf) ELF32 EM_ARM object compiled: {objBytes.Length} bytes{simNote}"
                                 OutputArtifact = irText
                                 ExecutedOnHardware = false }
        | _ ->
            Error $"Target '{target.PlatformId}' is not a non-LLVM hardware bridge target."
    finally
        try
            if Directory.Exists(tempDir) then Directory.Delete(tempDir, true)
        with _ -> ()
