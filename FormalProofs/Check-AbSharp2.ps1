param([string]$Packages = "$PSScriptRoot/../lean/.lake/packages")
$ErrorActionPreference = 'Stop'
$root = (Resolve-Path "$PSScriptRoot/..").Path
$packages = (Resolve-Path $Packages).Path
$oldPath = $env:LEAN_PATH
$work = Join-Path $PSScriptRoot ('.lake/audit-' + [guid]::NewGuid())
[void][IO.Directory]::CreateDirectory("$work/Connected")
Copy-Item "$root/lean/Connected/AliceBob" "$work/Connected" -Recurse
Copy-Item "$root/lean/lean-toolchain","$root/lean/lake-manifest.json","$root/alice-and-bob/checks/StatementCheck.lean" $work
$extras = 'AbSharp2 AbSectionFive AbComparisonBounds AbComparisonGrowth AbAsymptotic AbLocal AbSeven AbSevenSeries AbSevenLimit AbSevenModel AbSevenStatement'.Split(' ')
foreach ($mod in $extras) { Copy-Item "$PSScriptRoot/$mod.lean" $work }
Copy-Item "$root/lean/AbComparison.lean" $work
$extras += 'AbComparison'
Push-Location $work
try {
  $deps = (Get-Content lake-manifest.json -Raw | ConvertFrom-Json).packages
  $libs = foreach ($pkg in $deps) {
    $dir = (Resolve-Path "$packages/$($pkg.name)").Path.Replace('\','/')
    $rev = git -c safe.directory=$dir -C $dir rev-parse HEAD
    if ($rev -ne $pkg.rev) { throw "Wrong revision of $($pkg.name)" }
    "$dir/.lake/build/lib/lean"
  }
  $mods = 'Defs Factor GFCount GF Returns Core Trace Const Average LongNorm LongWords Long FibWords FibShort Fib LogsCount LogsSeries LogsWords LogsSmall Logs ShortPoly ShortCase ShortWords ShortDataA ShortDataB ShortDataC ShortLoop Short Main Formula Example Paper'.Split(' ')
  $prefix = 'Connected/AliceBob'
  $files = @($mods | ForEach-Object {"$prefix/$_.lean"})
  $files += 'StatementCheck.lean'
  $files += @($extras | ForEach-Object {"$_.lean"})
  if (Select-String -Path $files -Pattern '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b' -Quiet) {
    throw 'Inspect source before proceeding'
  }
  $out = Join-Path (Get-Location) 'audit-build'
  [void][IO.Directory]::CreateDirectory("$out/$prefix")
  $env:LEAN_PATH = (@($out) + $libs) -join ';'
  $version = lean --version
  if ($LASTEXITCODE) {throw 'Lean unavailable'}
  $version
  $expected = (Get-Content lean-toolchain -Raw).Trim().Split(':')[-1].TrimStart('v')
  if (-not $version.StartsWith("Lean (version $expected,")) {throw 'Unexpected Lean version'}
  "Mathlib " + ($deps | Where-Object name -eq 'mathlib').rev
  foreach ($file in $files) {
    $obj = "$out/" + [IO.Path]::ChangeExtension($file,'olean')
    Set-Content "$out/current.txt" $file
    "Checking $file at $(Get-Date -Format HH:mm:ss)"
    & lean -j1 -DautoImplicit=false -o $obj $file
    if ($LASTEXITCODE) {throw "Lean rejected $file ($LASTEXITCODE)"}
  }
  $names = @('restated')
  foreach ($n in 'main half_a half_b exact fibonacci root constant_a constant_b average_a average_b growth remark_three remark_mono'.Split(' ')) {
    $names += "Connected.AliceBob.Paper.$n"
  }
  foreach ($n in 'least_threshold table_values hundred short Short.check_sound Short.covered Short.covered_short'.Split(' ')) {
    $names += "Connected.AliceBob.$n"
  }
  foreach ($n in 3..11) { $names += "Connected.AliceBob.Short.ok$n" }
  foreach ($line in Get-Content "$prefix/ShortLoop.lean") {
    if ($line -match '^theorem (loop[0-9_]+) ') { $names += 'Connected.AliceBob.Short.' + $Matches[1] }
  }
  foreach ($n in 'delta_hundred win_hundred signedRoot thresholdEquality tieBound decimalAdvantage decimalTie Comparison.identity Comparison.reduction'.Split(' ')) {
    $names += "Connected.AliceBob.$n"
  }
  $names += 'AbSectionFive.periods AbSectionFive.reversal AbSectionFive.complement'.Split(' ')
  $names += 'AbComparisonBounds.shiftOne AbComparisonBounds.shiftTwo AbComparisonBounds.later AbComparisonBounds.split AbComparisonBounds.lengthFour'.Split(' ')
  $names += 'AbComparisonGrowth.growth','AbAsymptotic.leading_constant_rescaling'
  $names += 'AbLocal.remainder','AbLocal.polynomialRemainder'
  foreach ($n in 'half_fair const long Long.good_alt Long.good_big Long.good_mid Long.good_periodic'.Split(' ')) {
    $names += "Connected.AliceBob.$n"
  }
  foreach ($file in 'AbSeven','AbSevenSeries','AbSevenLimit','AbSevenModel','AbSevenStatement') {
    foreach ($line in Get-Content "$file.lean") {
      if ($line -cmatch '^(?:lemma|theorem) (\S+)') { $names += 'Connected.AliceBob.Seven.' + $Matches[1] }
    }
  }
  $imports = @('import StatementCheck') + @($extras | ForEach-Object {"import $_"})
  $imports + @($names | ForEach-Object {"#print axioms $_"}) | Set-Content AbSharp2Audit.lean -Encoding ascii
  $result = & lean -j1 AbSharp2Audit.lean
  $status = $LASTEXITCODE
  $result
  if ($status) {throw 'Audit failed'}
  $lines = ($result -join ' ') -replace '\s+', ' '
  foreach ($n in $names) {
    if ($lines -cnotmatch ("'" + [regex]::Escape($n) + "' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")) {
      throw "Missing report for $n"
    }
    foreach ($ax in ([string]$Matches[1]).Split(',')) {
      if ($ax.Trim() -cnotin '','propext','Quot.sound','Classical.choice') {throw "Unexpected axiom $ax"}
    }
  }
  "Checked $($names.Count) axiom reports."
} finally {
  $env:LEAN_PATH = $oldPath
  Pop-Location
}
