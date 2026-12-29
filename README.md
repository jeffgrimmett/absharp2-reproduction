# Reproducing *Who wins the generalized Alice/Bob HH vs HT game?*

This directory contains the manuscript source and only the Lean sources and configuration needed for its formal verification. The bibliography is embedded in `alice-and-bob/AbSharp2.tex` using the `filecontents*` environment. The current `AbSharp2.pdf` is included as a convenience and can be rebuilt from the TeX source; other LaTeX build intermediates are omitted.

## Build the manuscript

From this directory, run the following in a TeX installation that includes `amsart`, `amsplain`, and the packages loaded by the source:

```powershell
Set-Location alice-and-bob
pdflatex AbSharp2.tex
bibtex AbSharp2
pdflatex AbSharp2.tex
pdflatex AbSharp2.tex
```

This produces `AbSharp2.pdf` in `alice-and-bob/`.

## Check the Lean development

The project pins Lean and Mathlib in `lean/lean-toolchain` and `lean/lake-manifest.json`. With Lean, Lake, Git, and PowerShell 7 available, run:

```powershell
Set-Location lean
lake exe cache get
lake build
Set-Location ..
./FormalProofs/Check-AbSharp2.ps1
```

The audit script compiles the paper's Lean modules and supplementary theorem files, checks the restated manuscript statement, and prints axiom dependencies for the listed results. It rejects dependencies beyond Lean's standard `propext`, `Classical.choice`, and `Quot.sound` axioms, and rejects proof placeholders and unchecked computation markers in the checked source list. A successful build establishes the formal statements in the included Lean sources; consult those statements and `alice-and-bob/AbSharp2.tex` to compare their precise scope.

The script reports the Lean version and pinned Mathlib revision as it runs. The required toolchain and package revisions are fixed by the included configuration files.
