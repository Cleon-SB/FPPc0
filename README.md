# A renorming of c₀ with the fixed point property

This repository accompanies the manuscript *A renorming of c₀ with the fixed point property*.
The audit used the source snapshot labelled `arXiv-2`. That label identifies
the input files and does not specify an arXiv version number.

For each real $\eta>0$, the formalization constructs a norm $n$ on real
$c_0$ with

$$
\lVert x\rVert_\infty \le n(x) \le (1+\eta)\lVert x\rVert_\infty.
$$

Every nonexpansive self-map of every nonempty, bounded, closed, convex
subset of $(c_0,n)$ has a fixed point. The construction also gives a norm
$N$ on real $\ell_\infty$ with normal structure, and $n$ is its restriction
to $c_0$. Normal structure here includes nonclosed bounded convex sets of
positive diameter. No fixed point property for all of $\ell_\infty$ is asserted.

## Citation

Please cite this software and the accompanying paper separately.
[CITATION.cff](CITATION.cff) provides the software citation metadata,
including the ORCID iD of Cleon S. Barroso.

## Where to read the proofs

| Result | Lean declaration | Source |
| --- | --- | --- |
| Quantitative fixed point theorem (1.1) | `FPPc0.main_theorem` | [MainTheorem.lean](lean/FPPc0/MainTheorem.lean#L64) |
| Normal structure on both spaces (3.1) | `FPPc0.proposition_3_1` | [SequentialNormalStructure.lean](lean/FPPc0/SequentialNormalStructure.lean#L286) |

Start with [Definitions.lean](lean/FPPc0/Definitions.lean). The lower bound
makes the seminorm definite. The two bounds justify using the usual
topology and boundedness on $c_0$. The quantifiers in `MainStatement`
choose one norm before the domain and the map.
[Audit.lean](lean/FPPc0/Audit.lean#L189) restates this assertion with the
predicates expanded. The fixed point proof uses a separate
[compact case](lean/FPPc0/NormalStructure.lean) of normal structure.
The proof of Proposition 3.1 handles the general case by a sequential argument.

## Reproduce the project

Install Git and Elan. In this repository, open **the `lean/` directory**
as the project in VS Code, or use a terminal. For a clean reproduction,
start in the root of a fresh copy with no existing `lean/.lake/` directory.
The automated checks can verify that build products are present. Their
origin depends on starting with a clean copy and recording the build.
The first run needs network access to download the pinned Lean distribution,
dependencies and Mathlib cache. Keep `lean-toolchain` and `lake-manifest.json` unchanged.

```sh
cd lean
lake exe cache get
lake build FPPc0.Audit
lake env lean FPPc0/Audit.lean
lake build FPPc0.SequentialNormalStructure
lake env lean FPPc0/SequentialNormalStructure.lean
lake build +FPPc0
```

Require exit status zero for every command. The first two build targets
cover the mathematical development. The last command explicitly builds
the top-level module and `FPPc0.Basic`, bringing the total to 39 modules.
The top-level file alone imports only `FPPc0.Basic`.

Look for these two responses in the output of the direct Lean commands.

```text
'FPPc0.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'FPPc0.proposition_3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Check the complete output for errors or admissions. The audited snapshot
retains the original linter warnings, including two spacing warnings in
`SequentialNormalStructure.lean`. The project pins Lean and Mathlib to
`v4.37.0-rc2` and locks nine dependency revisions.

## Optional automated checks

With Python 3.10 or later, run `python tools/verify.py` from the repository
root to check the [manifest](SHA256SUMS), every expanded source against the
[original archive](audit/FPPc0-arXiv-2.zip), and the eight programs in
the [audit report](audit/Independent-Reproducibility-and-Semantic-Audit.tex).
This mode works offline. The manifest detects changes relative to this
distribution. An independently obtained digest is needed to authenticate
the distribution itself.

After the builds, from **inside `lean/`**, run

```sh
lake env python ../tools/verify.py --audit
```

Use `python3` in place of `python` if needed. The script runs the two Lean
query files, the environment census and four additional Lean checks.
It reads the five Lean helpers from the report in memory. It never runs
the three embedded PowerShell programs. Review the code before execution.

The audit compares 173 original queries and one supplementary query with
the inventory of 522 project constants, including 383 theorem entries.
It also checks 30 named auxiliary responses. It rejects missing or duplicate
responses, `sorryAx`, unexpected axioms and mismatches for named declarations.
Only the two named project results above are the principal claims.
The automated checks do not interpret the manuscript.

## Licenses

The original code is available under the [MIT License](LICENSE).
The original documentation is available under [CC BY 4.0](LICENSE-DOCS.md).
The [scope and attribution guide](LICENSE-DOCS.md#scope) explains how
these terms apply to the archived files and to code embedded in the
audit report. The paper is outside these licenses.

## Scope and provenance

The [report](audit/Independent-Reproducibility-and-Semantic-Audit.tex)
documents a second-machine rebuild using the original Lean sources, the
same Lean implementation and the official Mathlib cache. Its auxiliary
proofs import the original formalization. The process was AI-assisted.
It supplies evidence of reproducibility and a comparison with the manuscript.
It does not constitute a separately designed proof, an independent kernel
check or external peer review.

The formal construction uses one admissible enumeration of the tests.
The full dichotomy of Corollary 7.3 and the further conclusions in Section 9
are outside these formal statements. The report's historical recipe in
Section 10 also needs the exact manuscript source. This source is outside the code bundle.
A comparison with a later manuscript must record any changes.

| Input | SHA-256 |
| --- | --- |
| `FPPc0-arXiv-2.zip` | `C44ADB48D98F987EBD1C95C79A2510DB122FDB7EA763031286892C17D981DE57` |
| `a-renorming-of-c0-with-the-fixed-point-property-arXiv-2.tex` | `6357066573E3DD6CF7F30C4588A20218DDA07815DD9ABB9A189152FF73FAD184` |

The report is included verbatim, including the programs after
`\end{document}`. The source tree preserves the original line endings.
The automated verifier and this guide were added for distribution after
the recorded experiment. The original project ZIP contains only its 43
audited files.
