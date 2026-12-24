# Paper IV · A complexity classification for kernels by H-paths

**Revision 4 · 24 December 2026 · Research manuscript by zeptjan**

[Read the paper](paper/Paper-IV.pdf) · [Revision history](docs/REVISION.md) · [Final audit](docs/AUDIT.md) · [Sources](docs/SOURCES.md) · [Verification transcript](verification/replay.txt)

A turn pattern H tells us which colours may follow each other on a directed path. A kernel is a set of mutually unreachable vertices that every outside vertex can reach. This paper studies vertex-simple paths. The distinction from walks matters in the constructions.

## Main results

- **Theorem 1** addresses [Problem 16 of the preprint](https://arxiv.org/abs/1605.09589v1). For fixed H, kernel existence is universal for preorders with at most two mutual classes. The other cases are NP-complete or Θ₂ᴾ-complete according to a test on positive colour reachability. The paper also treats dynamic paths.
- **Theorem 12** gives Θ₂ᴾ-hardness of survival after a single recolouring, even with a unique hidden two-vertex kernel and a promise excluding replacements.
- **Theorems 13 and 16** characterise when one recolouring can reduce any initial count A to any B between zero and A. Every survivor is an unchanged vertex set and only one reachable pair to a sink is lost. Both vertices and arcs have optimal logarithmic order. The pattern must admit a turn and lie outside the universal class.
- **Corollaries 14 and 15** give oriented hosts with total degree at most six and a separate construction for successive edits, for gap patterns.
- **Theorem 17** proves #P-completeness of counting common or destroyed kernels for the patterns of Theorem 16, on the stated input domain with legal paths of at most nine arcs. Inputs failing the syntactic, edit, sink, relation or length tests receive count zero.

The claims are proposed mathematical results. Human refereeing and publication priority remain open. The paper and its supplementary files describe AI contributions and prior work. The complexity statements do not separate complexity classes.

## Reproducibility

Use Python 3.10 or later, assertions enabled, and Lean 4.26.0 with Std on PATH. The root lean-toolchain file pins the version. No mathlib or Python packages are required. From this directory run

    python3 -B verify.py

The full run can take several minutes. To run a single group use one of the following commands.

    python3 -B verify.py --only lean
    python3 -B verify.py --only base
    python3 -B verify.py --only relay
    python3 -B verify.py --only counts
    python3 -B verify.py --only audit

Each group builds or runs in a fresh temporary directory. Recorded transcripts are in verification/ with the corresponding group names. The Lean target string may differ by platform. The runner checks 18 modules, 152 named theorems and their printed dependencies. The full theorem for compact gap hosts is Exact.logarithmic. Read Appendices B and B.1 for limitations. The all-pattern extension and complexity proofs are written arguments.

To check the unmodified distribution on Linux run

    sha256sum -c SHA256SUMS

To typeset the paper use a TeX installation with pdfLaTeX, TikZ, Latin Modern and the packages named in the preamble.

    cd paper
    pdflatex -halt-on-error Paper-IV.tex
    pdflatex -halt-on-error Paper-IV.tex

The four TeX files form one manuscript. Rebuilding may change the PDF metadata and its checksum. The included [Paper III](docs/Paper-III.pdf) is a fixed source for comparison.

## Citation and contributions

zeptjan (2026). *A complexity classification for kernels by H-paths*. Paper IV, Revision 4. Research manuscript.

[How to cite](CITATION.cff) · [Author and AI contributions](CONTRIBUTORS.md) · [Questions for reviewers](docs/REVIEW.md)

## Licences

Copyright © 2026 zeptjan.

- The original manuscript, figures and LaTeX sources in [paper/](paper/) are licensed under [Creative Commons Attribution 4.0 International](LICENSE-CC-BY-4.0). Credit zeptjan, link to the [licence](https://creativecommons.org/licenses/by/4.0/) and indicate any changes.
- The Lean and Python code is covered by the [MIT licence](LICENSE-MIT).
- The included Paper III manuscript retains its [CC BY 4.0 attribution](CONTRIBUTORS.md). Third-party material retains its own terms.
