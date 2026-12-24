# Revision 4 · Kernel survival and counting

Theorems 1–11 and Appendix A retain their numbering. The new Sections 11–14 precede the appendices. The manuscript is one document with three included TeX files, plus the main file.

1. Theorem 12 incorporates the hidden two-vertex strengthening of the earlier survival claim. A singleton cannot survive loss of the specified pair to a forced sink. The total language checks all promises. Supplying the correct kernel under trusted promises is a different question.
2. Theorem 13 gives prescribed counts with unchanged surviving sets. The compact implementation from the later review uses at most three colours. Section 12.1 gives explicit size accounting, the foreign-guard argument and the lower bounds on vertices and arcs.
3. Corollaries 14 and 15 treat bounded degree and successive edits separately. An arbitrary label filter is chosen when constructing the host. No claim of arbitrary filtering on an already fixed host is made.
4. Theorem 16 integrates the written classification. Theorem 17 extends the supplied short-path counting proof to every positive case using a separate clause argument. See AUDIT.md for verification scope and the new tests.
5. Appendix C.1 compares the 1998 and 1999 results and the relevant argumentation literature. The originality of the combined result remains open.
6. Seven Lean modules and 69 named theorems join the 83 previously checked. Survival comes from the initial proposal. The first survival review supplied Bridge and Consequences, alongside the selector proof and family identity. Counts comes from the comparator addendum. The subsequent review supplied Exact, Uniform and Result, the compact construction, lower bounds, structural variants and classification. The final audit adds a distinct Python implementation, not additional Lean proofs.
7. The build runner now checks all 18 modules together, including nested namespaces. The original Python suites, the relay and counter checks, the later review programs and the final independent tests are available as separate groups. The programs under checks/pass4 retain the later review file names. The root verify.py is the common entry point.

The original review reports were AI-generated. This archive integrates mathematical arguments and checkable sources. No journal decision or independent human review is implied.

## Historical notes on Revision 3

Theorem statements and the constructions of Revision 2 are unchanged. This is an editorial revision with additional verification. No human or journal acceptance is claimed.

1. The abstract and Section 1.1 identify Problem 16 as the preprint's question. Appendix A concerns that version alone. The problem number for the 2024 article is distinguished from the negative branch of the preprint theorem.
2. Section 5 credits the two-route and bridge method to Bagan, Bonifati and Groz, Lemma 4. Section 1.1 gives their theorem numbers, including the zero-exponent convention. Section 3 credits the initial-class argument through Paper III. Section 8 identifies the dynamic precedents.
3. Sections 2 and 6.1 clarify state memory, the direction of monotonicity, retained positions, and how chain identities remain distinct when the bridge endpoints also carry a source arc. Appendix A.1 spells out the three forced square equations.
4. The four extra Lean declarations are in lean/Extra.lean, unchanged from the second referee supplement. They show that paths stay inside a forward-closed set, identify the restricted relation, transfer the interface, and give uniqueness for each assignment under injectivity. The specific closure and the expansion to literal chains still require written arguments.
5. The second supplement's checks.py is included unchanged as checks/independent/second.py. The revised runner now rebuilds eleven modules and runs eight test programs. Neither the second report's DNNF study nor the separate monotone-query study forms part of Paper IV.
6. A dated copy of Paper III is included for reviewers. This addresses access to that source and does not certify the separate manuscript.

## Historical notes on Revision 2

### Response to the first review

This is a new working draft. The 17-page AI report applies to the original ten-page version. It is not an acceptance by a journal or a review of this expanded version.

## What changed

1. Section 1.1 identifies the role of Theorem 15 and Problem 17 of the 2024 article, cross-references the earlier numbering, and derives the gap test from the regular simple-path deletion criterion. Pair reachability is prior theory. Paper III already gave the 13-vertex example, the fork example and the two positive arguments.
2. Lemma 5.1 and Section 6.1 isolate the port equations, entry and exit conditions, wire compression and finite interpretation of the typed model. Section 7 gives the uniformity argument and distinguishes a promise on existence inputs from a total exact-one decision problem.
3. Section 8 proves the classification persists when dynamic hosts permit at most two colours on each ordered pair. Section 9 proves candidate verification is DP-complete and the fixed or unary counting thresholds are Θ₂ᴾ-complete in the gap case. Section 10 treats a variable directed-path pattern. These sections use the additional arguments in the report. The two-port observation also came up independently before the report was shared.
4. Appendix A.1 gives the general extension criterion for the preprint. The old construction tests the height of the specified acyclic orientation against k. For k = 3, the 24-vertex instance has two extensions of the same specified port assignment. The 60-vertex instance has none for any assignment. These concern different claims. For the square ordering x,y,z,w and the vertex IDs in the Python output, the two sets are {0,7,13,15,16,18,20,22} and {0,7,13,15,16,18,21,23}. No claim is made about the unavailable journal proof.
5. Appendix B states formal coverage. The original 37 named theorems and 39 in the review were rebuilt and audited, then three additional theorems were checked in Review.lean. The original five Lean files and all four review modules are unchanged. The three new results sharpen the bound on the number of marks and check both the wire-free kernel identity and the two-port proposal under the interface hypotheses. The complexity consequence itself uses the written reduction.
6. The cross-check checks/pair.py builds queries using the original host generator and runs the independent kernel finder on the entire graph. Its two inputs are a disjoint pair of routes and a shared bottleneck. All four truth assignments are tested for each of 296 gap patterns through three colours.

## Additional observations kept outside the main argument

**Recognising the dynamic condition.** Using a turn matrix, classify colours by whether they have both an incoming and outgoing turn (core), only outgoing (sources), only incoming (sinks) or neither. Minimal live bundles are core singletons and source–sink pairs. To see whether any two live bundles lack a turn, it suffices to test minimal ones, since taking subsets preserves a missing turn. Every source bundle can offer just its core or pure source as outgoing witness, and every target bundle can receive just at its core or pure sink. Thus require all core-to-core turns. If both pure types exist, also require all core-to-sink, source-to-core and source-to-sink turns. A missing required turn gives a gap. This takes quadratic time in the palette size. Check completeness separately for the universal case.

**Pattern names.** In verification/examples.json the names F1, F4 and F5 follow arXiv:1903.10031v1. F1 permits every turn except 02. F4 has loops and 01,10,12. F5 adds 21. F4 and F5 use the same 10-vertex host. Construction S with M = 1 realises a directed triangle on the ports for both, since 20 remains forbidden. The 13-vertex F1 host is the Paper III instance with a relabelling. None of these sizes is asserted minimal. The antichain called F1 in arXiv:1605.09589v1 is a different pattern.

**Why uniqueness does not resolve P versus NP.** In the two-port case the existence question has the constant answer yes on every output, while determining whether the given pair is the kernel can encode the conjunction of an NP answer and a negative NP answer. The set is unique, but there can be many paths and proving absence of one is a separate obligation. A lower bound for the existence problem does not follow from this observation. No new general route past known lower-bound barriers has been established.
