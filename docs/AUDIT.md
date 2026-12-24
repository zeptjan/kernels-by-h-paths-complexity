# Paper IV · Final mathematical audit

**Scope** — The all-pattern characterisation and the bounded-path counting reduction. This is an additional AI-assisted mathematical and computational review. It is independent of the supplied code in the sense that the final checker imports none of it. The same assistant integrated the proofs. There has been no independent human certification.

## Verdict

The two arguments withstand this audit. Theorem 16 preserves the original quantifiers. Theorem 17 extends the gap-pattern result in the supplied review to every positive case of Theorem 16. That extension is an additional written argument in this revision. No dichotomy for the difficulty of counting in the excluded cases is asserted.

## 1. The counting criterion

The criterion concerns one change to a host arc, a loss of exactly one ordered reachable pair to a sink, no gains, and actual inclusion of the post-edit kernel family. The graphs have the same vertex set. The quantifier is over all integers 0 ≤ B ≤ A, including zero and equality.

Two exclusions are essential. With no allowed turn, single arcs are the entire reachability relation and recolouring cannot change it. A preorder with at most two mutual classes rules out a zero final count by the universal existence theorem in Section 3. In the ordered two-class proof, induction restricts the two preorders. The complement of the predecessor set is forward closed for the first preorder. That justifies restricting their composition without assuming that arbitrary host deletions preserve legal paths.

For the converse the following case checks are decisive.

| Case | Reason the encoding is faithful |
| --- | --- |
| A missing loop with an allowed successor | Direct same-colour wires cannot concatenate. Only the edited port can use the full relay. |
| A missing loop with no outgoing turn | The relay begins with an allowed two-letter word. Recolouring its first arc blocks its second. All incoming wire arrivals already block both departures. The two letters of the allowed word may coincide. |
| Reflexive and nontransitive | A two-turn witness gives three distinct colours. In R, passage to the foreign guard cannot finish a second wire, since the entrance would repeat. The shortcut preserves all earlier sources of access to the relay. |
| Preorder with three inequivalent representatives | A strict pair whose lower member fails to reach the third supplies a two-step wire. Otherwise the three representatives form the fork or the antichain. |
| Fork and antichain | A clause obstruction only reaches positions outside its own copy. The forbidden cross-turn blocks every route from the obstruction to variable ports. False positions are excluded, the last true position is forced, and every earlier position is absorbed. This makes the extension unique. |

In the last case a fresh obstruction forces Q. Therefore P is out, the new relay cannot create a replacement, and exactly one pair disappears. Positions for the same input assignment remain unchanged across the edit because all clause rows and variables are unchanged. The same conclusion follows from the triangle equations in the wire cases. The size estimate counts constant work per gate, clause and wire. The lower bound removes sinks and their predecessors from the already computed relation, preserving a one-to-one projection into maximal independent sets. Counting non-sinks in the original host supplies the independent arc lower bound.

## 2. Counting common or destroyed kernels

The function is total. It returns zero outside the explicitly checkable domain in Section 14. Testing the absence of a ten-arc simple prefix and enumerating paths of length at most nine are polynomial for fixed length. The verifier guesses precisely one bit per vertex and tests both computed relations deterministically. Guessing path certificates could count a kernel many times.

In the reduction, input pairs encode assignments including unused bits. Every gate has a forced value. With the editable test bypassed, each assignment has one complete initial kernel. After the edit it survives exactly for a true output. For counting destroyed sets, evaluate the negated formula first. The final count of interest is then exactly the original number of satisfying assignments, with no multiplicative or additive correction.

The scope extension from gap patterns uses the same circuit in the direct and two-step wire cases. In the two exceptional preorders, impose gate consistency clauses and omit the permanent comparison constraint. Each valid gate valuation gives one choice in every clause and the final test controls the output. An obstruction has at most seven vertices. An exit into its clause can visit at most three positions, and then cannot use a variable exit. This gives ten vertices, hence at most nine arcs. The final obstruction stops at Q. In compact S and R, even an auxiliary start can use at most one inter-block wire. With at most two blocks, the relay and the sink, the same length bound follows. The degree-six variant uses a merging tree and is not assumed to satisfy this length bound.

## 3. Falsification tests and results

[The final checker](../checks/final_audit.py) builds hosts from scratch and traces paths from every vertex, tracking the actual used vertices. It checks every reachable pair, the input and gate bits in every kernel, the one-to-one assignment correspondence, and the absence of any replacement. Its enumeration was checked against literal subset enumeration for all 64 loopless three-vertex relations.

- The classification test compares a constructive witness search against reflexivity, transitivity and the number of distinct preorder rows. All 66,067 labelled tables on zero to four colours passed.
- Restricting to the roles actually used yielded 21 signatures. Testing is per signature, not a separate set of host tests for all 66,067 patterns.
- The 25 functions per signature consist of all 2, 4 and 16 truth tables on zero, one and two inputs respectively, plus three functions on three inputs. Both the survivor and destruction versions were checked, giving 1,050 edits. The largest host had 1,159 vertices. Six arcs was the largest legal length observed. Nine is the proven upper bound in the manuscript and is not claimed sharp.
- During development the new checker initially compared gate outputs against a longer vector including the triangle. Restricting that comparison to the circuit coordinates fixed the test. The independent whole-kernel checks still include every vertex.
- The supplied suites, including the 102,003 recolourings and three negative controls, were separately rerun. The two classification censuses may choose different witnesses when a larger palette has several valid triples. Counts by construction are therefore not intrinsic pattern counts.

[Final audit log](../verification/audit.txt) · [Additional counting checks](../verification/counts.txt) · [Lean dependency transcript](../verification/lean.txt)

## 4. Limits and priorities

Theorem 13 has a concrete compact construction in Lean. The formal theorem uses bounded lists, genuine one-pair loss, and complete duplicate-free kernel families. The precise lower bounds, degree six, multiple edits, full Theorem 16, Theorem 17 and the complexity reductions rely on written proofs. Finite computation cannot prove those asymptotic or universal statements.

The full 1999 text confirms nested families under reversing a digraph. Stable-extension counting with a designated argument is also prior work. Priority for the present combined restrictions remains open. A human referee should especially check Section 13.1 and the extension in Section 14, which goes beyond the version externally supplied for this audit. No material was submitted or published by this review.
