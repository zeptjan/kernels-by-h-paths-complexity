# Request for review of Revision 4

Read the revised manuscript as a proposed theorem, independent of the earlier AI report. Focus on the actual encodings and quantifiers. Try to construct a counterexample first. Identify the exact section, assumptions, and a witness for each concern.

1. Check whether the statement matches Problem 16 in arXiv:1605.09589v1. Distinguish a universal versus NP-hard split from universal versus NP-complete. Check the regular-language specialisation for diagonal gaps and the acyclic case.
2. Reconstruct Lemma 5.1 without assuming the port interface. Check all exits including private returns, nontrivial S and R interiors, foreign wires, reciprocal wires, query padding and unsupported positions in the Lean model. Compare finite literal graphs with the typed paths in Unified. In particular, check the forward-closure premise of Extra.retained and injectivity in Extra.exact_projection.
3. Audit uniform generation of the circuit, the at-most-one promise, the total threshold problems, the DP claim for a supplied pair on hosts with one kernel, and the variable-H reduction including queries of unequal sizes. Check the distinction between unique sets and unique certificates.
4. Verify the bundle quantifiers and width-two restriction in Section 8. Check the earlier article's Lemmas 8 and 9 in the precise preprint version. If the journal version is available compare it separately.
5. Review the scope statements in Appendix B against each module. Inspect the programs before running PYTHONUTF8=1 python3 -B verify.py. Independently test at least one adversarial host outside the bundled finite tests. Check for earlier results on every added claim. Report mathematical proof, Lean evidence, finite observations and open checks separately.

No submission or external contact is requested.
