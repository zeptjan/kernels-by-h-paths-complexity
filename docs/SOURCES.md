# Prior work and limitations

Search date 23 December 2026. We examined the [arXiv preprint](https://arxiv.org/abs/1605.09589v1) of Galeana-Sánchez and Hernández-Cruz, including pages 10–13 and 18 and Figure 1. The retrieved file from https://arxiv.org/pdf/1605.09589 has SHA-256 3877e9fb3cb8db345923a2d2f366ec6283d1219262e4ac71c9abd336177cf550. [Journal metadata](https://doi.org/10.1002/jgt.22389) gives online publication in 2018, volume 90 in 2019. Wiley returned HTTP 403 for the full article. Appendix A concerns the preprint only. Please check the published version and subsequent corrections before making any public statement about that article.

The motivating path patterns and the positive arguments are discussed in Paper III. We checked its manuscript and the references there. The projection from paths to legal two-letter transitions is related to the general regular simple path query literature. The complexity of fixed regular simple path queries already has a general classification by Bagan, Bonifati and Groz. The draft uses a direct proof for turn patterns and makes no priority claim for the pair reachability classification. The linkage theorem and the two-colour theorem are standard inputs. We checked bibliographic details to varying degrees and did not reprove those two theorems.

An OpenAlex screen used the following queries, reading title and metadata matches rather than obtaining full text for each entry.

- kernel H-paths problem dichotomy Galeana Hernández Cruz patterns paths complexity
- "H-paths" "NP-complete" "patterns" digraph kernels
- "kernels by H-paths" graph complexity dichotomy
- "kernel by H-paths" dichotomy
- "kernels by paths" dichotomy H-arc-colored digraphs
- kernel by H-walks dichotomy problems survey 2026
- A trichotomy for regular simple path queries Bagan
- "regular simple" dichotomy bounded simple paths languages tractable

A citing-record lookup for W2963439221 returned two records. Neither title identified a full complexity classification for simple paths. The search did not locate an earlier solution to Problem 16. Coverage is limited by indexing, mathematical typography and the absence of full texts. No conclusion of originality follows. An independent review should check additional indexes, the journal version, current preprints and the general literature on kernels of implicit reachability relations.

## Revision 2

The earlier search above concerns the original classification. The additional consequences require separate priority checks. We checked the published text of [Panchromatic patterns by paths](https://doi.org/10.7151/dmgt.2459), especially Theorem 15 and Problem 17, against Paper III. We checked the regular-language criterion via Theorem 2.3 and Definition 2.4 of the [Martens–Popp restatement](https://www.theoinf.uni-bayreuth.de/pool/documents/Paper2021-25/Paper2022/rpqs-undirected-graphs.pdf). The fixed-endpoint HAMPATH input convention is in [Carnegie Mellon lecture 18](https://www.cs.cmu.edu/~lblum/flac/Handouts_pdf/Lecture18_handouts.pdf). The 2019 walk paper's published proof remains unchecked. The revision preserves the preprint-only qualification.

## Revision 3

The [author copy of Bagan, Bonifati and Groz](https://perso.liris.cnrs.fr/abonifat/pubs/jcss19.pdf) was checked directly at Lemma 4, pp. 33–34 and Theorems 3 and 6. The two differently labelled copies of each source arc and the single bridge are antecedents of Section 5. Theorem 6 allows exponent zero. Its zero case implies the positive version used in Section 1.1.

The included [Paper III](Paper-III.pdf) is the 23 December manuscript, SHA-256 42ef7d6e6388fc9f5b0822d40a1f03dd8ffa0ff29fdcc2ab062e175e21162e26. See Theorem 2 for the port construction, Section 4 for the fork and Section 5 for the composition proof. Reference [11] is credited through Paper III. Its full text was not checked in this pass. The Wiley version of the walk proof remains unverified.

## Revision 4

The following primary texts were retrieved and checked during the two most recent passes. These checks cover the comparisons described here, not a comprehensive priority search.

- [Harminc (1998)](https://actamath.savbb.sk/pdf/acta0602.pdf), opening statement and construction. Ordinary kernel and solution counts in strongly connected oriented graphs are established prior work.
- [Harminc and Soták (1999)](https://bibliotekanauki.pl/articles/744158.pdf#page=3), pp. 238–239. Proposition 2 explicitly identifies the pairs in each family for positive k ≤ s. A solution is a kernel in the reversed digraph. The construction has two s-vertex tournaments and two additional vertices.
- [Amgoud and Vesic, Lemma 1](https://arxiv.org/abs/2007.04221). Under stable labellings and reversal of the reachability relation, the target of the removed attack is p. A new kernel omitting p transfers back to the old relation.
- [Fichte, Hecher and Meier, Lemma 3 and Theorem 4](https://arxiv.org/abs/1811.11501). Stable extensions containing a designated argument already have a parsimonious counting reduction.

Section 12.1 proves the needed bound on maximal independent sets directly. Section 14 gives a verifier encoding for count preservation. No claim is made to have originated the NOR encoding, the general counting method or arbitrary ordinary kernel numbers. The preprint qualification in Appendix A remains in force.
