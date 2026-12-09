# Online pattern paintability: nonrepetitive, acyclic, star, and frugal colorings at arbitrary order

**Qian Peng** (corresponding author, qianpeng@student.unimelb.edu.au) and **Peiwei Wu**

Preprint v1.0.0 · December 10, 2026

[Paper](paper.pdf) · [TeX source](paper.tex) · [Citation](CITATION.cff) · [Qian Peng on ORCID](https://orcid.org/0009-0009-2486-2485) · [Peiwei Wu on ORCID](https://orcid.org/0009-0008-3096-1669)

In the painting game, Lister offers a fresh color to a set of unpainted sites and sees Painter's reply before making the next offer. Painter must make each choice permanent. The following bounds hold for every finite simple graph of maximum degree at most $d$, uniformly in its order.

| Coloring requirement | Sufficient tokens per site |
| --- | --- |
| Nonrepetitive vertices | $d^2+(3/2^{1/3}+o(1))d^{5/3}$ |
| Acyclic vertices | $(9/2^{5/3}+o(1))d^{4/3}$ |
| Star forests on every two vertex colors | $(16\sqrt{6}/9+o(1))d^{3/2}$ |
| Acyclic edges, $d\ge2$ | $2(d-1)+\lceil2.15145(d-1)\rceil$ |
| Proper $b$-frugal vertices, fixed $b\ge1$ | $O_b(d^{1+1/b})$ |

Theorems 1 and 3 also give explicit finite-degree ceilings. The nonrepetitive result matches the leading upper coefficient for offline lists. For acyclic edges the benchmark for offline lists is $4(d-1)$. The optimal online constants remain undetermined. [Dujmović, Joret, Kozik and Wood](https://doi.org/10.1007/s00493-015-3070-6) · [Esperet and Parreau](https://doi.org/10.1016/j.ejc.2013.02.007)

For a block of live sites with remaining budgets $h_i$, independent uniform target tokens give an exact worst-case equal-turn probability of $(\min_i h_i)/\prod_i h_i$. Products of these values track forbidden patterns. A conditional inequality for the signed independence polynomial chooses a feasible reply. Its linear form on a clique permits guards that inspect earlier decisions in the same turn. In the edge game, a color previously used at both endpoints of an edge specifies a unique possible opposite edge on a four-cycle. This bounds the number of real offers that the guard can skip. Theorem 5 also treats defect, hypergraph paths, and injective matching tuples declared within an adaptive batch.

## Reproduction

Build the manuscript with Tectonic. The release build used Tectonic 0.17.0 and the timestamp of December 10, 2026 at 00:00 UTC.

~~~sh
SOURCE_DATE_EPOCH=1796860800 tectonic paper.tex
~~~

The verifier requires Python 3.8 or later and uses the standard library. The first command runs all checks and compares the result byte for byte with the accompanying JSON. The second prints the computed report.

~~~sh
python3 -B verify_pattern_paintability.py --check
python3 -B verify_pattern_paintability.py
~~~

The finite checks include 18,932 ordinary block offers, joint firing laws, entry-level matching tuples, induced polynomial ratios, adaptive guard policies, and ordered matching histories. Rational arithmetic checks both edge-coefficient intervals. The proofs in the paper cover all finite graphs and all adaptive histories. [Verification summary](verification_summary.json)

The release archive contains the manuscript, its source, the verifier and its summary, the citation and deposit metadata, this README, and the license. The separate checksum manifest covers those eight files and the archive. With the files together in one directory, run the following command.

~~~sh
shasum -a 256 -c SHA256SUMS.txt
~~~

**2020 Mathematics Subject Classification.** Primary 05C15, secondary 05C65 and 05D40.

The manuscript and accompanying text and data use CC BY 4.0. The Python program uses the MIT License. [License](LICENSE)
