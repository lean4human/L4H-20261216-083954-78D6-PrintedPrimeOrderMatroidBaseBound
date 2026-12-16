# A false prime-order rank bound printed in the Garden

## Original statement

Does the following formula printed in the Garden hold for every finite matroid $M$ and map $w:E\to\mathbb Z_p$ with $p$ prime? The number of distinct base weight sums is at least $\min(p,\sum_g r(w^{-1}(g)))$.

## Source or original work

The Garden discussion omits the correction of one minus the rank that appears in Schrijver and Seymour’s Theorem 2.1. The mistake belongs to the transcription.

## Definitions and assumptions

Use exactly the displayed right side from the discussion, with no rank correction. A base contributes one sum modulo the prime.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Bases of many weights

https://web.archive.org/web/20241212173433id_/http://www.openproblemgarden.org/op/bases_of_many_weights

File SHA-256: dcf87deeb41b4d8ce2924f7e3ff445e88bfeba922bf7d7392b2c204097dbf1b2

Open Problem Garden, node 369, Discussion, Schrijver and Seymour as printed

Theorem (Schrijver, Seymour) Let $ M $ be a matroid on $ E $, let $ p $ be prime, and let $ w : E \rightarrow {\mathbb Z}_p $ be a map. Then $ \#\{ \sum_{b \in B} w(b) : B \mbox{ is a base} \} \ge \min \{p, \sum_{g \in {\mathbb Z}_p} rk(w^{-1}(g)) \} $.
