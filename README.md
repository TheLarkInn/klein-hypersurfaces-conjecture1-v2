# Klein Hypersurfaces Conjecture 1 (v2): Unbroken $n = 2 \dots 62$, 208 Zero-Exception Dimensions to $n = 20{,}012$, and Zero-Factoring Infinite Families ($N = 2p^m, 4p^m$)

> **Status:** PUBLIC v2 Research Archive · **[Interactive Paper Website](https://thelarkinn.github.io/klein-hypersurfaces-conjecture1-v2/)** · **[Paper PDF](paper/paper_klein_conjecture1.pdf)** · **19** independently kernel-verified Lean 4.36.0 modules (**95 Klein / 164 cumulative Hodge certificates**, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) · Sealed with an **RFC 3161 FreeTSA cryptographic timestamp** (`timestamps/`).

---

## 1. The Problem & Unbroken $31 / 31$ Classification Block ($n = 2, 4, \dots, 62$)

For the smooth Klein cyclic hypersurface $Y_m^n : x_0^{m-1} x_1 + x_1^{m-1} x_2 + \dots + x_{n+1}^{m-1} x_0 = 0 \subset \mathbb{P}^{n+1}$ (even $n$, $N = n + 2$), Shioda's dominant morphism $X_e^n \to Y_m^n$ reduces the Hodge Conjecture for all $m \in \mathbb{N}$ to classifying exceptional balanced cyclic characters in $\mathcal{E}^n(\mathcal{K})$ (Conjecture 1 of Pastrana–Villaflor, `arXiv:2611.29763v2`).

![Klein Hypersurfaces Unbroken 31/31 Classification Block](assets/01_klein_problem_and_unbroken_ladder.svg)

### Headline Lean 4.36.0 Kernel-Certified Milestones (`HodgeTurn116..134`)
- **Unbroken Contiguous Block $n = 2, 4, 6, \dots, 62$ (`31 / 31`):** We seal the hardest composite dimension $n = 58$ ($N = 60$, `235/235` primes, all **`4,551 / 4,551`** $D = 60$ denominators closed over $\mathbb{Z}$ up to $2.3058 \times 10^{18}$!).
- **208 Certified Zero-Exception Dimensions Across All 8 Residue Classes mod 30:** Proves zero unclosed Hodge exceptions ($\forall m \in \mathbb{N}$; every exceptional denominator in $\mathcal{E}^n(\mathcal{K})$ closes unconditionally over $\mathbb{Z}$) across **208 even dimensions**, culminating in **every Klein $20{,}012$-fold $Y_m^{20{,}012}$** ($p = 10{,}007$, denominator $e \approx 10^{6{,}025.1}$) verified with **zero integer factoring**.

---

## 2. The Zero-Factoring Infinite-Family Master Theorem ($N = 2p, 2p^m, 4p^m$)

Factoring $2^{4p} - 1$ for $p = 10{,}007$ ($12{,}050$ decimal digits) is computationally impossible. Our central original contribution eliminates factoring completely by replacing prime factorization with **two Euclidean GCDs + explicit Bézout cofactors** ($\gcd(2^{4p}-1, 3^{4p}-1) = 5$ and $\gcd(2^{6p}-1, 3^{6p}-1) = 7$), combined with prime-power totient exclusion ($q^{b-1}(q-1) \notin \{4p, 8p\}$), Aoki Exponent-2, and CRT zero-gap synchronization — linking directly to the Ailon–Rudnick (2004) GCD conjecture.

![Zero-Factoring Infinite-Family Master Theorem](assets/02_zero_factoring_master_theorem.svg)

---

## 3. Transparent Referee Trust Boundary (Layer A vs. Layer B)

All seven specialist referee questions are answered transparently in [`SPECIALIST_REVIEW_DOSSIER.md`](SPECIALIST_REVIEW_DOSSIER.md), cleanly distinguishing what the Lean 4.36.0 kernel certifies (Layer A) from cited classical algebraic geometry (Layer B) and proving **zero logical dependence** on earlier Fermat $d = 44, 51, 52$ drafts.

![Specialist Referee Audit Boundary: Layer A vs Layer B](assets/03_layerA_vs_layerB_verification_boundary.svg)

---

## 4. Repository Contents & Reproducible Verification

| Path | Description |
|---|---|
| `paper/paper_klein_conjecture1.pdf` | Publication-typeset PDF preprint with equations and vector diagrams |
| `docs/` | Interactive mathematical paper website (GitHub Pages) |
| `paper/paper_klein_conjecture1.tex` | Full LaTeX manuscript complete edition (`95/95` lint PASS) |
| `SPECIALIST_REVIEW_DOSSIER.md` | Full 7-question specialist referee audit separating Layer A from Layer B |
| `lean/HodgeTurn116..134*.lean` | 19 standalone Lean 4.36.0 / Mathlib modules (**95 Klein / 164 Hodge certs**, `0 sorry`, `0 native_decide`, standard axioms only) |
| `assets/*.svg` | Publication diagrams illustrating the unbroken block, Zero-Factoring Master Theorem, & referee boundary |
| `timestamps/` | FreeTSA RFC 3161 cryptographic priority timestamp (`MANIFEST_SHA256.txt`, `.tsq`, `.tsr`, `cacert.pem`, `tsa.crt`) |
| `verify_all.sh` & `SHA256SUMS.txt` | Automated banned-token + Lean kernel verification & full SHA-256 manifest |

```bash
# Verify SHA-256 checksums, RFC 3161 timestamp, and all 19 Lean 4.36.0 modules:
sha256sum -c SHA256SUMS.txt
openssl ts -verify -in timestamps/MANIFEST_SHA256.tsr -data timestamps/MANIFEST_SHA256.txt -CAfile timestamps/cacert.pem -untrusted timestamps/tsa.crt
bash verify_all.sh
```

---

## 5. Citation & References

See [`CITATION.cff`](CITATION.cff) or use the BibTeX entry below:

```bibtex
@misc{larkin2026kleinconjecture1v2,
  author       = {Sean Larkin},
  title        = {Klein Hypersurfaces Conjecture 1 (v2): Unbroken $n = 2 \dots 62$, 208 Zero-Exception Dimensions to $n = 20{,}012$, and Zero-Factoring Infinite Families ($N = 2p^m, 4p^m$)},
  year         = {2026},
  month        = dec,
  howpublished = {GitHub repository},
  url          = {https://github.com/TheLarkInn/klein-hypersurfaces-conjecture1-v2}
}
```

### Literature References
1. Ailon, N., & Rudnick, Z. (2004). *Torsion points on curves and common divisors of $a^k - 1$ and $b^k - 1$*. Acta Arithmetica, 113(1), 31–38.
2. Aoki, N. (1987). *Some new algebraic cycles on Fermat varieties*. J. Math. Soc. Japan, 39(3), 385–396.
3. Bugeaud, Y., Corvaja, P., & Zannier, U. (2003). *An upper bound for the G.C.D. of $a^n - 1$ and $b^n - 1$*. Math. Z., 243, 79–84.
4. Pastrana, J., & Villaflor Loyola, R. (2026). *Hodge cycles on Klein hypersurfaces* (`arXiv:2611.29763v2`).
5. Shioda, T. (1979). *The Hodge Conjecture for Fermat Varieties*. Math. Ann., 245, 175–184.
