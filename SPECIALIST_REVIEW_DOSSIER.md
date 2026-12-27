# Specialist Review Dossier — Seven Referee Questions & Formal Verification Boundary

> **Draft Status & Honest Scope:** This dossier documents direct answers to the seven core referee questions for [`klein-hypersurfaces-conjecture1`](README.md) (targeting **Conjecture 1** and **Corollary 0.5** of Pastrana & Villaflor, *Hodge cycles of Klein hypersurfaces*, `arXiv:2611.29763v2`, Dec. 17, 2026) and explicitly separates **Lean 4.36.0 kernel-certified steps** from **prose, external-citation, and non-Lean-verified computational steps**. This repository is a draft pending specialist peer review and is **not** a proof of the general Clay Millennium Prize Hodge Conjecture.

---

## Executive Summary Matrix (7 Referee Questions)

| # | Question | Direct Answer | Lean 4.36.0 Certified? | Unverified / Prose / External Steps |
|---|---|---|---|---|
| 1 | **How does the proof cover arbitrarily large degrees $m \in \mathbb{N}$?** | `PV26` Thm. 0.3 / 3.3 reduces all $m \in \mathbb{N}$ at fixed $n$ to a finite denominator set $\mathcal{E}^n(\mathcal{K})$ via $r \equiv 1 - m \pmod e$; our quotient-order bound + exponent monotonicity prove every prime power $q^b \in B$ lies below explicit finite cutoffs, with zero cap on $m$. | **Yes (arithmetic finiteness bounds):** pigeonhole $\rho \le 2|A|$, quotient-order bound, odd-$q$ & $q=2$ monotonicity, master cutoff lemma, all `325/325` prime cutoffs, and universal Mersenne family $\forall N \ge 3$. | `PV26` Thm. 0.3 / 3.3 geometric-to-arithmetic reduction; completeness of the integer factorizations of $\prod (p_i^{N\rho}-1)$; CRT subset-search driver. |
| 2 | **What new lemma makes exhaustive classification possible?** | **Theorem 3.3+ (Coupled-Character Elimination)**: any prime $p_i \in A$ coupled to $q \in B$ must divide $\mathrm{cond}(\chi)$ for a maximal-conductor odd character $\chi \in \Psi_e$, dropping $p_i$ from Eq. (3.2) and cutting $n = 10$ by **`12,417,027×`** (`3.60×10^13 → 2.90×10^6`, `47.1s`). | **Yes (lemma itself):** `cert_thm33_plus_coupled_character_elimination` proves Theorem 3.3+ abstractly in Lean 4.36.0 (`0 sorry`, standard axioms only). | Dynamic application of Theorem 3.3+ inside the external Python/C++ CRT enumerator that outputs the exact lists $\mathcal{E}^n(\mathcal{K})$. |
| 3 | **Are all exceptional characters accounted for?** | Yes under `PV26` Thm. 3.3 + Theorem 3.3+, conditional on factorization completeness and the CRT enumerator: all `325` candidate primes are either eliminated at $b = 1$ or capped at $b_{\max}+1$ (with strict monotonicity for all $b > b_{\max}$), and exhaustive CRT checks every surviving residue $r^N \equiv 1 \pmod e$. | **Partial:** all `325/325` prime-power cutoffs and all-$b$ monotonicity are Lean-certified (`HodgeTurn116..119*.lean`). | **Not Lean-certified:** prime factorization of the finite cyclotomic products generating the 325 candidate primes, and the CRT traversal script extracting `11, 8, 13, 38, 7` denominators. |
| 4 | **Why is dimension $n = 6$ excluded from the zero-exception Hodge result?** | Conjecture 1 **is** resolved for $n = 6$ ($\mathcal{E}^6(\mathcal{K})$ has 8 exact denominators for all $m \in \mathbb{N}$). Only **one** denominator ($e = 204$, four residues $[m]_{204} \in \{20, 44, 128, 152\}$) is excluded from the Hodge corollary because $\alpha_0(204, m) = \xi_{68}^{(204)}$ literally, hitting the open degree-$68$ sixfold Fermat obstruction. | **Yes (identity):** `cert_klein_n6_e204_exact_equality_xi68` certifies $\alpha_0(204, m) = \xi_{68}^{(204)}$ for all 4 residues; $e = 510$ closes via Universal Mersenne cert. | Algebraicity of the other 6 denominators in $\mathcal{E}^6(\mathcal{K})$ cites `PV26` Cor. 0.5 (plus Python $\mathbb{Z}$-torsion check for $e = 102$). Non-algebraicity of $\xi_{68}$ is **not** claimed—it remains open. |
| 5 | **Which proof steps are Lean-certified?** | **35 theorems/lemmas** across 4 modules (`0 sorry`, `0 native_decide`, standard axioms only) certify the arithmetic cutoffs, Theorem 3.3+, Kubert identities, and conic-bundle algebraic/Galois equations—**not** an end-to-end geometric formalization of the Hodge Conjecture. | **Layer A (detailed below):** abstract inequalities, Theorem 3.3+, `325/325` cutoffs, universal Mersenne + $n=8,10,12$ Kubert certs, $X_{110}^4$ conic equation & Galois audit. | **Layer B (detailed below):** Shioda covering, `PV26`/`MMRV26` citations, cyclotomic factorization & CRT enumerator, Tsen + Bloch–Srinivas / Conte–Murre + Lefschetz `(1,1)` geometric descent. |
| 6 | **Does the proof depend on our earlier Fermat $d < 65$ draft?** | **No.** Zero logical dependence on [`fermat-hodge-d-lt-65-draft`](https://github.com/TheLarkInn/fermat-hodge-d-lt-65-draft) ($d = 44, 51/102, 52$); no gap there can propagate here. It **does** depend on published/preprint external Fermat results (`PV26`, `MMRV26` outside $\{44,51,52\}$, Shioda, Aoki, Kang 2016), except at $n = 12$ (`7/7` pure Kubert). | **Partial:** `e=220 → 2ξ_55` (zero `ξ_44`), `e=510`, `e=195 → 5ξ_39`, `n=10` `q≥65`, `n=12` `7/7` are Lean-certified. | Python/$\mathbb{F}_p$ $\mathbb{Z}$-torsion checks confirming `n=6 e=102` and `n=10 e=52, 156` lie in $D_e+S_e$ and `n=4 e=156` reduces to a surface character in $\mathfrak{B}_{78}^2$; external citations (`PV26`, `MMRV26`, Kang 2016). |
| 7 | **Has publication priority been independently established?** | **Timing only, not peer-reviewed priority or correctness.** Dual RFC 3161 timestamps (FreeTSA + DigiCert, `2026-12-27 00:45:03–04 GMT`) cryptographically prove the frozen archive existed at that UTC instant; formal academic priority and validation require arXiv submission and peer review. | **Cryptographically verifiable** via `openssl ts -verify` on `timestamps/{freetsa,digicert}.tsr` (SHA-256 `e7fcb044...3c58ba2`). | **Not yet established:** arXiv posting, specialist peer review, mathematical correctness endorsement, and independent originality audit against unpublished work. |

---

## Detailed Answers (Questions 1–7)

### 1. How does the proof cover arbitrarily large degrees $m \in \mathbb{N}$?

For a fixed even dimension $n$ ($N := n + 2$), the degree $m$ of the Klein hypersurface $Y_m^n \subset \mathbb{P}^{n+1}$ is never bounded.

1. **Reduction to a finite set of denominators (`PV26`, external citation):** By Pastrana & Villaflor (`arXiv:2611.29763v2`, Theorems 0.3 & 3.3), Shioda's monomial covering $\phi : X_{md}^n \dashrightarrow Y_m^n$ ($d = ((m-1)^N - 1)/m$) reduces the Hodge Conjecture for $Y_m^n$ to the algebraicity of $\alpha_0(e, m) = (1, r, r^2, \dots, r^{N-1}) \in \mathfrak{B}_e^n$ ($r := 1 - m \pmod e$) over the exceptional denominators $e \in \mathcal{E}_m^n(\mathcal{K})$. Crucially, $m$ enters **only** through its residue $r \pmod e$.
2. **Eliminating all sufficiently large prime powers $q^b$ (Lean-certified arithmetic engine):** Writing $e = \prod p_i^{\alpha_i}$, partition prime factors into $A = \{i : |G_i| = 1\}$ (which forces $\varphi(p_i^{\alpha_i}) \mid N$, so $A$ is drawn from a tiny finite set of prime powers) and $B = \{j : |G_j| \ge 2\}$, where each $q^b = p_j^{\alpha_j} \in B$ must satisfy Eq. (3.2):
   $$1 \;\le\; \frac{1}{|G_j|} + \sum_{i \in A} \frac{1}{\mathrm{ord}_{G_j}(p_i)}.$$
   Because $\mathrm{ord}_{G_j}(p_i) \ge \mathrm{ord}_{q^b}(p_i^N)$ grows monotonically with $b$, the pigeonhole step $\rho := \min_{i \in A} \mathrm{ord}_{q^b}(p_i^N) \le 2|A|$ forces $q^b \mid \prod_{i \in A}(p_i^{N\rho} - 1)$ for a finite list of exponents $\rho$. Once every prime $q$ dividing that finite product is either rejected at $b = 1$ or capped at $q^{b_{\max}+1}$, strict monotonicity kills all $b > b_{\max}$ simultaneously—giving a finite upper box independent of $m$.
3. **Verification boundary:**
   - **Lean-certified:** `cert_thm33_pigeonhole_rho_bound`, `cert_quotient_order_lower_bound`, `cert_minG_and_ord_monotonicity_in_b` (`HodgeTurn117KleinAuditAndY8Cert.lean`); `cert_thm33_cutoff_master_lemma`, `cert_klein_conjecture1_all_27_prime_power_cutoffs` (`HodgeTurn116KleinBreakthroughCert.lean`); `cert_all_85_rejected_candidate_primes_n4_n6_n8` (`HodgeTurn117`); `cert_n10_all_20_surviving_prime_power_cutoffs`, `cert_n10_all_172_rejected_candidate_primes` (`HodgeTurn118`); `cert_n12_all_21_candidate_primes_unconditional` (`HodgeTurn119`); and `cert_universal_mersenne_telescoping_kubert` ($\forall N \ge 3$, `HodgeTurn118`).
   - **Not Lean-certified:** `PV26` Theorems 0.3 & 3.3 themselves; the integer factorization step listing the 325 candidate primes dividing $\prod(p_i^{N\rho}-1)$; and the CRT traversal script over the surviving finite box.

---

### 2. What new lemma makes exhaustive classification possible?

Pastrana & Villaflor remarked that the raw Theorem 3.3 bounds are *"astronomical, and so they are useless for computer implementation"* (e.g., $3.60 \times 10^{13}$ candidate pairs at $n = 10$). The central original algebraic lemma that collapses this search is **Theorem 3.3+ (Coupled-Character Elimination)** (`PAPER.md` Theorem 2):

- **Statement:** Fix a maximal-conductor odd character $\chi \in \Psi_e := \{\psi \in C^-(e) : \psi(r) = 1\}$ and a prime $q = p_j \in B$ ($|G_j| \ge 2$). Call $i \in A$ **coupled to $q$** if there exist a non-trivial character $\psi_i \pmod{p_i^{\alpha_i}}$ and a character $\psi_j \pmod q$ with $\psi_i(-1)\psi_j(-1) = 1$ and $\psi_i(r)\psi_j(r) = 1$. Then $p_i \mid \mathrm{cond}(\chi)$, so $i$ drops completely out of Eq. (3.2):
  $$1 \;\le\; \frac{1}{|G_j|} + \sum_{\substack{i \in A \\ i \text{ uncoupled to } q}} \frac{1}{\mathrm{ord}_{G_j}(p_i)}.$$
- **Proof idea (3 lines):** If $\chi_{p_i} = 1$, choose $\theta \in \widehat{G_j}$ (possible since $|G_j| \ge 2$) with $\chi_q \psi_j \theta \ne 1$. Then $\chi' := \chi \psi_i \psi_j \theta \in \Psi_e$ preserves the prime conductor $q$ at $j$ while strictly multiplying the conductor by $\mathrm{cond}(\psi_i) \ge p_i$, contradicting maximality of $\mathrm{cond}(\chi)$.
- **Impact:** Slashes raw Eq. (3.2) enumeration from $5.04 \times 10^6 \to 1{,}025$ ($n = 4$), $9.83 \times 10^5 \to 2{,}481$ ($n = 6$), $1.78 \times 10^7 \to 49{,}605$ ($n = 8$), and **$3.60 \times 10^{13} \to 2{,}902{,}488$ (`12,417,027×`, `47.1s`)** at $n = 10$.
- **Verification boundary:**
  - **Lean-certified:** `cert_thm33_plus_coupled_character_elimination` in `lean/HodgeTurn118KleinN10AndAuditCert.lean:62` proves Theorem 3.3+ formally (`0 sorry`, standard axioms only).
  - **Not Lean-certified:** The external Python/C++ CRT search driver applying Theorem 3.3+ across prime-power subsets.

---

### 3. Are all exceptional characters accounted for?

Every step needed to ensure no exceptional denominator or character is missed falls into two clearly separated parts:

1. **Prime-power universe completeness (Lean-certified cutoffs, external factorization):**
   - For each $n \in \{4, 6, 8, 10, 12\}$, the set of primes $q$ that can possibly satisfy Eq. (3.2) at $b = 1$ must divide $\prod_{i \in A}(p_i^{N\rho}-1)$ for $1 \le \rho \le 2|A|$.
   - Every one of the `325` resulting candidate primes (`34 + 35 + 43 + 192 + 21`) is formally checked in Lean: `269` are rejected at $b = 1$, and all `56` surviving prime powers (`9, 8, 10, 20, 9`) are capped at $q^{b_{\max}+1}$, with `cert_minG_and_ord_monotonicity_in_b` proving no higher $b > b_{\max}$ can ever satisfy Eq. (3.2).
2. **Subset/CRT completeness (NOT yet Lean-certified — requires independent code audit):**
   - Given the finite surviving prime-power box for each $n$, an external CRT program traverses all combinations permitted by Theorem 3.3+, solves $r^N \equiv 1 \pmod e$ via CRT, and tests exact Hodge-character membership $\sum_{k=0}^{N-1} \langle t r^k \rangle_e = \frac{N}{2} e$ for all $t \in (\mathbb{Z}/e\mathbb{Z})^\times$ (rejecting decomposable $D_e$ pairs).
   - **Sanity checks:** Exact reproduction of `PV26`'s computations up to $e \le 10^7$ ($n = 4, 6$) and $e \le 10^6$ ($n = 8, 10$), plus exact reproduction of $n = 2$: $\mathcal{E}^2(\mathcal{K}) = \{20, 30, 60, 120\}$.
   - **Honest risk flag for referees:** Because neither (a) the integer factorization of $\prod(p_i^{N\rho}-1)$ nor (b) the CRT subset-search implementation is currently verified inside the Lean kernel, a missed factor or a bug in the CRT loop could omit a denominator. Independent re-factorization and independent re-implementation of the CRT search are straightforward (`< 1 min`) and explicitly welcomed.

---

### 4. Why is dimension $n = 6$ excluded from the zero-exception Hodge result?

Dimension $n = 6$ is **not** excluded from **Conjecture 1**—Conjecture 1 is resolved for $n = 6$ for every $m \in \mathbb{N}$:
$$\mathcal{E}^6(\mathcal{K}) = \{20, 30, 60, 102, 120, 170, 204, 510\}.$$

Rather, **exactly one denominator** ($e = 204$, corresponding to the four congruence classes $[m]_{204} \in \{20, 44, 128, 152\}$) is excluded from the unconditional Hodge Conjecture corollary (`PAPER.md` §2):

- For all four residues $[m]_{204} \in \{20, 44, 128, 152\}$, the Lean-certified theorem `cert_klein_n6_e204_exact_equality_xi68` (`HodgeTurn116KleinBreakthroughCert.lean:113`) proves that the Klein character equals **literally, with zero Kubert terms**, the unique length-$8$ sixfold Fermat obstruction of degree $68$:
  $$\alpha_0(204, m) \;=\; \xi_{68}^{(204)} \;=\; (1, 13, 53, 77, 157, 161, 169, 185) \;=\; \langle 53 \rangle.$$
- Because degree $68 > 65$ lies beyond the $d < 65$ Fermat Hodge frontier (`arXiv:2609.27301v2`), algebraicity of $\xi_{68}$ remains **open** (we do **not** claim $\xi_{68}$ is a counterexample—the Hodge Conjecture predicts it is algebraic).
- For **every other** $m \in \mathbb{N}$ at $n = 6$ ($[m]_{204} \notin \{20, 44, 128, 152\}$), the Hodge Conjecture holds unconditionally (combining Conjecture 1 with `PV26` Corollary 0.5 and our Lean-certified Universal Mersenne identity for $e = 510$).

---

### 5. Which proof steps are Lean-certified? (Arithmetic vs. End-to-End Geometric Boundary)

**Lean 4.36.0 does NOT certify an end-to-end geometric proof of the Hodge Conjecture for Klein hypersurfaces.** It certifies the arithmetic, group-theoretic, Kubert-module, and explicit algebraic-equation engine (`35` theorems/lemmas across `4` modules, `0 sorry`, `0 native_decide`, standard axioms $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$). Every claim outside Layer A below rests on human-readable mathematical prose, external literature citations, or non-Lean-verified computation.

#### Layer A — Machine-Verified by the Lean 4.36.0 Kernel (`lean/*.lean`)

| Proof Component | Exact Lean Module & Theorem(s) |
|---|---|
| Pigeonhole step $\rho \le 2|A|$, quotient-order lower bound $\mathrm{ord}_{G_q}(p_i) \ge \mathrm{ord}_{q^b}(p_i^N)$, odd-$q$ & non-cyclic $q=2$ exponent monotonicity | `HodgeTurn117KleinAuditAndY8Cert.lean`: `cert_thm33_pigeonhole_rho_bound`, `cert_quotient_order_lower_bound`, `cert_minG_and_ord_monotonicity_in_b`; `HodgeTurn116`: `cert_thm33_cutoff_master_lemma` |
| **Theorem 3.3+ (Coupled-Character Elimination)** | `HodgeTurn118KleinN10AndAuditCert.lean`: `cert_thm33_plus_coupled_character_elimination` |
| All **`325 / 325` prime-power cutoffs** ($n = 4, 6, 8, 10, 12$: `269` rejected at $b=1$ + `56` surviving capped at $b_{\max}+1$) | `HodgeTurn116`: `cert_klein_conjecture1_all_27_prime_power_cutoffs`; `HodgeTurn117`: `checkRejPrime_sound`, `cert_all_85_rejected_candidate_primes_n4_n6_n8`; `HodgeTurn118`: `check4_sound`, `check5_sound`, `cert_n10_all_20_surviving_prime_power_cutoffs`, `cert_n10_all_172_rejected_candidate_primes`; `HodgeTurn119`: `check1_sound`, `check2_sound`, `cert_n12_all_21_candidate_primes_unconditional` |
| **Universal pure-$p=2$ Mersenne telescoping Kubert identity** ($\forall N \ge 3$, closing $e = 30, 126, 510, 2046, 8190, 32766, \dots$) | `HodgeTurn118KleinN10AndAuditCert.lean`: `cert_universal_mersenne_telescoping_kubert`; `HodgeTurn116`: `cert_klein_n8_e2046_telescoping_kubert_closure` |
| Abstract Kubert mod-$D$ soundness over any `AddCommGroup M` | `HodgeTurn119KleinN10HodgeAndN12Cert.lean`: `cert_kubert_mod_D_soundness` (+ helper soundness lemmas) |
| **$n = 6, e = 204$ exact equality** $\alpha_0(204, m) = \xi_{68}^{(204)}$ (4 residues) | `HodgeTurn116KleinBreakthroughCert.lean`: `cert_klein_n6_e204_exact_equality_xi68` |
| **$n = 8, e = 220$ reduction to $2\xi_{55}$** (13 Kubert terms) | `HodgeTurn116KleinBreakthroughCert.lean`: `cert_klein_n8_e220_13term_kubert_reduction_to_xi55` |
| **$X_{110}^4 / (K_{\mathrm{sym}} \rtimes S_5)$ conic-bundle algebra & Galois audit** (Newton $p_{11}$, lattice det $110{,}000$, $C_2(1,0,0)=22$, $\Delta(1,0,0,0)=-33 \ne 0$, $H_5=\{1,31,71,81,91\}$ all even $5$-cycles $\mathrm{sgn}=+1$) | `HodgeTurn117KleinAuditAndY8Cert.lean`: `newton_recurrence_p11`, `newton_p11_identity`, `cert_xi55_s5_conic_bundle_on_X110_4`; `HodgeTurn118`: `cert_xi55_galois_s5_even_stabilizer_audit` |
| **$n = 10$ closures:** $e = 195 \to 5\xi_{39}$ (6 terms, zero $\xi_{65}$) & all `11` remaining $q \ge 65$ denominators (`15` orbits, `64` residues) in $D_e + S_e$ | `HodgeTurn119KleinN10HodgeAndN12Cert.lean`: `cert_klein_n10_e195_exact_reduction_to_5_xi39`, `cert_klein_n10_all_11_remaining_q_ge_65_in_DS` |
| **$n = 12$ complete closure:** all `7 / 7` denominators in $D_e + S_e$ | `HodgeTurn119KleinN10HodgeAndN12Cert.lean`: `cert_klein_n12_all_7_denominators_pure_kubert` |

#### Layer B — NOT Lean-Certified (Prose, External Literature, or Non-Lean Computation Requiring Specialist Review)

1. **Geometric reduction from $Y_m^n$ to $\mathcal{E}^n(\mathcal{K})$ and Eq. (3.2):** Cited from Pastrana & Villaflor (`arXiv:2611.29763v2`, Theorems 0.3, 3.3, 4.1 & Corollary 0.5) and Shioda's monomial covering $\phi : X_{md}^n \dashrightarrow Y_m^n$.
2. **Factorization completeness & CRT enumeration:** Prime factorization of $\prod_{i \in A}(p_i^{N\rho}-1)$ producing the `325` candidate primes, and the Python/C++ CRT script enumerating the exact surviving sets $\mathcal{E}^n(\mathcal{K})$ (`11, 8, 13, 38, 7` denominators).
3. **Geometric descent for the Kang-free $S_5$-symmetric conic bundle ($n = 8, e = 220$):** Showing birationality of $X_{110}^4 / (K_{\mathrm{sym}} \rtimes S_5)$ to the weighted-projective conic bundle over $\mathbb{P}(1,2,3,1)$, invoking Tsen's theorem + Bloch–Srinivas (1983) / Conte–Murre (1978) + Lefschetz `(1,1)` to conclude $H^{2,2}(\widetilde{Z}, \mathbb{Q})$ is algebraic, and verifying non-zero projection of $\eta_+$ onto $V(\xi_{55})$. (Note: $e = 220$ also has an independent published route via `MMRV26` / Kang 2016.)
4. **Small-denominator ($q < 65$) algebraicity & $\mathbb{Z}$-torsion checks:** Reliance on `PV26` Corollary 0.5 and `MMRV26` (`arXiv:2609.27301v2` Theorem 1.1) for $n = 4$, $n = 6 \setminus \{204, 510\}$, and the `25` $q < 65$ denominators of $n = 10$ (including Python/$\mathbb{F}_p$ $\mathbb{Z}$-membership checks for $n = 6, e = 102$ and $n = 10, e \in \{52, 156\}$ that are not yet encoded as Lean certificates).

---

### 6. Does the proof depend on our earlier Fermat $d < 65$ result?

**No — there is zero logical dependence on [`fermat-hodge-d-lt-65-draft`](https://github.com/TheLarkInn/fermat-hodge-d-lt-65-draft) (which targets the three sixfold Fermat exceptions $d \in \{44, 51 \text{ (lifted to } 102\text{)}, 52\}$).** Any unresolved gap in that earlier draft **cannot** propagate into this repository.

#### Exhaustive Audit of Every Multiple of $\{44, 51, 52\}$ Across $\mathcal{E}^4, \mathcal{E}^6, \mathcal{E}^8, \mathcal{E}^{10}, \mathcal{E}^{12}$

| Earlier Fermat Degree | Multiples Appearing in $\mathcal{E}^n(\mathcal{K})$ ($n \le 12$) | Actual Behavior Here | Verification Status |
|---|---|---|---|
| **$d = 44$** | **$n = 8, e = 220 = 5 \cdot 44$** (none in $n = 4, 6, 10, 12$) | Reduces in 13 Kubert terms to **$2\xi_{55}$** (**zero $\xi_{44}$ component**). Closed independently via Kang (2016) / `MMRV26` and via our Kang-free $S_5$ conic bundle on $X_{110}^4$. | Reduction + conic algebra **Lean-certified** (`HodgeTurn116..118`); geometric descent is prose/citation. |
| **$d = 51$ (lifted $102$)** | **$n = 6, e \in \{102, 204, 510\}$** (none in $n = 4, 8, 10, 12$) | $e = 510 \in D_{510}+S_{510}$ (Universal Mersenne); $e = 102 \in D_{102}+S_{102}$ over $\mathbb{Z}$ (zero torsion); $e = 204$ equals $\xi_{68}^{(204)}$ (not $\xi_{51}$) and is **explicitly excluded**. | $e = 510$ & $e = 204$ **Lean-certified**; $e = 102 \in D_{102}+S_{102}$ checked by Python/$\mathbb{F}_p$ rank audit + `PV26` Cor. 0.5 (not yet a Lean cert). |
| **$d = 52$** | **$n = 4, e = 156 = 3 \cdot 52$**; **$n = 10, e \in \{52, 156\}$** (none in $n = 6, 8, 12$) | At $n = 10$, both $e = 52$ and $e = 156$ lie directly in $D_e + S_e$ over $\mathbb{Z}$ (zero torsion). At $n = 4$, $Y_m^4$ is a **fourfold** (not sixfold $X_{52}^6$), and $s_{2,1}+s_{2,55}+s_{2,61}$ reduces $\alpha_0(156)$ to the **surface** Hodge character $(1, 39, 55, 61) \in \mathfrak{B}_{78}^2$ (Lefschetz `(1,1)` and `PV26` Cor. 0.5). | Checked by Python/$\mathbb{F}_p$ rank audit + explicit surface reduction + `PV26` Cor. 0.5 (not yet Lean-certified). |

#### What External Fermat Results This Proof *Does* Depend On
- **$n = 12$ (`7 / 7` denominators):** **Zero** Fermat torsion input—all 7 denominators lie purely in $D_e + S_e$ (Lean-certified), requiring only Shioda's monomial covering + Kubert relations.
- **$n = 4, 6 \setminus \{204\}, 8, 10$:** Depends on **external** Fermat results already established in the literature—specifically Pastrana & Villaflor (`arXiv:2611.29763v2` Thm. 3.3, Cor. 0.5) and Miranda–Movasati–Rufino–Villaflor (`arXiv:2609.27301v2` Thm. 1.1, which proved Fermat Hodge for all $d < 65$ *outside* $\{44, 51, 52\}$, covering e.g. $d = 35, 39, 55$), together with Shioda (1979), Aoki (1983/1987), Kang (2016), and Lefschetz `(1,1)`.

---

### 7. Has publication priority been independently established?

We draw a strict distinction between **cryptographic proof of timing** and **academic priority / validation**:

- **What IS independently established (timing only):**
  - The frozen archive `klein_conjecture1_bundle.tar` (`MANIFEST_SHA256.txt`, `PAPER.md`, `PAPER.pdf`, `tex/paper_klein_conjecture1.tex`, and `lean/HodgeTurn116..119*.lean`; SHA-256 `e7fcb044c9fec5a463a9e63834014924e8e98400f9f4fcea275ebcd4b3c58ba2`) is cryptographically timestamped by two independent public RFC 3161 Time-Stamping Authorities:
    - **FreeTSA:** `2026-12-27 00:45:03.211 GMT` (`timestamps/freetsa.tsr`, verifiable via `openssl ts -verify` — see [`timestamps/VERIFY_TIMESTAMP.md`](timestamps/VERIFY_TIMESTAMP.md)).
    - **DigiCert Public TSA:** `2026-12-27 00:45:04 GMT` (`timestamps/digicert.tsr`).
  - Public GitHub commit history provides an additional immutable publication record. (Note: this dossier and `README.md` link were added *after* that bundle was sealed; none of the timestamped files in `timestamps/MANIFEST_SHA256.txt` were modified.)
- **What is NOT established yet:**
  - An RFC 3161 timestamp establishes **only** that those exact bytes existed at that UTC timestamp. It does **not** certify mathematical correctness, completeness, or originality over independent unpublished work.
  - Formal academic priority and validation still require posting to **arXiv** (`math.AG` / `math.NT`) and completing **specialist peer review** (including outreach to Pastrana, Villaflor, and Movasati).
