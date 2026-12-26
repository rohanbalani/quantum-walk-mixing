# Quantum walk mixing on cycles (Lean 4)

**Paper:** R. Balani, *Uniform mixing of continuous-time quantum walks on cycles and Schanuel's conjecture*, [arXiv:2612.33602](https://arxiv.org/abs/2612.33602) (2026).

**Manuscript and source archive:** [Zenodo](https://doi.org/10.5281/zenodo.25403163).

**Source code:** [GitHub repository](https://github.com/rohanbalani/quantum-walk-mixing).

A Lean 4 / Mathlib formalization of two results on continuous-time quantum walks on cycles:

1. **Even cycles, unconditionally:** the walk never comes close to the uniform distribution.
2. **All cycles, assuming Schanuel's conjecture:** only $C_3$ and $C_4$ admit uniform mixing, which is the conjecture of Ahmadi, Belk, Tamon and Wendler [ABTW]. Every case $n \ge 5$ is proved in Lean.

## Setting

Let $U(t) = e^{-itH}$ with $H = A/2$, where $A$ is the adjacency matrix of the cycle $C_n$, and let $P_j(t) = |U(t)_{j0}|^2$ be the probability that the walk started at vertex $0$ is at vertex $j$ at time $t$. *Uniform mixing* means $P_j(t) = 1/n$ for all $j$ at some $t > 0$. *ε-uniform mixing* means all $P_j(t)$ can be made simultaneously within any $\varepsilon > 0$ of $1/n$.

The definitions `cycleHamiltonian`, `transition` and `IsUniform` are copied verbatim from [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/quant-ph.0209106/CycleMixing.lean), so the uniform-mixing theorems below are cases of the open statement `cycle_mixing` there.

## Result 1: even cycles (unconditional)

**Theorem.** If $n \ge 6$ is even, then for every $t \in \mathbb{R}$ there is a vertex $j$ with

$$\left|P_j(t) - \frac{1}{n}\right| \ge \frac{1}{n^2}.$$

So for even $n \ge 6$, $C_n$ admits neither ε-uniform nor uniform mixing. The theorem holds for every bipartite circulant Hamiltonian on $\mathbb{Z}/n$: $H_{ij} = c(i-j)$ with any real weights satisfying $c(-s) = c(s)$ and $c(s) = 0$ for even $s$.

## Result 2: all cycles, assuming Schanuel's conjecture

**Theorem.** Assume Schanuel's conjecture. Then $C_n$ admits uniform mixing only for $n = 3$ and $n = 4$.

In Lean this is `AllCycles.cycle_mixing_of_schanuel`: the statement `cycle_mixing` of formal-conjectures, for every $n \ge 5$, with Schanuel's conjecture as a hypothesis. The cases split three ways:

| Range of $n$ | How it is proved |
|---|---|
| even $n \ge 6$ | Result 1 (no Schanuel needed) |
| all $n \ge 26$ | norm argument (steps 1–6 below) |
| odd $5 \le n \le 25$ | chain certificates (step 7 below), checked by Lean's kernel |

Schanuel's conjecture enters as an explicit hypothesis `AllCycles.SchanuelConjecture`, not as an axiom. Its statement is copied from formal-conjectures (`Schanuel.schanuel_conjecture`) and openai/math (`OAI.NumberTheory.Transcendence.schanuel`).

## Lean names

Every result is machine-checked. There is no `sorry`, and each theorem below uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Result | Lean name |
|---|---|
| Result 1, bipartite circulants | `EvenCycleMixing.bipartite_circulant_deviation` |
| Result 1, cycle $C_n$ | `EvenCycleMixing.even_cycle_deviation` |
| No ε-uniform mixing, even $n \ge 6$ | `EvenCycleMixing.even_cycle_not_eps_uniform` |
| No uniform mixing, even $n \ge 6$ | `EvenCycleMixing.even_cycle_no_uniform_mixing` |
| **Schanuel ⇒ no uniform mixing, all $n \ge 5$** | `AllCycles.cycle_mixing_of_schanuel` |
| Schanuel ⇒ no uniform mixing, $n \ge 26$ | `AllCycles.cycle_no_uniform_mixing_of_schanuel` |
| Schanuel ⇒ no uniform mixing on $C_n$, odd $5 \le n \le 25$ | `AllCycles.no_uniform_mixing_5`, …, `AllCycles.no_uniform_mixing_25` |
| Schanuel + uniform mixing ⇒ common factor of all $F_s$ | `AllCycles.exists_common_factor_of_uniform` |
| Schanuel ⇒ $r-1$ of the $e^{-it\lambda_i}$ are algebraically independent | `AllCycles.exists_algebraicIndependent_of_schanuel` |
| Common factor from algebraic dependence | `AllCycles.exists_common_factor` |
| Width of a factor ≤ width of the polynomial | `AllCycles.weight_sub_le_width_of_dvd` |
| Norm bound $\prod_a \lvert\sigma_a(2v)\rvert \ge 1$ | `AllCycles.one_le_prod_abs_sigma` |
| Top transfer from a polynomial to its factors | `AllCycles.top_eq_of_dvd` |
| A valid chain certificate rules out uniform mixing | `AllCycles.no_uniform_of_chain` |

## Status of Schanuel's conjecture

On December 11–12, 2026, OpenAI posted a claimed proof of Schanuel's conjecture [OAI], with a Lean formalization whose main theorem `OAI.NumberTheory.Transcendence.schanuel` has exactly the statement of `AllCycles.SchanuelConjecture`. Press reports say Andrew Sutherland (MIT) rechecked it, with module-by-module rechecking still incomplete as of December 13; it has not been peer reviewed.

If that proof stands, Result 2 becomes unconditional: the ABTW conjecture is true. In Lean, the step would be

```lean
AllCycles.cycle_mixing_of_schanuel OAI.NumberTheory.Transcendence.schanuel
```

This composition has **not** been compiled. openai/math pins Lean `v4.34.1` with an older Mathlib, while this project uses `v4.36.0`, and OpenAI's proof imports all of Mathlib plus about 900 files of its own.

## Context

- Ahmadi, Belk, Tamon and Wendler [ABTW] conjectured that $C_3$ and $C_4$ are the only cycles with uniform mixing.
- Godsil, Mullin and Roy [GMR] proved this for even $n \ge 6$ and for primes $p \ge 5$; for even $n$ divisible by 4 their argument uses the Gelfond–Schneider theorem. They also showed that $C_p$ admits ε-uniform mixing.
- Monterde [M, Thm 9] showed that ε-uniform mixing on a weighted bipartite graph forces $4 \mid n$. If the graph is also singular with integer weights, $n$ must be an even perfect square. Since $A(C_n)$ is singular exactly when $4 \mid n$, this left the even cycles $C_{4a^2}$ with $a \ge 2$ ($C_{16}, C_{36}, C_{64}, \dots$) open.
- Cao and Zhu [CZ] excluded uniform mixing on $C_9$ and $C_{15}$ (see also [GPY] for $C_9$) and showed that $C_{p^2}$ admits ε-uniform mixing. A Lean proof for $C_{21}$ has been posted [TR], and Aw, Cao and Ku [ACK] have since excluded every cycle of prime-power order $n \ge 5$.
- Ye [Ye] was the first to prove, and formalize in Lean, that Schanuel's conjecture implies the full ABTW conjecture (posted 15 December 2026). Our proof of that implication (Result 2) was found independently; both reduce to a common factor of the autocorrelation polynomials and rule it out differently.

**New here** (to our knowledge, as of December 2026):

1. $C_4$ is the only even cycle with ε-uniform mixing. This settles $C_{4a^2}$ for $a \ge 2$.
2. The same holds for all bipartite circulants of order $n \ge 6$ with arbitrary real weights, with an explicit gap of $1/n^2$ at every time.
3. The even case of the ABTW conjecture gets a proof without transcendence theory.

**Also here:**

4. An independent proof, and an independent Lean formalization, of Ye's theorem [Ye] that Schanuel's conjecture implies the full ABTW conjecture.
5. Everything above is formalized in Lean 4.

## Proof outline, Result 1

Write $n = 2m$ and $\omega = e^{2\pi i/n}$.

1. **Diagonalize.** $H = F\,\mathrm{diag}(\mu)\,F^{-1}$ with $F_{jk} = \omega^{jk}$. So $n\,U(t)_{j0} = \hat z_j := \sum_k \omega^{jk} z_k$, where $z_k = e^{-it\mu_k}$ and $|z_k| = 1$.
2. **Use bipartiteness.** Because $c$ lives on odd residues, $\mu_{k+m} = -\mu_k$, so $z_{k+m} = \overline{z_k}$. Hence $\hat z_j$ is real for even $j$ and purely imaginary for odd $j$. Write $\hat z_j = r_j$ or $i r_j$ with $r_j$ real and $r_{-j} = r_j$. Unitarity gives $\sum_j r_{j+l} r_j = 0$ for every even $l \ne 0$.
3. **Round.** If $|nP_j(t) - 1| < 1/n$ for all $j$, then $|r_j^2 - n| < 1$. Let $\sigma_j$ be the sign of $r_j$. Each product $r_{j+l} r_j$ is then within $1$ of $n\,\sigma_{j+l}\sigma_j$, so the integer autocorrelation $\sum_j \sigma_{j+l}\sigma_j$ vanishes for every even $l \ne 0$.
4. **Count.** No symmetric $\pm1$ sequence on $\mathbb{Z}/n$ with $n \ge 6$ even has that property. All its autocorrelations are $\equiv n \pmod 4$, which rules out $n \equiv 2 \pmod 4$. For $4 \mid n$, a pairing argument forces the autocorrelation at shift $n/2$ to equal $\pm(n-2) \pm 2 \ne 0$.

The header of [`QuantumWalkMixing/EvenCycles.lean`](QuantumWalkMixing/EvenCycles.lean) gives the full argument.

## Proof outline, Result 2

Let $\mu_k = \cos(2\pi k/n)$ and $z_k = e^{-it\mu_k}$.

1. **Autocorrelations.** Uniform mixing at time $t$ forces $\sum_k z_{k+s}\overline{z_k} = 0$ for every $s \ne 0$.
2. **Polynomials.** The $\mu_k$ span a lattice $\Lambda \subset \mathbb{R}$ of rank $r = \varphi(n)/2$. Pick a basis $\lambda_1, \dots, \lambda_r$ and write $\mu_k = \sum_i c_{k,i} \lambda_i$. With $u_i = e^{-it\lambda_i}$, step 1 says $F_s(u) = 0$, where $F_s = \sum_k u^{c_{k+s} - c_k}$ (shifted to be a polynomial).
3. **Schanuel.** The numbers $-it\lambda_1, \dots, -it\lambda_r$ are linearly independent over $\mathbb{Q}$ and the $\lambda_i$ are algebraic, so at least $r-1$ of the $u_i$ are algebraically independent.
4. **Common factor.** Then all the $F_s$ share a factor $G$ with two different monomials, with exponents $p \ne q$.
5. **Width.** Fix a Galois conjugation $\sigma_a$ of $\mathbb{Q}(\zeta_n)$ and take $s = a^{-1} \bmod n$. Then $\sigma_a(\mu_{k+s} - \mu_k) = -2\sin(\pi/n)\sin(\pi(2ak+1)/n)$, so the exponents of $F_s$ spread over an interval of length at most $4\sin(\pi/n)$ under $\sigma_a$. A factor spreads no more than its multiple, so $v = p - q \in \Lambda \setminus \{0\}$ satisfies $|\sigma_a(v)| \le 4\sin(\pi/n)$ for every $a$.
6. **Norm.** $2v$ is a nonzero algebraic integer, so $\prod_a |\sigma_a(2v)| \ge 1$. Each factor is at most $8\sin(\pi/n)$, which is $< 1$ for $n \ge 26$. Contradiction.

For odd $5 \le n \le 25$, $8\sin(\pi/n) \ge 1$ and step 6 fails. These cases use a different contradiction:

7. **Chains.** Order monomials by an injective weight $W$. If $W$ and another weight $W'$ pick out the same extreme monomial of some $F_s$, they pick out the same extreme monomial of its factor $G$ (the extreme monomial of a product is the product of the extreme monomials). So a chain of weights $W_0, W_1, \dots, W_N = -W_0$, each consecutive pair agreeing on the top monomial of some $F_s$, shows that $G$'s $W_0$-largest monomial is also its $W_0$-smallest; then $G$ has only one monomial, contradicting step 4. The weights are integer combinations of the power-basis coordinates of $\mathbb{Q}(\zeta_n)$, with ties broken by $\sigma_1$. For each $n$ a computer search found a chain of two to four steps, and Lean checks it by direct computation (`decide`).

The headers of [`QuantumWalkMixing/AllCycles.lean`](QuantumWalkMixing/AllCycles.lean), [`Chain.lean`](QuantumWalkMixing/Chain.lean) and [`SmallCycles.lean`](QuantumWalkMixing/SmallCycles.lean) summarize the formal proof.

## Building

Install Lean with [elan](https://github.com/leanprover/elan). Then run, in this folder:

```
lake exe cache get
lake build
```

`lake exe cache get` downloads prebuilt Mathlib. The build should end with `Build completed successfully`. Versions are pinned to Lean `v4.36.0` and Mathlib `v4.36.0`.

To print the axioms of the main theorems, run

```
lake env lean scripts/PrintAxioms.lean
```

Two optional Python scripts (need `pip install python-flint`; each runs in seconds):

- `python scripts/gen_small_cycles.py` regenerates the chain certificates in `SmallCycles.lean`. Lean re-checks them, so this script does not need to be trusted.
- `python scripts/small_odd_cycles.py` is an independent cross-check by a different method: it computes $\gcd(F_1, F_2)$ exactly for odd $5 \le n \le 25$. Each line should end in `True`.

## Layout

- `QuantumWalkMixing/EvenCycles.lean`: Result 1.
- `QuantumWalkMixing/SmallCycles.lean`: Result 2 for all $n \ge 5$, and the certificates for odd $5 \le n \le 25$.
- `QuantumWalkMixing/Chain.lean`: the chain argument.
- `QuantumWalkMixing/AllCycles.lean`: Result 2 for $n \ge 26$, and the reduction to a common factor.
- `QuantumWalkMixing/SchanuelReduction.lean`: Schanuel's conjecture ⇒ algebraic independence of the $u_i$.
- `QuantumWalkMixing/CommonFactor.lean`: algebraic dependence ⇒ common factor.
- `QuantumWalkMixing/Width.lean`: widths of factors.
- `QuantumWalkMixing/CycloNorm.lean`: Galois conjugates of $\Lambda$ and the norm bound.
- `QuantumWalkMixing.lean`: root module.
- `scripts/PrintAxioms.lean`: prints the axioms of the main theorems.
- `scripts/gen_small_cycles.py`: finds the chain certificates.
- `scripts/small_odd_cycles.py`: independent gcd cross-check of odd $5 \le n \le 25$.
- `.github/workflows/lean_action_ci.yml`: rebuilds the project on GitHub after every push.

## Unconditional version

Carlo Perassi has compiled this repository, unchanged, together with a port of OpenAI's Lean proof of Schanuel's conjecture [OAI] to Lean and Mathlib v4.36.0: [carlok/quantum-walk-unconditional](https://github.com/carlok/quantum-walk-unconditional). There, `cycle_mixing` is `AllCycles.cycle_mixing_of_schanuel` with the hypothesis removed, using only the standard axioms. It rests on OpenAI's proof, which has been machine-checked [Sut] but not refereed. Its final check used previously compiled files of the port; its README lists what was rebuilt from source.

Cao and Luo [CL] have since used Schanuel's conjecture, citing OpenAI's proof, to classify uniform mixing on all simple undirected circulant graphs: only $K_2$, $K_3$, $C_4$ and $K_4$ admit it.

## Open targets

- ε-uniform mixing on $C_{p^k}$ for $k \ge 3$ (e.g. $C_{27}$).

## Provenance

The proofs and the Lean formalization were developed with Claude (Anthropic) at the direction of Rohan Balani.

## License

Apache 2.0 (see `LICENSE`). The three definitions copied from formal-conjectures are © 2026 The Formal Conjectures Authors, also under Apache 2.0.

## References

- [ABTW] A. Ahmadi, R. Belk, C. Tamon, C. Wendler, *On mixing in continuous-time quantum walks on some circulant graphs*, Quantum Inf. Comput. 3 (2003). [arXiv:quant-ph/0209106](https://arxiv.org/abs/quant-ph/0209106)
- [GMR] C. Godsil, N. Mullin, A. Roy, *Uniform mixing and association schemes*, Electron. J. Combin. 24(3) (2017), P3.22. [arXiv:1301.5889](https://arxiv.org/abs/1301.5889)
- [M] H. Monterde, *Local ε-uniform mixing in continuous quantum walks* (2026). [arXiv:2603.20977](https://arxiv.org/abs/2603.20977)
- [CZ] X. Cao, C. Zhu, *Uniform mixing and ε-uniform mixing on cycles* (2026). [arXiv:2607.04207](https://arxiv.org/abs/2607.04207)
- [GPY] A. Gray, P. Patel, I. Young, *The cycle $C_9$ does not admit uniform mixing* (2026). [arXiv:2607.28345](https://arxiv.org/abs/2607.28345)
- [OAI] OpenAI, *Schanuel's conjecture*, preprint dated December 9, 2026 (repository edition of December 11, 2026). [paper](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/paper.pdf), Lean: [`lean/OAI/NumberTheory/Transcendence/Schanuel.lean`](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/Schanuel.lean)
- [Sut] A. V. Sutherland, *Schanuel's conjecture: verification status* (December 19, 2026). [report](https://math.mit.edu/~drew/schanuel/)
- [ACK] W. C. Aw, X. Cao, C. Y. Ku, *Constrained cyclic roots of prime-power length and uniform mixing* (2026). [arXiv:2612.36095](https://arxiv.org/abs/2612.36095)
- [CL] X. Cao, G. Luo, *Instantaneous uniform mixing on circulant graphs* (2026). [arXiv:2612.38598](https://arxiv.org/abs/2612.38598)
- [TR] the-omega-institute/trureturing, Lean proof for $C_{21}$. [pull request #14443](https://github.com/the-omega-institute/trureturing/pull/14443)
- [Ye] Z. Ye, *Instantaneous uniform mixing on cycle graphs: unconditional exclusion of even cycles and complete characterization under Schanuel's conjecture* (December 15, 2026). [Zenodo](https://doi.org/10.5281/zenodo.25246709), [GitHub](https://github.com/LingyeNBird/cycle-quantum-walk-uniform-mixing)
- Schanuel's conjecture in Lean: [formal-conjectures `Wikipedia/Schanuel.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/Schanuel.lean)
