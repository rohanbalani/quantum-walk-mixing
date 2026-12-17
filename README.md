# Quantum walk mixing on cycles (Lean 4)

**Status: private working repository — unpublished.**

A Lean 4 / Mathlib formalization showing that continuous-time quantum walks on even cycles never come close to the uniform distribution.

## Main result

Let $U(t) = e^{-itH}$ with $H = A/2$, where $A$ is the adjacency matrix of the cycle $C_n$, and let $P_j(t) = |U(t)_{j0}|^2$ be the probability that the walk started at vertex $0$ is at vertex $j$ at time $t$.

**Theorem.** If $n \ge 6$ is even, then for every $t \in \mathbb{R}$ there is a vertex $j$ with

$$\left|P_j(t) - \frac{1}{n}\right| \ge \frac{1}{n^2}.$$

**Corollaries.** For even $n \ge 6$, the cycle $C_n$ admits neither *ε-uniform mixing* (all $P_j(t)$ simultaneously within any $\varepsilon > 0$ of $1/n$) nor *uniform mixing* (all $P_j(t) = 1/n$ exactly).

**Generalization.** The theorem holds for every bipartite circulant Hamiltonian on $\mathbb{Z}/n$: $H_{ij} = c(i-j)$ for any real weights with $c(-s) = c(s)$ and $c(s) = 0$ for even $s$.

Every result is machine-checked. There is no `sorry`, and the main theorems use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Result | Lean name |
|---|---|
| Theorem, bipartite circulants | `EvenCycleMixing.bipartite_circulant_deviation` |
| Theorem, cycle $C_n$ | `EvenCycleMixing.even_cycle_deviation` |
| No ε-uniform mixing | `EvenCycleMixing.even_cycle_not_eps_uniform` |
| No uniform mixing | `EvenCycleMixing.even_cycle_no_uniform_mixing` |
| Key lemma on ±1 sequences | `EvenCycleMixing.comb_key` |

The definitions `cycleHamiltonian`, `transition` and `IsUniform` are copied verbatim from [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/quant-ph.0209106/CycleMixing.lean). So `even_cycle_no_uniform_mixing` is exactly the even-$n$ case of the open statement `cycle_mixing` there.

## Context

- Ahmadi, Belk, Tamon and Wendler [ABTW] conjectured that $C_3$ and $C_4$ are the only cycles with uniform mixing.
- Godsil, Mullin and Roy [GMR] proved this for even $n \ge 6$ and for primes $p \ge 5$; for even $n$ divisible by 4 their argument uses the Gelfond–Schneider theorem. They also showed that $C_p$ admits ε-uniform mixing.
- Monterde [M, Thm 9] showed that ε-uniform mixing on a weighted bipartite graph forces $4 \mid n$. If the graph is also singular with integer weights, $n$ must be an even perfect square. Since $A(C_n)$ is singular exactly when $4 \mid n$, this left the even cycles $C_{4a^2}$ with $a \ge 2$ ($C_{16}, C_{36}, C_{64}, \dots$) open.
- Cao and Zhu [CZ] excluded uniform mixing on $C_9$ and $C_{15}$ (see also [GPY] for $C_9$) and showed that $C_{p^2}$ admits ε-uniform mixing.

**New here** (to our knowledge, as of December 2026):

1. $C_4$ is the only even cycle with ε-uniform mixing. This settles $C_{4a^2}$ for $a \ge 2$.
2. The same holds for all bipartite circulants of order $n \ge 6$ with arbitrary real weights.
3. The gap of $1/n^2$ is explicit and holds at every time.
4. The even case of the ABTW conjecture gets a proof without transcendence theory.
5. Everything is formalized in Lean 4.

## Proof outline

Write $n = 2m$ and $\omega = e^{2\pi i/n}$.

1. **Diagonalize.** $H = F\,\mathrm{diag}(\mu)\,F^{-1}$ with $F_{jk} = \omega^{jk}$. So $n\,U(t)_{j0} = \hat z_j := \sum_k \omega^{jk} z_k$, where $z_k = e^{-it\mu_k}$ and $|z_k| = 1$.
2. **Use bipartiteness.** Because $c$ lives on odd residues, $\mu_{k+m} = -\mu_k$, so $z_{k+m} = \overline{z_k}$. Hence $\hat z_j$ is real for even $j$ and purely imaginary for odd $j$. Write $\hat z_j = r_j$ or $i r_j$ with $r_j$ real and $r_{-j} = r_j$. Unitarity gives $\sum_j r_{j+l} r_j = 0$ for every even $l \ne 0$.
3. **Round.** If $|nP_j(t) - 1| < 1/n$ for all $j$, then $|r_j^2 - n| < 1$. Let $\sigma_j$ be the sign of $r_j$. Each product $r_{j+l} r_j$ is then within $1$ of $n\,\sigma_{j+l}\sigma_j$, so the integer autocorrelation $\sum_j \sigma_{j+l}\sigma_j$ vanishes for every even $l \ne 0$.
4. **Count.** No symmetric $\pm1$ sequence on $\mathbb{Z}/n$ with $n \ge 6$ even has that property. All its autocorrelations are $\equiv n \pmod 4$, which rules out $n \equiv 2 \pmod 4$. For $4 \mid n$, a pairing argument forces the autocorrelation at shift $n/2$ to equal $\pm(n-2) \pm 2 \ne 0$.

The header of [`QuantumWalkMixing/EvenCycles.lean`](QuantumWalkMixing/EvenCycles.lean) gives the full argument.

## Building

Install Lean with [elan](https://github.com/leanprover/elan). Then run, in this folder:

```
lake exe cache get
lake build
```

`lake exe cache get` downloads prebuilt Mathlib. The build should end with `Build completed successfully`. Versions are pinned to Lean `v4.36.0` and Mathlib `v4.36.0`.

To print the axioms, make a file containing

```lean
import QuantumWalkMixing
#print axioms EvenCycleMixing.even_cycle_not_eps_uniform
```

and run `lake env lean <file>`.

## Layout

- `QuantumWalkMixing/EvenCycles.lean`: all definitions and proofs.
- `QuantumWalkMixing.lean`: root module.
- `.github/workflows/lean_action_ci.yml`: rebuilds the project on GitHub after every push.

## Open targets

- Uniform mixing on odd composite cycles other than $C_9$ and $C_{15}$ (e.g. $C_{21}$, $C_{25}$, $C_{27}$).
- ε-uniform mixing on $C_{p^k}$ for $k \ge 3$ (e.g. $C_{27}$).

## Provenance

The proof and the Lean formalization were developed with Claude (Anthropic) at the direction of Rohan Balani.

## License

Apache 2.0 (see `LICENSE`). The three definitions copied from formal-conjectures are © 2026 The Formal Conjectures Authors, also under Apache 2.0.

## References

- [ABTW] A. Ahmadi, R. Belk, C. Tamon, C. Wendler, *On mixing in continuous-time quantum walks on some circulant graphs*, Quantum Inf. Comput. 3 (2003). [arXiv:quant-ph/0209106](https://arxiv.org/abs/quant-ph/0209106)
- [GMR] C. Godsil, N. Mullin, A. Roy, *Uniform mixing and association schemes*, Electron. J. Combin. 24(3) (2017), P3.22. [arXiv:1301.5889](https://arxiv.org/abs/1301.5889)
- [M] H. Monterde, *Local ε-uniform mixing in continuous quantum walks* (2026). [arXiv:2603.20977](https://arxiv.org/abs/2603.20977)
- [CZ] X. Cao, C. Zhu, *Uniform mixing and ε-uniform mixing on cycles* (2026). [arXiv:2607.04207](https://arxiv.org/abs/2607.04207)
- [GPY] A. Gray, P. Patel, I. Young, *The cycle $C_9$ does not admit uniform mixing* (2026). [arXiv:2607.28345](https://arxiv.org/abs/2607.28345)
