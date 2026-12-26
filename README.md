# The exact circuit size of modulo-four predicates

**Arist Kojevnikov** · [Preprint v0.1.0](mod4b2.pdf) · [LaTeX source](mod4b2.tex) · [Lean theorems](Mod4B2/MainTheorem.lean) · [DOI 10.5281/zenodo.25651784](https://doi.org/10.5281/zenodo.25651784)

Let $C(n,r)$ be the minimum number of gates needed to recognize $n$-bit words of Hamming weight congruent to $r$ modulo four. Each gate computes an arbitrary Boolean function of two inputs over the full binary basis $B_2$. Fan-out, constants and negations are free.

For every $n\ge 5$ and every residue $r$,

$$
C(n,r)=\left\lfloor\frac{5n}{2}\right\rfloor-3-[n\equiv 2r\pmod 4].
$$

The brackets denote an indicator. For divisibility by four, the extra gate is saved exactly when $4\mid n$. The table gives all smaller cases.

| $n$ | $r=0$ | $r=1$ | $r=2$ | $r=3$ |
| ---: | ---: | ---: | ---: | ---: |
| 0, 1 | 0 | 0 | 0 | 0 |
| 2 | 1 | 1 | 1 | 0 |
| 3 | 2 | 4 | 4 | 2 |
| 4 | 5 | 7 | 6 | 7 |

## Verify the proof

The project uses Lean 4.37.1 with no external packages. With [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake build --log-level=warning --wfail
lake env lean scripts/Audit.lean
lake env leanchecker --fresh Mod4B2
```

The [audit](scripts/Audit.lean) checks the public statements and the transitive axiom dependencies of every library declaration. It permits only `propext`, `Classical.choice` and `Quot.sound`. The last command replays the proofs in a fresh environment. The proof uses Boolean identities, structural arguments about circuits and integer arithmetic. It uses no circuit enumeration, SAT solver, native decision procedure or admitted lemma.

## Use the results

```lean
import Mod4B2

open Mod4B2

#check exact_size
#check main_theorem
#check optimal

example : complexity 4 1 = 7 := (exact_size 4 1).trans rfl
#eval (build 100 0).size  -- 246
#eval (build 100 1).size  -- 247
```

`exact_size` identifies the independently defined minimum with [`bound n r`](Mod4B2/Formula.lean) for all natural numbers $n,r$. The residue is reduced modulo four. `main_theorem` gives the displayed formula. `optimal` proves that `build n r` is a valid circuit, computes the predicate on every input, has the stated size and is no larger than any other implementation.

Print an optimal circuit for exactly one set bit among four inputs with

```sh
lake env lean --run scripts/Print.lean 4 1
```

The two arguments are $n$ and $r$. Each `g` line is one gate in [algebraic normal form](Mod4B2/Polynomial.lean) over $\mathbb F_2$. Addition is XOR and multiplication is AND. The primary inputs start at `x0`. The final `out` line is a free unary readout.

## Guide to the proof

| Preprint | Lean entry points |
| --- | --- |
| §2. Boolean circuits | [Concrete gates and wire addresses](Mod4B2/Network.lean), [semantic circuits](Mod4B2/Circuits.lean) |
| §3. Two more inputs for five gates | [Adding equal and opposite bits](Mod4B2/Encoding.lean), [counter](Mod4B2/Counter.lean), [constructor](Mod4B2/UpperBound.lean) |
| §4. Eliminating three or five gates | [Counting marked gates](Mod4B2/Single.lean), [delaying a repeated read](Mod4B2/Delay.lean), [the common reader](Mod4B2/Common.lean), [descent](Mod4B2/Elimination.lean) |
| §5. A path for Boolean differentiation | [Counting extra reads](Mod4B2/Frontier.lean), [first branching signals](Mod4B2/Path.lean), [chain rule](Mod4B2/Derivative.lean), [derivative circuit](Mod4B2/Differentiate.lean), [four-input lower bound](Mod4B2/OneHot.lean) |
| §6. Three-input circuits and sensitivity | [Three restrictions and the two reads of a repeated input](Mod4B2/Three.lean), [sensitivity](Mod4B2/Sensitivity.lean), [joint lower bound](Mod4B2/Majority.lean), [sharpness](Mod4B2/Sharpness.lean) |
| §7. Completing the lower bound | [Small cases](Mod4B2/Small.lean), [induction](Mod4B2/LowerBound.lean), [exact size and optimality](Mod4B2/MainTheorem.lean) |

The critical case is $C(4,1)\ge7$. Six gates leave room for only three extra reads. The XOR and NOR restrictions prevent two input paths from meeting before either branches, so one input has a unique path to the output. Differentiating along it gives the complement of three-bit majority, which costs four gates. If the path contains just one XOR, the derivative circuit also supplies a wire that changes at every unit vector relative to the origin. Computing both requires five gates. Parity realizes the extra wire at that cost.

The proof adapts the analysis of XOR chains from the [English preprint by Kojevnikov, Kulikov and Yaroslavtsev](https://www.pdmi.ras.ru/preprint/2008/08-18.html) and the counting and restriction arguments from [Knuth's conjecture on the gate complexity of MOD 3](https://doi.org/10.5281/zenodo.25577356).

## Citation and release

Arist Kojevnikov. *The exact circuit size of modulo-four predicates*. Preprint, Zenodo. [doi:10.5281/zenodo.25651784](https://doi.org/10.5281/zenodo.25651784).

Run `tectonic mod4b2.tex` to rebuild the PDF. See [CITATION.cff](CITATION.cff), [Zenodo metadata](.zenodo.json), the [Zenodo deposit instructions](docs/zenodo.md) and [LICENSE](LICENSE).
