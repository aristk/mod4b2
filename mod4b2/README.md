# MOD₄ over B₂

[Read the research draft (PDF)](mod4b2.pdf) · [LaTeX source](mod4b2.tex)

Let $C(n,r)$ be the minimum number of binary Boolean gates needed to recognize inputs of Hamming weight congruent to $r$ modulo four. Negations, constants and fan-out are free.

For $n\ge 5$ the draft proves

$$
C(n,r)=\left\lfloor\frac{5n}{2}\right\rfloor-3-[n\equiv 2r\pmod 4].
$$

For divisibility by four, the extra gate is saved exactly when $4\mid n$. The exceptional value at four inputs is $C(4,0)=5$.

| Pages | Argument |
| --- | --- |
| 1–2 | Exact values and the five-gate update for a pair of inputs |
| 3–4 | Gate elimination with the substitution $x\oplus y=1$ |
| 5–6 | Why testing for exactly one set bit among four requires seven gates |
| 7 | Small cases and induction on $n$ |

Build from this directory with `tectonic mod4b2.tex`.
