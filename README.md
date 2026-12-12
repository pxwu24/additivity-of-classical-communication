# Additivity of classical communication

Can entangling inputs across independent quantum channels increase the classical communication rate or lower the minimum output entropy? The two projects study these questions for channel classes that include every qubit-to-qubit channel.

| Project | Paper | Results and verification |
| --- | --- | --- |
| 1. Classical communication | Peixue Wu, *Classical communication over quantum channels: does entanglement help in nature?* (October 2026). [arXiv:2610.40585](https://arxiv.org/abs/2610.40585) | [Results](01-classical-communication/) · [Written proofs](01-classical-communication/Proofs/) · [Lean verification](01-classical-communication/Lean/verification.md) |
| 2. Minimum output Rényi entropy | Peixue Wu, *Additivity of minimum output Rényi entropy for qubit channels*. [Manuscript (PDF)](02-renyi-minimum-output-entropy/manuscript/qubit_renyi_additivity.pdf) | [Results by order](02-renyi-minimum-output-entropy/) · [Lean verification](02-renyi-minimum-output-entropy/Lean/verification.md) |

## How the projects connect

At $p=1$, Rényi entropy is von Neumann entropy. Shor proved that additivity of minimum output von Neumann entropy for **all channel pairs** is equivalent to additivity of the single-use Holevo information for **all channel pairs**. This equivalence motivates studying minimum output Rényi entropy as the order $p$ varies. [Shor, *Equivalence of Additivity Questions in Quantum Information Theory*](https://arxiv.org/abs/quant-ph/0305035)

For qubit channels the projects share a proof at $p=1$. Project 1 uses an entropy bound for ensembles to establish strong Holevo additivity for qubit-to-qubit and phase-covariant channels. For a qubit-to-qubit channel, bounding each ensemble average below by the corresponding minimum output entropy gives the $p=1$ result of Project 2. [Order-one proof in Lean](02-renyi-minimum-output-entropy/Lean/Renyi/VonNeumann.lean)

Project 2 proves **strong additivity of minimum output Rényi entropy** for every qubit-to-qubit channel paired with any finite-dimensional channel at $p=0$ and $1/2\le p\le\infty$. For each $0<p<1/2$, two copies of a qubit channel can violate additivity.

For $p\ge1/2$, the proof uses triangular Schatten norm compression with $q=2p$. [Fang’s Theorem 3](https://arxiv.org/abs/2609.14621) proves the triangular $2\times 2$ special case of [Audenaert’s Conjecture 1](https://arxiv.org/abs/math/0702186) for $q\ge2$. It gives the upper bound needed for $p>1$. For $1/2\le p<1$, [Theorem 1.2 of Project 2](02-renyi-minimum-output-entropy/manuscript/qubit_renyi_additivity.pdf#page=3) proves the reverse inequality for the same triangular matrices. The bounds agree at $q=2$. The entropy results at $p=1$ and $p=\infty$ follow by continuity.

[Results by order](02-renyi-minimum-output-entropy/README.md#results) · [Manuscript with the triangular compression proof](02-renyi-minimum-output-entropy/manuscript/qubit_renyi_additivity.pdf) · [CMS slides](02-renyi-minimum-output-entropy/presentation/classical_capacity_CMS_2026.pdf) · [Lean proof and remaining analytic hypotheses](02-renyi-minimum-output-entropy/Lean/verification.md#intermediate-orders)
