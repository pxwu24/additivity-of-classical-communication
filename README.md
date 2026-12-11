# Additivity of classical communication

Can entangling inputs across independent quantum channels increase the classical communication rate or lower the minimum output entropy? The two projects study these questions for channel classes that include every qubit-to-qubit channel.

| Project | Paper | Results and verification |
| --- | --- | --- |
| 1. Classical communication | Peixue Wu, *Classical communication over quantum channels: does entanglement help in nature?* (October 2026). [arXiv:2610.40585](https://arxiv.org/abs/2610.40585) | [Results](01-classical-communication/) · [Written proofs](01-classical-communication/Proofs/) · [Lean verification](01-classical-communication/Lean/verification.md) |
| 2. Minimum output Rényi entropy | Peixue Wu, *Additivity of minimum output Rényi entropy for qubit channels*. [Manuscript (PDF)](02-renyi-minimum-output-entropy/manuscript/qubit_renyi_additivity.pdf) | [Results by order](02-renyi-minimum-output-entropy/) · [Lean verification](02-renyi-minimum-output-entropy/Lean/verification.md) |

## How the projects connect

At $p=1$, Rényi entropy is von Neumann entropy. Shor proved that additivity of minimum output von Neumann entropy for **all channel pairs** is equivalent to additivity of the single-use Holevo information for **all channel pairs**. This equivalence motivates studying minimum output Rényi entropy as the order $p$ varies. [Shor, *Equivalence of Additivity Questions in Quantum Information Theory*](https://arxiv.org/abs/quant-ph/0305035)

For qubit channels the projects share a proof at $p=1$. Project 1 uses an entropy bound for ensembles to establish strong Holevo additivity for qubit-to-qubit and phase-covariant channels. For a qubit-to-qubit channel, bounding each ensemble average below by the corresponding minimum output entropy gives the $p=1$ result of Project 2. [Order-one proof in Lean](02-renyi-minimum-output-entropy/Lean/Renyi/VonNeumann.lean)

Project 2 proves strong additivity for every qubit-to-qubit channel at $p=0$, $p=1/2$, and $1\le p\le\infty$. For $1/2<p<1$, strong additivity for an arbitrary nonunital qubit channel remains open. The best we know is **two-copy additivity** for an arbitrary nonunital qubit channel. For $0<p<1/2$, qubit counterexamples already exist. [Results by order](02-renyi-minimum-output-entropy/README.md#results) · [Lean theorem for every real $p\ge1$](02-renyi-minimum-output-entropy/Lean/Renyi/KingCompression.lean)
