# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Baio et al.’s quasidistillability conjecture for fixed marginals

## Original statement

    For each integer $d\ge 2$, fix any two density matrices $\alpha$ and $\beta$ on $\mathbb C^d$. The feasible joint states are
    $$
    \mathcal C(\alpha,\beta)
    =\{\rho\succeq 0:\operatorname{Tr}\rho=1,\ \operatorname{Tr}_B\rho=\alpha,\ \operatorname{Tr}_A\rho=\beta\}
    $$
    on $\mathbb C^d\otimes\mathbb C^d$. Let $\rho\in\mathcal C(\alpha,\beta)$ satisfy $\mathcal N(\sigma)\le\mathcal N(\rho)$ for every $\sigma\in\mathcal C(\alpha,\beta)$. Must every such $\rho$ be quasidistillable to the maximally entangled state on the given two factors?

## Source or original work

    Giuseppe Baio, Dariusz Chruściński, Paweł Horodecki, Antonino Messina, Gniewomir Sarbicki (2019), Bounds on bipartite entanglement from fixed marginals, arXiv version 2. Published as Bounds on the entanglement of two-qutrit systems from fixed marginals, Physical Review A 99, 062312. Page 6, final paragraph of Section III B. The filtering definition is on page 5 in Section III B, equation 32. Negativity is defined on page 1 in Section I, equation 4.

## Definitions and assumptions

    The density matrices are Hermitian positive semidefinite and have trace one. Write $\mathcal N(\tau)=(\|\tau^{T_B}\|_1-1)/2$, where $T_B$ is transposition on the second factor in its computational basis and $\|\cdot\|_1$ is the sum of the singular values.
    
    For quasidistillability, require sequences of local filters $(A_n)$ and $(B_n)$ on $\mathbb C^d$, with $A_n^\dagger A_n\preceq I_d$ and $B_n^\dagger B_n\preceq I_d$. Define
    $$
    X_n=(A_n\otimes B_n)\rho(A_n\otimes B_n)^\dagger,\qquad
    p_n=\operatorname{Tr}X_n,\qquad
    \lvert\Phi_d\rangle=d^{-1/2}\sum_{i=1}^{d}\lvert i,i\rangle .
    $$
    The required conditions are $p_n>0$ for every $n$, $p_n\to 0$, and $X_n/p_n\to\lvert\Phi_d\rangle\langle\Phi_d\rvert$. The last limit may be read entrywise, equivalently in any matrix norm in this finite dimension.

## Source attribution

Authors: Giuseppe Baio, Dariusz Chruściński, Paweł Horodecki, Antonino Messina, Gniewomir Sarbicki

Location: Page 6, final paragraph of Section III B. The filtering definition is on page 5 in Section III B, equation 32. Negativity is defined on page 1 in Section I, equation 4.

The five authors posed the conjecture in the final paragraph of Section III B. Their negativity definition cites Vidal and Werner, and their definition of quasidistillability follows Michał Horodecki, Paweł Horodecki and Ryszard Horodecki.

Previous manuscript commit: `260ce3676cd8a15e59ae6065151a8c46c0b14565`

## 中文题面

对每个整数 $d\ge 2$，任取并固定 $\mathbb C^d$ 上的两个密度矩阵 $\alpha$ 和 $\beta$。在 $\mathbb C^d\otimes\mathbb C^d$ 上，满足这两个边缘条件的联合态为
$$
\mathcal C(\alpha,\beta)
=\{\rho\succeq 0:\operatorname{Tr}\rho=1,\ \operatorname{Tr}_B\rho=\alpha,\ \operatorname{Tr}_A\rho=\beta\}.
$$
设 $\rho\in\mathcal C(\alpha,\beta)$，且对每个 $\sigma\in\mathcal C(\alpha,\beta)$ 都有 $\mathcal N(\sigma)\le\mathcal N(\rho)$。每个这样的 $\rho$ 是否都能拟蒸馏到这两个给定因子上的最大纠缠态？
