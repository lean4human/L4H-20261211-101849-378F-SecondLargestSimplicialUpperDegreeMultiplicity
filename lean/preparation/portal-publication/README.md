# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Multiplicity of the second-largest distinct upper degree in deterministic simplicial complexes

## Original statement

    For all integers $d\ge 0$ and $n\ge d+2$, prove that $K^{(d)}(n)$ has a second-largest value $\widetilde{M}^{(d)}(n)$ and that its multiplicity is
    $$
    D^{(d)}\!\left(\widetilde{M}^{(d)}(n),n\right)=\frac{(d+1)(d+2)}{2}.
    $$
    The second-largest value is taken among the distinct upper degrees. In dimension zero, the faces are vertices and their upper degrees are their ordinary vertex degrees.

## Source or original work

    S. N. Dorogovtsev and P. L. Krapivsky, Deterministic simplicial complexes. Section Two, subsection C, equation fifty-eight and the conjecture sentence that immediately follows it, on page six of version one of the preprint.

## Definitions and assumptions

    Use the unconstrained deterministic simplicial complex growth rule. Let $C_n$ be the family of nonempty faces at generation $n$, starting from $C_0=\{\{v_0\}\}$. Label a fresh vertex by $v(s,\sigma)$ for each pair of a step index and a finite vertex set, with distinct labels for distinct pairs and with all labels different from $v_0$. At step $s+1$, keep all faces of $C_s$. For each $\sigma\in C_s$, adjoin the faces $\{v(s+1,\sigma)\}\cup\beta$ for all $\beta\subseteq\sigma$, including the empty subset.
    
    A face $\tau\in C_n$ has dimension $d$ if $|\tau|=d+1$. Its upper degree is
    $$
    u_n(\tau)=\bigl|\{\rho\in C_n:\tau\subseteq\rho,\ |\rho|=|\tau|+1\}\bigr|.
    $$
    Write $K^{(d)}(n)$ for the set of upper-degree values of the $d$-dimensional faces and $D^{(d)}(k,n)$ for the number of those faces whose upper degree is $k$.
