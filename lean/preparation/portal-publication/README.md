# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Brenti–Sentinelli Conjecture 6.4 on the simplicity of signed Wachs polytopes

## Original statement

    Let $P_m=c(W(B_{2m}))$ be the convex hull in $\mathbb{R}^{2m}$ of the windows $(\sigma(1),\ldots,\sigma(2m))$ of all signed Wachs permutations of size $2m$.
    
    Prove that $P_m$ is simple for every integer $m\ge 1$. That is, at each vertex of $P_m$, the number of incident one-dimensional faces equals the dimension of the affine span of $P_m$.

## Source or original work

    Francesco Brenti and Paolo Sentinelli, Wachs permutations, Bruhat order and weak order, arXiv:2212.04932v1 (9 December 2022). §6, Conjecture 6.4, p. 36. The signed permutations and their windows are defined in §2, p. 5, and the signed Wachs condition in §4, p. 19. The authors report their finite verification on p. 37.

## Definitions and assumptions

    Let $m\ge 1$ be an integer and $[\pm 2m]=\{-2m,\ldots,-1,1,\ldots,2m\}$. A signed Wachs permutation of size $2m$ is a bijection $\sigma:[\pm 2m]\to[\pm 2m]$ such that $\sigma(-i)=-\sigma(i)$ for $1\le i\le 2m$ and $|\sigma^{-1}(2j-1)-\sigma^{-1}(2j)|=1$ for $1\le j\le m$. The latter distance is computed by subtracting the signed integer positions.
