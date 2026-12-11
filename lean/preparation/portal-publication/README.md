# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nonnegativity in Andrews and El Bachraoui’s first two-color partition conjecture

## Original statement

    Andrews and El Bachraoui conjectured that for all nonnegative integers $k$ and $n$, the coefficient $C'(k,1,n)$ is nonnegative.
    
    $$
    \forall k,n\in\mathbb{Z}_{\ge 0},\qquad C'(k,1,n)\ge 0.
    $$

## Source or original work

    George E. Andrews and Mohamed El Bachraoui. Certain positive q-series and inequalities for two-color partitions. arXiv:2507.09276v1 (2025). Conjecture 1 in Section 2 on page 3. Equation (1.2) and the definition of positivity in Section 1 on page 1.

## Definitions and assumptions

    Use $q$ as a formal variable. The products are defined by
    
    $$
    (a;q^2)_\infty=\prod_{i\ge 0}(1-aq^{2i}),\qquad
    (a,b;q^2)_\infty=(a;q^2)_\infty(b;q^2)_\infty.
    $$
    
    At $m=1$, equation (1.2) defines the integer coefficients by
    
    $$
    \sum_{n\ge0} C'(k,1,n)q^n =
    \sum_{j\ge0} q^{2j+1}
    \frac{(q^{2j+2},q^{2j+2k};q^2)_\infty}{(q^{2j+1};q^2)_\infty^2}.
    $$
    
    The conjecture uses this product at $k=0$ as well.
