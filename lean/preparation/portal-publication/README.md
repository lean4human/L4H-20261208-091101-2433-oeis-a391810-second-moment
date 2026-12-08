# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s full Laurent row second moment (OEIS A391810, Formula (4))

## Original statement

    For each positive integer $n$, set $B_n=\left\lfloor\frac{n+1}{2}\right\rfloor^2$. Form the bilateral formal Laurent series at $x=0$
    $$S_n(x)=\sum_{j\in\mathbb Z}x^j(1-x^j)^{n+j},\qquad T(n,k)=[x^{-k}]S_n(x).$$
    Thus the $n$th row of A391810 consists of the coefficients $T(n,k)$ for $0\le k\le B_n$. Prove that for every integer $n\ge 2$,
    $$\sum_{k=0}^{B_n} k^2 T(n,k)=-(2n-5).$$

## Source or original work

    Paul D. Hanna, OEIS A391810, Formula (4), introduced in revision 2 on December 21, 2025 and retained in revision 39 on February 3, 2026. Haobo Ma and Wenlin Zhang prove it in version 4 of their A391810 note, Corollary 5.

## Definitions and assumptions

    The outer index $j$ ranges over all integers. For $j\ne 0$, negative integer powers are formal Laurent inverses in $\mathbb Q((x))$. The $j=0$ summand is zero for $n\ge 1$. The least exponents tend to positive infinity in both tails, so every coefficient is a finite sum. Both endpoints $0$ and $B_n$ belong to the weighted sum, and $2n-5$ uses integer subtraction.
