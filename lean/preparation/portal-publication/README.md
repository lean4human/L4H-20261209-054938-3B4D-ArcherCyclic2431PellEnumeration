# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Archer et al.’s Pell-number conjecture for cyclic permutations avoiding (2431; 1324)

## Original statement

    For $n\ge 2$, let $A_n^\circ(2431;1324)$ be the set of single $n$-cycles $\pi$ on $\{1,\ldots,n\}$ whose one-line word $\pi(1),\ldots,\pi(n)$ avoids $2431$ and for which every cyclic rotation of the cycle word $C(\pi)=(1,\pi(1),\ldots,\pi^{n-1}(1))$ avoids $1324$.
    
    Determine whether $|A_n^\circ(2431;1324)|=P_{n-1}$ for every $n\ge 2$, where $P_0=0$, $P_1=1$, and $P_{j+2}=2P_{j+1}+P_j$ for $j\ge 0$.

## Source or original work

    Archer, Borsh, Bridges, Graves, and Jeske proposed the formula in §4 of arXiv:2408.15000v1. The TrureTuring literature record credits Pan’s arXiv:2409.17482 with the subsequent written solution for this pattern pair.

## Definitions and assumptions

    An occurrence of a pattern is a subsequence whose entries have the same relative order as the pattern. Its positions may have gaps. Rotations include the original cycle word, and each qualifying permutation is counted once. Section 4 leaves the starting size implicit. The formula is posed from $n=2$ because at $n=1$ the singleton cycle avoids both patterns, giving $|A_1^\circ(2431;1324)|=1$, and $P_0=0$.
