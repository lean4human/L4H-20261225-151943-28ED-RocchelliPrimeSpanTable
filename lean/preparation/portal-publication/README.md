# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Initial primes with a short span between their neighbors

## Original statement

    Let $q<p<r$ be three consecutive primes in increasing order. Select the middle prime $p$ exactly when $r-q<2\log p$, where $\log$ is the natural logarithm. Exclude $2$, which has no preceding prime.
    
    The following are exactly the $57$ selected primes $p\le653$, in increasing order.
    
    $41, 43, 59, 61, 71, 73, 101, 103, 107, 109$  
    $137, 151, 163, 167, 179, 193, 197, 227, 229, 233$  
    $239, 269, 271, 277, 281, 311, 313, 349, 353, 379$  
    $383, 419, 421, 431, 433, 439, 443, 457, 461, 463$  
    $487, 491, 499, 503, 563, 569, 571, 593, 599, 601$  
    $607, 613, 617, 641, 643, 647, 653$

## Source or original work

    Alain Rocchelli supplied the original list. Jakub Buczak shortened the displayed prefix. Robert Israel supplied the extended table and Maple search. Stefano Spezia contributed a Mathematica filter. A later note by ckpxgfnksd-max reports independent computations covering the printed list.

## Definitions and assumptions

    Both neighbors must be immediate. The span $r-q$ is the sum $(p-q)+(r-p)$ of the two gaps. The threshold is evaluated at $p$.
