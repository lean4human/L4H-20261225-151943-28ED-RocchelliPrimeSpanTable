# Initial primes with a short span between their neighbors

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

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Primes with a short span between their neighbors

https://raw.githubusercontent.com/oeis/oeisdata/1e1949b90910bdfb004d00629912506087e5a27a/seq/A381/A381850.seq

Paper 6b2e6fe62bb559634f695e49 / 3 / root

SHA-256: 0b4faeac0f90b2742aa8a0fc1cc31c08943f248d1d0a17e6e19b5544f8e8120c

Alain Rocchelli, OEIS A381850, revision forty, lines two to six, printed initial terms and membership condition.

%S A381850 41,43,59,61,71,73,101,103,107,109,137,151,163,167,179,193,197,227,
%T A381850 229,233,239,269,271,277,281,311,313,349,353,379,383,419,421,431,433,
%U A381850 439,443,457,461,463,487,491,499,503,563,569,571,593,599,601,607,613,617,641,643,647,653
%N A381850 Primes p preceded and followed by primes whose difference is less than 2*log(p).
%C A381850 Primes prime(k) such that prime(k+1) - prime(k-1) < 2*log(prime(k)).
