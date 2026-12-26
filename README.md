# Erdős 1094 | Finite verification and fixed columns

For 1 <= k and 2k <= n, call (n,k) exceptional when the least prime factor
of C(n,k) exceeds max(floor(n/k), k). The sharp question asks whether the
14 historical pairs are all of them. A fifteenth pair would refute that
claim while leaving the [finiteness question](https://www.erdosproblems.com/1094)
open. No fifteenth pair was found here.

## What is checked

* [Finite.lean](Finite.lean) proves the exact historical list for **all
  n <= 100,000**, including the equality boundary n = 2k. This covers
  2,500,000,000 admissible pairs. The proof skips intervals.
* The same file proves a necessary condition for all n and k, used to turn
  an infinite column into a search over divisors.
* [columns.cjs](columns.cjs) checks whole columns above the previously
  reported k <= 200 range. [Counts and scope](RESULTS.md) describe the runs.
* [edges.cjs](edges.cjs) excludes the upper parts of five additional
  columns. Every remaining exception there must satisfy the strict bounds below.

| k | Required n | Remainders searched | Complementary divisors tested |
|---:|---:|---:|---:|
|211|n < 2^184|83|2,280,763|
|256|n < 2^228|94|1,404,834|
|512|n < 2^486|100|814,542|
|1024|n < 2^1001|134|470,538|
|2026|n < 2^2000|176|1,570,280|

All five bounds improve on k times 2^(k-1) plus k. The unsearched portions
of these columns can still be very large.

### Trust and reproduction

With Lean and Mathlib v4.36.0 and Node.js 24, run from this directory.

    lake update
    lake exe cache get Mathlib/Data/Nat/Choose/Factorization.lean
    lake env lean Finite.lean
    node columns.cjs
    node edges.cjs

The Lean file was checked directly with the matching Mathlib cache on
LEAN_PATH. Its final commands print the axioms. The interval argument
(E1094.classify) and the lemmas cap_condition and successor_dvd depend only on propext, Classical.choice,
and Quot.sound. The two closed computations in exact_column_triangle use
native_decide, which additionally trusts Lean's compiler. The two Node
programs are separate exhaustive computations, outside the Lean proof.
They throw on any unresolved candidate. The fixed constants in these
programs matter. Changing the columns requires checking the modulus choices
and the prime table limit again.

## Why the searches cover their stated domains

### 1. A witness covers an interval

By Kummer's theorem, if p is prime, e >= 1 and m = p^e, then

    n mod m < k mod m  implies  p divides C(n,k).

Indeed, adding k and n-k then produces a carry across the boundary m.
The Lean proof derives this from Mathlib's Nat.factorization_choose.
For an eligible prime p <= max(floor(n/k), k), put
t = (k mod m) - (n mod m). When t > 0, that witness excludes
n through n+t-1. There is no wrap within the interval, and eligibility
persists as n increases. The scan checks primality, the exponent and
eligibility at every jump. Failure to find a witness makes the check
fail, except at a pair explicitly in the list. For k = 1 the claim
follows directly from C(n,1) = n. A second calculation checks every listed
pair using exact factorials and least prime factors.

### 2. A remainder-dependent divisor cap

Write n = kq + r with 0 <= r < k. Suppose (n,k) is exceptional.
For any prime power m = p^e dividing kq, the prime p divides k or q
and is eligible. Since n and r agree modulo m, the preceding test forces

    k mod m <= r mod m.

If m > k this would say k <= r. Thus m <= k. This is cap_condition
in Lean. For each prime p <= k take the largest a such that **every**
power p^i for 1 <= i <= a satisfies both tests. Define A(k,r) as the
product of p^a over these primes. Then

    k divides A(k,r),     kq divides A(k,r),     q divides A(k,r)/k.

The first statement holds because all powers dividing k pass automatically.
The second follows by applying the condition to each prime power in kq.
A later successful power cannot compensate for a failed earlier one.
This distinction is why caps stops at the first failure.

One can compare this cap directly with the exponential bound. In fact

    A(k,r) divides k C(k-1,r).

For each power m = p^i included in A, either m divides k, contributing
one unit to the valuation of k, or k mod m is positive. In the latter
case r mod m >= k mod m > (k-1) mod m, contributing a carry in C(k-1,r).
These are distinct levels, so summing proves divisibility. Even without
the search this gives the uniform bound

    n <= k C(k-1,floor((k-1)/2)) + k - 1.

The implementation uses the possibly smaller A, since a carry at a
higher level does not compensate for a missing one below it.

### 3. Complete columns by residue matching

For each k, choose primes P > k and Q <= k. Check 2k <= n < kP directly.
For n >= kP every prime dividing k+1 is eligible, even when k+1 is prime. Lean theorem successor_dvd proves the resulting divisibility k+1 | n+1.
For each maximal prime power m dividing k+1, k mod m = m-1, forcing
n mod m = m-1. Combining them gives

    n = k (mod k+1),   n mod P >= k,   n mod Q >= k mod Q.

Enumerate the allowed residues s modulo M = (k+1) P Q. Split the distinct
prime-power factors of A/k between two lists, assigning all primes dividing
M to the right. Expand each side into its full list of divisors. Every
possible q has a unique representation xy, one divisor from each side.
Here kx is invertible modulo M. For each x and s, the right list only
needs entries satisfying

    y = (s-r) (kx)^(-1) (mod M).

The program indexes these entries by residue and checks every match
above the small range with prime powers of primes <= k. No probabilistic
primality tests are used. The choice of order affects speed only. A
single violating power suffices to discard a match. BigInt handles the
large divisors and candidate n. The small residue products use exact
integers below 2^53, with an explicit M^2 check.

### 4. Upper edges by complementary divisors

For a proposed exclusion n >= L write t = A/(kq). Then t divides A/k
and t <= floor(A/(L-r)). Conversely each such t gives the candidate
n = A/t + r. The program enumerates the divisors in nondecreasing
prime-factor order, pruning only when that bound or divisibility fails.
For every resulting candidate it finds a carry with some p <= k.

## Context

The [1988 paper by Erdős, Lacampagne and Selfridge](https://matwbn.icm.edu.pl/ksiazki/aa/aa49/aa4955.pdf)
gives the historical list. Compare the [all-n search through k = 200](https://isitsolved.com/journal/bd63c99dafd8)
and the [later report on the n < k² region](https://isitsolved.com/journal/2611.00539/erdos-1094-no-new-exception-with-n-k2-for-k-107-k-1000).
The latter reports kernel checks for k <= 1000 below the parabola and
all n for k <= 40. The triangular theorem here uses a different domain
and trust model. The column calculations are reported for independent
checking. No claim of priority or general solution is made.
