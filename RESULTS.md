# All-n computation for 201 through 210

Each row completed without an exception for any n >= 2k. These are
computational results. Only the universal necessary conditions and
the separate finite triangle are checked in Lean.

* P is 211 through k = 209 and 223 for k = 210.
* Q is 103 through k = 204 and 107 thereafter.
* Count sums the number of divisors of A(k,r)/k over r.
* Joined counts matches of the three congruences before the size check.
* Checked counts matches with n >= kP, each rejected by a carry.
  The excluded small match in each row is n = k. The program directly
  tests every integer in the interval 2k <= n < kP.

The following is the output of node columns.cjs. A trailing n marks
a JavaScript BigInt.

```text
{ k: 201, count: 149072413318n, joined: 6790458, checked: 6790457 }
{ k: 202, count: 98066690794n, joined: 2406562, checked: 2406561 }
{ k: 203, count: 73827130538n, joined: 4045932, checked: 4045931 }
{ k: 204, count: 84925194618n, joined: 839203, checked: 839202 }
{ k: 205, count: 191461263898n, joined: 8338789, checked: 8338788 }
{ k: 206, count: 124944492106n, joined: 4013746, checked: 4013745 }
{ k: 207, count: 99560086010n, joined: 13718966, checked: 13718965 }
{ k: 208, count: 310697590150n, joined: 3690771, checked: 3690770 }
{ k: 209, count: 270549138046n, joined: 10652533, checked: 10652532 }
{ k: 210, count: 922812623562n, joined: 14203970, checked: 14203969 }
```
