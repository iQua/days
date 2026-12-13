------------------------------ MODULE DaysArith ------------------------------
\* Exact unsigned multi-limb integer, 64-bit SplitMix64, and exact rational
\* arithmetic for Days TLA+/TLC trace-replay specifications.
\*
\* TLC evaluates integer expressions using 32-bit signed integers
\* ([-2^31, 2^31 - 1]). Days trace certificates use exact u64, Q63,
\* 95-bit CUBIC cube-root, 128-bit intermediate products, 64-bit SplitMix64,
\* and exact reduced rationals.
\*
\* Representation:
\* - BigNat: canonical little-endian sequence of base-2^14 (16384) limbs
\*   with no trailing zeros (`0` is `<<>>`, `1` is `<<1>>`).
\*   Because representations are canonical, value equality is TLA+ `=`.
\*   Every intermediate arithmetic operation stays strictly within signed
\*   32-bit integers (max small factor <= 131071 -> 131071*16384 < 2^31).
\* - Rat: record `[n |-> BigNat, d |-> BigNat]` with `d /= <<>>` and
\*   (for reduced rationals) `BigGcd(n, d) = <<1>>`.

EXTENDS Naturals, Integers, Sequences

BIG_BASE == 16384  \* 2^14

BIG_ZERO     == <<>>
BIG_ONE      == <<1>>
BIG_TWO      == <<2>>
BIG_THREE    == <<3>>
BIG_65535    == <<16383, 3>>
BIG_1E9      == <<2560, 11883, 3>>
BIG_2E15     == <<0, 9780, 12244, 454>>
BIG_2_5E18   == <<0, 2536, 3090, 11378, 34>>
BIG_POW2_63  == <<0, 0, 0, 0, 128>>
BIG_POW2_64  == <<0, 0, 0, 0, 256>>
BIG_MAX_U64  == <<16383, 16383, 16383, 16383, 255>>

SM_GOLDEN       == <<15381, 15657, 7063, 3550, 158>>  \* 0x9e3779b97f4a7c15
SM_M1           == <<9657, 13203, 14033, 5649, 191>>  \* 0xbf58476d1ce4e5b9
SM_M2           == <<4587, 3268, 7089, 13330, 148>>   \* 0x94d049bb133111eb
ECN_RAMP_DOMAIN == <<3408, 2309, 9717, 4307, 69>>     \* 0x45434e5f52414d50

\* ---------------------------------------------------------------------------
\* Basic helpers and conversions
\* ---------------------------------------------------------------------------

BigLimb(a, i) == IF i <= Len(a) THEN a[i] ELSE 0

RECURSIVE BigTrim(_)
BigTrim(s) ==
  IF Len(s) = 0 THEN <<>>
  ELSE IF s[Len(s)] = 0 THEN BigTrim(SubSeq(s, 1, Len(s) - 1))
  ELSE s

BigIsZero(a) == a = <<>>

BigIsPos(a) == a # <<>>

BigFromNat(n) ==
  IF n = 0 THEN <<>>
  ELSE IF n < BIG_BASE THEN <<n>>
  ELSE LET d1 == n % BIG_BASE
           q1 == n \div BIG_BASE
       IN IF q1 < BIG_BASE THEN <<d1, q1>>
          ELSE <<d1, q1 % BIG_BASE, q1 \div BIG_BASE>>

\* Convert a BigNat known to fit in 31-bit non-negative Int (<= 2^31 - 1).
BigToNat(a) ==
  IF Len(a) = 0 THEN 0
  ELSE IF Len(a) = 1 THEN a[1]
  ELSE IF Len(a) = 2 THEN a[1] + a[2] * BIG_BASE
  ELSE a[1] + a[2] * BIG_BASE + a[3] * BIG_BASE * BIG_BASE

\* Check canonical BigNat validity (each limb in 0..BIG_BASE-1, no trailing 0).
BigWellFormed(a) ==
  /\ \A i \in 1..Len(a) : a[i] >= 0 /\ a[i] < BIG_BASE
  /\ (Len(a) = 0 \/ a[Len(a)] > 0)

\* ---------------------------------------------------------------------------
\* Comparison
\* ---------------------------------------------------------------------------

RECURSIVE BigCmpAt(_, _, _)
BigCmpAt(a, b, i) ==
  IF i = 0 THEN 0
  ELSE IF a[i] < b[i] THEN -1
  ELSE IF a[i] > b[i] THEN 1
  ELSE BigCmpAt(a, b, i - 1)

BigCmp(a, b) ==
  IF Len(a) < Len(b) THEN -1
  ELSE IF Len(a) > Len(b) THEN 1
  ELSE BigCmpAt(a, b, Len(a))

BigLt(a, b)  == BigCmp(a, b) = -1
BigLe(a, b)  == BigCmp(a, b) <= 0
BigGt(a, b)  == BigCmp(a, b) = 1
BigGe(a, b)  == BigCmp(a, b) >= 0
BigMin(a, b) == IF BigLe(a, b) THEN a ELSE b
BigMax(a, b) == IF BigGe(a, b) THEN a ELSE b

BigIsU64(a) == BigLe(a, BIG_MAX_U64)

\* ---------------------------------------------------------------------------
\* Addition and saturating (Nat) subtraction
\* ---------------------------------------------------------------------------

RECURSIVE BigAddRec(_, _, _, _, _)
BigAddRec(a, b, i, n, carry) ==
  IF i > n THEN
    IF carry = 0 THEN <<>> ELSE <<carry>>
  ELSE
    LET s == BigLimb(a, i) + BigLimb(b, i) + carry
    IN <<s % BIG_BASE>> \o BigAddRec(a, b, i + 1, n, s \div BIG_BASE)

BigAdd(a, b) ==
  LET n == IF Len(a) >= Len(b) THEN Len(a) ELSE Len(b)
  IN IF n = 0 THEN <<>> ELSE BigAddRec(a, b, 1, n, 0)

RECURSIVE BigSubRec(_, _, _, _)
BigSubRec(a, b, i, borrow) ==
  IF i > Len(a) THEN <<>>
  ELSE
    LET d == a[i] - BigLimb(b, i) - borrow
    IN IF d < 0 THEN <<d + BIG_BASE>> \o BigSubRec(a, b, i + 1, 1)
       ELSE <<d>> \o BigSubRec(a, b, i + 1, 0)

\* Truncating Nat subtraction: max(a - b, 0).
BigSub(a, b) ==
  IF BigLe(a, b) THEN <<>>
  ELSE BigTrim(BigSubRec(a, b, 1, 0))

BigSatU64(a) == BigMin(a, BIG_MAX_U64)
BigSatAdd(a, b) == BigSatU64(BigAdd(a, b))
BigSatSucc(a) == BigSatAdd(a, BIG_ONE)

\* ---------------------------------------------------------------------------
\* Multiplication
\* ---------------------------------------------------------------------------

\* Exact multiply by small scalar m in [0, 131071].
RECURSIVE BigMulSmallRec(_, _, _, _)
BigMulSmallRec(a, m, i, carry) ==
  IF i > Len(a) THEN BigFromNat(carry)
  ELSE
    LET p == a[i] * m + carry
    IN <<p % BIG_BASE>> \o BigMulSmallRec(a, m, i + 1, p \div BIG_BASE)

BigMulSmall(a, m) ==
  IF a = <<>> \/ m = 0 THEN <<>>
  ELSE IF m = 1 THEN a
  ELSE BigMulSmallRec(a, m, 1, 0)

RECURSIVE BigMulRec(_, _, _, _)
BigMulRec(a, b, j, acc) ==
  IF j > Len(b) THEN acc
  ELSE IF b[j] = 0 THEN BigMulRec(a, b, j + 1, acc)
  ELSE
    LET prod == BigMulSmall(a, b[j])
        shifted == IF j = 1 THEN prod ELSE [k \in 1..(j - 1) |-> 0] \o prod
    IN BigMulRec(a, b, j + 1, BigAdd(acc, shifted))

BigMul(a, b) ==
  IF a = <<>> \/ b = <<>> THEN <<>>
  ELSE IF Len(b) = 1 THEN BigMulSmall(a, b[1])
  ELSE IF Len(a) = 1 THEN BigMulSmall(b, a[1])
  ELSE BigMulRec(a, b, 1, <<>>)

BigSatMul(a, b) == BigSatU64(BigMul(a, b))

\* ---------------------------------------------------------------------------
\* Division, remainder, shifts, and GCD
\* ---------------------------------------------------------------------------

\* Exact divide by small divisor d in [1, 131071].
RECURSIVE BigDivSmallRec(_, _, _, _, _)
BigDivSmallRec(a, d, i, rem, qAcc) ==
  IF i = 0 THEN [q |-> BigTrim(qAcc), r |-> rem]
  ELSE
    LET cur == rem * BIG_BASE + a[i]
    IN BigDivSmallRec(a, d, i - 1, cur % d, <<cur \div d>> \o qAcc)

BigDivModSmall(a, d) ==
  IF a = <<>> THEN [q |-> <<>>, r |-> 0]
  ELSE BigDivSmallRec(a, d, Len(a), 0, <<>>)

BigDivSmall(a, d) == BigDivModSmall(a, d).q
BigModSmall(a, d) == BigDivModSmall(a, d).r

\* Shift right by whole limbs and by arbitrary bit count.
BigShrLimbs(a, k) ==
  IF Len(a) <= k THEN <<>>
  ELSE SubSeq(a, k + 1, Len(a))

Pow2Small(r) ==
  CASE r = 0  -> 1
    [] r = 1  -> 2
    [] r = 2  -> 4
    [] r = 3  -> 8
    [] r = 4  -> 16
    [] r = 5  -> 32
    [] r = 6  -> 64
    [] r = 7  -> 128
    [] r = 8  -> 256
    [] r = 9  -> 512
    [] r = 10 -> 1024
    [] r = 11 -> 2048
    [] r = 12 -> 4096
    [] r = 13 -> 8192

BigDivPow2(a, bits) ==
  LET limbs == bits \div 14
      remBits == bits % 14
      shifted == BigShrLimbs(a, limbs)
  IN IF remBits = 0 THEN shifted
     ELSE BigDivSmall(shifted, Pow2Small(remBits))

\* Exact floor(x / 10^9) = floor(floor(floor(x / 1000) / 1000) / 1000).
BigDiv1e9(a) ==
  BigDivSmall(BigDivSmall(BigDivSmall(a, 1000), 1000), 1000)

\* Exact floor(x / 5e18), using 5e18 = 2^18 * 5^6 * 5^6 * 5^7.
BigDiv5e18(a) ==
  BigDivSmall(BigDivSmall(BigDivSmall(BigDivPow2(a, 18), 15625), 15625), 78125)

\* General arbitrary-precision Euclidean division a = q * b + r (b > 0).
RECURSIVE BigDivDigit(_, _, _, _)
BigDivDigit(rem1, b, lo, hi) ==
  IF lo = hi THEN lo
  ELSE
    LET mid == (lo + hi + 1) \div 2
    IN IF BigLe(BigMulSmall(b, mid), rem1) THEN BigDivDigit(rem1, b, mid, hi)
       ELSE BigDivDigit(rem1, b, lo, mid - 1)

RECURSIVE BigDivLongRec(_, _, _, _, _)
BigDivLongRec(a, b, pos, rem, qAcc) ==
  IF pos = 0 THEN [q |-> BigTrim(qAcc), r |-> rem]
  ELSE
    LET limb == a[pos]
        rem1 == IF rem = <<>> THEN (IF limb = 0 THEN <<>> ELSE <<limb>>)
                ELSE <<limb>> \o rem
    IN IF BigLt(rem1, b) THEN
         BigDivLongRec(a, b, pos - 1, rem1, <<0>> \o qAcc)
       ELSE
         LET d == BigDivDigit(rem1, b, 1, BIG_BASE - 1)
             remNext == BigSub(rem1, BigMulSmall(b, d))
         IN BigDivLongRec(a, b, pos - 1, remNext, <<d>> \o qAcc)

BigDivMod(a, b) ==
  IF BigLt(a, b) THEN [q |-> <<>>, r |-> a]
  ELSE IF Len(b) = 1 THEN
    LET res == BigDivModSmall(a, b[1])
    IN [q |-> res.q, r |-> BigFromNat(res.r)]
  ELSE BigDivLongRec(a, b, Len(a), <<>>, <<>>)

BigDiv(a, b) == BigDivMod(a, b).q
BigMod(a, b) == BigDivMod(a, b).r

BigCeilDiv(a, b) ==
  IF a = <<>> THEN <<>>
  ELSE BigDiv(BigAdd(a, BigSub(b, BIG_ONE)), b)

RECURSIVE SmallGcd(_, _)
SmallGcd(x, y) == IF y = 0 THEN x ELSE SmallGcd(y, x % y)

RECURSIVE BigGcd(_, _)
BigGcd(a, b) ==
  IF b = <<>> THEN a
  ELSE IF Len(a) <= 1 /\ Len(b) <= 1 THEN
    BigFromNat(SmallGcd(BigLimb(a, 1), BigLimb(b, 1)))
  ELSE BigGcd(b, BigMod(a, b))

\* ---------------------------------------------------------------------------
\* Exact 64-bit SplitMix64 (mirrors lean/LeanGuard/Days/SplitMix.lean)
\* ---------------------------------------------------------------------------

Xor4(a, b) ==
  LET b0 == ((a % 2) + (b % 2)) % 2
      b1 == (((a \div 2) % 2) + ((b \div 2) % 2)) % 2
      b2 == (((a \div 4) % 2) + ((b \div 4) % 2)) % 2
      b3 == (((a \div 8) % 2) + ((b \div 8) % 2)) % 2
  IN b0 + 2 * b1 + 4 * b2 + 8 * b3

Xor14(a, b) ==
  LET n0 == Xor4(a % 16, b % 16)
      n1 == Xor4((a \div 16) % 16, (b \div 16) % 16)
      n2 == Xor4((a \div 256) % 16, (b \div 256) % 16)
      n3 == Xor4(a \div 4096, b \div 4096)
  IN n0 + 16 * n1 + 256 * n2 + 4096 * n3

BitXor64(a, b) ==
  BigTrim(<<
    Xor14(BigLimb(a, 1), BigLimb(b, 1)),
    Xor14(BigLimb(a, 2), BigLimb(b, 2)),
    Xor14(BigLimb(a, 3), BigLimb(b, 3)),
    Xor14(BigLimb(a, 4), BigLimb(b, 4)),
    Xor14(BigLimb(a, 5) % 256, BigLimb(b, 5) % 256)
  >>)

Wrap64(a) ==
  BigTrim(<<
    BigLimb(a, 1),
    BigLimb(a, 2),
    BigLimb(a, 3),
    BigLimb(a, 4),
    BigLimb(a, 5) % 256
  >>)

SplitMixFinish(v0) ==
  LET v1 == Wrap64(BigMul(BitXor64(v0, BigDivPow2(v0, 30)), SM_M1))
      v2 == Wrap64(BigMul(BitXor64(v1, BigDivPow2(v1, 27)), SM_M2))
  IN BitXor64(v2, BigDivPow2(v2, 31))

SplitMixMix(v) ==
  SplitMixFinish(Wrap64(BigAdd(v, SM_GOLDEN)))

\* ---------------------------------------------------------------------------
\* Exact non-negative rationals (mirrors Lean Rat for Days WFQ)
\* ---------------------------------------------------------------------------

RatZero == [n |-> BIG_ZERO, d |-> BIG_ONE]

RatReduced(r) ==
  /\ BigIsPos(r.d)
  /\ BigGcd(r.n, r.d) = BIG_ONE

RatReduce(r) ==
  IF r.n = BIG_ZERO THEN RatZero
  ELSE LET g == BigGcd(r.n, r.d)
       IN IF g = BIG_ONE THEN r
          ELSE [n |-> BigDiv(r.n, g), d |-> BigDiv(r.d, g)]

RatEq(a, b) == BigMul(a.n, b.d) = BigMul(b.n, a.d)
RatLt(a, b) == BigLt(BigMul(a.n, b.d), BigMul(b.n, a.d))
RatLe(a, b) == BigLe(BigMul(a.n, b.d), BigMul(b.n, a.d))

RatAdd(a, b) ==
  IF a.n = BIG_ZERO THEN b
  ELSE IF b.n = BIG_ZERO THEN a
  ELSE IF a.d = b.d THEN RatReduce([n |-> BigAdd(a.n, b.n), d |-> a.d])
  ELSE RatReduce([n |-> BigAdd(BigMul(a.n, b.d), BigMul(b.n, a.d)),
                  d |-> BigMul(a.d, b.d)])

RatSub(a, b) ==
  IF b.n = BIG_ZERO THEN a
  ELSE IF a.d = b.d THEN RatReduce([n |-> BigSub(a.n, b.n), d |-> a.d])
  ELSE RatReduce([n |-> BigSub(BigMul(a.n, b.d), BigMul(b.n, a.d)),
                  d |-> BigMul(a.d, b.d)])

RatMulBig(a, k) ==
  IF a.n = BIG_ZERO \/ k = BIG_ZERO THEN RatZero
  ELSE RatReduce([n |-> BigMul(a.n, k), d |-> a.d])

RatDivBig(a, k) ==
  IF a.n = BIG_ZERO THEN RatZero
  ELSE RatReduce([n |-> a.n, d |-> BigMul(a.d, k)])

\* ---------------------------------------------------------------------------
\* Days 4-tuple canonical EventKey
\* (time_ns: BigNat, event_phase: Nat, event_origin_node: BigNat, event_origin_sequence: BigNat)
\* ---------------------------------------------------------------------------

EventKeyOf(r) ==
  [time_ns |-> r.time_ns,
   phase |-> r.event_phase,
   origin_node |-> r.event_origin_node,
   origin_seq |-> r.event_origin_sequence]

EventKeyLt(a, b) ==
  IF a.time_ns # b.time_ns THEN BigLt(a.time_ns, b.time_ns)
  ELSE IF a.phase # b.phase THEN a.phase < b.phase
  ELSE IF a.origin_node # b.origin_node THEN BigLt(a.origin_node, b.origin_node)
  ELSE BigLt(a.origin_seq, b.origin_seq)

=============================================================================
