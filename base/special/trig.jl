# This file is a part of Julia. Except for the asin, acos and atan functions (see below),
# license is MIT: https://julialang.org/license

# atan functions are based on openlibm code: s_atan.c, s_atanf.c.
# acos functions are based on openlibm code: e_acos.c, e_acosf.c.
# asin functions are based on openlibm code: e_asin.c, e_asinf.c. The above
# functions are made available under the following licence:

## Copyright (C) 1993 by Sun Microsystems, Inc. All rights reserved.
##
## Developed at SunPro, a Sun Microsystems, Inc. business.
## Permission to use, copy, modify, and distribute this
## software is freely granted, provided that this notice
## is preserved.

# Trigonometric functions
### sincos methods

_sincos(x::AbstractFloat) = sincos(x)
_sincos(x) = (sin(x), cos(x))

"""
    sincos(x::T) where T -> Tuple{float(T),float(T)}

Simultaneously compute the sine and cosine of `x`, where `x` is in radians, returning
a tuple `(sine, cosine)`.

Throw a [`DomainError`](@ref) if `isinf(x)`, return a `(T(NaN), T(NaN))` if `isnan(x)`.

See also [`cis`](@ref), [`sincospi`](@ref), [`sincosd`](@ref).
"""
sincos(x) = _sincos(float(x))

# Float16, Float32 and Float64 sin/cos/sincos/tan, the corresponding functions of π*x (sinpi, ...)
# and of x in degrees (sind, ...), based on CORE-MATH's sinf/cosf (https://core-math.gitlabpages.inria.fr/,
# MIT licensed). The angle is reduced to π/16*(n + z) with |z| <= 1/2, and the angle-addition
# formulas are applied with sin(π n/16) and cos(π n/16) from a 32-entry table, so there is no
# branch on the quadrant. Float16 is computed in Float32 and Float32 in Float64, so each result is
# rounded only once at the end; Float64 uses hi + lo table entries and fma-based error terms instead.
# Only the reduction differs between radians, π*x and degrees.

# sin(π j/16) for j = 0:31; cos(π j/16) is entry j + 8
const SINPI16_TABLE = (0x0p+0, 0x1.8f8b83c69a60bp-3, 0x1.87de2a6aea963p-2, 0x1.1c73b39ae68c8p-1,
    0x1.6a09e667f3bcdp-1, 0x1.a9b66290ea1a3p-1, 0x1.d906bcf328d46p-1, 0x1.f6297cff75cbp-1,
    0x1p+0, 0x1.f6297cff75cbp-1, 0x1.d906bcf328d46p-1, 0x1.a9b66290ea1a3p-1,
    0x1.6a09e667f3bcdp-1, 0x1.1c73b39ae68c8p-1, 0x1.87de2a6aea963p-2, 0x1.8f8b83c69a60bp-3,
    0x0p+0, -0x1.8f8b83c69a60bp-3, -0x1.87de2a6aea963p-2, -0x1.1c73b39ae68c8p-1,
    -0x1.6a09e667f3bcdp-1, -0x1.a9b66290ea1a3p-1, -0x1.d906bcf328d46p-1, -0x1.f6297cff75cbp-1,
    -0x1p+0, -0x1.f6297cff75cbp-1, -0x1.d906bcf328d46p-1, -0x1.a9b66290ea1a3p-1,
    -0x1.6a09e667f3bcdp-1, -0x1.1c73b39ae68c8p-1, -0x1.87de2a6aea963p-2, -0x1.8f8b83c69a60bp-3)
const SINPI16_TABLE_F32 = map(Float32, SINPI16_TABLE)
# :nothrow needed since the compiler can't prove the index is inbounds.
@assume_effects :nothrow sinpi16_table(::Type{Float64}, n::Int64) = getfield(SINPI16_TABLE, (n & 31) % Int + 1)
@assume_effects :nothrow sinpi16_table(::Type{Float32}, n::Int64) = getfield(SINPI16_TABLE_F32, (n & 31) % Int + 1)

# Float64: the low parts of SINPI16_TABLE, so that sin(π j/16) ≈ hi + lo
const SINPI16_TABLE_LO = (0.0, -0x1.26d19b9ff8d82p-57, -0x1.72cedd3d5a61p-57, 0x1.b25dd267f66p-55,
    -0x1.bdd3413b26456p-55, 0x1.9f630e8b6dac8p-60, 0x1.457e610231ac2p-56, 0x1.562172a361fd3p-56,
    0.0, 0x1.562172a361fd3p-56, 0x1.457e610231ac2p-56, 0x1.9f630e8b6dac8p-60,
    -0x1.bdd3413b26456p-55, 0x1.b25dd267f66p-55, -0x1.72cedd3d5a61p-57, -0x1.26d19b9ff8d82p-57,
    0.0, 0x1.26d19b9ff8d82p-57, 0x1.72cedd3d5a61p-57, -0x1.b25dd267f66p-55,
    0x1.bdd3413b26456p-55, -0x1.9f630e8b6dac8p-60, -0x1.457e610231ac2p-56, -0x1.562172a361fd3p-56,
    0.0, -0x1.562172a361fd3p-56, -0x1.457e610231ac2p-56, -0x1.9f630e8b6dac8p-60,
    0x1.bdd3413b26456p-55, -0x1.b25dd267f66p-55, 0x1.72cedd3d5a61p-57, 0x1.26d19b9ff8d82p-57)
@assume_effects :nothrow function sinpi16_table_hilo(n::Int64)
    i = (n & 31) % Int + 1
    return getfield(SINPI16_TABLE, i), getfield(SINPI16_TABLE_LO, i)
end

# Returns (sin(π z/16), 1 - cos(π z/16)): minimax polynomials with errors of about 2^-37 (relative)
# and 2^-34 (absolute) in Float64 (for Float32 results), and 2^-23 and 2^-20 in Float32 (for Float16
# results). They are fitted for |z| <= 0.53, which covers the rounding of n in the reductions.
@inline function sincos16_poly(z::Float64)
    z2 = z*z
    z4 = z2*z2
    sz = z*muladd(z4, 2.4310853410670896e-6, muladd(z2, -0.0012616485288428397, 0.1963495408478149))
    omc = z2*muladd(z2, -6.189991248606663e-5, 0.01927656839146767)
    return sz, omc
end
@inline function sincos16_poly(z::Float32)
    z2 = z*z
    return z*muladd(z2, -0.0012609607f0, 0.19634952f0), z2*0.019262165f0
end

# For Float16 and Float32 (computed in Float32 and Float64) and |z| <= 1/2, returns
# (sin(π(n+z)/16), cos(π(n+z)/16)) via the angle-addition formulas.
@inline function sincos16_kernel(z::T, n::Int64) where T<:Union{Float32, Float64}
    sz, omc = sincos16_poly(z)
    s0 = sinpi16_table(T, n)
    c0 = sinpi16_table(T, n + 8)
    return muladd(sz, c0, muladd(-omc, s0, s0)), muladd(-sz, s0, muladd(-omc, c0, c0))
end

# For Float64: returns sin(π n/16 + r) and cos(π n/16 + r) for r = rh + rl with |r| <= π/32,
# each as an unevaluated sum hi + lo. The high part sin(π n/16) + cos(π n/16)*rh is rounded once
# by an fma, and a second fma gives its rounding error: sin(π n/16) - sh is exact (Sterbenz),
# since |cos(π n/16)*rh| <= 0.494|sin(π n/16)| unless sin(π n/16) == 0, and similarly for cos.
# The other terms are below 2^-7, so they only need Float64 accuracy and are combined with as few
# operations as possible.
@inline function sincos16_kernel_hilo(rh::Float64, rl::Float64, n::Int64)
    s0h, s0l = sinpi16_table_hilo(n)
    c0h, c0l = sinpi16_table_hilo(n + 8)
    r2 = rh*rh
    r4 = r2*r2
    # sin(r) - r = r^3*P(r^2) and cos(r) - 1 = r^2*Q(r^2) (minimax polynomials for
    # |r| <= 0.53*π/16, evaluated by Estrin's scheme)
    P = muladd(r4, muladd(r2, 2.7549955351646673e-6, -0.0001984126909501825),
                   muladd(r2, 0.008333333333303527, -0.16666666666666663))
    Q = muladd(r4, muladd(r2, 2.4794226240351404e-5, -0.0013888888211012165),
                   muladd(r2, 0.04166666666642064, -0.4999999999999997))
    sr = fma(rh*r2, P, rl) # sin(r) - rh
    cr = r2*Q              # cos(r) - 1
    sh = fma(c0h, rh, s0h)
    sl = fma(c0h, sr, fma(s0h, cr, fma(c0l, rh, s0l) + fma(c0h, rh, s0h - sh)))
    ch = fma(-s0h, rh, c0h)
    cl = fma(-s0h, sr, fma(c0h, cr, fma(-s0l, rh, c0l) + fma(-s0h, rh, c0h - ch)))
    return sh, sl, ch, cl
end
@inline function sincos16_kernel(rh::Float64, rl::Float64, n::Int64)
    sh, sl, ch, cl = sincos16_kernel_hilo(rh, rl, n)
    return sh + sl, ch + cl
end

# tan as sin/cos. For Float64, the quotient of the unevaluated sums is compensated with one
# reciprocal; when cos is exactly zero (only at table points), the quotient is already ±Inf.
@inline function tan16(rh::Float64, rl::Float64, n::Int64)
    sh, sl, ch, cl = sincos16_kernel_hilo(rh, rl, n)
    s = sh + sl
    se = (sh - s) + sl
    c = ch + cl
    ce = (ch - c) + cl
    ic = inv(c)
    q = s*ic
    return ifelse(iszero(c), q, muladd(fma(-q, c, s) + muladd(-q, ce, se), ic, q))
end
@inline function tan16(z::Union{Float32, Float64}, n::Int64)
    si, co = sincos16_kernel(z, n)
    return si/co
end

# The reductions for π*x and degrees, returning the same form as rem_pio16 (radians, in
# pi_remainders.jl): they take a = |x| for finite x and find n and z with |z| <= 1/2 and
# a = (n + z)/16 (for π*x) or a = 11.25*(n + z) (for degrees). Float16 and Float32 return (z, n);
# Float64 returns (rh, rl, n), with the reduced angle π/16*z = rh + rl in radians.

# π*x: 16a is exact. All Float32 with a >= 2^24 are even integers, which behave like a = 0.
@inline function rem_pi16(a::Float32)
    ad = Float64(a)
    id, n = roundmul(ad, 16.0)
    return 16*ad - id, n
end
@inline function rem_pi16(a::Float16)
    af = Float32(a)
    id, n = roundmul(af, 16f0)
    return 16*af - id, n
end

# π*x, Float64: 16a and z = 16a - n are exact, and r = π/16*z is formed as hi + lo. All Float64
# with a >= 2^53 are even integers, which behave like a = 0. (16a can exceed 2^51, so n is computed
# with round rather than roundmul.)
@inline function rem_pi16(a::Float64)
    t = 16*a
    n = round(t)
    z = t - n
    rh = PIO16_HI*z
    return rh, muladd(PIO16_LO, z, fma(PIO16_HI, z, -rh)), unsafe_trunc(Int64, n)
end

# Degrees: 11.25 is exact, and for a < 2^48 (all finite Float16) both n*11.25 and a - n*11.25
# are exact, so multiples of 11.25 (including all zeros of sind and cosd) give z == 0. Larger
# Float32 are first reduced exactly by 360 = 32*11.25, which doesn't change n & 31.
@inline function rem_deg16(a::Float32)
    ad = Float64(a)
    fn, n = roundmul(ad, 4/45)
    return (ad - 11.25*fn)*(4/45), n
end
@inline function rem_deg16(a::Float16)
    af = Float32(a)
    fn, n = roundmul(af, 4f0/45)
    return (af - 11.25f0*fn)*(4f0/45), n
end

# Degrees, Float64: as for Float32, a - 11.25*n is exact, and r = π/180*(a - 11.25*n) is formed
# as hi + lo. Below 2^45, the rounding of 4/45 moves |z| at most 2^-12 beyond 1/2, which
# sincos16_kernel_hilo allows for; larger a are first reduced exactly by 360.
@inline function rem_deg16(a::Float64)
    fn, k = roundmul(a, 4/45)
    d = a - 11.25*fn
    rh = 0x1.1df46a2529d39p-6*d
    return rh, muladd(0x1.5c1d8becdd291p-62, d, fma(0x1.1df46a2529d39p-6, d, -rh)), k
end

# The reductions above and rem_pio16 are valid for trig16_limit_lo(rem16, a) < a <
# trig16_limit_hi(rem16, a). trig16_large reduces finite a above that range and trig16_small computes
# f(x) below it. By default there is no lower limit (nothing, which skips the comparison, since LLVM
# doesn't fold one against -Inf), and the upper limit is Inf, where the comparison only catches ±Inf
# and NaN.
trig16_limit_lo(rem16, a) = nothing
trig16_limit_hi(rem16, a) = typemax(a)
trig16_large(rem16, a) = rem16(a)
@inline function trig16_inrange(rem16, a)
    lo = trig16_limit_lo(rem16, a)
    return (lo === nothing || lo < a) && a < trig16_limit_hi(rem16, a)
end
trig16_limit_hi(::typeof(rem_pi16), ::Float32) = Float32(0x1p24)
trig16_limit_hi(::typeof(rem_pi16), ::Float64) = 0x1p53
trig16_large(::typeof(rem_pi16), a::Union{Float32, Float64}) = rem_pi16(zero(a))
trig16_limit_hi(::typeof(rem_deg16), ::Float32) = Float32(0x1p48)
trig16_limit_hi(::typeof(rem_deg16), ::Float64) = 0x1p45
trig16_large(::typeof(rem_deg16), a::Union{Float32, Float64}) = rem_deg16(rem(a, oftype(a, 360)))

# trig16(f, rem16, x) computes f(x) when |x| is in the range of the fast reduction, and otherwise
# calls trig16_slow, which returns x for NaN, throws for ±Inf and handles small and large x. NaN
# takes the slow path because the sign of a NaN computed by the kernels depends on the platform
# (LLVM leaves it unspecified, and AArch64 negates NaNs in fnmadd), and the range check costs
# nothing extra.
@inline function trig16(f::F, rem16::R, x) where {F, R}
    a = abs(x)
    trig16_inrange(rem16, a) || return @noinline trig16_slow(f, rem16, x)
    return trig16_finish(f, x, rem16(a)...)
end
function sincospi end
function sincosd end
# For Float16 and Float32 sincos, the two paths merge the results separately: a merged tuple goes
# through the stack, which adds a store-forwarding delay to the fast path. (A merged Float64 tuple
# is faster.)
@inline function trig16(f::Union{typeof(sincos), typeof(sincospi), typeof(sincosd)}, rem16::R,
                        x::Union{Float16, Float32}) where R
    a = abs(x)
    if trig16_inrange(rem16, a)
        si, co = trig16_finish(f, x, rem16(a)...)
    else
        si, co = @noinline trig16_slow(f, rem16, x)
    end
    return si, co
end
@noinline function trig16_slow(f::F, rem16::R, x) where {F, R}
    isnan(x) && return trig16_nan(f, x)
    isinf(x) && throw_finite_domainerror(nameof(f), x)
    a = abs(x)
    lo = trig16_limit_lo(rem16, a)
    lo !== nothing && a <= lo && return trig16_small(f, rem16, x)
    return trig16_finish(f, x, trig16_large(rem16, a)...)
end
trig16_nan(f, x) = x

for T in (Float16, Float32, Float64), (rem16, fsin, fcos, fsincos, ftan) in (
        (:rem_pio16, :sin, :cos, :sincos, :tan),
        (:rem_pi16, :sinpi, :cospi, :sincospi, :tanpi),
        (:rem_deg16, :sind, :cosd, :sincosd, :tand))
    @eval begin
        $fsin(x::$T) = trig16($fsin, $rem16, x)
        $fcos(x::$T) = trig16($fcos, $rem16, x)
        $fsincos(x::$T) = trig16($fsincos, $rem16, x)
        $ftan(x::$T) = trig16($ftan, $rem16, x)
        # The odd functions are computed at |x| and flipsign keeps the sign of zero results.
        @inline trig16_finish(::typeof($fsin), x::$T, r...) = flipsign($T(sincos16_kernel(r...)[1]), x)
        @inline trig16_finish(::typeof($fcos), x::$T, r...) = $T(sincos16_kernel(r...)[2])
        @inline function trig16_finish(::typeof($fsincos), x::$T, r...)
            si, co = sincos16_kernel(r...)
            return flipsign($T(si), x), $T(co)
        end
        @inline trig16_finish(::typeof($ftan), x::$T, r...) = flipsign($T(tan16(r...)), x)
    end
end
trig16_nan(::Union{typeof(sincos), typeof(sincospi), typeof(sincosd)}, x) = (x, x)

# Float64 π*x and degrees: below 2^-1000, the low part of the reduced angle loses bits to underflow.
# There sin(c*x) and tan(c*x) round to c*x and cos(c*x) to 1, for c = π or π/180 = c_hi + c_lo.
# c*|x| = p + r is computed with x scaled by 2^200 so that nothing underflows. When the result is
# subnormal, scaling p back rounds it again, so y is corrected with the rest of c*|x| instead.
trig16_limit_lo(::Union{typeof(rem_pi16), typeof(rem_deg16)}, ::Float64) = 0x1p-1000
@inline function mul_small(c_hi::Float64, c_lo::Float64, x::Float64)
    s = abs(x)*0x1p200
    p = c_hi*s
    r = fma(c_hi, s, -p) + c_lo*s
    y = p*0x1p-200
    cx = y >= floatmin(Float64) ? (p + r)*0x1p-200 : y + ((p - y*0x1p200) + r)*0x1p-200
    return copysign(cx, x)
end
for (rem16, fsin, fcos, fsincos, ftan, c_hi, c_lo) in (
        (:rem_pi16, :sinpi, :cospi, :sincospi, :tanpi, 0x1.921fb54442d18p+1, 0x1.1a62633145c07p-53),
        (:rem_deg16, :sind, :cosd, :sincosd, :tand, 0x1.1df46a2529d39p-6, 0x1.5c1d8becdd291p-62))
    @eval begin
        trig16_small(::Union{typeof($fsin), typeof($ftan)}, ::typeof($rem16), x::Float64) =
            mul_small($c_hi, $c_lo, x)
        trig16_small(::typeof($fcos), ::typeof($rem16), x::Float64) = 1.0
        trig16_small(::typeof($fsincos), ::typeof($rem16), x::Float64) =
            (mul_small($c_hi, $c_lo, x), 1.0)
    end
end

# Inverse trigonometric functions
# asin methods
ASIN_X_MIN_THRESHOLD(::Type{Float32}) = 2.0f0^-12
ASIN_X_MIN_THRESHOLD(::Type{Float64}) = sqrt(eps(Float64))

arc_p(t::Float64) =
    t*@horner(t,
    1.66666666666666657415e-01,
    -3.25565818622400915405e-01,
    2.01212532134862925881e-01,
    -4.00555345006794114027e-02,
    7.91534994289814532176e-04,
    3.47933107596021167570e-05)

arc_q(z::Float64) =
    @horner(z,
    1.0,
    -2.40339491173441421878e+00,
    2.02094576023350569471e+00,
    -6.88283971605453293030e-01,
    7.70381505559019352791e-02)

arc_p(t::Float32) =
    t*@horner(t,
    1.6666586697f-01,
    -4.2743422091f-02,
    -8.6563630030f-03)

arc_q(t::Float32) = @horner(t, 1.0f0, -7.0662963390f-01)

@inline arc_tRt(t) = arc_p(t)/arc_q(t)


@inline function asin_kernel(t::Float64, x::Float64)
    # for 1/2 <= |x| < 1 we have asin(|x|) = π/2 - 2asin(√t), t = (1-|x|)/2.
    # two_sqrt gives √t ≈ s + e, so 2asin(√t) ≈ 2*(s + e + s*R(t)) up to the
    # dropped e*R(t), and the π/2 is subtracted as a double-double.
    pio2_hi = 1.57079632679489655800e+00
    pio2_lo = 6.12323399573676603587e-17
    s, e = two_sqrt(t)
    whi = 2.0*s
    wlo = muladd(s, arc_tRt(t), e)
    r, rlo = fast_two_diff(pio2_hi, whi)
    return flipsign(r + (rlo + muladd(-2.0, wlo, pio2_lo)), x)
end
@inline function asin_kernel(t::Float32, x::Float32)
    s = sqrt_llvm(Float64(t))
    tRt = arc_tRt(t) # rational approximation
    flipsign(Float32(muladd(-2.0, muladd(s, tRt, s), pi/2)), x)
end

@noinline asin_domain_error(x) = throw(DomainError(x, "asin(x) is not defined for |x| > 1."))
function asin(x::T) where T<:Union{Float32, Float64}
    # Since  asin(x) = x + x^3/6 + x^5*3/40 + x^7*15/336 + ...
    # we approximate asin(x) on [0,0.5] by
    #     asin(x) = x + x*x^2*R(x^2)
    # where
    #     R(x^2) is a rational approximation of (asin(x)-x)/x^3
    # and its remez error is bounded by
    #     |(asin(x)-x)/x^3 - R(x^2)| < 2^(-58.75)
    absx = abs(x)
    if absx >= T(1.0) # |x|>= 1
        if absx == T(1.0)
            return flipsign(T(pi)/2, x)
        end
        asin_domain_error(x)
    elseif absx < T(1.0)/2
        # arc_tRt(0) is 0, so tiny |x| returns x unchanged
        return muladd(x, arc_tRt(x*x), x)
    end
    # else 1/2 <= |x| < 1, where (1 - |x|)/2 is exact, fused or not
    t = muladd(T(-0.5), absx, T(0.5))
    return asin_kernel(t, x)
end

# atan methods
ATAN_1_O_2_HI(::Type{Float64}) = 4.63647609000806093515e-01 # atan(0.5).hi
ATAN_2_O_2_HI(::Type{Float64}) = 7.85398163397448278999e-01 # atan(1.0).hi
ATAN_3_O_2_HI(::Type{Float64}) = 9.82793723247329054082e-01 # atan(1.5).hi
ATAN_INF_HI(::Type{Float64}) = 1.57079632679489655800e+00 # atan(Inf).hi

ATAN_1_O_2_HI(::Type{Float32}) = 4.6364760399f-01 # atan(0.5).hi
ATAN_2_O_2_HI(::Type{Float32}) = 7.8539812565f-01 # atan(1.0).hi
ATAN_3_O_2_HI(::Type{Float32}) = 9.8279368877f-01 # atan(1.5).hi
ATAN_INF_HI(::Type{Float32}) = 1.5707962513f+00 # atan(Inf).hi

ATAN_1_O_2_LO(::Type{Float64}) = 2.26987774529616870924e-17 # atan(0.5).lo
ATAN_2_O_2_LO(::Type{Float64}) = 3.06161699786838301793e-17 # atan(1.0).lo
ATAN_3_O_2_LO(::Type{Float64}) = 1.39033110312309984516e-17 # atan(1.5).lo
ATAN_INF_LO(::Type{Float64}) = 6.12323399573676603587e-17 # atan(Inf).lo

ATAN_1_O_2_LO(::Type{Float32}) = 5.0121582440f-09  # atan(0.5).lo
ATAN_2_O_2_LO(::Type{Float32}) = 3.7748947079f-08  # atan(1.0).lo
ATAN_3_O_2_LO(::Type{Float32}) = 3.4473217170f-08  # atan(1.5).lo
ATAN_INF_LO(::Type{Float32}) = 7.5497894159f-08  # atan(Inf).lo

ATAN_LARGE_X(::Type{Float64}) = 2.0^66 # seems too large? 2.0^60 gives the same
ATAN_SMALL_X(::Type{Float64}) = 2.0^-27
ATAN_LARGE_X(::Type{Float32}) = 2.0f0^26
ATAN_SMALL_X(::Type{Float32}) = 2.0f0^-12

atan_p(z::Float64, w::Float64) = z*@horner(w,
     3.33333333333329318027e-01,
     1.42857142725034663711e-01,
     9.09088713343650656196e-02,
     6.66107313738753120669e-02,
     4.97687799461593236017e-02,
     1.62858201153657823623e-02)
atan_q(w::Float64) = w*@horner(w,
     -1.99999999998764832476e-01,
     -1.11111104054623557880e-01,
     -7.69187620504482999495e-02,
     -5.83357013379057348645e-02,
     -3.65315727442169155270e-02)
# The two-argument Float32 kernels evaluate this fit in Float64.
atan32_p(z, w) = z*@horner(w, 3.3333328366f-01,  1.4253635705f-01, 6.1687607318f-02)
atan32_q(w) = w*@horner(w, -1.9999158382f-01, -1.0648017377f-01)
atan_p(z::Float32, w::Float32) = atan32_p(z, w)
atan_q(w::Float32) = atan32_q(w)
@inline function atan_pq(x)
    x² = x*x
    x⁴ = x²*x²
    # break sum from i=0 to 10 aT[i]z**(i+1) into odd and even poly
    atan_p(x², x⁴), atan_q(x⁴)
end

function atan(x::T) where T<:Union{Float32, Float64}
    # Method
    #   1. Reduce x to positive by atan(x) = -atan(-x).
    #   2. According to the integer k=4t+0.25 chopped, t=x, the argument
    #      is further reduced to one of the following intervals and the
    #      arctangent of t is evaluated by the corresponding formula:
    #
    #      [0,7/16]      atan(x) = t-t^3*(a1+t^2*(a2+...(a10+t^2*a11)...)
    #      [7/16,11/16]  atan(x) = atan(1/2) + atan( (t-0.5)/(1+t/2) )
    #      [11/16.19/16] atan(x) = atan( 1 ) + atan( (t-1)/(1+t) )
    #      [19/16,39/16] atan(x) = atan(3/2) + atan( (t-1.5)/(1+1.5t) )
    #      [39/16,INF]   atan(x) = atan(INF) + atan( -1/t )
    #
    #  If isnan(x) is true, then the nan value will eventually be passed to
    #  atan_pq(x) and return the appropriate nan value.

    absx = abs(x)
    if absx >= ATAN_LARGE_X(T)
        return copysign(T(1.5707963267948966), x)
    end
    if absx < T(7/16)
        # no reduction needed
        if absx < ATAN_SMALL_X(T)
            return x
        end
        p, q = atan_pq(x)
        return muladd(-x, p + q, x)
    end
    xsign = sign(x)
    # The four centers share xr = (a*|x| - b)/(a + b*|x|), with (a, b) = (0, 1)
    # degenerating to -1/|x|. Every coefficient is exact, so this agrees with the
    # nested form bit for bit, and the three comparisons need no branch between them.
    i = (absx >= T(11/16)) + (absx >= T(19/16)) + (absx >= T(39/16)) + 1
    @assume_effects :nothrow begin # needed because of #63076
        a = (T(2.0), T(1.0), T(2.0), T(0.0))[i]
        b = (T(1.0), T(1.0), T(3.0), T(1.0))[i]
        hi = (ATAN_1_O_2_HI(T), ATAN_2_O_2_HI(T), ATAN_3_O_2_HI(T), ATAN_INF_HI(T))[i]
        lo = (ATAN_1_O_2_LO(T), ATAN_2_O_2_LO(T), ATAN_3_O_2_LO(T), ATAN_INF_LO(T))[i]
    end
    x = muladd(a, absx, -b)/muladd(b, absx, a)
    # end of argument reduction
    p, q = atan_pq(x)
    z = hi - (muladd(x, p + q, -lo) - x)
    copysign(z, xsign)
end
# atan2 methods
ATAN2_PI_LO(::Type{Float64}) = 1.2246467991473531772E-16
ATAN2_RATIO_THRESHOLD(::Type{Float64}) = 60

# Eighth scaling keeps the reciprocal of even the largest operand sum normal.
const ATAN2_SCALE_DOWN = ldexp(1.0, -3)
# Upward scale for protecting product residuals when the larger operand has headroom.
const ATAN2_SCALE_UP = ldexp(1.0, precision(Float64) + 1)
# Operand threshold for upward scaling to protect residuals near underflow.
const ATAN2_SMALL_OPERAND_LIMIT = ldexp(floatmin(Float64), 2)
# Largest positive denominator whose reciprocal is normal.
const ATAN2_NORMAL_INV_LIMIT = 1/floatmin(Float64)
# Upper bound of the unreduced interval for the atan polynomial.
const ATAN2_REDUCTION_THRESHOLD = 7/16
# Conservative tiny-ratio cutoff with a precision-sized exponent margin for residuals.
const ATAN2_TINY_RATIO = floatmin(Float64)*ATAN2_SCALE_UP

function atan(y::T, x::T) where T<:Union{Float32, Float64}
    # Method :
    #    M1) Reduce y to positive by atan2(y,x)=-atan2(-y,x).
    #    M2) Reduce x to positive by (if x and y are unexceptional):
    #        ARG (x+iy) = arctan(y/x)          ... if x > 0,
    #        ARG (x+iy) = pi - arctan[y/(-x)]   ... if x < 0,
    #
    # Special cases:
    #
    #    S1) ATAN2((anything), NaN ) is NaN;
    #    S2) ATAN2(NAN , (anything) ) is NaN;
    #    S3) ATAN2(+-0, +(anything but NaN)) is +-0  ;
    #    S4) ATAN2(+-0, -(anything but NaN)) is +-pi ;
    #    S5) ATAN2(+-(anything but 0 and NaN), 0) is +-pi/2;
    #    S6) ATAN2(+-(anything but INF and NaN), +INF) is +-0 ;
    #    S7) ATAN2(+-(anything but INF and NaN), -INF) is +-pi;
    #    S8) ATAN2(+-INF,+INF ) is +-pi/4 ;
    #    S9) ATAN2(+-INF,-INF ) is +-3pi/4;
    #    S10) ATAN2(+-INF, (anything but,0,NaN, and INF)) is +-pi/2;
    if isnan(x) | isnan(y) # S1 or S2
        return isnan(x) ? x : y
    end

    if x == T(1.0) # then y/x = y and x > 0, see M2
        return atan(y)
    end
    if iszero(y)
        return signbit(x) ? flipsign(T(pi), y) : y
    elseif iszero(x)
        return flipsign(T(pi)/2, y)
    end

    if isinf(x)
        isinf(y) && return flipsign(signbit(x) ? 3*T(pi)/4 : T(pi)/4, y)
        return flipsign(signbit(x) ? T(pi) : zero(T), y)
    end

    # x wasn't Inf, but y is
    isinf(y) && return copysign(T(pi)/2, y)

    return atan2_kernel(y, x)
end

"""
    atan2_reduce(y::Float32, x::Float32)

Reduce finite, nonzero operands to an octant angle in Float64.

Return the angle and the index of its quadrant offset.
"""
@inline function atan2_reduce(y::Float32, x::Float32)
    absy, absx = Float64(abs(y)), Float64(abs(x))
    swapped = absy > absx
    small, large = minmax(absy, absx)
    diagonal = small >= ATAN2_REDUCTION_THRESHOLD*large
    # Float32 operands can neither overflow nor underflow this single Float64 division.
    ratio = ifelse(diagonal, small - large, small)/ifelse(diagonal, small + large, large)
    ratio = flipsign(ratio, ifelse(xor(swapped, signbit(x)), -1.0, 1.0))
    # Clamping keeps ratio⁴ normal, where the polynomial term is negligible anyway.
    ratio² = max(abs(ratio), 0x1p-200)^2
    ratio⁴ = ratio²*ratio²
    angle = muladd(-ratio, atan32_p(ratio², ratio⁴) + atan32_q(ratio⁴), ratio)
    return angle, 4Int(diagonal) + 2Int(swapped) + Int(signbit(x)) + 1
end

"""
    atan2_kernel(y::Float32, x::Float32)

Compute `atan(y, x)` for finite, nonzero inputs.
"""
@inline function atan2_kernel(y::Float32, x::Float32)
    angle, index = atan2_reduce(y, x)
    @assume_effects :nothrow begin
        offset = (0.0, Float64(pi), ATAN_INF_HI(Float64), ATAN_INF_HI(Float64),
                  ATAN_2_O_2_HI(Float64), 3*ATAN_2_O_2_HI(Float64),
                  ATAN_2_O_2_HI(Float64), 3*ATAN_2_O_2_HI(Float64))[index]
    end
    return copysign(Float32(offset + angle), y)
end

"""
    atan2_scale(small::Float64, large::Float64)

Scale finite operands with `0 < small <= large` to protect octant reduction.

Retain the original inputs for tiny-angle paths because scaling may underflow `small`.
"""
@inline function atan2_scale(small::Float64, large::Float64)
    # Scale down to keep small + large finite and its reciprocal normal.
    if large > ATAN2_NORMAL_INV_LIMIT
        small *= ATAN2_SCALE_DOWN
        large *= ATAN2_SCALE_DOWN
    elseif small < ATAN2_SMALL_OPERAND_LIMIT &&
           large < ATAN2_NORMAL_INV_LIMIT/ATAN2_SCALE_UP
        # Scale up to protect tiny product residuals without overflowing `large`.
        shift = ifelse(large < ATAN2_SMALL_OPERAND_LIMIT,
                       -exponent(floatmin(Float64)), precision(Float64) + 1)
        # ldexp normalizes subnormals with integer operations, avoiding slow subnormal multiplication.
        small = ldexp(small, shift)
        large = ldexp(large, shift)
    end
    return small, large
end

"""
    atan2_small_ratio(small::Float64, large::Float64)

Test whether the exponent fields of finite operands with `0 < small <= large` guarantee `small/large < 2^-60`.
"""
@inline function atan2_small_ratio(small::Float64, large::Float64)
    # Subnormal exponent fields are zero, making this test conservative.
    # Comparing fields avoids division and subnormal arithmetic.
    small_exponent = (reinterpret(UInt64, small) >> significand_bits(Float64)) % Int
    large_exponent = (reinterpret(UInt64, large) >> significand_bits(Float64)) % Int
    return large_exponent - small_exponent > ATAN2_RATIO_THRESHOLD(Float64)
end

"""
    atan2_quotient_correction(ratio::Float64, reciprocal::Float64, small::Float64, large::Float64)

Compute the radian angle correction for scaled finite operands with
`ATAN2_TINY_RATIO <= small/large < 7/16`.

Supply `reciprocal = 1/large` and `ratio = small*reciprocal`.
"""
@inline function atan2_quotient_correction(ratio::Float64, reciprocal::Float64, small::Float64, large::Float64)
    residual = product_residual(ratio, large, small)
    # With `δ ≈ small/large - r` estimated as `residual * reciprocal` and
    r = ratio
    # the Taylor expansion of `atan` around `r` gives
    # atan(r + δ) - atan(r) = δ/(1 + r²) + O(δ²).
    # Since δ is a quotient rounding error, the higher-order terms are negligible.
    # For
    z = r^2
    # approximate `1/(1 + z)` on `[0, b], b = (7/16)²`, by a quadratic `P(z)`.
    # Its relative error `E(z) = (1 + z)*P(z) - 1` is cubic in `z` with `E(-1) = -1`.
    # Conversely, this constraint makes `(E(z) + 1)/(1 + z)` a quadratic.
    # To construct an error with four equal alternating extrema, map `[0, b]`
    # to `[-1, 1]` using `t(z) = 2z/b - 1`. The Chebyshev polynomial
    # `T₃(t) = 4t³ - 3t` takes alternating values `-1, 1, -1, 1` at
    # `t = -1, -1/2, 1/2, 1`, with `|T₃(t)| <= 1` throughout `[-1, 1]`.
    # Thus take `E(z) = C*T₃(t(z))`. Since `t(-1) = -2/b - 1`, the constraint is
    # `C*T₃(-2/b - 1) = -1`, giving `C = -1/T₃(-2/b - 1)` and therefore
    # `E(z) = -T₃(2z/b - 1) / T₃(-2/b - 1)`.
    # This has four alternating local extrema of equal magnitude at `0, b/4, 3b/4, b`.
    # Let `M = max |E(z)|` on `[0, b]`. A quadratic `Q` with strictly smaller
    # maximum relative error would satisfy `|E_Q(z)| < M`, where
    # `E_Q(z) = (1 + z)*Q(z) - 1`.
    # At those four points, `E` takes values `-M, M, -M, M`, so `E_Q - E`
    # has signs `+, -, +, -`. Since `Q(z) - P(z) = (E_Q(z) - E(z))/(1 + z)`
    # and `1 + z > 0`, `Q - P` has the same signs and thus a root in each of
    # the three gaps. This is impossible for a nonzero polynomial of degree at
    # most two. Hence `P` is the relative-minimax quadratic.
    # Recover `P(z) = (1 + E(z))/(1 + z) = (1 - T₃(2z/b - 1)/T₃(-2/b - 1))/(1 + z)`.
    # Expanding `T₃(t) = 4t³ - 3t` and dividing the numerator by `1 + z` gives
    # `P(z) = c₀ + c₁*z + c₂*z²`, with coefficients
    # `c₀ = (32 + 48b + 18b²)/D, c₁ = -(32 + 48b)/D, c₂ = 32/D`,
    # where `D = 32 + 48b + 18b² + b³` is their common denominator.
    # The coefficients below are these exact rational values rounded to Float64.
    # Before coefficient and evaluation rounding, max |E(z)| = b³/D < 0.000168.
    # A two-term relative-minimax fit gives about 0.00383 instead, while the
    # five-term geometric series 1 - z + z² - z³ + z⁴ gives b⁵ ≈ 0.000257.
    # This error scales only the quotient correction δ, not the main angle.
    # Unlike the geometric series, the minimax fit trades accuracy near zero
    # for a smaller worst-case error. It does not minimize final-angle ULPs,
    # which also depend on rounding in the polynomial and quadrant reconstruction.
    #
    # Horner evaluation P(z) = c₀ + z*(c₁ + z*c₂) needs two muladds.
    # Counts exclude z = r². Depth counts dependent arithmetic operations, not cycles.
    #
    # ┌────────────────────┬─────┬───────┬─────────┬──────┬───────┐
    # │ Evaluation         │ FMA │ Mult. │ Add/Sub │ FMAs │ Depth │
    # ├────────────────────┼─────┼───────┼─────────┼──────┼───────┤
    # │ Factored geometric │  ✗  │   2   │    3    │  0   │   4   │
    # │ Factored geometric │  ✓  │   1   │    2    │  1   │   3   │
    # │ Minimax, Horner    │  ✗  │   2   │    2    │  0   │   4   │
    # │ Minimax, Horner    │  ✓  │   0   │    0    │  2   │   2   │
    # └────────────────────┴─────┴───────┴─────────┴──────┴───────┘
    #
    # The quadratic needs more coefficient constants, but fewer arithmetic operations.
    # In the full kernel, z² is shared with atan_pq, reducing the operation savings.
    derivative = evalpoly(z, (0.999832454904662, -0.9840763773675735,
                             0.7645631338576595))
    # Rescale the residual before applying the derivative to avoid subnormal intermediates.
    # This first product can run in parallel with the derivative polynomial.
    return (residual * reciprocal) * derivative
end

"""
    atan2_diagonal(small::Float64, large::Float64)

Compute `(small - large)/(small + large)` with compensated arithmetic for scaled
finite operands with `0 < small <= large` and `7/16 <= small/large <= 1`.

Return the reduced argument for reconstruction around the diagonal angle π/4.
"""
@inline function atan2_diagonal(small::Float64, large::Float64)
    # atan(small/large) = π/4 + atan((small - large)/(small + large)).
    # The reduced quotient lies in [-9/23, 0], without first forming small/large.
    # Since large >= small, the Fast2Sum algorithm recovers the low words of both
    # operations:
    # small - large = numerator + numerator_lo,
    # small + large = denominator + denominator_lo.
    numerator, numerator_lo = fast_two_diff_rev(small, large)
    denominator, denominator_lo = fast_two_sum(large, small)
    reciprocal = 1.0/denominator
    ratio = numerator*reciprocal
    # For the exact quotient q and the rounded ratio r,
    # q - r = ((numerator - r*denominator) + (numerator_lo - r*denominator_lo)) /
    #         (denominator + denominator_lo).
    # Multiplying this residual by reciprocal neglects only second-order errors.
    residual = product_residual(ratio, denominator, numerator)
    residual += muladd(-ratio, denominator_lo, numerator_lo)
    return muladd(residual, reciprocal, ratio)
end

"""
    atan2_kernel(y::Float64, x::Float64)

Compute `atan(y, x)` for finite, nonzero inputs.
"""
@inline function atan2_kernel(y::Float64, x::Float64)
    # Reduce to the first octant using one division, with argument small/large
    # or (small - large)/(small + large) in [-9/23, 7/16].
    absy, absx = abs(y), abs(x)
    swapped = absy > absx
    original_small, original_large = minmax(absy, absx)
    @inline function tiny_angle()
        angle = swapped ? Float64(pi)/2 :
                signbit(x) ? Float64(pi) : original_small/original_large
        return copysign(angle, y)
    end
    small, large = atan2_scale(original_small, original_large)
    if small < ATAN2_REDUCTION_THRESHOLD*large
        atan2_small_ratio(original_small, original_large) && return tiny_angle()
        reciprocal = 1.0/large
        ratio = small*reciprocal
        ratio < ATAN2_TINY_RATIO && return tiny_angle()
        quotient_correction = atan2_quotient_correction(ratio, reciprocal, small, large)
        if !swapped && !signbit(x)
            poly_p, poly_q = atan_pq(ratio)
            return copysign(ratio + muladd(-ratio, poly_p + poly_q, quotient_correction), y)
        end
        offset_hi = ifelse(swapped, ATAN_INF_HI(Float64),
                           ifelse(signbit(x), Float64(pi), 0.0))
        offset_lo = ifelse(swapped, ATAN_INF_LO(Float64),
                           ifelse(signbit(x), ATAN2_PI_LO(Float64), 0.0))
    else
        ratio = atan2_diagonal(small, large)
        quotient_correction = 0.0
        offset_hi = ifelse(signbit(x), 3*ATAN_2_O_2_HI(Float64), ATAN_2_O_2_HI(Float64))
        offset_lo = ifelse(signbit(x), 3*ATAN_2_O_2_LO(Float64), ATAN_2_O_2_LO(Float64))
    end
    # Reconstruct the quadrant with split multiples of pi/4 and a compensated sum.
    orientation = ifelse(xor(swapped, signbit(x)), -1.0, 1.0)
    ratio = flipsign(ratio, orientation)
    quotient_correction = flipsign(quotient_correction, orientation)
    poly_p, poly_q = atan_pq(ratio)
    correction = muladd(-ratio, poly_p + poly_q, offset_lo + quotient_correction)
    result, result_lo = fast_two_sum(offset_hi, ratio)
    # |offset_hi| >= |ratio| ensures an exact low word. Combine it with the
    # angle correction before the final rounding.
    return copysign(result + (result_lo + correction), y)
end

# acos methods
PIO2_HI(::Type{Float32}) = 1.5707962513f+00
PIO2_LO(::Type{Float32}) = 7.5497894159f-08
PIO2_HI(::Type{Float64}) = 1.57079632679489655800e+00
PIO2_LO(::Type{Float64}) = 6.12323399573676603587e-17
ACOS_PI(::Type{Float32}) = 3.1415925026f+00
ACOS_PI(::Type{Float64}) = 3.14159265358979311600e+00

@noinline acos_domain_error(x) = throw(DomainError(x, "acos(x) not defined for |x| > 1"))
function acos(x::T) where T <: Union{Float32, Float64}
    # Method :
    #    acos(x)  = pi/2 - asin(x)
    #    acos(-x) = pi/2 + asin(x)
    # As a result, we use the same rational approximation (arc_tRt) as in asin.
    # See the comments in asin for more information about this approximation.
    # 1) For |x| <= 0.5
    #    acos(x) = pi/2 - (x + x*x^2*R(x^2))
    # 2) For x < -0.5
    #    acos(x) = pi - 2asin(sqrt((1 - |x|)/2))
    #        = pi - 0.5*(s+s*z*R(z))
    # where z=(1-|x|)/2, s=sqrt(z)
    # 3) For x > 0.5
    #     acos(x) = pi/2 - (pi/2 - 2asin(sqrt((1 - x)/2)))
    #        = 2asin(sqrt((1 - x)/2))
    #        ≈ 2*(s + e + s*z*R(z))     ...z=(1 - x)/2, s+e≈sqrt(z)
    #    where s+e is the two_sqrt splitting of sqrt(z), which carries about
    #    twice the working precision. The dropped term is e*z*R(z).

    # Special cases:
    #    4) if x is NaN, return x itself;
    #    5) if |x|>1 throw warning.

    absx = abs(x)
    if absx >= T(1.0)
        # acos(-1) = π, acos(1) = 0
        absx == T(1.0) && return x > T(0.0) ? T(0.0) : T(pi)
        # acos(x) is not defined for |x| > 1
        acos_domain_error(x) # see 5) above
    elseif absx < T(1.0)/2 # see 1) above
        # tiny |x| collapses this to pi/2
        correction = muladd(-x, arc_tRt(x*x), PIO2_LO(T))
        return PIO2_HI(T) - (x - correction)
    end
    z = muladd(T(-0.5), absx, T(0.5))
    zRz = arc_tRt(z)
    s, e = two_sqrt(z)
    if x < T(0.0) # see 2) above
        return muladd(T(-2.0), s + (zRz*s + (e - PIO2_LO(T))), ACOS_PI(T))
    else # see 3) above
        # With √z ≈ s + e, acos(x) = 2asin(√z) ≈ 2*(s + e + s*R(z)) for x > 0.5.
        return T(2.0)*(s + muladd(zRz, s, e))
    end
end

# Inverse trigonometric functions in half-turns
#
# asinpi, acospi and atanpi reuse the argument reductions and the rational
# approximations of asin, acos and atan above, rescaled by a double-double 1/π.
# The π/2, π, atan(1) and atan(Inf) that those reductions add become 1/2, 1,
# 1/4 and 1/2, exact in binary floating point rather than rounded constants.
# The results at ±1 and ±Inf, and the whole quadrant table of atanpi(y, x),
# are exact as a consequence.
const INV_PI_HI = 0.3183098861837907            # (1/π).hi
const INV_PI_LO = -1.9678676675182486e-17       # (1/π).lo
const TWO_INV_PI_HI = 2.0*INV_PI_HI
const TWO_INV_PI_LO = 2.0*INV_PI_LO
const ATANPI_1_O_2_HI = 0.14758361765043326     # (atan(0.5)/π).hi
const ATANPI_1_O_2_LO = 1.1095511164473943e-17  # (atan(0.5)/π).lo
const ATANPI_3_O_2_HI = 0.3128329581890012      # (atan(1.5)/π).hi
const ATANPI_3_O_2_LO = -1.4076885713501453e-17 # (atan(1.5)/π).lo
# atan(1.0)/π and atan(Inf)/π are exactly 0.25 and 0.5

"""
    divpi(x)

Compute `x/π` using compensated multiplication by a split `1/π`.

Correct rounding is not guaranteed.
"""
@inline function divpi(x::Float64)
    return fma(x, INV_PI_HI, x*INV_PI_LO)
end

"""
    scale_divpi(x, t)

Compute `(x + x*t)/π` using compensated multiplication by a split `1/π`, for `t` small against 1.

Correct rounding is not guaranteed.
"""
@inline function scale_divpi(x::Float64, t::Float64)
    # x*INV_PI_HI has to reach the addition unrounded, which is why the outer fma is used.
    return fma(x, INV_PI_HI, x*muladd(t, INV_PI_HI, INV_PI_LO))
end

"""
    acospi_kernel(x)

Compute `acos(1-2x)/π = 2asin(√x)/π` on x∈(0; 1/4] as an unevaluated sum `hi + lo`.
"""
@inline function acospi_kernel(x::Float64)
    # For s = √x, asin(s) ≈ s + s*arc_tRt(x) on s∈[0; 1/2]. Using
    # s ≈ shi + slo gives asin(√x) ≈ shi + slo + shi*arc_tRt(x),
    # dropping slo*arc_tRt(x), which stays under 2^-57 of asin(√x). Fast2Sum then
    # renormalizes shi + vlo to v + verr, and the factor 2 of acos(1-2x) is
    # included in the double-double 2/π.
    shi, slo = two_sqrt(x)
    vlo = muladd(shi, arc_tRt(x), slo)
    v, verr = fast_two_sum(shi, vlo)
    hi, lo = two_mul(v, TWO_INV_PI_HI)
    return hi, muladd(verr, TWO_INV_PI_HI, muladd(v, TWO_INV_PI_LO, lo))
end

"""
    asinpi(x::T) where T -> float(T)

Compute ``\\arcsin(x)/\\pi``, the inverse sine of `x` in half-turns, more accurately than
`asin(x)/pi`.

Throw a [`DomainError`](@ref) if `abs(x) > 1`, return a `T(NaN)` if `isnan(x)`.

!!! compat "Julia 1.15"
    This function requires at least Julia 1.15.

See also [`sinpi`](@ref), [`asind`](@ref), [`acospi`](@ref), [`atanpi`](@ref).

# Examples
```jldoctest
julia> asinpi(0.5) # asin(0.5) is π/6, a sixth of a half-turn
0.16666666666666666

julia> asin(0.5)/pi
0.16666666666666669

julia> asinpi(1)
0.5
```
"""
function asinpi(x::Float64)
    absx = abs(x)
    if absx >= 1.0
        absx == 1.0 && return copysign(0.5, x)
        asin_domain_error(x)
    elseif absx < 0.5
        # if |x| sufficiently small, asin(x)/π is x/π to within a rounding
        absx < ASIN_X_MIN_THRESHOLD(Float64) && return copysign(divpi(absx), x)
        # asin(x)/π = (x/π)*(1 + x²R(x²))
        return scale_divpi(x, arc_tRt(x*x))
    end
    # else 1/2 <= |x| < 1, where asin(|x|)/π = 1/2 - acos(|x|)/π and (1 - |x|)/2 is exact
    hi, lo = acospi_kernel(muladd(-0.5, absx, 0.5))
    r, rlo = fast_two_diff(0.5, hi)
    return copysign(r + (rlo - lo), x)
end

"""
    acospi(x::T) where T -> float(T)

Compute ``\\arccos(x)/\\pi``, the inverse cosine of `x` in half-turns, more accurately than
`acos(x)/pi`.

Throw a [`DomainError`](@ref) if `abs(x) > 1`, return a `T(NaN)` if `isnan(x)`.

!!! compat "Julia 1.15"
    This function requires at least Julia 1.15.

See also [`cospi`](@ref), [`acosd`](@ref), [`asinpi`](@ref), [`atanpi`](@ref).

# Examples
```jldoctest
julia> acospi(0.5) # acos(0.5) is π/3, a third of a half-turn
0.3333333333333333

julia> acos(0.5)/pi
0.33333333333333337

julia> acospi(-1)
1.0
```
"""
function acospi(x::Float64)
    absx = abs(x)
    if absx >= 1.0
        absx == 1.0 && return x > 0.0 ? 0.0 : 1.0
        acos_domain_error(x)
    elseif absx < 0.5
        # acos(x)/π = 1/2 - (x/π)*(1 + x²R(x²))
        # tiny |x| collapses this to 1/2
        hi, lo = two_mul(x, INV_PI_HI)
        a = muladd(hi, arc_tRt(x*x), muladd(x, INV_PI_LO, lo))
        r, rlo = fast_two_diff(0.5, hi)
        return r + (rlo - a)
    end
    hi, lo = acospi_kernel(muladd(-0.5, absx, 0.5))
    x > 0.0 && return hi + lo
    # acos(x)/π = 1 - acos(|x|)/π for x < 0
    r, rlo = fast_two_diff(1.0, hi)
    return r + (rlo - lo)
end

"""
    atanpi(y::T) where T -> float(T)
    atanpi(y::T, x::S) where {T,S} -> float(promote_type(T,S))

Compute the inverse tangent in half-turns, more accurately than `atan(y)/pi` or `atan(y, x)/pi`.

With one argument, return ``\\arctan(y)/\\pi`` in the interval ``[-1/2, 1/2]``.
With two arguments, use the signs of both `y` and `x` to select the quadrant,
returning a value in ``[-1, 1]`` corresponding to [`atan(y, x)`](@ref atan) scaled by ``1/\\pi``.
For negative `x`, `y = +0.0` returns `1.0` and `y = -0.0` returns `-1.0`,
distinguishing the two sides of the branch cut.

Return a `NaN` if `isnan(y)` or `isnan(x)`.

!!! compat "Julia 1.15"
    This function requires at least Julia 1.15.

See also [`tanpi`](@ref), [`atand`](@ref), [`asinpi`](@ref), [`acospi`](@ref).

# Examples
```jldoctest
julia> atanpi(1)
0.25

julia> atanpi(Inf)
0.5

julia> atanpi(-1, -1) # third quadrant, i.e. -135°
-0.75
```
"""
function atanpi(x::Float64)
    absx = abs(x)
    # for large |x| the correction to 1/2 is below half an ulp; NaN falls through
    absx >= ATAN_LARGE_X(Float64) && return copysign(0.5, x)
    # 7/16 is the radius atan_pq is fitted on. Past it, atan(x)/π is taken as
    # atan(c)/π + atan(xr)/π around a center c ∈ {1/2, 1, 3/2, ∞}, the breakpoints
    # chosen so that xr = (x-c)/(1+c*x) stays inside that radius. See atan above.
    if absx < 7/16
        # if |x| sufficiently small, atan(x)/π is x/π to within a rounding
        absx < ATAN_SMALL_X(Float64) && return copysign(divpi(absx), x)
        p, q = atan_pq(x)
        # atan(x)/π = (x/π)*(1 - (p + q))
        return scale_divpi(x, -(p + q))
    end
    # xr = (a*|x| - b)/(a + b*|x|) covers all four centers; see atan above.
    i = (absx >= 11/16) + (absx >= 19/16) + (absx >= 39/16) + 1
    @assume_effects :nothrow begin # needed because of #63076
        a = (2.0, 1.0, 2.0, 0.0)[i]
        b = (1.0, 1.0, 3.0, 1.0)[i]
        zhi = (ATANPI_1_O_2_HI, 0.25, ATANPI_3_O_2_HI, 0.5)[i]
        zlo = (ATANPI_1_O_2_LO, 0.0, ATANPI_3_O_2_LO, 0.0)[i]
    end
    xr = muladd(a, absx, -b)/muladd(b, absx, a)
    # end of argument reduction
    p, q = atan_pq(xr)
    t = muladd(-xr, p + q, xr)
    thi, tlo = two_mul(t, INV_PI_HI)
    z, zerr = fast_two_sum(zhi, thi)
    return copysign(z + (zerr + (muladd(t, INV_PI_LO, tlo) + zlo)), x)
end

function atanpi(y::T, x::T) where T<:Union{Float32,Float64}
    # The special cases are those of atan(y, x), scaled by 1/π. Unlike there,
    # every one of them is exactly representable, so no π_lo correction is needed
    # and each collapses to a magnitude selected by signbit(x), signed by y:
    # atanpi is odd in y, and a negative x adds a half-turn.
    if isnan(x) | isnan(y)
        return isnan(x) ? x : y
    end

    if x == T(1.0) # then y/x = y and x > 0
        return atanpi(y)
    end

    if iszero(y)
        return signbit(x) ? flipsign(one(T), y) : y # ±0 for x > 0, ±1 for x < 0
    elseif iszero(x)
        return flipsign(T(0.5), y)
    end

    if isinf(x)
        isinf(y) && return flipsign(signbit(x) ? T(0.75) : T(0.25), y)
        return flipsign(signbit(x) ? one(T) : zero(T), y)
    end

    # x wasn't Inf, but y is
    isinf(y) && return flipsign(T(0.5), y)

    return atanpi_kernel(y, x)
end

"""
    atanpi_kernel(y::Float32, x::Float32)

Compute `atan(y, x)/π` for finite, nonzero inputs.
"""
@inline function atanpi_kernel(y::Float32, x::Float32)
    angle, index = atan2_reduce(y, x)
    @assume_effects :nothrow begin
        offset = (0.0, 1.0, 0.5, 0.5, 0.25, 0.75, 0.25, 0.75)[index]
    end
    return copysign(Float32(muladd(angle, INV_PI_HI, offset)), y)
end

"""
    atanpi_small_ratio(small::Float64, large::Float64)

Compute `small/large/pi` for finite operands with `0 < small <= large`.

The caller guarantees that the cubic atan correction is negligible.
"""
@inline function atanpi_small_ratio(small::Float64, large::Float64)
    # Normalize the original operands to protect quotient and inverse-pi residuals.
    # With small = mₛ*2^eₛ and large = mₗ*2^eₗ, both fractions lie in [1/2, 1).
    # Compute (mₛ/mₗ)/π in the normal range, then restore the factor 2^(eₛ - eₗ).
    small_fraction, small_exponent = frexp(small)
    large_fraction, large_exponent = frexp(large)
    reciprocal = 1.0/large_fraction
    quotient = small_fraction*reciprocal
    residual = product_residual(quotient, large_fraction, small_fraction)
    # mₛ/mₗ ≈ quotient + δ, with δ = residual*reciprocal. Splitting 1/π gives
    # (quotient + δ)/π ≈ quotient*INV_PI_HI + quotient*INV_PI_LO + δ*INV_PI_HI.
    # The product's low word and the quotient correction must survive until the sum.
    hi, lo = two_mul(quotient, INV_PI_HI)
    lo = muladd(quotient, INV_PI_LO, lo)
    scaled_angle = hi + muladd(residual*reciprocal, INV_PI_HI, lo)
    return ldexp(scaled_angle, small_exponent - large_exponent)
end

"""
    atanpi_kernel(y::Float64, x::Float64)

Compute `atan(y, x)/π` for finite, nonzero inputs.
"""
@inline function atanpi_kernel(y::Float64, x::Float64)
    # Reduce to the first octant using one division, with argument small/large
    # or (small - large)/(small + large) in [-9/23, 7/16].
    absy, absx = abs(y), abs(x)
    swapped = absy > absx
    original_small, original_large = minmax(absy, absx)
    small, large = atan2_scale(original_small, original_large)
    if small < ATAN2_REDUCTION_THRESHOLD*large
        # Below 2^-60, the angle correction cannot affect nonzero quadrant offsets.
        # Zero-offset angles still need compensation for the quotient and 1/pi factor.
        if atan2_small_ratio(original_small, original_large)
            angle = swapped ? 0.5 : signbit(x) ? 1.0 :
                    atanpi_small_ratio(original_small, original_large)
            return copysign(angle, y)
        end
        reciprocal = 1.0/large
        ratio = small*reciprocal
        angle = if ratio < ATAN2_TINY_RATIO
            # Scaling may underflow small, so normalize the original operands.
            atanpi_small_ratio(original_small, original_large)
        else
            quotient_correction = atan2_quotient_correction(ratio, reciprocal, small, large)
            poly_p, poly_q = atan_pq(ratio)
            # Carry the quotient's angle correction into the inverse-pi product's low word.
            hi, lo = two_mul(ratio, INV_PI_HI)
            lo = muladd(-hi, poly_p + poly_q, muladd(ratio, INV_PI_LO, lo))
            hi + muladd(quotient_correction, INV_PI_HI, lo)
        end
        index = 2Int(swapped) + Int(signbit(x)) + 1
        @assume_effects :nothrow begin
            offset = (0.0, 1.0, 0.5, 0.5)[index]
            orientation = (1.0, -1.0, -1.0, 1.0)[index]
        end
        result = offset + flipsign(angle, orientation)
        return copysign(result, y)
    end
    ratio = atan2_diagonal(small, large)
    # Reconstruct diagonal cases around exact offsets of 1/4 or 3/4.
    offset = ifelse(signbit(x), 0.75, 0.25)
    ratio = flipsign(ratio, ifelse(xor(swapped, signbit(x)), -1.0, 1.0))
    poly_p, poly_q = atan_pq(ratio)
    # Carry the polynomial correction in the low word of the product by 1/pi.
    hi, lo = two_mul(ratio, INV_PI_HI)
    lo = muladd(-hi, poly_p + poly_q, muladd(ratio, INV_PI_LO, lo))
    result, result_lo = fast_two_sum(offset, hi)
    # |offset| >= |hi| ensures an exact low word. Combine it with the product
    # correction before the final rounding.
    return copysign(result + (result_lo + lo), y)
end

for f in (:asinpi, :acospi, :atanpi)
    @eval $f(x::Union{Float16,Float32}) = oftype(x, $f(Float64(x)))
end
asinpi(x::AbstractFloat) = asin(x)/oftype(x, pi)
acospi(x::AbstractFloat) = acos(x)/oftype(x, pi)
atanpi(x::AbstractFloat) = atan(x)/oftype(x, pi)
atanpi(y::Real, x::Real) = atanpi(promote(float(y), float(x))...)
atanpi(::T, ::T) where {T<:AbstractFloat} = Base.no_op_err("atanpi", T)

"""
    sinpi(x::T) where T -> float(T)

Compute ``\\sin(\\pi x)`` more accurately than `sin(pi*x)`, especially for large `x`.

Throw a [`DomainError`](@ref) if `isinf(x)`, return a `T(NaN)` if `isnan(x)`.

See also [`sind`](@ref), [`cospi`](@ref), [`sincospi`](@ref).
"""
sinpi(x::Number)

"""
    cospi(x::T) where T -> float(T)

Compute ``\\cos(\\pi x)`` more accurately than `cos(pi*x)`, especially for large `x`.

Throw a [`DomainError`](@ref) if `isinf(x)`, return a `T(NaN)` if `isnan(x)`.

See also [`cispi`](@ref), [`sincosd`](@ref), [`sinpi`](@ref).
"""
cospi(x::Number)

"""
    sincospi(x::T) where T -> Tuple{float(T),float(T)}

Simultaneously compute [`sinpi(x)`](@ref) and [`cospi(x)`](@ref) (the sine and cosine of `π*x`,
where `x` is in radians), returning a tuple `(sine, cosine)`.

Throw a [`DomainError`](@ref) if `isinf(x)`, return a `(T(NaN), T(NaN))` tuple if `isnan(x)`.

!!! compat "Julia 1.6"
    This function requires Julia 1.6 or later.

See also [`cispi`](@ref), [`sincosd`](@ref), [`sinpi`](@ref).
"""
sincospi(x::Number)

"""
    tanpi(x::T) where T -> float(T)

Compute ``\\tan(\\pi x)`` more accurately than `tan(pi*x)`, especially for large `x`.

Throw a [`DomainError`](@ref) if `isinf(x)`, return a `T(NaN)` if `isnan(x)`.

!!! compat "Julia 1.10"
    This function requires at least Julia 1.10.

See also [`tand`](@ref), [`sinpi`](@ref), [`cospi`](@ref), [`sincospi`](@ref).
"""
tanpi(x::Number)

sinpi(x::Integer) = x >= 0 ? zero(float(x)) : -zero(float(x))
cospi(x::Integer) = isodd(x) ? -one(float(x)) : one(float(x))
tanpi(x::Integer) = x >= 0 ? (isodd(x) ? -zero(float(x)) : zero(float(x))) :
                             (isodd(x) ? zero(float(x)) : -zero(float(x)))
sincospi(x::Integer) = (sinpi(x), cospi(x))
sinpi(x::AbstractFloat) = sin(pi*x)
cospi(x::AbstractFloat) = cos(pi*x)
sincospi(x::AbstractFloat) = sincos(pi*x)
tanpi(x::AbstractFloat) = tan(pi*x)

function tanpi(z::Complex)
    zr, zi = reim(z)
    iszero(zi) && return Complex(tanpi(zr))
    sr, cr = sincospi(zr)
    ti = tanh(zi * pi)
    cz = Complex(cr, ti * sr)
    Complex(sr, ti * cr) * cz / abs2(cz)
end

function sinpi(z::Complex{T}) where T
    F = float(T)
    zr, zi = reim(z)
    if isinteger(zr)
        # zr = ...,-2,-1,0,1,2,...
        # sin(pi*zr) == ±0
        # cos(pi*zr) == ±1
        # cosh(pi*zi) > 0
        s = copysign(zero(F),zr)
        c_pos = isa(zr,Integer) ? iseven(zr) : isinteger(zr/2)
        sh = sinh(pi*zi)
        Complex(s, c_pos ? sh : -sh)
    elseif isinteger(2*zr)
        # zr = ...,-1.5,-0.5,0.5,1.5,2.5,...
        # sin(pi*zr) == ±1
        # cos(pi*zr) == +0
        # sign(sinh(pi*zi)) == sign(zi)
        s_pos = isinteger((2*zr-1)/4)
        ch = cosh(pi*zi)
        Complex(s_pos ? ch : -ch, isnan(zi) ? zero(F) : copysign(zero(F),zi))
    elseif !isfinite(zr)
        if zi == 0 || isinf(zi)
            Complex(F(NaN), F(zi))
        else
            Complex(F(NaN), F(NaN))
        end
    else
        pizi = pi*zi
        sipi, copi = sincospi(zr)
        Complex(sipi*cosh(pizi), copi*sinh(pizi))
    end
end

function cospi(z::Complex{T}) where T
    F = float(T)
    zr, zi = reim(z)
    if isinteger(zr)
        # zr = ...,-2,-1,0,1,2,...
        # sin(pi*zr) == ±0
        # cos(pi*zr) == ±1
        # sign(sinh(pi*zi)) == sign(zi)
        # cosh(pi*zi) > 0
        s = copysign(zero(F),zr)
        c_pos = isa(zr,Integer) ? iseven(zr) : isinteger(zr/2)
        ch = cosh(pi*zi)
        Complex(c_pos ? ch : -ch, isnan(zi) ? s : -flipsign(s,zi))
    elseif isinteger(2*zr)
        # zr = ...,-1.5,-0.5,0.5,1.5,2.5,...
        # sin(pi*zr) == ±1
        # cos(pi*zr) == +0
        # sign(sinh(pi*zi)) == sign(zi)
        s_pos = isinteger((2*zr-1)/4)
        sh = sinh(pi*zi)
        Complex(zero(F), s_pos ? -sh : sh)
    elseif !isfinite(zr)
        if zi == 0
            Complex(F(NaN), isnan(zr) ? zero(F) : -flipsign(F(zi),zr))
        elseif isinf(zi)
            Complex(F(Inf), F(NaN))
        else
            Complex(F(NaN), F(NaN))
        end
    else
        pizi = pi*zi
        sipi, copi = sincospi(zr)
        Complex(copi*cosh(pizi), -sipi*sinh(pizi))
    end
end

function sincospi(z::Complex{T}) where T
    F = float(T)
    zr, zi = reim(z)
    if isinteger(zr)
        # zr = ...,-2,-1,0,1,2,...
        # sin(pi*zr) == ±0
        # cos(pi*zr) == ±1
        # cosh(pi*zi) > 0
        s = copysign(zero(F),zr)
        c_pos = isa(zr,Integer) ? iseven(zr) : isinteger(zr/2)
        pizi = pi*zi
        sh, ch = sinh(pizi), cosh(pizi)
        (
            Complex(s, c_pos ? sh : -sh),
            Complex(c_pos ? ch : -ch, isnan(zi) ? s : -flipsign(s,zi)),
        )
    elseif isinteger(2*zr)
        # zr = ...,-1.5,-0.5,0.5,1.5,2.5,...
        # sin(pi*zr) == ±1
        # cos(pi*zr) == +0
        # sign(sinh(pi*zi)) == sign(zi)
        s_pos = isinteger((2*zr-1)/4)
        pizi = pi*zi
        sh, ch = sinh(pizi), cosh(pizi)
        (
            Complex(s_pos ? ch : -ch, isnan(zi) ? zero(F) : copysign(zero(F),zi)),
            Complex(zero(F), s_pos ? -sh : sh),
        )
    elseif !isfinite(zr)
        if zi == 0
            Complex(F(NaN), F(zi)), Complex(F(NaN), isnan(zr) ? zero(F) : -flipsign(F(zi),zr))
        elseif isinf(zi)
            Complex(F(NaN), F(zi)), Complex(F(Inf), F(NaN))
        else
            Complex(F(NaN), F(NaN)), Complex(F(NaN), F(NaN))
        end
    else
        pizi = pi*zi
        sipi, copi = sincospi(zr)
        sihpi, cohpi = sinh(pizi), cosh(pizi)
        (
            Complex(sipi*cohpi, copi*sihpi),
            Complex(copi*cohpi, -sipi*sihpi),
        )
    end
end

"""
    fastabs(x::Number)

Faster `abs`-like function for rough magnitude comparisons.
`fastabs` is equivalent to `abs(x)` for most `x`,
but for complex `x` it computes `abs(real(x))+abs(imag(x))` rather
than requiring `hypot`.
"""
fastabs(x::Number) = abs(x)
fastabs(z::Complex) = abs(real(z)) + abs(imag(z))

# sinc and cosc are zero if the real part is Inf and imag is finite
isinf_real(x::Real) = isinf(x)
isinf_real(x::Complex) = isinf(real(x)) && isfinite(imag(x))
isinf_real(x::Number) = false

"""
    sinc(x::T) where {T <: Number} -> float(T)

Compute normalized sinc function ``\\operatorname{sinc}(x) = \\sin(\\pi x) / (\\pi x)`` if ``x \\neq 0``, and ``1`` if ``x = 0``.

Return a `T(NaN)` if `isnan(x)`.

See also [`cosc`](@ref), its derivative.
"""
sinc(x::Number) = _sinc(float(x))
sinc(x::Integer) = iszero(x) ? one(x) : zero(x)
_sinc(x::Number) = iszero(x) ? one(x) : isinf_real(x) ? zero(x) : sinpi(x)/(pi*x)
_sinc_threshold(::Type{Float64}) = 0.001
_sinc_threshold(::Type{Float32}) = 0.05f0
@inline _sinc(x::Union{T,Complex{T}}) where {T<:Union{Float32,Float64}} =
    fastabs(x) < _sinc_threshold(T) ? evalpoly(x^2, (T(1), -T(pi)^2/6, T(pi)^4/120)) : isinf_real(x) ? zero(x) : sinpi(x)/(pi*x)
_sinc(x::Float16) = Float16(_sinc(Float32(x)))
_sinc(x::ComplexF16) = ComplexF16(_sinc(ComplexF32(x)))

"""
    cosc(x::T) where {T <: Number} -> float(T)

Compute ``\\cos(\\pi x) / x - \\sin(\\pi x) / (\\pi x^2)`` if ``x \\neq 0``, and ``0`` if
``x = 0``. This is the derivative of `sinc(x)`.

Return a `T(NaN)` if `isnan(x)`.

See also [`sinc`](@ref).
"""
cosc(x::Number) = _cosc(float(x))
function _cosc_generic(x)
    pi_x = pi * x
    (pi_x*cospi(x)-sinpi(x))/(pi_x*x)
end
function _cosc(x::Number)
    # naive cosc formula is susceptible to catastrophic
    # cancellation error near x=0, so we use the Taylor series
    # for small enough |x|.
    if fastabs(x) < 0.5
        # generic Taylor series: π ∑ (-1)^n (πx)^{2n-1}/a(n) where
        # a(n) = (1+2n)*(2n-1)! (= OEIS A174549)
        s = (term = -(π*x))/3
        iszero(s) && return s  # preserve floating-point signed zero
        π²x² = term^2
        ε = eps(fastabs(term)) # error threshold to stop sum
        n = 1
        while true
            n += 1
            term *= π²x²/((1-2n)*(2n-2))
            s += (δs = term/(1+2n))
            fastabs(δs) ≤ ε && break
        end
        return π*s
    else
        return isinf_real(x) ? zero(x) : _cosc_generic(x)
    end
end

#=

## `cosc(x)` for `x` around the first zero, at `x = 0`

`Float32`:

```sollya
prec = 500!;
accurate = ((pi * x) * cos(pi * x) - sin(pi * x)) / (pi * x * x);
b1 = 0.27001953125;
b2 = 0.449951171875;
domain_0 = [-b1/2, b1];
domain_1 = [b1, b2];
machinePrecision = 24;
freeMonomials = [|1, 3, 5, 7|];
freeMonomialPrecisions = [|machinePrecision, machinePrecision, machinePrecision, machinePrecision|];
polynomial_0 = fpminimax(accurate, freeMonomials, freeMonomialPrecisions, domain_0);
polynomial_1 = fpminimax(accurate, freeMonomials, freeMonomialPrecisions, domain_1);
polynomial_0;
polynomial_1;
```

`Float64`:

```sollya
prec = 500!;
accurate = ((pi * x) * cos(pi * x) - sin(pi * x)) / (pi * x * x);
b1 = 0.1700439453125;
b2 = 0.27001953125;
b3 = 0.340087890625;
b4 = 0.39990234375;
domain_0 = [-b1/2, b1];
domain_1 = [b1, b2];
domain_2 = [b2, b3];
domain_3 = [b3, b4];
machinePrecision = 53;
freeMonomials = [|1, 3, 5, 7, 9, 11|];
freeMonomialPrecisions = [|machinePrecision, machinePrecision, machinePrecision, machinePrecision, machinePrecision, machinePrecision|];
polynomial_0 = fpminimax(accurate, freeMonomials, freeMonomialPrecisions, domain_0);
polynomial_1 = fpminimax(accurate, freeMonomials, freeMonomialPrecisions, domain_1);
polynomial_2 = fpminimax(accurate, freeMonomials, freeMonomialPrecisions, domain_2);
polynomial_3 = fpminimax(accurate, freeMonomials, freeMonomialPrecisions, domain_3);
polynomial_0;
polynomial_1;
polynomial_2;
polynomial_3;
```

=#

function _cos_cardinal_eval(x::AbstractFloat, polynomials_close_to_origin::NTuple)
    function choose_poly(a::AbstractFloat, polynomials_close_to_origin::NTuple{2})
        ((b1, p0), (_, p1)) = polynomials_close_to_origin
        if a ≤ b1
            p0
        else
            p1
        end
    end
    function choose_poly(a::AbstractFloat, polynomials_close_to_origin::NTuple{4})
        ((b1, p0), (b2, p1), (b3, p2), (_, p3)) = polynomials_close_to_origin
        if a ≤ b2  # hardcoded binary search
            if a ≤ b1
                p0
            else
                p1
            end
        else
            if a ≤ b3
                p2
            else
                p3
            end
        end
    end
    a = abs(x)
    if (polynomials_close_to_origin !== ()) && (a ≤ polynomials_close_to_origin[end][1])
        x * evalpoly(x * x, choose_poly(a, polynomials_close_to_origin))
    elseif isinf(x)
        typeof(x)(0)
    else
        _cosc_generic(x)
    end
end

const _cosc_f32 = let b = Float32 ∘ Float16
    (
        (b(0.27), (-3.289868f0, 3.246966f0, -1.1443111f0, 0.20542027f0)),
        (b(0.45), (-3.2898617f0, 3.2467577f0, -1.1420113f0, 0.1965574f0)),
    )
end

const _cosc_f64 = let b = Float64 ∘ Float16
    (
        (b(0.17), (-3.289868133696453, 3.2469697011333203, -1.1445109446992934, 0.20918277797812262, -0.023460519561502552, 0.001772485141534688)),
        (b(0.27), (-3.289868133695205, 3.246969700970421, -1.1445109360543062, 0.20918254132488637, -0.023457115021035743, 0.0017515112964895303)),
        (b(0.34), (-3.289868133634355, 3.246969697075094, -1.1445108347839286, 0.209181201609773, -0.023448079433318045, 0.001726628430505518)),
        (b(0.4),  (-3.289868133074254, 3.2469696736659346, -1.1445104406286049, 0.20917785794416457, -0.02343378376047161, 0.0017019796223768677)),
    )
end

function _cosc(x::Union{Float32, Float64})
    if x isa Float32
        pols = _cosc_f32
    else
        pols = _cosc_f64
    end
    _cos_cardinal_eval(x, pols)
end

# hard-code Float64/Float32 Taylor series, with coefficients
#  Float64.([(-1)^n*big(pi)^(2n)/((2n+1)*factorial(2n-1)) for n = 1:6])
_cosc(x::ComplexF64) =
    fastabs(x) < 0.14 ? x*evalpoly(x^2, (-3.289868133696453, 3.2469697011334144, -1.1445109447325053, 0.2091827825412384, -0.023460810354558236, 0.001781145516372852)) :
    isinf_real(x) ? zero(x) : _cosc_generic(x)
_cosc(x::ComplexF32) =
    fastabs(x) < 0.26f0 ? x*evalpoly(x^2, (-3.289868f0, 3.2469697f0, -1.144511f0, 0.20918278f0)) :
    isinf_real(x) ? zero(x) : _cosc_generic(x)
_cosc(x::Float16) = Float16(_cosc(Float32(x)))
_cosc(x::ComplexF16) = ComplexF16(_cosc(ComplexF32(x)))

for (finv, f, finvh, fh, finvd, fd, fn) in ((:sec, :cos, :sech, :cosh, :secd, :cosd, "secant"),
                                            (:csc, :sin, :csch, :sinh, :cscd, :sind, "cosecant"),
                                            (:cot, :tan, :coth, :tanh, :cotd, :tand, "cotangent"))
    name = string(finv)
    hname = string(finvh)
    dname = string(finvd)
    @eval begin
        @doc """
            $($name)(x::T) where {T <: Number} -> float(T)

        Compute the $($fn) of `x`, where `x` is in radians.

        Throw a [`DomainError`](@ref) if `isinf(x)`, return a `T(NaN)` if `isnan(x)`.
        """ ($finv)(z::Number) = inv(($f)(z))
        @doc """
            $($hname)(x::T) where {T <: Number} -> float(T)

        Compute the hyperbolic $($fn) of `x`.

        Return a `T(NaN)` if `isnan(x)`.
        """ ($finvh)(z::Number) = inv(($fh)(z))
        @doc """
            $($dname)(x::T) where {T <: Number} -> float(T)

        Compute the $($fn) of `x`, where `x` is in degrees.

        Throw a [`DomainError`](@ref) if `isinf(x)`, return a `T(NaN)` if `isnan(x)`.
        """ ($finvd)(z::Number) = inv(($fd)(z))
    end
end

for (tfa, tfainv, hfa, hfainv, fn) in ((:asec, :acos, :asech, :acosh, "secant"),
                                       (:acsc, :asin, :acsch, :asinh, "cosecant"),
                                       (:acot, :atan, :acoth, :atanh, "cotangent"))
    tname = string(tfa)
    hname = string(hfa)
    @eval begin
        @doc """
            $($tname)(x::T) where {T <: Number} -> float(T)

        Compute the inverse $($fn) of `x`, where the output is in radians.
        """ ($tfa)(y::Number) = ($tfainv)(inv(y))
        @doc """
            $($hname)(x::T) where {T <: Number} -> float(T)

        Compute the inverse hyperbolic $($fn) of `x`.
        """ ($hfa)(y::Number) = ($hfainv)(inv(y))
    end
end


function sind(x::Real)
    if isinf(x)
        return throw_finite_domainerror(:sind, x)
    elseif isnan(x)
        return x
    end

    rx = copysign(float(rem(x,360)),x)
    rx isa IEEEFloat && return sind(rx)
    arx = abs(rx)

    if rx == zero(rx)
        return rx
    elseif arx < oftype(rx,45)
        return sin(deg2rad(rx))
    elseif arx <= oftype(rx,135)
        y = deg2rad(oftype(rx,90) - arx)
        return copysign(cos(y),rx)
    elseif arx == oftype(rx,180)
        return copysign(zero(rx),rx)
    elseif arx < oftype(rx,225)
        y = deg2rad((oftype(rx,180) - arx)*sign(rx))
        return sin(y)
    elseif arx <= oftype(rx,315)
        y = deg2rad(oftype(rx,270) - arx)
        return -copysign(cos(y),rx)
    else
        y = deg2rad(rx - copysign(oftype(rx,360),rx))
        return sin(y)
    end
end

function cosd(x::Real)
    if isinf(x)
        return throw_finite_domainerror(:cosd, x)
    elseif isnan(x)
        return x
    end

    rx = abs(float(rem(x,360)))
    rx isa IEEEFloat && return cosd(rx)

    if rx <= oftype(rx,45)
        return cos(deg2rad(rx))
    elseif rx < oftype(rx,135)
        y = deg2rad(oftype(rx,90) - rx)
        return sin(y)
    elseif rx <= oftype(rx,225)
        y = deg2rad(oftype(rx,180) - rx)
        return -cos(y)
    elseif rx < oftype(rx,315)
        y = deg2rad(rx - oftype(rx,270))
        return sin(y)
    else
        y = deg2rad(oftype(rx,360) - rx)
        return cos(y)
    end
end

tand(x::Real) = sind(x) / cosd(x)

"""
    sincosd(x::T) where T -> Tuple{float(T),float(T)}

Simultaneously compute the sine and cosine of `x`, where `x` is in degrees, returning
a tuple `(sine, cosine)`.

Throw a [`DomainError`](@ref) if `isinf(x)`, return a `(T(NaN), T(NaN))` tuple if `isnan(x)`.

!!! compat "Julia 1.3"
    This function requires at least Julia 1.3.
"""
sincosd(x) = (sind(x), cosd(x))

sincosd(::Missing) = (missing, missing)

for (fd, f, fn) in ((:sind, :sin, "sine"), (:cosd, :cos, "cosine"), (:tand, :tan, "tangent"))
    for (fu, un) in ((:deg2rad, "degrees"),)
        name = string(fd)
        @eval begin
            @doc """
                $($name)(x::T) where T -> float(T)

            Compute $($fn) of `x`, where `x` is in $($un).
            If `x` is a matrix, `x` needs to be a square matrix.

            Throw a [`DomainError`](@ref) if `isinf(x)`, return a `T(NaN)` if `isnan(x)`.

            !!! compat "Julia 1.7"
                Matrix arguments require Julia 1.7 or later.
            """ ($fd)(x) = ($f)(($fu).(x))
        end
    end
end

for (fd, f, fn) in ((:asind, :asin, "sine"), (:acosd, :acos, "cosine"),
                    (:asecd, :asec, "secant"), (:acscd, :acsc, "cosecant"), (:acotd, :acot, "cotangent"))

    for (fu, un) in ((:rad2deg, "degrees"),)
        name = string(fd)
        @eval begin
            @doc """
                $($name)(x)

            Compute the inverse $($fn) of `x`, where the output is in $($un).
            If `x` is a matrix, `x` needs to be a square matrix.

            !!! compat "Julia 1.7"
                Matrix arguments require Julia 1.7 or later.
            """ ($fd)(x) = ($fu).(($f)(x))
        end
    end
end

"""
    atand(y::T) where T -> float(T)
    atand(y::T, x::S) where {T,S} -> promote_type(T,S)
    atand(y::AbstractMatrix{T}) where T -> AbstractMatrix{Complex{float(T)}}

Compute the inverse tangent of `y` or `y/x`, respectively, where the output is in degrees.

Return a `NaN` if `isnan(y)` or `isnan(x)`. The returned `NaN` is either a `T` in the single
argument version, or a `promote_type(T,S)` in the two argument version.

!!! compat "Julia 1.7"
    The one-argument method supports square matrix arguments as of Julia 1.7.
"""
atand(y)    = rad2deg.(atan(y))
atand(y, x) = rad2deg.(atan(y,x))

# Float16 has too little precision for the degree conversions, so compute in Float32
for f in (:asind, :acosd, :asecd, :acscd, :acotd, :atand)
    @eval $f(x::Float16) = Float16($f(Float32(x)))
end
atand(y::Float16, x::Float16) = Float16(atand(Float32(y), Float32(x)))
