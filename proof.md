# Consecutive binomial Eulerian polynomials interlace

**Status.** This note was produced with an AI assistant (Claude) and has **not** been peer reviewed.
Every step was sanity-checked by exact rational computation (see `scripts/`), but a computation is
not a referee. Please treat the argument as a proposed proof and report errors.

## 1. Statement

For a permutation σ ∈ S_n let

- exc(σ) = #{i : σ(i) > i} (excedances),
- aexc(σ) = #{i : σ(i) < i} (anti-excedances),
- fix(σ) = #{i : σ(i) = i} (fixed points).

The *binomial Eulerian polynomial* (Postnikov–Reiner–Williams; Shareshian–Wachs) is

    Ã_n(t) = Σ_{σ ∈ S_n} (1+t)^{fix(σ)} t^{exc(σ)},        Ã_0 = 1.

So Ã_1 = 1+t, Ã_2 = 1+3t+t², Ã_3 = 1+7t+7t²+t³, Ã_4 = 1+15t+33t²+15t³+t⁴.
Haglund and Zhang (2019) proved that Ã_n has only real zeros. Whether Ã_n interlaces Ã_{n+1}
was listed as open on P. Alexandersson's page of open problems on real-rooted polynomials
(accessed 2026-11-30).

**Correction (2026-12-02).** The result is not new. Strict interlacing of consecutive binomial
Eulerian polynomials had already been proved and formalized in Lean in the RealRooted repository
on 2026-10-13 (pull request 1685, https://github.com/PerAlexandersson/RealRooted/pull/1685,
theorem `HaglundZhang.binomialEulerianPolynomial_strictInterl_succ`). The present note is a later,
independent proof by a different method; priority belongs to that work.

For real-rooted polynomials f, g with positive leading coefficients and zeros
α_1 ≥ α_2 ≥ … (of f), β_1 ≥ β_2 ≥ … (of g), write **f ≪ g** if deg g − deg f ∈ {0, 1} and

    β_1 ≥ α_1 ≥ β_2 ≥ α_2 ≥ ⋯ .

**Theorem.** For every n ≥ 0, Ã_n ≪ Ã_{n+1}. That is, Ã_n and Ã_{n+1} have only real zeros
and the zeros of Ã_n interlace those of Ã_{n+1}.

(Interlacing here is in the usual weak sense. Strict interlacing with simple zeros was verified by
exact computation for all n ≤ 60, see `scripts/verify_interlacing.py`, but is not proved below.)

## 2. A three-variable refinement and a shift variable

Let

    H_n(α, β, γ) = Σ_{σ ∈ S_n} α^{exc(σ)} β^{aexc(σ)} γ^{fix(σ)},

a homogeneous polynomial of degree n, so that Ã_n(t) = H_n(t, 1, 1+t).

**Lemma 1 (insertion).** H_{n+1} = γ·H_n + αβ·(∂_α + ∂_β + ∂_γ) H_n.

*Proof.* Let σ ∈ S_{n+1}. If σ(n+1) = n+1, deleting n+1 gives σ' ∈ S_n and the weight of σ is γ
times the weight of σ'. Otherwise let i = σ^{-1}(n+1) and define σ' ∈ S_n by σ'(i) = σ(n+1),
σ'(j) = σ(j) for j ≠ i. The map σ ↦ (σ', i) is a bijection onto S_n × [n]. In σ, the element i
is an excedance (weight α) and n+1 is an anti-excedance (weight β); every j ≠ i has the same
status in σ and σ'. Hence weight(σ) = αβ · weight(σ') / (factor contributed by i in σ').
Summing over i ∈ [n] removes each of the n factors of the monomial weight(σ') once, which is
exactly (∂_α + ∂_β + ∂_γ) applied to that monomial. ∎

Now let a, b, s be indeterminates and define

    G_n(s) = H_n(a+s, b+s, a+b+s) = Σ_{k=0}^{n} c_{n,k}(a,b) s^k.

Expanding each factor shows that c_{n,k}(a,b) is a homogeneous polynomial of degree n−k in (a,b)
with nonnegative integer coefficients, that c_{n,n} = n!, and that

    c_{n,0}(a,b) = H_n(a, b, a+b),      in particular  c_{n,0}(t,1) = Ã_n(t).

By the chain rule, dG_n/ds is (∂_α+∂_β+∂_γ)H_n evaluated at (a+s, b+s, a+b+s). Lemma 1 therefore gives

    G_{n+1}(s) = (a+b+s)·G_n(s) + (a+s)(b+s)·G_n'(s).                                   (1)

Comparing coefficients of s^k:

    c_{n+1,k} = (k+1)·[ ab·c_{n,k+1} + (a+b)·c_{n,k} ] + k·c_{n,k−1}.                    (2)

For k = 0 and (a,b) = (t,1) this reads

    Ã_{n+1}(t) = (1+t)·Ã_n(t) + t·S_n(t),      where  S_n(t) := c_{n,1}(t,1).              (3)

## 3. The polynomials P_n

Define

    P_n(a,b; w) = Σ_{k=0}^{n} c_{n,k}(a,b) · w^k / k!.

Then P_n is homogeneous of degree n in (a,b,w), has nonnegative coefficients, and is monic in w
(because c_{n,n} = n!). Note P_n(a,b;0) = c_{n,0} and ∂_w P_n(a,b;0) = c_{n,1}.

**Lemma 2.** P_0 = 1 and P_{n+1} = T P_n, where T = T_{a,b} is the differential operator in w

    T f = ab·(w f')' + (a+b)·(w f)' + w f
        = (1 + a∂)[ w·(1 + b∂) f ] + b f
        = (1 + b∂)[ w·(1 + a∂) f ] + a f           (∂ = d/dw).

*Proof.* Write P_n = Σ p_k w^k with p_k = c_{n,k}/k!. The coefficient of w^k in (w f')' is
(k+1)² p_{k+1}, in (w f)' it is (k+1) p_k, and in w f it is p_{k−1}. Multiplying (2) by 1/k! gives
exactly c_{n+1,k}/k! = ab (k+1)² p_{k+1} + (a+b)(k+1) p_k + p_{k−1}. The two factored forms are
verified by expanding: (1+a∂)[w(f + b f')] + b f = w f + (a+b) f + (a+b) w f' + ab f' + ab w f''. ∎

## 4. Two elementary lemmas on T

Throughout, "real-rooted" allows multiple zeros. Limits of real-rooted polynomials of bounded
degree are real-rooted (or zero), so it suffices to prove each lemma for generic data.

**Lemma A.** Let a, b ≥ 0 and let f be a monic real polynomial all of whose zeros are real and ≤ 0.
Then T f is real-rooted.

*Proof.* By continuity assume a, b > 0 and that f has simple zeros 0 > ρ_1 > ⋯ > ρ_n (the case n = 0
is trivial: T1 = w + a + b).

Let h = f + b f'. Since h(ρ_i) = b f'(ρ_i) has sign (−1)^{i−1} and h is monic of degree n, h has
zeros σ_1 > ⋯ > σ_n with ρ_i > σ_i > ρ_{i+1} for i < n and σ_n < ρ_n. In particular σ_1 < 0.

Let g = w h, with zeros 0 > σ_1 > ⋯ > σ_n, and let G = g + a g'. The same argument applied to g
shows that G has zeros Γ_0 > Γ_1 > ⋯ > Γ_n with 0 > Γ_0 > σ_1 > Γ_1 > σ_2 > ⋯ > σ_n > Γ_n.

By Lemma 2, T f = G + b f. For each j, exactly j zeros of G lie above σ_j and exactly j zeros of f
lie above σ_j, so G(σ_j) and f(σ_j) both have sign (−1)^j. Hence (T f)(σ_j) has sign (−1)^j for
j = 1, …, n. Since T f is monic of degree n+1, it is positive near +∞ and has sign (−1)^{n+1}
near −∞. So T f changes sign on each of the n+1 intervals
(σ_1, ∞), (σ_2, σ_1), …, (σ_n, σ_{n−1}), (−∞, σ_n), and therefore has n+1 real zeros. ∎

**Lemma B.** Let a, b be real with ab < 0 and let f be a monic real-rooted polynomial.
Then T f is real-rooted.

*Proof.* T is symmetric in (a,b), so assume a > 0 > b. The case n = deg f = 0 is trivial. By
continuity assume f has simple zeros ρ_1 > ⋯ > ρ_n, and that 0 is not a zero of f, of
h_a := f + a f', or of h_b := f + b f'. (These are non-trivial polynomial conditions on
(ρ_1, …, ρ_n), so such f are dense among monic real-rooted polynomials of degree n, and T f is
always monic of degree n+1 and depends continuously on f.)

As in Lemma A, h_a has zeros σ_1 > ⋯ > σ_n with σ_i ∈ (ρ_{i+1}, ρ_i) for i < n and σ_n < ρ_n.
Because b < 0, h_b has zeros τ_1 > ⋯ > τ_n with τ_1 > ρ_1 and τ_i ∈ (ρ_i, ρ_{i−1}) for i ≥ 2.
On each interval (ρ_{i+1}, ρ_i) the function f'/f decreases from +∞ to −∞, and
(f'/f)(τ_{i+1}) = −1/b > 0 > −1/a = (f'/f)(σ_i). Hence

    τ_1 > ρ_1 > σ_1 > τ_2 > ρ_2 > σ_2 > ⋯ > τ_n > ρ_n > σ_n.                            (4)

*Sign of T f at positive σ_j.* By Lemma 2, T f = (1+b∂)(w h_a) + a f, so
(T f)(σ_j) = b σ_j h_a'(σ_j) + a f(σ_j). Here h_a'(σ_j) has sign (−1)^{j−1}, so for σ_j > 0 the
first term has sign (−1)^j (as b < 0); and f(σ_j) has sign (−1)^j because ρ_1, …, ρ_j are the
zeros of f above σ_j. Thus sign (T f)(σ_j) = (−1)^j whenever σ_j > 0.

*Sign of T f at negative τ_j.* By Lemma 2, T f = (1+a∂)(w h_b) + b f, so
(T f)(τ_j) = a τ_j h_b'(τ_j) + b f(τ_j). Here h_b'(τ_j) has sign (−1)^{j−1}, so for τ_j < 0 the
first term has sign (−1)^j; and f(τ_j) has sign (−1)^{j−1} (the zeros of f above τ_j are
ρ_1, …, ρ_{j−1}), so b f(τ_j) has sign (−1)^j. Thus sign (T f)(τ_j) = (−1)^j whenever τ_j < 0.

*Counting.* Put σ_0 = +∞ and τ_{n+1} = −∞; the signs of T f there are (−1)^0 and (−1)^{n+1},
consistent with the two rules above. Let p = #{j ≥ 1 : σ_j > 0} and let q be the least index
j ∈ {1, …, n+1} with τ_j < 0. By (4), τ_p > σ_p > 0 if p ≥ 1, so q ≥ p+1 (trivially so if
p = 0). If p+2 ≤ n then τ_{p+2} < σ_{p+1} < 0, so q ≤ p+2; if p+2 ≥ n+1 then q ≤ n+1 ≤ p+2
anyway (and p = n forces q = n+1 = p+1). So p+1 ≤ q ≤ p+2 in all cases.

The sign changes along σ_0 > σ_1 > ⋯ > σ_p give p zeros of T f in (σ_p, ∞), and the sign changes
along τ_q > ⋯ > τ_{n+1} give n+1−q zeros in (−∞, τ_q).

- If q = p+1: T f has sign (−1)^p at σ_p and (−1)^{p+1} at τ_{p+1} < σ_p, giving one more zero.
  Total: p + (n−p) + 1 = n+1.
- If q = p+2: then τ_{p+1} > 0 > σ_{p+1}, and ρ_{p+1} lies between them. We claim (T f)(0) has sign
  (−1)^{p+1}. Indeed (T f)(0) = (a+b) f(0) + ab f'(0) = a·h_b(0) + b·f(0) = b·h_a(0) + a·f(0).
  If ρ_{p+1} < 0: exactly p+1 zeros of h_b are positive, so a h_b(0) has sign (−1)^{p+1}; exactly p
  zeros of f are positive, so b f(0) has sign (−1)^{p+1}.
  If ρ_{p+1} > 0: exactly p zeros of h_a are positive, so b h_a(0) has sign (−1)^{p+1}; exactly p+1
  zeros of f are positive, so a f(0) has sign (−1)^{p+1}.
  Since T f has sign (−1)^p at both σ_p > 0 and τ_{p+2} < 0, there are zeros in (0, σ_p) and in
  (τ_{p+2}, 0). Total: p + (n−p−1) + 2 = n+1.

In both cases T f, of degree n+1, has n+1 real zeros. ∎

*Remark.* Lemma A really needs the zeros of f to be ≤ 0: for a = b = 1 and f = (w − 7/2)^5 the
polynomial T f has non-real zeros. This is why the next proposition splits into cases.

## 5. P_n is real-rooted in w for all real a, b

**Proposition 1.** For every n ≥ 0 and all real a, b, the polynomial w ↦ P_n(a,b;w) has only real
zeros. If a, b ≥ 0 these zeros are ≤ 0.

*Proof.* Induction on n; P_0 = 1. Fix real (a,b) and put f = P_n(a,b;·), monic and real-rooted by
induction, so that P_{n+1}(a,b;·) = T_{a,b} f by Lemma 2.

- a, b ≥ 0: the coefficients of f are ≥ 0 and f is monic, so f has no positive zeros. Lemma A applies.
- ab < 0: Lemma B applies.
- a, b ≤ 0: by homogeneity P_{n+1}(a,b;w) = (−1)^{n+1} P_{n+1}(−a,−b;−w), reducing to the first case.

The last sentence of the proposition holds because P_n(a,b;·) has nonnegative coefficients. ∎

## 6. From Proposition 1 to stability

A polynomial F(z_1,…,z_m) is *stable* if F ≠ 0 whenever Im z_j > 0 for all j. We use three
standard facts.

- **(Gårding 1959.)** Let F be a real homogeneous polynomial that is hyperbolic with respect to
  e (i.e. F(e) ≠ 0 and s ↦ F(x − s e) is real-rooted for every real x). Then
  Λ = {x : all zeros of s ↦ F(x − s e) are positive} is an open convex cone, and F is hyperbolic
  with respect to every e' ∈ Λ.
- **(Hurwitz.)** A limit of polynomials that are non-vanishing on a connected open set is
  non-vanishing there or identically zero.
- **(Hermite–Biehler / Obreschkoff; see Wagner's survey, §2.)** If f, g are real polynomials such
  that f + y·g is stable in (t, y), then f and g are real-rooted and g ≪ f.

**Proposition 2.** F(a,b,w) := P_n(a,b;w) is stable.

*Proof.* F is homogeneous of degree n with F(0,0,1) = 1, and by Proposition 1 it is hyperbolic with
respect to e = (0,0,1). Let x = (a,b,w) with a, b, w > 0. The zeros of s ↦ F(a,b,w−s) are
s = w − ρ where ρ ≤ 0 runs over the zeros of P_n(a,b;·) (Proposition 1), so they are positive;
hence the open positive orthant is contained in Λ. By Gårding's theorem, for every real x and every
y ∈ ℝ³ with positive entries, s ↦ F(x + s y) is real-rooted. If F(x + i y) = 0 for such x, y,
then s = i would be a zero of s ↦ F(x + s y), a contradiction. ∎

**Corollary 3.** S_n ≪ Ã_n, where S_n(t) = c_{n,1}(t,1) is as in (3) (for n ≥ 1).

*Proof.* Fix a, b in the open upper half-plane. Since F is stable and monic in w, all zeros ρ_k of
w ↦ F(a,b,w) satisfy Im ρ_k ≤ 0. For Im w > 0 we get Im(∂_w F / F) = Σ_k Im 1/(w − ρ_k) < 0
(the sum is non-empty since n ≥ 1), hence
F + y ∂_w F = F·(1 + y ∂_wF/F) ≠ 0 for Im y > 0, because 1 + yL = 0 would force L = −1/y, which has
positive imaginary part. So F + y ∂_w F is stable in (a, b, w, y). Now substitute b = 1 + iε and
w = iε with ε > 0: the resulting polynomials in (t, y) = (a, y) are non-vanishing on the product of
two open upper half-planes and converge locally uniformly as ε → 0⁺. By Hurwitz's theorem the limit

    c_{n,0}(t,1) + y·c_{n,1}(t,1) = Ã_n(t) + y·S_n(t)

is stable in (t, y), since it is not identically zero. Hermite–Biehler gives S_n ≪ Ã_n. ∎

## 7. Proof of the Theorem

The case n = 0 is trivial (Ã_0 = 1, Ã_1 = 1+t). Let n ≥ 1. By Corollary 3, Ã_n has real zeros
ρ_1 ≥ ⋯ ≥ ρ_n and S_n has real zeros σ_1 ≥ ⋯ ≥ σ_{n−1} with ρ_1 ≥ σ_1 ≥ ρ_2 ≥ ⋯ ≥ σ_{n−1} ≥ ρ_n.
Both polynomials have nonnegative coefficients and Ã_n(0) = 1, so all these zeros are ≤ 0 and
ρ_1 < 0. Consequently

    0 ≥ ρ_1 ≥ σ_1 ≥ ρ_2 ≥ ⋯ ≥ σ_{n−1} ≥ ρ_n,    i.e.    Ã_n ≪ t·S_n,

and trivially Ã_n ≪ (1+t)·Ã_n. For a fixed real-rooted f, the set of polynomials g with positive
leading coefficient and f ≪ g is a convex cone, also when the summands have different degrees
(deg f and deg f + 1) and the interlacing is weak; this is standard, see Wagner's survey, §2, or
Borcea–Brändén. By (3),

    Ã_{n+1} = (1+t)·Ã_n + t·S_n,

so Ã_n ≪ Ã_{n+1}. ∎

## 8. Remarks

1. The argument also reproves the Haglund–Zhang theorem that Ã_n is real-rooted.
2. More is true: Proposition 2 says that the homogeneous polynomial
   P_n(a,b;w) = Σ_k c_{n,k}(a,b) w^k/k! is stable. In particular c_{n,k+1}(t,1) ≪ c_{n,k}(t,1)
   for every k, and the two-variable polynomial H_n(a, b, a+b) = Σ_σ a^{exc} b^{aexc} (a+b)^{fix}
   is stable.
3. The key step is the substitution (α,β,γ) = (a+s, b+s, a+b+s): along this line the insertion
   recurrence becomes the first-order equation (1) in s, and after the Borel-type transform
   s^k ↦ w^k/k! the recurrence has nonnegative coefficients and is given by the operator T.
4. What is *not* proved here: strict interlacing / simplicity of zeros (checked for n ≤ 60).

## References

- L. Gårding, *An inequality for hyperbolic polynomials*, J. Math. Mech. 8 (1959), 957–965.
- J. Haglund, P. B. Zhang, *Real-rootedness of variations of Eulerian polynomials*,
  Adv. in Appl. Math. 109 (2019), 38–54.
- A. Postnikov, V. Reiner, L. Williams, *Faces of generalized permutohedra*, Doc. Math. 13 (2008), 207–273.
- J. Shareshian, M. Wachs, *Gamma-positivity of variations of Eulerian polynomials*,
  J. Comb. 11 (2020), 1–33.
- D. G. Wagner, *Multivariate stable polynomials: theory and applications*,
  Bull. Amer. Math. Soc. 48 (2011), 53–84.
- P. Alexandersson, *Real-rooted polynomials: open problems*,
  https://www.symmetricfunctions.com/realRootedOpenProblems.htm
- J. Borcea, P. Brändén, *Multivariate Pólya–Schur classification problems in the Weyl algebra*,
  Proc. Lond. Math. Soc. 101 (2010), 73–104.
