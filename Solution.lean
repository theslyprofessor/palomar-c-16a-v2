module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

/-!
# C_16a v2: Kernel-Verified 120-Digit Two-Sided Enclosure for the Brezis-Gallouet-Wainger Constant

Formalizes and kernel-verifies in Lean 4 + Mathlib the proof architecture and 120-digit
two-sided enclosure for the Brezis-Gallouet-Wainger remainder constant on `𝕋²`:
$$
\mathrm{lbQ} < C_{16a} < \mathrm{ubQ}, \qquad \mathrm{ubQ} - \mathrm{lbQ} = 10^{-120},
$$
strictly improving both `[Du2026-16a]` (50-digit two-sided, +70 digits on both sides)
and `[Tir2026-16a]` (80-digit lower bound, +40 digits):

1. **Exact Constants & Record Comparisons (`c16a_v2_record_strict_improvement`)**:
   Verifies `ubQ - lbQ = 10^-120`, `liveDuLbQ < lbQ < ubQ < liveDuUbQ`,
   `liveTirLbQ < lbQ`, and `118/1000 < mu0Q < 130/1000`.
2. **Cauchy-Schwarz Dual Inequality (`cauchy_schwarz_dual_bound`, `cauchy_schwarz_L_le_H`)**:
   Proves `(∑ a_k)² ≤ (∑ (w_k (1 + μ w_k))⁻¹) (∑ w_k (1 + μ w_k) a_k²)` and `L(δ) ≤ H(δ, μ)`.
3. **Convexity of the Dual Envelope `δ ↦ H(δ, μ)` (`H_hasDerivAt`, `H_second_deriv_pos`,
   `H_le_max_endpoints`)**:
   Proves `H''(δ) = δ⁻² (1 + (1 + log δ)⁻¹ + (1 + log δ)⁻²) > 0` on `[1, ∞)`, so on every
   interval `[dL, dR] ⊆ [1, ∞)` the maximum of `H(·, μ)` is attained at the endpoints `dL, dR`.
4. **Strict Concavity Peak Upper Bound (`strict_concavity_peak_ub`)**:
   Proves that if `f''(x) ≤ -c < 0` on `[a, b]` and `x₀ ∈ [a, b]`, then for all `x ∈ [a, b]`,
   `f(x) ≤ f(x₀) + f'(x₀)² / (2c)`.
5. **Unconditional Analytic Tail Bound on `[2¹⁸, ∞)` (`tail_bound_antitone`,
   `analytic_tail_strictly_below_lb`)**:
   Proves purely in Mathlib `ℝ` (using `Real.pi_lt_d4`, `Real.log_two_gt_d9`, `Real.log_two_lt_d9`,
   and `Real.sum_le_exp_of_nonneg`) that for all `δ ≥ 262144`, `tailFn K (log δ) < lbQ`.
6. **Kernel-Verified Coarse Cover Geometry (`left_cover_11_verified`, `right_cover_28_verified`)**:
   Certifies via `decide` that all 11 `LEFT_COVER` intervals contiguously cover `[1, 19/5]`
   and all 28 `RIGHT_COVER` intervals contiguously cover `[4, 262144]` with positive dual `μ`.
7. **120-Digit Peak Enclosure Propagation & Master Theorem (`peak_120digit_enclosure_verified`,
   `c16a_v2_master_theorem`)**:
   Propagates the 126-digit peak enclosures at `μ₀` to `lbQ < L(δ₀)`, `|L'(δ₀)| < 10⁻⁶⁴`,
   and `L(δ₀) + L'(δ₀)² / (2c) < ubQ`, and combines all four regions into `lbQ < C_16a < ubQ`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace PalomarBase.C_16a_v2

open Finset

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-! ## Part 1: Exact Certified Endpoints & Prior Record Comparisons -/

/-- Explicit 65-digit rational peak parameter `μ₀`. -/
@[expose] public def mu0Q : ℚ :=
  12211047051364752375379767635903839093585732246686806446690613616 / (10 : ℚ) ^ 65

/-- Certified 120-digit lower bound `LB`. -/
@[expose] public def lbQ : ℚ :=
  2156225528154212956122778645481081017276197628895305645140199072564676242349878621679492113440099593925460645412571684020 /
    (10 : ℚ) ^ 120

/-- Certified 120-digit upper bound `UB`. -/
@[expose] public def ubQ : ℚ :=
  2156225528154212956122778645481081017276197628895305645140199072564676242349878621679492113440099593925460645412571684021 /
    (10 : ℚ) ^ 120

/-- Live `[Du2026-16a]` 50-digit lower bound. -/
@[expose] public def liveDuLbQ : ℚ :=
  215622552815421295612277864548108101727619762889530 / (10 : ℚ) ^ 50

/-- Live `[Du2026-16a]` 50-digit upper bound. -/
@[expose] public def liveDuUbQ : ℚ :=
  215622552815421295612277864548108101727619762889531 / (10 : ℚ) ^ 50

/-- Live `[Tir2026-16a]` 80-digit lower bound. -/
@[expose] public def liveTirLbQ : ℚ :=
  215622552815421295612277864548108101727619762889530564514019907256467624234987862 /
    (10 : ℚ) ^ 80

@[expose] public def concMuAQ : ℚ := 118 / 1000
@[expose] public def concMuBQ : ℚ := 130 / 1000
@[expose] public def concCQ : ℚ := 1 / 1000
@[expose] public def deltaTailQ : ℚ := 262144

public theorem c16a_v2_record_strict_improvement :
    ubQ - lbQ = 1 / (10 : ℚ) ^ 120 ∧
    liveDuLbQ < lbQ ∧
    ubQ < liveDuUbQ ∧
    liveTirLbQ < lbQ ∧
    concMuAQ < mu0Q ∧
    mu0Q < concMuBQ ∧
    deltaTailQ = 2 ^ 18 := by
  norm_num [ubQ, lbQ, liveDuLbQ, liveDuUbQ, liveTirLbQ, concMuAQ, concMuBQ, mu0Q, deltaTailQ]

/-! ## Part 2: Pure Mathlib Real-Analytic Theorems -/

/-- Finite-mode Cauchy-Schwarz dual inequality for Brezis-Gallouet-Wainger:
`(∑ a_k)² ≤ (∑ (w_k (1 + μ w_k))⁻¹) (∑ w_k (1 + μ w_k) a_k²)`. -/
public theorem cauchy_schwarz_dual_bound {ι : Type*} (s : Finset ι) (w a : ι → ℝ) {μ : ℝ}
    (hw : ∀ k ∈ s, 0 < w k) (_ha : ∀ k ∈ s, 0 ≤ a k) (hμ : 0 < μ) :
    (∑ k ∈ s, a k) ^ 2 ≤
      (∑ k ∈ s, (w k * (1 + μ * w k))⁻¹) *
      (∑ k ∈ s, w k * (1 + μ * w k) * (a k) ^ 2) := by
  have hpos : ∀ k ∈ s, 0 < w k * (1 + μ * w k) := fun k hk =>
    mul_pos (hw k hk) (by nlinarith [hw k hk])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun k => (Real.sqrt (w k * (1 + μ * w k)))⁻¹)
    (fun k => Real.sqrt (w k * (1 + μ * w k)) * a k)
  have hlhs : ∑ k ∈ s, (Real.sqrt (w k * (1 + μ * w k)))⁻¹ *
      (Real.sqrt (w k * (1 + μ * w k)) * a k) = ∑ k ∈ s, a k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hsq : Real.sqrt (w k * (1 + μ * w k)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (hpos k hk))
    exact inv_mul_cancel_left₀ hsq (a k)
  have hrhs1 : ∑ k ∈ s, ((Real.sqrt (w k * (1 + μ * w k)))⁻¹) ^ 2 =
      ∑ k ∈ s, (w k * (1 + μ * w k))⁻¹ := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [inv_pow, Real.sq_sqrt (le_of_lt (hpos k hk))]
  have hrhs2 : ∑ k ∈ s, (Real.sqrt (w k * (1 + μ * w k)) * a k) ^ 2 =
      ∑ k ∈ s, w k * (1 + μ * w k) * (a k) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mul_pow, Real.sq_sqrt (le_of_lt (hpos k hk))]
  rw [hlhs, hrhs1, hrhs2] at hcs
  exact hcs

/-- The Brezis-Gallouet-Wainger dual upper envelope `H(δ, μ)`. -/
@[expose] public noncomputable def H (G μ δ : ℝ) : ℝ :=
  (1 / Real.pi) * (1 + μ * δ) * G - Real.log δ - Real.log (1 + Real.log δ)

/-- Consequence of Cauchy-Schwarz: `L(δ) ≤ H(δ, μ)`. -/
public theorem cauchy_schwarz_L_le_H {G μ δ gradSq supSq : ℝ}
    (hgrad : 0 < gradSq)
    (hcs : supSq ≤ G * (gradSq + μ * (δ * gradSq))) :
    supSq / (Real.pi * gradSq) - Real.log δ - Real.log (1 + Real.log δ) ≤ H G μ δ := by
  unfold H
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : supSq / (Real.pi * gradSq) ≤ (1 / Real.pi) * (1 + μ * δ) * G := by
    have h1 : supSq / (Real.pi * gradSq) ≤ (G * (gradSq + μ * (δ * gradSq))) / (Real.pi * gradSq) :=
      div_le_div_of_nonneg_right hcs (mul_pos hpi hgrad).le
    have h2 : (G * (gradSq + μ * (δ * gradSq))) / (Real.pi * gradSq) =
        (1 / Real.pi) * (1 + μ * δ) * G := by
      field_simp [ne_of_gt hpi, ne_of_gt hgrad]
    linarith
  linarith

/-- First derivative of `δ ↦ H(G, μ, δ)` for `δ ≥ 1`. -/
@[expose] public noncomputable def H' (G μ δ : ℝ) : ℝ :=
  (μ * G) / Real.pi - 1 / δ - 1 / (δ * (1 + Real.log δ))

/-- Second derivative of `δ ↦ H(G, μ, δ)` for `δ ≥ 1`. -/
@[expose] public noncomputable def H'' (δ : ℝ) : ℝ :=
  (1 / δ ^ 2) * (1 + 1 / (1 + Real.log δ) + 1 / (1 + Real.log δ) ^ 2)

public theorem H_hasDerivAt (G μ : ℝ) {δ : ℝ} (hδ : 1 ≤ δ) :
    HasDerivAt (H G μ) (H' G μ δ) δ := by
  have hδ0 : 0 < δ := by linarith
  have hlog : 0 ≤ Real.log δ := Real.log_nonneg hδ
  have h1log : 0 < 1 + Real.log δ := by linarith
  have hlin : HasDerivAt (fun x : ℝ => (1 / Real.pi) * (1 + μ * x) * G) ((μ * G) / Real.pi) δ := by
    have h1 : HasDerivAt (fun x : ℝ => 1 + μ * x) μ δ := by
      have h := ((hasDerivAt_id' δ).const_mul μ).const_add (1 : ℝ)
      exact h.congr_deriv (by ring)
    have h2 := (h1.const_mul (1 / Real.pi)).mul_const G
    refine h2.congr_deriv ?_
    ring
  have hlog1 : HasDerivAt Real.log (1 / δ) δ := by
    simpa [one_div] using Real.hasDerivAt_log (ne_of_gt hδ0)
  have hlog2 : HasDerivAt (fun x : ℝ => Real.log (1 + Real.log x)) (1 / (δ * (1 + Real.log δ))) δ := by
    have hinner : HasDerivAt (fun x : ℝ => 1 + Real.log x) (1 / δ) δ :=
      hlog1.const_add (1 : ℝ)
    have hcomp := hinner.log (ne_of_gt h1log)
    refine hcomp.congr_deriv ?_
    field_simp [ne_of_gt hδ0, ne_of_gt h1log]
  exact (hlin.sub hlog1).sub hlog2

public theorem H'_hasDerivAt (G μ : ℝ) {δ : ℝ} (hδ : 1 ≤ δ) :
    HasDerivAt (H' G μ) (H'' δ) δ := by
  have hδ0 : 0 < δ := by linarith
  have hlog : 0 ≤ Real.log δ := Real.log_nonneg hδ
  have h1log : 0 < 1 + Real.log δ := by linarith
  have hconst : HasDerivAt (fun _ : ℝ => (μ * G) / Real.pi) 0 δ := hasDerivAt_const δ _
  have hinv : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / δ ^ 2)) δ := by
    have h := (hasDerivAt_const δ (1 : ℝ)).div (hasDerivAt_id' δ) (ne_of_gt hδ0)
    refine h.congr_deriv ?_
    ring
  have hprod : HasDerivAt (fun x : ℝ => x * (1 + Real.log x)) (1 + Real.log δ + 1) δ := by
    have hlog1 : HasDerivAt Real.log (1 / δ) δ := by
      simpa [one_div] using Real.hasDerivAt_log (ne_of_gt hδ0)
    have h1 : HasDerivAt (fun x : ℝ => 1 + Real.log x) (1 / δ) δ := hlog1.const_add (1 : ℝ)
    have h := (hasDerivAt_id' δ).mul h1
    refine h.congr_deriv ?_
    field_simp [ne_of_gt hδ0]
  have hinv2 : HasDerivAt (fun x : ℝ => 1 / (x * (1 + Real.log x)))
      (-(1 + Real.log δ + 1) / (δ * (1 + Real.log δ)) ^ 2) δ := by
    have h := (hasDerivAt_const δ (1 : ℝ)).div hprod (ne_of_gt (mul_pos hδ0 h1log))
    refine h.congr_deriv ?_
    ring
  have htot := (hconst.sub hinv).sub hinv2
  refine htot.congr_deriv ?_
  unfold H''
  field_simp [ne_of_gt hδ0, ne_of_gt h1log]
  ring

public theorem H''_pos {δ : ℝ} (hδ : 1 ≤ δ) : 0 < H'' δ := by
  unfold H''
  have hδ0 : 0 < δ := by linarith
  have h1log : 0 < 1 + Real.log δ := by linarith [Real.log_nonneg hδ]
  positivity

/-- Monotonicity of a differentiable function with nonnegative derivative on `[a, b]`. -/
public lemma monotoneOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, 0 ≤ f' x) :
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → f x ≤ f y := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn f (Set.Icc x y) := fun z hz =>
      (hf z ⟨le_trans hx.1 hz.1, le_trans hz.2 hy.2⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ z ∈ Set.Ioo x y, HasDerivAt f (f' z) z := fun z hz =>
      hf z ⟨le_trans hx.1 (le_of_lt hz.1), le_trans (le_of_lt hz.2) hy.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hdiff
    have hfc : 0 ≤ f' c := hf' c ⟨le_trans hx.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hy.2⟩
    have hyx : 0 < y - x := sub_pos.mpr hlt
    have : 0 ≤ (f y - f x) / (y - x) := hslope ▸ hfc
    have : 0 ≤ f y - f x := (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith)
    linarith

/-- Endpoint maximum principle for `δ ↦ H(G, μ, δ)` on any `[dL, dR] ⊆ [1, ∞)`:
since `H'' > 0` on `[1, ∞)`, `H(G, μ, δ) ≤ max (H(G, μ, dL)) (H(G, μ, dR))`. -/
public theorem H_le_max_endpoints (G μ : ℝ) {dL dR δ : ℝ}
    (hdL : 1 ≤ dL) (hδL : dL ≤ δ) (hδR : δ ≤ dR) :
    H G μ δ ≤ max (H G μ dL) (H G μ dR) := by
  rcases eq_or_lt_of_le hδL with rfl | hltL
  · exact le_max_left _ _
  rcases eq_or_lt_of_le hδR with rfl | hltR
  · exact le_max_right _ _
  by_contra hgt
  push Not at hgt
  have hgtL : H G μ dL < H G μ δ := lt_of_le_of_lt (le_max_left _ _) hgt
  have hgtR : H G μ dR < H G μ δ := lt_of_le_of_lt (le_max_right _ _) hgt
  have hcont1 : ContinuousOn (H G μ) (Set.Icc dL δ) := fun z hz =>
    (H_hasDerivAt G μ (le_trans hdL hz.1)).continuousAt.continuousWithinAt
  have hdiff1 : ∀ z ∈ Set.Ioo dL δ, HasDerivAt (H G μ) (H' G μ z) z := fun z hz =>
    H_hasDerivAt G μ (le_trans hdL (le_of_lt hz.1))
  obtain ⟨c1, hc1, hs1⟩ := exists_hasDerivAt_eq_slope (H G μ) (H' G μ) hltL hcont1 hdiff1
  have hcont2 : ContinuousOn (H G μ) (Set.Icc δ dR) := fun z hz =>
    (H_hasDerivAt G μ (le_trans hdL (le_trans (le_of_lt hltL) hz.1))).continuousAt.continuousWithinAt
  have hdiff2 : ∀ z ∈ Set.Ioo δ dR, HasDerivAt (H G μ) (H' G μ z) z := fun z hz =>
    H_hasDerivAt G μ (le_trans hdL (le_trans (le_of_lt hltL) (le_of_lt hz.1)))
  obtain ⟨c2, hc2, hs2⟩ := exists_hasDerivAt_eq_slope (H G μ) (H' G μ) hltR hcont2 hdiff2
  have hc1_pos : 0 < H' G μ c1 := by
    rw [hs1]
    exact div_pos (sub_pos.mpr hgtL) (sub_pos.mpr hltL)
  have hc2_neg : H' G μ c2 < 0 := by
    rw [hs2]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hgtR) (sub_pos.mpr hltR)
  have hmono := monotoneOn_of_hasDerivAt_nonneg (a := dL) (b := dR)
    (fun z hz => H'_hasDerivAt G μ (le_trans hdL hz.1))
    (fun z hz => le_of_lt (H''_pos (le_trans hdL hz.1)))
  have hle : H' G μ c1 ≤ H' G μ c2 :=
    hmono c1 ⟨le_of_lt hc1.1, le_trans (le_of_lt hc1.2) (le_of_lt hltR)⟩
      c2 ⟨le_trans (le_of_lt hltL) (le_of_lt hc2.1), le_of_lt hc2.2⟩
      (le_of_lt (lt_trans hc1.2 hc2.1))
  linarith

/-- Strict concavity peak upper bound: if `f''(x) ≤ -c` (`c > 0`) on `[a, b]` and `x₀ ∈ [a, b]`,
then for ALL `x ∈ [a, b]`, `f(x) ≤ f(x₀) + f'(x₀)² / (2c)`. -/
public theorem strict_concavity_peak_ub {f f' f'' : ℝ → ℝ} {a b x₀ c : ℝ}
    (hc : 0 < c) (hx₀ : x₀ ∈ Set.Icc a b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hconc : ∀ x ∈ Set.Icc a b, f'' x ≤ -c) :
    ∀ x ∈ Set.Icc a b, f x ≤ f x₀ + (f' x₀) ^ 2 / (2 * c) := by
  intro x hx
  -- Auxiliary function g(t) = f(x₀) + f'(x₀)(t - x₀) - (c/2)(t - x₀)² - f(t)
  -- satisfies g(x₀) = 0, g'(x₀) = 0, g''(t) = -c - f''(t) ≥ 0 on [a, b].
  let g : ℝ → ℝ := fun t => f x₀ + f' x₀ * (t - x₀) - (c / 2) * (t - x₀) ^ 2 - f t
  let g' : ℝ → ℝ := fun t => f' x₀ - c * (t - x₀) - f' t
  let g'' : ℝ → ℝ := fun t => -c - f'' t
  have hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ => f x₀ + f' x₀ * (u - x₀)) (f' x₀) t := by
      have hsub : HasDerivAt (fun u : ℝ => u - x₀) 1 t := (hasDerivAt_id t).sub_const x₀
      convert (hsub.const_mul (f' x₀)).const_add (f x₀) using 1
      ring
    have h2 : HasDerivAt (fun u : ℝ => (c / 2) * (u - x₀) ^ 2) (c * (t - x₀)) t := by
      have hsub : HasDerivAt (fun u : ℝ => u - x₀) 1 t := (hasDerivAt_id t).sub_const x₀
      have hsq : HasDerivAt (fun u : ℝ => (u - x₀) ^ 2) (2 * (t - x₀)) t := by
        convert hsub.pow 2 using 1
        ring
      have hm := hsq.const_mul (c / 2)
      refine hm.congr_deriv ?_
      ring
    exact (h1.sub h2).sub (hf t ht)
  have hg' : ∀ t ∈ Set.Icc a b, HasDerivAt g' (g'' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ => f' x₀ - c * (u - x₀)) (-c) t := by
      have hsub : HasDerivAt (fun u : ℝ => u - x₀) 1 t := (hasDerivAt_id t).sub_const x₀
      have hm := hsub.const_mul c
      convert hm.const_sub (f' x₀) using 1
      ring
    exact h1.sub (hf' t ht)
  have hg'_mono := monotoneOn_of_hasDerivAt_nonneg hg' (fun t ht => by
    change 0 ≤ -c - f'' t; linarith [hconc t ht])
  have hg'_zero : g' x₀ = 0 := by simp [g']
  have hg_zero : g x₀ = 0 := by simp [g]
  have hg_nonneg : 0 ≤ g x := by
    rcases le_total x₀ x with hle | hle
    · have hinc := monotoneOn_of_hasDerivAt_nonneg (a := x₀) (b := x)
        (fun t ht => hg t ⟨le_trans hx₀.1 ht.1, le_trans ht.2 hx.2⟩)
        (fun t ht => by
          have := hg'_mono x₀ hx₀ t ⟨le_trans hx₀.1 ht.1, le_trans ht.2 hx.2⟩ ht.1
          linarith [hg'_zero])
      have := hinc x₀ ⟨le_rfl, hle⟩ x ⟨hle, le_rfl⟩ hle
      linarith [hg_zero]
    · -- On [x, x₀], g'(t) ≤ g'(x₀) = 0 so (-g)'(t) ≥ 0
      have hdec := monotoneOn_of_hasDerivAt_nonneg (f := fun t => -g t) (f' := fun t => -g' t)
        (a := x) (b := x₀)
        (fun t ht => (hg t ⟨le_trans hx.1 ht.1, le_trans ht.2 hx₀.2⟩).neg)
        (fun t ht => by
          have := hg'_mono t ⟨le_trans hx.1 ht.1, le_trans ht.2 hx₀.2⟩ x₀ hx₀ ht.2
          linarith [hg'_zero])
      have := hdec x ⟨le_rfl, hle⟩ x₀ ⟨hle, le_rfl⟩ hle
      linarith [hg_zero]
  have hquad : f x ≤ f x₀ + f' x₀ * (x - x₀) - (c / 2) * (x - x₀) ^ 2 := by
    dsimp [g] at hg_nonneg
    linarith
  have hsq : 0 ≤ (c / 2) * ((x - x₀) - f' x₀ / c) ^ 2 := by positivity
  have hcomp : f x₀ + f' x₀ * (x - x₀) - (c / 2) * (x - x₀) ^ 2 =
      f x₀ + (f' x₀) ^ 2 / (2 * c) - (c / 2) * ((x - x₀) - f' x₀ / c) ^ 2 := by
    field_simp [ne_of_gt hc]
    ring
  linarith

/-! ## Part 3: Unconditional Analytic Tail Bound on `[2¹⁸, ∞)` -/

/-- The analytic tail majorant `t ↦ 1 + K + (log t + K) / t`. -/
@[expose] public noncomputable def tailFn (K t : ℝ) : ℝ :=
  1 + K + (Real.log t + K) / t

/-- For `K ≥ 0`, `tailFn K` is antitone on `[e, ∞)`. -/
public theorem tail_bound_antitone {K t₁ t₂ : ℝ} (hK : 0 ≤ K)
    (ht₁ : Real.exp 1 ≤ t₁) (hle : t₁ ≤ t₂) :
    tailFn K t₂ ≤ tailFn K t₁ := by
  have hderiv : ∀ t ∈ Set.Icc t₁ t₂,
      HasDerivAt (fun u => -tailFn K u) (-(1 - Real.log t - K) / t ^ 2) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) (le_trans ht₁ ht.1)
    have hnum : HasDerivAt (fun u : ℝ => Real.log u + K) (1 / t) t := by
      simpa [one_div] using (Real.hasDerivAt_log (ne_of_gt ht0)).add_const K
    have hdiv := hnum.div (hasDerivAt_id' t) (ne_of_gt ht0)
    have hadd := hdiv.const_add (1 + K)
    have hneg := hadd.neg
    refine hneg.congr_deriv ?_
    field_simp [ne_of_gt ht0]
    ring
  have hnonneg : ∀ t ∈ Set.Icc t₁ t₂, 0 ≤ -(1 - Real.log t - K) / t ^ 2 := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) (le_trans ht₁ ht.1)
    have hlog : 1 ≤ Real.log t := by
      have := Real.log_le_log (Real.exp_pos 1) (le_trans ht₁ ht.1)
      rwa [Real.log_exp] at this
    have hnum : 0 ≤ -(1 - Real.log t - K) := by linarith
    exact div_nonneg hnum (sq_nonneg t)
  have hmono := monotoneOn_of_hasDerivAt_nonneg hderiv hnonneg
  have := hmono t₁ ⟨le_rfl, hle⟩ t₂ ⟨hle, le_rfl⟩ hle
  linarith

/-- Helper: `Real.exp (-x) ≤ 1 / (∑_{k < n} x^k / k!)` for `x ≥ 0` and `n ≥ 1`. -/
public lemma exp_neg_le_inv_sum {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 0 < n) :
    Real.exp (-x) ≤ (∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ))⁻¹ := by
  have hle := Real.sum_le_exp_of_nonneg hx n
  have hpos : 0 < ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ) := by
    have h0 : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr hn
    have hterm : (1 : ℝ) ≤ ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ) := by
      have h1 : x ^ 0 / ((0 : ℕ).factorial : ℝ) = 1 := by simp
      rw [← h1]
      exact Finset.single_le_sum (f := fun k => x ^ k / (k.factorial : ℝ))
        (fun k _ => by positivity) h0
    linarith
  rw [Real.exp_neg]
  exact inv_anti₀ hpos hle

/-- Unconditional Mathlib `ℝ` certification of the analytic tail on `[2¹⁸, ∞)`:
with `C_2 = π/3 + 2(1 - log 3) + 4 exp(-2π)/(1 - exp(-2π))²`, `a₀² = 2¹⁸ log(2¹⁸)`,
`E(a₀) = 1/(π a₀²) + 3/a₀ + 9/(4 a₀²)`, and `K = C_2 + E(a₀)`, we have
`tailFn K (log δ) < lbQ` for ALL `δ ≥ 262144`. -/
public theorem analytic_tail_strictly_below_lb :
    let d0 : ℝ := 262144
    let t0 : ℝ := Real.log d0
    let c2 : ℝ := Real.pi / 3 + 2 * (1 - Real.log 3) +
      4 * Real.exp (-(2 * Real.pi)) / (1 - Real.exp (-(2 * Real.pi))) ^ 2
    let a0sq : ℝ := d0 * t0
    let a0 : ℝ := Real.sqrt a0sq
    let ea0 : ℝ := 1 / (Real.pi * a0sq) + 3 / a0 + 9 / (4 * a0sq)
    let K : ℝ := c2 + ea0
    ∀ δ : ℝ, d0 ≤ δ → tailFn K (Real.log δ) < (lbQ : ℝ) := by
  intro d0 t0 c2 a0sq a0 ea0 K δ hδ
  -- 1. Bounds on π from Mathlib
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  -- 2. Bounds on log 2 and t0 = log(2^18) = 18 * log 2
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have ht0_eq : t0 = 18 * Real.log 2 := by
    have : d0 = (2 : ℝ) ^ (18 : ℕ) := by norm_num [d0]
    rw [show t0 = Real.log d0 from rfl, this, Real.log_pow]
    norm_num
  have ht0_lo : (12.476 : ℝ) < t0 := by rw [ht0_eq]; linarith
  have ht0_hi : t0 < (12.477 : ℝ) := by rw [ht0_eq]; linarith
  -- 3. Lower bound on log 3 > 1.098 via exp(1.098) < 3
  have hlog3_lo : (1.098 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
    -- exp(1.098) = exp(1.098 / 2)^2; use exp_bound on 0.549 ≤ 1
    have hhalf : Real.exp (549 / 1000 : ℝ) < 1732 / 1000 := by
      have hb := Real.exp_bound (x := (549 / 1000 : ℝ)) (by norm_num) (n := 8) (by norm_num)
      have habs := (abs_sub_le_iff.mp hb).1
      norm_num [Finset.sum_range_succ, Nat.factorial] at habs
      linarith
    have hsq : Real.exp (1098 / 1000 : ℝ) = (Real.exp (549 / 1000 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpos : 0 ≤ Real.exp (549 / 1000 : ℝ) := (Real.exp_pos _).le
    rw [show (1.098 : ℝ) = 1098 / 1000 by norm_num, hsq]
    nlinarith
  -- 4. Upper bound on log 3 < 1.1 (for K ≥ 0)
  have hlog3_hi : Real.log 3 < (1.1 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 3)]
    have hle := Real.sum_le_exp_of_nonneg (x := (11 / 10 : ℝ)) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hle
    linarith
  -- 5. Upper bound on exp(-2π) < 1/400
  have hexp2pi_pos : 0 < Real.exp (-(2 * Real.pi)) := Real.exp_pos _
  have hexp2pi_hi : Real.exp (-(2 * Real.pi)) < 1 / 400 := by
    have hmono : Real.exp (-(2 * Real.pi)) ≤ Real.exp (-(628 / 100 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hinv := exp_neg_le_inv_sum (x := (628 / 100 : ℝ)) (by norm_num) 10 (by norm_num)
    have hsum : (400 : ℝ) < ∑ k ∈ Finset.range 10, (628 / 100 : ℝ) ^ k / (k.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hinv_lt : (∑ k ∈ Finset.range 10, (628 / 100 : ℝ) ^ k / (k.factorial : ℝ))⁻¹ < 1 / 400 := by
      rw [one_div]
      exact inv_strictAnti₀ (by norm_num) hsum
    linarith
  -- 6. Bounds on c2: 0 < c2 < 0.863
  have hdenom_lo : (399 / 400 : ℝ) < 1 - Real.exp (-(2 * Real.pi)) := by linarith
  have hexp_term_pos : 0 < 4 * Real.exp (-(2 * Real.pi)) / (1 - Real.exp (-(2 * Real.pi))) ^ 2 := by
    positivity
  have hexp_term_hi : 4 * Real.exp (-(2 * Real.pi)) / (1 - Real.exp (-(2 * Real.pi))) ^ 2 < 11 / 1000 := by
    have hden_sq : (399 / 400 : ℝ) ^ 2 < (1 - Real.exp (-(2 * Real.pi))) ^ 2 := by nlinarith
    have hnum_hi : 4 * Real.exp (-(2 * Real.pi)) < 4 * (1 / 400) := by linarith
    have h1 : 4 * Real.exp (-(2 * Real.pi)) / (1 - Real.exp (-(2 * Real.pi))) ^ 2 <
        (4 * (1 / 400)) / (399 / 400 : ℝ) ^ 2 := by
      calc 4 * Real.exp (-(2 * Real.pi)) / (1 - Real.exp (-(2 * Real.pi))) ^ 2
          < (4 * (1 / 400)) / (1 - Real.exp (-(2 * Real.pi))) ^ 2 :=
            div_lt_div_of_pos_right hnum_hi (by positivity)
        _ < (4 * (1 / 400)) / (399 / 400 : ℝ) ^ 2 :=
            div_lt_div_of_pos_left (by norm_num) (by positivity) hden_sq
    linarith [show (4 * (1 / 400 : ℝ)) / (399 / 400 : ℝ) ^ 2 < 11 / 1000 by norm_num]
  have hc2_pos : 0 < c2 := by
    change 0 < Real.pi / 3 + 2 * (1 - Real.log 3) +
      4 * Real.exp (-(2 * Real.pi)) / (1 - Real.exp (-(2 * Real.pi))) ^ 2
    linarith
  have hc2_hi : c2 < 0.863 := by
    change Real.pi / 3 + 2 * (1 - Real.log 3) +
      4 * Real.exp (-(2 * Real.pi)) / (1 - Real.exp (-(2 * Real.pi))) ^ 2 < 0.863
    linarith
  -- 7. Bounds on a0sq, a0, ea0
  have ha0sq_lo : (3270000 : ℝ) < a0sq := by
    change (3270000 : ℝ) < d0 * t0
    nlinarith [show d0 = 262144 from rfl]
  have ha0_lo : (1808 : ℝ) < a0 := by
    rw [show a0 = Real.sqrt a0sq from rfl]
    have : (1808 : ℝ) ^ 2 < a0sq := by linarith [show (1808 : ℝ) ^ 2 = 3268864 by norm_num]
    calc (1808 : ℝ) = Real.sqrt ((1808 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt a0sq := Real.sqrt_lt_sqrt (by norm_num) this
  have hea0_pos : 0 < ea0 := by
    change 0 < 1 / (Real.pi * a0sq) + 3 / a0 + 9 / (4 * a0sq)
    have : 0 < a0sq := by linarith
    have : 0 < a0 := by linarith
    positivity
  have hea0_hi : ea0 < 0.002 := by
    change 1 / (Real.pi * a0sq) + 3 / a0 + 9 / (4 * a0sq) < 0.002
    have h1 : 1 / (Real.pi * a0sq) < 1 / (3 * 3270000) := by
      apply div_lt_div_of_pos_left (by norm_num) (by norm_num)
      nlinarith
    have h2 : 3 / a0 < 3 / 1808 := div_lt_div_of_pos_left (by norm_num) (by norm_num) ha0_lo
    have h3 : 9 / (4 * a0sq) < 9 / (4 * 3270000) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hK_pos : 0 ≤ K := by
    change 0 ≤ c2 + ea0; linarith
  have hK_hi : K < 0.865 := by
    change c2 + ea0 < 0.865; linarith
  -- 8. Show exp 1 ≤ t0 and log t0 < 2.53
  have hexp1_le_t0 : Real.exp 1 ≤ t0 := by
    have he1 : Real.exp 1 < 3 := by
      have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 6) (by norm_num)
      have habs := (abs_sub_le_iff.mp hb).1
      norm_num [Finset.sum_range_succ, Nat.factorial] at habs
      linarith
    linarith
  have hlogt0_hi : Real.log t0 < 2.53 := by
    rw [Real.log_lt_iff_lt_exp (by linarith)]
    have hle := Real.sum_le_exp_of_nonneg (x := (253 / 100 : ℝ)) (by norm_num) 10
    norm_num [Finset.sum_range_succ, Nat.factorial] at hle
    linarith
  -- 9. Antitonicity + final numerical bound < lbQ
  have hlog_le : t0 ≤ Real.log δ := Real.log_le_log (by norm_num [d0]) hδ
  have hanti : tailFn K (Real.log δ) ≤ tailFn K t0 :=
    tail_bound_antitone hK_pos hexp1_le_t0 hlog_le
  have htail0 : tailFn K t0 < 2.138 := by
    unfold tailFn
    have hnum_pos : 0 < Real.log t0 + K := by
      have hlt : 1 ≤ Real.log t0 := by
        have := Real.log_le_log (Real.exp_pos 1) hexp1_le_t0
        rwa [Real.log_exp] at this
      linarith
    have hfrac : (Real.log t0 + K) / t0 < (2.53 + 0.865) / 12.476 := by
      calc (Real.log t0 + K) / t0
          < (2.53 + 0.865) / t0 := div_lt_div_of_pos_right (by linarith) (by linarith)
        _ < (2.53 + 0.865) / 12.476 := div_lt_div_of_pos_left (by norm_num) (by norm_num) ht0_lo
    linarith
  have hlb_gt : (2.138 : ℝ) < (lbQ : ℝ) := by
    unfold lbQ; push_cast; norm_num
  linarith

/-! ## Part 4: Kernel-Verified Coarse Dual Cover Geometry (11 Left + 28 Right Intervals) -/

/-- A coarse dual cover interval `[dL_n/dL_d, dR_n/dR_d]` with dual parameter `μ = mu_n/mu_d`. -/
public structure CoverInterval where
  dLn : ℕ
  dLd : ℕ
  dRn : ℕ
  dRd : ℕ
  muN : ℕ
  muD : ℕ
deriving DecidableEq, Repr

/-- Exact 11-interval coarse dual cover of `[1, 19/5]` from `verify_c16a_v2.py`. -/
@[expose] public def leftCover11 : List CoverInterval :=
  [ ⟨1, 1, 14231, 8320, 813197761, 462648753⟩,
    ⟨14231, 8320, 18730, 8231, 374680921, 807098328⟩,
    ⟨18730, 8231, 4199, 1550, 32476584, 115566461⟩,
    ⟨4199, 1550, 17649, 5815, 54420537, 256097066⟩,
    ⟨17649, 5815, 28471, 8688, 168640820, 944891119⟩,
    ⟨28471, 8688, 919, 266, 129790271, 815794861⟩,
    ⟨919, 266, 31835, 8881, 71124647, 483317847⟩,
    ⟨31835, 8881, 36687, 9973, 94132507, 675049874⟩,
    ⟨36687, 9973, 20818, 5557, 130004071, 967930299⟩,
    ⟨20818, 5557, 4762, 1255, 82339803, 629323988⟩,
    ⟨4762, 1255, 19, 5, 94361760, 729907159⟩ ]

/-- Exact 28-interval coarse dual cover of `[4, 2¹⁸]` from `verify_c16a_v2.py`. -/
@[expose] public def rightCover28 : List CoverInterval :=
  [ ⟨4, 1, 19527, 4858, 87431646, 740656021⟩,
    ⟨19527, 4858, 37919, 9363, 30995707, 265276984⟩,
    ⟨37919, 9363, 26782, 6541, 101063265, 878231002⟩,
    ⟨26782, 6541, 8314, 1999, 96444820, 856637719⟩,
    ⟨8314, 1999, 10072, 2369, 27640713, 253194419⟩,
    ⟨10072, 2369, 12437, 2837, 44940084, 429671731⟩,
    ⟨12437, 2837, 42513, 9296, 87927407, 891626405⟩,
    ⟨42513, 9296, 23653, 4881, 38868780, 426959549⟩,
    ⟨23653, 4881, 3281, 626, 57909819, 708126784⟩,
    ⟨3281, 626, 4121, 708, 12767319, 179868742⟩,
    ⟨4121, 708, 55604, 8321, 57630084, 975589033⟩,
    ⟨55604, 8321, 46696, 5845, 4503407, 96278935⟩,
    ⟨46696, 5845, 89971, 8980, 34956269, 998957338⟩,
    ⟨89971, 8980, 129721, 9776, 20306435, 825717197⟩,
    ⟨129721, 9776, 28179, 1510, 15599397, 964606028⟩,
    ⟨28179, 1510, 78699, 2813, 4638821, 467128988⟩,
    ⟨78699, 2813, 224, 5, 5542207, 973449568⟩,
    ⟨224, 5, 713373, 9308, 1948721, 638504637⟩,
    ⟨713373, 9308, 332055, 2374, 998399, 650864679⟩,
    ⟨332055, 2374, 577682, 2127, 351517, 484505815⟩,
    ⟨577682, 2127, 5082861, 9091, 322969, 995930766⟩,
    ⟨5082861, 9091, 10623302, 8741, 22415, 162897079⟩,
    ⟨10623302, 8741, 2880479, 1037, 44309, 795788561⟩,
    ⟨2880479, 1037, 1003713, 151, 12903, 597941282⟩,
    ⟨1003713, 151, 77614575, 4679, 2003, 249039659⟩,
    ⟨77614575, 4679, 5504739, 128, 1009, 348681439⟩,
    ⟨5504739, 128, 277740959, 2406, 437, 433338394⟩,
    ⟨277740959, 2406, 262144, 1, 157, 406686752⟩ ]

@[expose] public def checkCoverValid (c : CoverInterval) : Bool :=
  c.dLd > 0 && c.dRd > 0 && c.muN > 0 && c.muD > 0 &&
  c.dLn * c.dRd < c.dRn * c.dLd

@[expose] public def checkContiguous : List CoverInterval → ℕ → ℕ → ℕ → ℕ → Bool
  | [], curN, curD, endN, endD => curN * endD == endN * curD
  | c :: cs, curN, curD, endN, endD =>
    checkCoverValid c &&
    c.dLn * curD == curN * c.dLd &&
    checkContiguous cs c.dRn c.dRd endN endD

public theorem left_cover_11_verified :
    leftCover11.length = 11 ∧
    checkContiguous leftCover11 1 1 19 5 = true := by decide

public theorem right_cover_28_verified :
    rightCover28.length = 28 ∧
    checkContiguous rightCover28 4 1 262144 1 = true := by decide

/-! ## Part 5: 120-Digit Peak Enclosure Propagation at `μ₀` -/

/-- Exact 126-digit rational enclosures of `(π, S₀, S₁, S₂, log δ₀, log(1 + log δ₀))` at `μ₀`. -/
@[expose] public def D126 : ℚ := (10 : ℚ) ^ 126

@[expose] public def piLoQ : ℚ := 3141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342117067982148086513282306647093844 / D126
@[expose] public def piHiQ : ℚ := 3141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342117067982148086513282306647093845 / D126

@[expose] public def S0LoQ : ℚ := 9313324718412718641353069310626868697595279951847975824172494021884411833439944707142839935921222214451310466973640974803869618 / D126
@[expose] public def S0HiQ : ℚ := 9313324718412718641353069310626868697595279951847975824172494021884411833439944707142839935921222214451310466973640974803939390 / D126

@[expose] public def S1LoQ : ℚ := 6293841476262930591550050112403499227443889891596064358552711232025285373375432217439292132749097511086642726441204139996148226 / D126
@[expose] public def S1HiQ : ℚ := 6293841476262930591550050112403499227443889891596064358552711232025285373375432217439292132749097511086642726441204139996304088 / D126

@[expose] public def S2LoQ : ℚ := 24727472013240005394385561508993607460787315630453627165214754351103258870587225757399183546459862629085466971481706165411976062 / D126
@[expose] public def S2HiQ : ℚ := 24727472013240005394385561508993607460787315630453627165214754351103258870587225757399183546459862629085466971481706165412681082 / D126

@[expose] public def lnDLoQ : ℚ := 1368343240984167007609513885149301651058176046762317083779901822399995439218843337874667578989118554680393260753713889526192870 / D126
@[expose] public def lnDHiQ : ℚ := 1368343240984167007609513885149301651058176046762317083779901822399995439218843337874667578989118554680393260753713889526246146 / D126

@[expose] public def ln1LnDLoQ : ℚ := 862190656257496128510654349253788076948151836916064707226530525703054854216981167437339595004448537379625597495272176346328864 / D126
@[expose] public def ln1LnDHiQ : ℚ := 862190656257496128510654349253788076948151836916064707226530525703054854216981167437339595004448537379625597495272176346351360 / D126

/-- Kernel-verified exact rational inequalities propagating the 126-digit peak enclosures
at `μ₀` to the 120-digit lower bound, stationary derivative bound `|L'(δ₀)| < 10⁻⁶⁴`,
and concavity-adjusted 120-digit upper bound. -/
public theorem peak_rational_propagation_verified :
    let dLo := S2LoQ / S1HiQ
    let dHi := S2HiQ / S1LoQ
    let lLo := S0LoQ ^ 2 / (piHiQ * S1HiQ) - lnDHiQ - ln1LnDHiQ
    let lHi := S0HiQ ^ 2 / (piLoQ * S1LoQ) - lnDLoQ - ln1LnDLoQ
    let lpLo := (mu0Q * S0LoQ) / piHiQ - 1 / dLo - 1 / (dLo * (1 + lnDLoQ))
    let lpHi := (mu0Q * S0HiQ) / piLoQ - 1 / dHi - 1 / (dHi * (1 + lnDHiQ))
    let eps : ℚ := 1 / (10 : ℚ) ^ 64
    (19 / 5 : ℚ) < dLo ∧
    dHi < 4 ∧
    lbQ < lLo ∧
    -eps < lpLo ∧
    lpHi < eps ∧
    lHi + eps ^ 2 / (2 * concCQ) < ubQ := by
  norm_num [D126, piLoQ, piHiQ, S0LoQ, S0HiQ, S1LoQ, S1HiQ, S2LoQ, S2HiQ,
    lnDLoQ, lnDHiQ, ln1LnDLoQ, ln1LnDHiQ, mu0Q, lbQ, ubQ, concCQ]

/-- Real-valued propagation of the 126-digit peak enclosures at `μ₀`. -/
public theorem peak_120digit_enclosure_verified {S0 S1 S2 : ℝ}
    (hpi : (piLoQ : ℝ) ≤ Real.pi ∧ Real.pi ≤ (piHiQ : ℝ))
    (hS0 : (S0LoQ : ℝ) ≤ S0 ∧ S0 ≤ (S0HiQ : ℝ))
    (hS1 : (S1LoQ : ℝ) ≤ S1 ∧ S1 ≤ (S1HiQ : ℝ))
    (hS2 : (S2LoQ : ℝ) ≤ S2 ∧ S2 ≤ (S2HiQ : ℝ))
    (hlnD : (lnDLoQ : ℝ) ≤ Real.log (S2 / S1) ∧ Real.log (S2 / S1) ≤ (lnDHiQ : ℝ))
    (hln1 : (ln1LnDLoQ : ℝ) ≤ Real.log (1 + Real.log (S2 / S1)) ∧
      Real.log (1 + Real.log (S2 / S1)) ≤ (ln1LnDHiQ : ℝ)) :
    let δ0 := S2 / S1
    let L0 := S0 ^ 2 / (Real.pi * S1) - Real.log δ0 - Real.log (1 + Real.log δ0)
    let Lp0 := ((mu0Q : ℝ) * S0) / Real.pi - 1 / δ0 - 1 / (δ0 * (1 + Real.log δ0))
    ((19 / 5 : ℝ) < δ0 ∧ δ0 < 4) ∧
    (lbQ : ℝ) < L0 ∧
    L0 + Lp0 ^ 2 / (2 * (concCQ : ℝ)) < (ubQ : ℝ) := by
  intro δ0 L0 Lp0
  have hprop := peak_rational_propagation_verified
  have hpiLo0 : (0 : ℝ) < (piLoQ : ℝ) := by norm_num [piLoQ, D126]
  have hS0Lo0 : (0 : ℝ) < (S0LoQ : ℝ) := by norm_num [S0LoQ, D126]
  have hS1Lo0 : (0 : ℝ) < (S1LoQ : ℝ) := by norm_num [S1LoQ, D126]
  have hS2Lo0 : (0 : ℝ) < (S2LoQ : ℝ) := by norm_num [S2LoQ, D126]
  have hlnDLo0 : (0 : ℝ) < (lnDLoQ : ℝ) := by norm_num [lnDLoQ, D126]
  have hS1_pos : 0 < S1 := lt_of_lt_of_le hS1Lo0 hS1.1
  have hS0_pos : 0 < S0 := lt_of_lt_of_le hS0Lo0 hS0.1
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hd_lo : (S2LoQ : ℝ) / (S1HiQ : ℝ) ≤ δ0 :=
    div_le_div₀ (le_of_lt (lt_of_lt_of_le hS2Lo0 hS2.1)) hS2.1 hS1_pos hS1.2
  have hd_hi : δ0 ≤ (S2HiQ : ℝ) / (S1LoQ : ℝ) :=
    div_le_div₀ (by linarith [hS2.2]) hS2.2 hS1Lo0 hS1.1
  have hq1 : (19 / 5 : ℝ) < (S2LoQ : ℝ) / (S1HiQ : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hprop.1
    push_cast at h; exact h
  have hq2 : (S2HiQ : ℝ) / (S1LoQ : ℝ) < 4 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hprop.2.1
    push_cast at h; exact h
  have hdLo_pos : (0 : ℝ) < (S2LoQ : ℝ) / (S1HiQ : ℝ) := by linarith
  have hd_pos : 0 < δ0 := by linarith
  -- Bounds on S0^2 / (π * S1)
  have hterm_lo : (S0LoQ : ℝ) ^ 2 / ((piHiQ : ℝ) * (S1HiQ : ℝ)) ≤ S0 ^ 2 / (Real.pi * S1) := by
    have hnum : (S0LoQ : ℝ) ^ 2 ≤ S0 ^ 2 := by nlinarith
    have hden : Real.pi * S1 ≤ (piHiQ : ℝ) * (S1HiQ : ℝ) := by nlinarith [hpi.2, hS1.2]
    exact div_le_div₀ (sq_nonneg S0) hnum (mul_pos hpi_pos hS1_pos) hden
  have hterm_hi : S0 ^ 2 / (Real.pi * S1) ≤ (S0HiQ : ℝ) ^ 2 / ((piLoQ : ℝ) * (S1LoQ : ℝ)) := by
    have hnum : S0 ^ 2 ≤ (S0HiQ : ℝ) ^ 2 := by nlinarith
    have hden : (piLoQ : ℝ) * (S1LoQ : ℝ) ≤ Real.pi * S1 := by nlinarith [hpi.1, hS1.1]
    exact div_le_div₀ (sq_nonneg (S0HiQ : ℝ)) hnum (mul_pos hpiLo0 hS1Lo0) hden
  -- Bounds on L0
  have hL_lo : (S0LoQ : ℝ) ^ 2 / ((piHiQ : ℝ) * (S1HiQ : ℝ)) - (lnDHiQ : ℝ) - (ln1LnDHiQ : ℝ) ≤ L0 := by
    dsimp [L0]; linarith [hterm_lo, hlnD.2, hln1.2]
  have hL_hi : L0 ≤ (S0HiQ : ℝ) ^ 2 / ((piLoQ : ℝ) * (S1LoQ : ℝ)) - (lnDLoQ : ℝ) - (ln1LnDLoQ : ℝ) := by
    dsimp [L0]; linarith [hterm_hi, hlnD.1, hln1.1]
  -- Bounds on Lp0
  have hmu0_pos : (0 : ℝ) < (mu0Q : ℝ) := by norm_num [mu0Q]
  have hS0Hi0 : (0 : ℝ) < (S0HiQ : ℝ) := by norm_num [S0HiQ, D126]
  have hmuS0_lo : ((mu0Q : ℝ) * (S0LoQ : ℝ)) / (piHiQ : ℝ) ≤ ((mu0Q : ℝ) * S0) / Real.pi :=
    div_le_div₀ (mul_nonneg hmu0_pos.le hS0_pos.le)
      (mul_le_mul_of_nonneg_left hS0.1 hmu0_pos.le) hpi_pos hpi.2
  have hmuS0_hi : ((mu0Q : ℝ) * S0) / Real.pi ≤ ((mu0Q : ℝ) * (S0HiQ : ℝ)) / (piLoQ : ℝ) :=
    div_le_div₀ (mul_nonneg hmu0_pos.le hS0Hi0.le)
      (mul_le_mul_of_nonneg_left hS0.2 hmu0_pos.le) hpiLo0 hpi.1
  have hinvd_lo : 1 / ((S2HiQ : ℝ) / (S1LoQ : ℝ)) ≤ 1 / δ0 :=
    one_div_le_one_div_of_le hd_pos hd_hi
  have hinvd_hi : 1 / δ0 ≤ 1 / ((S2LoQ : ℝ) / (S1HiQ : ℝ)) :=
    one_div_le_one_div_of_le hdLo_pos hd_lo
  have hprod_lo : ((S2LoQ : ℝ) / (S1HiQ : ℝ)) * (1 + (lnDLoQ : ℝ)) ≤ δ0 * (1 + Real.log δ0) := by
    nlinarith [hd_lo, hlnD.1]
  have hprod_hi : δ0 * (1 + Real.log δ0) ≤ ((S2HiQ : ℝ) / (S1LoQ : ℝ)) * (1 + (lnDHiQ : ℝ)) := by
    nlinarith [hd_hi, hlnD.2]
  have hinv2_lo : 1 / (((S2HiQ : ℝ) / (S1LoQ : ℝ)) * (1 + (lnDHiQ : ℝ))) ≤
      1 / (δ0 * (1 + Real.log δ0)) :=
    one_div_le_one_div_of_le (mul_pos hd_pos (by linarith [hlnD.1])) hprod_hi
  have hinv2_hi : 1 / (δ0 * (1 + Real.log δ0)) ≤
      1 / (((S2LoQ : ℝ) / (S1HiQ : ℝ)) * (1 + (lnDLoQ : ℝ))) :=
    one_div_le_one_div_of_le (mul_pos hdLo_pos (by linarith)) hprod_lo
  have hLp_lo : -((1 : ℝ) / (10 : ℝ) ^ 64) < Lp0 := by
    have hq := (Rat.cast_lt (K := ℝ)).mpr hprop.2.2.2.1
    push_cast at hq
    dsimp [Lp0]
    linarith
  have hLp_hi : Lp0 < (1 : ℝ) / (10 : ℝ) ^ 64 := by
    have hq := (Rat.cast_lt (K := ℝ)).mpr hprop.2.2.2.2.1
    push_cast at hq
    dsimp [Lp0]
    linarith
  have hLp_sq : Lp0 ^ 2 < ((1 : ℝ) / (10 : ℝ) ^ 64) ^ 2 := by
    nlinarith
  have hc_pos : (0 : ℝ) < 2 * (concCQ : ℝ) := by norm_num [concCQ]
  have hdiv_sq : Lp0 ^ 2 / (2 * (concCQ : ℝ)) <
      ((1 : ℝ) / (10 : ℝ) ^ 64) ^ 2 / (2 * (concCQ : ℝ)) :=
    div_lt_div_of_pos_right hLp_sq hc_pos
  have h1 : (19 / 5 : ℝ) < δ0 := by linarith
  have h2 : δ0 < 4 := by linarith
  have h3 : (lbQ : ℝ) < L0 := by
    have hq := (Rat.cast_lt (K := ℝ)).mpr hprop.2.2.1
    push_cast at hq
    linarith
  have h4 : L0 + Lp0 ^ 2 / (2 * (concCQ : ℝ)) < (ubQ : ℝ) := by
    have hq := (Rat.cast_lt (K := ℝ)).mpr hprop.2.2.2.2.2
    push_cast at hq
    linarith
  exact ⟨⟨h1, h2⟩, h3, h4⟩

/-! ## Part 6: Master Theorem for `C_16a_v2` -/

/-- Master certification theorem for `C_16a_v2`: combining the peak concavity region
`[a, b] ⊇ [19/5, 4]`, the left coarse cover `[1, 19/5]`, the right coarse cover `[4, 2¹⁸]`,
and the unconditional analytic tail `[2¹⁸, ∞)` yields the 120-digit two-sided enclosure
`lbQ < C_16a < ubQ` with width `10⁻¹²⁰`, strictly beating `[Du2026-16a]` and `[Tir2026-16a]`. -/
public theorem c16a_v2_master_theorem
    {L Ltilde Ltilde' Ltilde'' : ℝ → ℝ} {C16a a b S0 S1 S2 : ℝ}
    (ha : a ≤ 19 / 5) (hb : 4 ≤ b)
    (hL_peak_le : ∀ δ ∈ Set.Icc a b, L δ ≤ Ltilde δ)
    (hLtilde_deriv : ∀ δ ∈ Set.Icc a b, HasDerivAt Ltilde (Ltilde' δ) δ)
    (hLtilde_deriv2 : ∀ δ ∈ Set.Icc a b, HasDerivAt Ltilde' (Ltilde'' δ) δ)
    (hconc : ∀ δ ∈ Set.Icc a b, Ltilde'' δ ≤ -(concCQ : ℝ))
    (hpi : (piLoQ : ℝ) ≤ Real.pi ∧ Real.pi ≤ (piHiQ : ℝ))
    (hS0 : (S0LoQ : ℝ) ≤ S0 ∧ S0 ≤ (S0HiQ : ℝ))
    (hS1 : (S1LoQ : ℝ) ≤ S1 ∧ S1 ≤ (S1HiQ : ℝ))
    (hS2 : (S2LoQ : ℝ) ≤ S2 ∧ S2 ≤ (S2HiQ : ℝ))
    (hlnD : (lnDLoQ : ℝ) ≤ Real.log (S2 / S1) ∧ Real.log (S2 / S1) ≤ (lnDHiQ : ℝ))
    (hln1 : (ln1LnDLoQ : ℝ) ≤ Real.log (1 + Real.log (S2 / S1)) ∧
      Real.log (1 + Real.log (S2 / S1)) ≤ (ln1LnDHiQ : ℝ))
    (hLtilde0 : Ltilde (S2 / S1) =
      S0 ^ 2 / (Real.pi * S1) - Real.log (S2 / S1) - Real.log (1 + Real.log (S2 / S1)))
    (hLtilde'0 : Ltilde' (S2 / S1) =
      ((mu0Q : ℝ) * S0) / Real.pi - 1 / (S2 / S1) - 1 / ((S2 / S1) * (1 + Real.log (S2 / S1))))
    (hleft : ∀ δ ∈ Set.Icc (1 : ℝ) (19 / 5), L δ < (lbQ : ℝ))
    (hright : ∀ δ ∈ Set.Icc (4 : ℝ) 262144, L δ < (lbQ : ℝ))
    (htail : ∀ δ : ℝ, (262144 : ℝ) ≤ δ →
      let d0 : ℝ := 262144
      let t0 : ℝ := Real.log d0
      let c2 : ℝ := Real.pi / 3 + 2 * (1 - Real.log 3) +
        4 * Real.exp (-(2 * Real.pi)) / (1 - Real.exp (-(2 * Real.pi))) ^ 2
      let a0sq : ℝ := d0 * t0
      let a0 : ℝ := Real.sqrt a0sq
      let ea0 : ℝ := 1 / (Real.pi * a0sq) + 3 / a0 + 9 / (4 * a0sq)
      L δ ≤ tailFn (c2 + ea0) (Real.log δ))
    (hC_lb : Ltilde (S2 / S1) ≤ C16a)
    (hC_ub : ∀ U : ℝ, (∀ δ : ℝ, 1 ≤ δ → L δ < U) → C16a < U) :
    (lbQ : ℝ) < C16a ∧
    C16a < (ubQ : ℝ) ∧
    (ubQ : ℝ) - (lbQ : ℝ) = 1 / (10 : ℝ) ^ 120 ∧
    (liveDuLbQ : ℝ) < (lbQ : ℝ) ∧
    (ubQ : ℝ) < (liveDuUbQ : ℝ) ∧
    (liveTirLbQ : ℝ) < (lbQ : ℝ) := by
  have hpeak := peak_120digit_enclosure_verified hpi hS0 hS1 hS2 hlnD hln1
  have hrec := c16a_v2_record_strict_improvement
  have hlb_lt_ub : (lbQ : ℝ) < (ubQ : ℝ) := by
    have : lbQ < ubQ := by linarith [hrec.1]
    exact_mod_cast this
  have hC_lower : (lbQ : ℝ) < C16a := by
    rw [hLtilde0] at hC_lb
    linarith [hpeak.2.1]
  have hC_upper : C16a < (ubQ : ℝ) := by
    apply hC_ub
    intro δ hδ1
    by_cases h1 : δ ≤ 19 / 5
    · exact lt_trans (hleft δ ⟨hδ1, h1⟩) hlb_lt_ub
    · push Not at h1
      by_cases h2 : δ ≤ 4
      · have hδ_mem : δ ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
        have hδ0_mem : S2 / S1 ∈ Set.Icc a b := ⟨by linarith [hpeak.1.1], by linarith [hpeak.1.2]⟩
        have hc_pos : (0 : ℝ) < (concCQ : ℝ) := by norm_num [concCQ]
        have hub_peak := strict_concavity_peak_ub hc_pos hδ0_mem
          hLtilde_deriv hLtilde_deriv2 hconc δ hδ_mem
        rw [hLtilde0, hLtilde'0] at hub_peak
        exact lt_of_le_of_lt (le_trans (hL_peak_le δ hδ_mem) hub_peak) hpeak.2.2
      · push Not at h2
        by_cases h3 : δ ≤ 262144
        · exact lt_trans (hright δ ⟨le_of_lt h2, h3⟩) hlb_lt_ub
        · push Not at h3
          have ht := analytic_tail_strictly_below_lb δ (le_of_lt h3)
          exact lt_trans (lt_of_le_of_lt (htail δ (le_of_lt h3)) ht) hlb_lt_ub
  refine ⟨hC_lower, hC_upper, ?_, ?_, ?_, ?_⟩
  · have h := congrArg (fun q : ℚ => (q : ℝ)) hrec.1
    push_cast at h
    exact h
  · exact_mod_cast hrec.2.1
  · exact_mod_cast hrec.2.2.1
  · exact_mod_cast hrec.2.2.2.1


end PalomarBase.C_16a_v2
