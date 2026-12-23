import IGBlueprint.Lib.N36_3Lift
import IGBlueprint.Lib.N28_2AccessBoundary
import IGBlueprint.Lib.N21_3Had

/-!
Change of target for two radial Loewner chains. If a disk automorphism `μ` carries the domains of
one chain to those of another, after a time change `σ`, then the drivers and force points of the
second chain are the images of those of the first under the automorphisms
`g₂ ∘ μ ∘ g₁⁻¹`. No probability is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex Metric Polynomial
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadGen

/-! ## Disk automorphisms -/

def diskMob (a y : ℂ) : ℂ := (y - a) / (1 - (starRingEnd ℂ) a * y)

theorem diskMob_den {a y : ℂ} (ha : ‖a‖ < 1) (hy : ‖y‖ ≤ 1) :
    1 - (starRingEnd ℂ) a * y ≠ 0 := by
  intro h
  have h1 : ‖(starRingEnd ℂ) a * y‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h1
  have := mul_le_of_le_one_right (norm_nonneg a) hy
  linarith

theorem diskMob_norm_lt {a y : ℂ} (ha : ‖a‖ < 1) (hy : ‖y‖ < 1) : ‖diskMob a y‖ < 1 := by
  have hd := diskMob_den ha hy.le
  have h1 : normSq a < 1 := by
    rw [normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) ha two_ne_zero
  have h2 : normSq y < 1 := by
    rw [normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) hy two_ne_zero
  have key : normSq (y - a) < normSq (1 - (starRingEnd ℂ) a * y) := by
    have e : normSq (1 - (starRingEnd ℂ) a * y) - normSq (y - a) =
        (1 - normSq a) * (1 - normSq y) := by
      simp only [normSq_apply, sub_re, sub_im, one_re, one_im, mul_re, mul_im, conj_re, conj_im]
      ring
    have := mul_pos (sub_pos.2 h1) (sub_pos.2 h2)
    linarith
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at key
  rw [diskMob, norm_div, div_lt_one (norm_pos_iff.2 hd)]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) key

theorem mem_D_iff {z : ℂ} : z ∈ D ↔ ‖z‖ < 1 := by rw [D, mem_ball, dist_zero_right]

theorem diskMob_inv {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    diskMob a (diskMob (-a) z) = z := by
  have h1 : 1 - (starRingEnd ℂ) (-a) * z ≠ 0 := diskMob_den (by rwa [norm_neg]) hz.le
  rw [map_neg, neg_mul, sub_neg_eq_add] at h1
  have h2 : 1 - (starRingEnd ℂ) a * a ≠ 0 := diskMob_den ha ha.le
  unfold diskMob
  rw [map_neg, neg_mul, sub_neg_eq_add, sub_neg_eq_add]
  have h3 : (z + a) / (1 + (starRingEnd ℂ) a * z) - a =
      z * (1 - (starRingEnd ℂ) a * a) / (1 + (starRingEnd ℂ) a * z) := by
    rw [div_sub' h1]; congr 1; ring
  have h4 : 1 - (starRingEnd ℂ) a * ((z + a) / (1 + (starRingEnd ℂ) a * z)) =
      (1 - (starRingEnd ℂ) a * a) / (1 + (starRingEnd ℂ) a * z) := by
    rw [mul_div_assoc', one_sub_div h1]; congr 1; ring
  rw [h3, h4, div_div_div_cancel_right₀ h1, mul_div_cancel_right₀ _ h2]

theorem diskMob_differentiableOn {a : ℂ} (ha : ‖a‖ < 1) : DifferentiableOn ℂ (diskMob a) D :=
  fun y hy => ((differentiableAt_id.sub_const a).div
    ((differentiableAt_id.const_mul _).const_sub 1)
    (diskMob_den ha (mem_D_iff.1 hy).le)).differentiableWithinAt

/-- A bijective holomorphic self map of the disk is `λ (y - a) / (1 - conj a y)`. -/
theorem disk_automorphism {N : ℂ → ℂ} (hN : DifferentiableOn ℂ N D) (hb : BijOn N D D) {a : ℂ}
    (ha : a ∈ D) (h0 : N a = 0) : ∃ l : ℂ, ‖l‖ = 1 ∧ ∀ y ∈ D, N y = l * diskMob a y := by
  have ha1 := mem_D_iff.1 ha
  have hna : ‖-a‖ < 1 := by rwa [norm_neg]
  set T := diskMob (-a) with hT
  have hTm : MapsTo T D D := fun z hz => mem_D_iff.2 (diskMob_norm_lt hna (mem_D_iff.1 hz))
  have hTi : InjOn T D := fun z hz w hw h => by
    rw [← diskMob_inv ha1 (mem_D_iff.1 hz), ← diskMob_inv ha1 (mem_D_iff.1 hw), ← hT, h]
  have hTs : SurjOn T D D := fun y hy => by
    refine ⟨diskMob a y, mem_D_iff.2 (diskMob_norm_lt ha1 (mem_D_iff.1 hy)), ?_⟩
    have := diskMob_inv hna (mem_D_iff.1 hy)
    rwa [neg_neg] at this
  set R := N ∘ T with hR
  have hRb : BijOn R D D := hb.comp ⟨hTm, hTi, hTs⟩
  have hRd : DifferentiableOn ℂ R D := hN.comp (diskMob_differentiableOn hna) hTm
  have h00 : (0 : ℂ) ∈ D := mem_D_iff.2 (by simp)
  have hR0 : R 0 = 0 := by
    have : T 0 = a := by simp [hT, diskMob]
    rw [hR, Function.comp_apply, this, h0]
  set G := Function.invFunOn R D with hG
  have hGd : DifferentiableOn ℂ G D := by
    have := IGBlueprint.Lib.N28_2.differentiableOn_invFunOn_ball hRd hRb.injOn
    rwa [show R '' ball 0 1 = D from hRb.image_eq] at this
  have hGm : MapsTo G D D := fun y hy => Function.invFunOn_mem (hRb.surjOn hy)
  have hGR : ∀ z ∈ D, G (R z) = z := fun z hz => hRb.injOn.leftInvOn_invFunOn hz
  have hG0 : G 0 = 0 := by have := hGR 0 h00; rwa [hR0] at this
  have hle : ∀ z ∈ D, ‖R z‖ = ‖z‖ := by
    intro z hz
    refine le_antisymm (Complex.norm_le_norm_of_mapsTo_ball (R := 1) hRd
      (fun y hy => ball_subset_closedBall (hRb.mapsTo hy)) hR0 (mem_D_iff.1 hz)) ?_
    have := Complex.norm_le_norm_of_mapsTo_ball (R := 1) hGd
      (fun y hy => ball_subset_closedBall (hGm hy)) hG0 (mem_D_iff.1 (hRb.mapsTo hz))
    rwa [hGR z hz] at this
  have hz0 : (1 / 2 : ℂ) ∈ D := mem_D_iff.2 (by norm_num)
  obtain ⟨C, hC, hE⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
    (f := R) (c := 0) (R₁ := 1) (R₂ := 1) hRd
    (fun y hy => by rw [hR0]; exact ball_subset_closedBall (hRb.mapsTo hy))
    ⟨1 / 2, hz0, by
      rw [dslope_of_ne _ (by norm_num : (1 / 2 : ℂ) ≠ 0), slope_def_field, hR0, sub_zero,
        sub_zero, norm_div, hle _ hz0, div_self (by norm_num), div_one]⟩
  rw [div_one] at hC
  refine ⟨C, hC, fun y hy => ?_⟩
  have hm : diskMob a y ∈ D := mem_D_iff.2 (diskMob_norm_lt ha1 (mem_D_iff.1 hy))
  have h1 : T (diskMob a y) = y := by
    have := diskMob_inv hna (mem_D_iff.1 hy)
    rwa [neg_neg] at this
  have h2 := hE hm
  simp only [hR0, zero_add, sub_zero, smul_eq_mul] at h2
  rw [hR, Function.comp_apply, h1] at h2
  rw [h2, mul_comm]

/-! ## The differentiated conjugacy -/

/-- The velocity of `l · diskMob a` at `y`, when `y` moves with the radial flow with driver `ω`. -/
def mobVel (a a' l l' ω y : ℂ) : ℂ :=
  l' * diskMob a y + l *
    (((y * (ω + y) / (ω - y) - a') * (1 - (starRingEnd ℂ) a * y) -
      (y - a) * (-((starRingEnd ℂ) a' * y + (starRingEnd ℂ) a * (y * (ω + y) / (ω - y))))) /
      (1 - (starRingEnd ℂ) a * y) ^ 2)

theorem mob_ode {a a' l l' ω1 ω2 : ℂ} {s : ℝ} {S : Set ℂ} (hS : S.Infinite) (hSD : S ⊆ D)
    (ha : ‖a‖ < 1) (hl : ‖l‖ = 1) (hω1 : ‖ω1‖ = 1) (hω2 : ‖ω2‖ = 1)
    (h : ∀ y ∈ S, (s : ℂ) * (l * diskMob a y * (ω2 + l * diskMob a y) /
      (ω2 - l * diskMob a y)) = mobVel a a' l l' ω1 y) :
    ω2 = l * diskMob a ω1 ∧ s = ((1 - ‖a‖ ^ 2) / ‖ω1 - a‖ ^ 2) ^ 2 ∧
      ∀ y : ℂ, ‖y‖ = 1 → y ≠ ω1 → (s : ℂ) * (l * diskMob a y * (ω2 + l * diskMob a y) /
        (ω2 - l * diskMob a y)) = mobVel a a' l l' ω1 y := by
  set ac := (starRingEnd ℂ) a with hac
  set ac' := (starRingEnd ℂ) a' with hac'
  set N : ℂ[X] := 1 - C ac * X with hN
  set E : ℂ[X] := C l' * (X - C a) * N + C l * (-(C a') * N + (X - C a) * C ac' * X) with hE
  set L : ℂ[X] := E * (C ω1 - X) + C (l * (1 - a * ac)) * X * (C ω1 + X) with hL
  set Q : ℂ[X] := C ω2 * N - C l * (X - C a) with hQ
  set Z : ℂ[X] := C ((s : ℂ) * l) * (X - C a) * (C ω2 * N + C l * (X - C a)) * N with hZ
  set P : ℂ[X] := L * Q - Z * (C ω1 - X) with hP
  have hl0 : l ≠ 0 := norm_pos_iff.1 (by rw [hl]; exact one_pos)
  have hω10 : ω1 ≠ 0 := norm_pos_iff.1 (by rw [hω1]; exact one_pos)
  have haa : a * ac = (normSq a : ℂ) := mul_conj a
  have hns : normSq a < 1 := by
    rw [normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) ha two_ne_zero
  have h1a : 1 - a * ac ≠ 0 := by
    rw [haa]; exact_mod_cast (sub_pos.2 hns).ne'
  -- the two sides over common denominators
  have hside : ∀ y : ℂ, 1 - ac * y ≠ 0 → ω1 - y ≠ 0 → Q.eval y ≠ 0 →
      (s : ℂ) * (l * diskMob a y * (ω2 + l * diskMob a y) / (ω2 - l * diskMob a y)) =
        Z.eval y / ((1 - ac * y) ^ 2 * Q.eval y) ∧
      mobVel a a' l l' ω1 y = L.eval y / ((1 - ac * y) ^ 2 * (ω1 - y)) := by
    intro y hNy hωy hQy
    have hQe : Q.eval y = ω2 * (1 - ac * y) - l * (y - a) := by
      simp [hQ, hN]
    have hsub : ω2 - l * diskMob a y = Q.eval y / (1 - ac * y) := by
      rw [hQe, diskMob, ← hac, eq_comm, div_eq_iff hNy, sub_mul, mul_assoc,
        div_mul_cancel₀ _ hNy]
    have hadd : ω2 + l * diskMob a y = (ω2 * (1 - ac * y) + l * (y - a)) / (1 - ac * y) := by
      rw [diskMob, ← hac, eq_comm, div_eq_iff hNy, add_mul, mul_assoc, div_mul_cancel₀ _ hNy]
    constructor
    · rw [hsub, hadd, diskMob, ← hac]
      simp only [hZ, hN, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one]
      field_simp
    · rw [mobVel, diskMob, ← hac, ← hac']
      simp only [hL, hE, hN, eval_mul, eval_add, eval_sub, eval_neg, eval_C, eval_X, eval_one]
      field_simp
      ring
  have hroot : ∀ y ∈ S, P.eval y = 0 := by
    intro y hy
    have hy1 := mem_D_iff.1 (hSD hy)
    have hNy : 1 - ac * y ≠ 0 := diskMob_den ha hy1.le
    have hωy : ω1 - y ≠ 0 := sub_ne_zero.2 fun hc => by rw [← hc, hω1] at hy1; exact lt_irrefl _ hy1
    have hY : ‖l * diskMob a y‖ < 1 := by
      rw [norm_mul, hl, one_mul]; exact diskMob_norm_lt ha hy1
    have hQy : Q.eval y ≠ 0 := by
      have hne : ω2 - l * diskMob a y ≠ 0 := sub_ne_zero.2 fun hc => by
        rw [← hc, hω2] at hY; exact lt_irrefl _ hY
      have e : Q.eval y = (ω2 - l * diskMob a y) * (1 - ac * y) := by
        simp only [hQ, hN, diskMob, ← hac, eval_mul, eval_sub, eval_C, eval_X, eval_one]
        field_simp
      rw [e]; exact mul_ne_zero hne hNy
    obtain ⟨e1, e2⟩ := hside y hNy hωy hQy
    have h' := h y hy
    rw [e1, e2, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hNy) hQy)
      (mul_ne_zero (pow_ne_zero 2 hNy) hωy)] at h'
    have h'' : L.eval y * Q.eval y = Z.eval y * (ω1 - y) := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hNy)
      linear_combination -h'
    simp only [hP, eval_sub, eval_mul, eval_C, eval_X]
    rw [h'', sub_self]
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hS.mono fun y hy => hroot y hy)
  have hω1a : ω1 - a ≠ 0 := sub_ne_zero.2 fun hc => by rw [← hc, hω1] at ha; exact lt_irrefl _ ha
  have hN1 : 1 - ac * ω1 ≠ 0 := diskMob_den ha hω1.le
  have hLω : L.eval ω1 = l * (1 - a * ac) * ω1 * (2 * ω1) := by
    simp [hL, two_mul]
  have hQ1 : Q.eval ω1 = 0 := by
    have h1 := congrArg (eval ω1) hP0
    simp only [hP, eval_sub, eval_mul, eval_C, eval_X, sub_self,
      mul_zero, sub_zero, eval_zero] at h1
    refine (mul_eq_zero.1 h1).resolve_left ?_
    rw [hLω]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hl0 h1a) hω10) (mul_ne_zero two_ne_zero hω10)
  have hQ1' : ω2 * (1 - ac * ω1) = l * (ω1 - a) := by
    have : Q.eval ω1 = ω2 * (1 - ac * ω1) - l * (ω1 - a) := by simp [hQ, hN]
    rw [this] at hQ1; exact sub_eq_zero.1 hQ1
  set c := ω2 * ac + l with hc
  have hcω : ω2 + l * a = c * ω1 := by rw [hc]; linear_combination hQ1'
  have hQc : Q = C c * (C ω1 - X) := by
    have e : Q = C (ω2 + l * a) - C c * X := by
      rw [hQ, hN, hc]; simp only [map_add, map_mul]; ring
    rw [e, hcω, map_mul]; ring
  have hcN : c * (1 - ac * ω1) = l * (1 - a * ac) := by
    apply mul_right_cancel₀ hω10
    linear_combination (-(1 - ac * ω1)) * hcω + hQ1'
  have hR : L * C c - Z = 0 := by
    have h1 : (C ω1 - X) * (L * C c - Z) = 0 := by
      rw [← hP0, hP, hQc]; ring
    refine (mul_eq_zero.1 h1).resolve_left fun h2 => ?_
    have := congrArg (fun p : ℂ[X] => p.coeff 1) (sub_eq_zero.1 h2)
    simp [coeff_C] at this
  have hs : (s : ℂ) * (normSq (ω1 - a) : ℂ) ^ 2 = (1 - a * ac) ^ 2 := by
    have h1 := congrArg (eval ω1) hR
    simp only [eval_sub, eval_mul, eval_C, eval_zero, hLω, hZ, eval_add, hN,
      eval_X, eval_one] at h1
    rw [hQ1'] at h1
    have hmod : (1 - ac * ω1) * (ω1 - a) = ω1 * (normSq (ω1 - a) : ℂ) := by
      have hω : ω1 * (starRingEnd ℂ) ω1 = 1 := by
        rw [mul_conj, normSq_eq_norm_sq, hω1]; norm_num
      rw [← mul_conj (ω1 - a), map_sub, ← hac]
      linear_combination (-(ω1 - a)) * hω
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hl0) (pow_ne_zero 2 hω10))
    have h2 : l * (1 - a * ac) ^ 2 * ω1 ^ 2 = (s : ℂ) * l * ((1 - ac * ω1) * (ω1 - a)) ^ 2 := by
      have h3 : 2 * (l * (1 - a * ac) * ω1 ^ 2 * c) =
          2 * ((s : ℂ) * l * (ω1 - a) * (l * (ω1 - a)) * (1 - ac * ω1)) := by
        linear_combination h1
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hl0)
      linear_combination (1 - ac * ω1) * h3 - 2 * l * (1 - a * ac) * ω1 ^ 2 * hcN
    rw [hmod] at h2
    have h4 : l * (ω1 ^ 2 * ((s : ℂ) * (normSq (ω1 - a) : ℂ) ^ 2)) =
        l * (ω1 ^ 2 * (1 - a * ac) ^ 2) := by linear_combination -h2
    linear_combination 2 * h4
  have hnz : normSq (ω1 - a) ≠ 0 := fun h0 => hω1a (normSq_eq_zero.1 h0)
  have hs' : s * normSq (ω1 - a) ^ 2 = (1 - normSq a) ^ 2 := by
    rw [haa] at hs; exact_mod_cast hs
  refine ⟨?_, ?_, ?_⟩
  · rw [diskMob, ← hac, mul_div_assoc', eq_div_iff hN1]; exact hQ1'
  · rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, div_pow, eq_div_iff (pow_ne_zero 2 hnz)]
    exact hs'
  · intro y hy hyω
    have hNy : 1 - ac * y ≠ 0 := diskMob_den ha hy.le
    have hωy : ω1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm hyω)
    have hc0 : c ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hcN
      exact mul_ne_zero hl0 h1a hcN.symm
    have hQy : Q.eval y ≠ 0 := by
      rw [hQc]; simpa using mul_ne_zero hc0 hωy
    obtain ⟨e1, e2⟩ := hside y hNy hωy hQy
    rw [e1, e2, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hNy) hQy)
      (mul_ne_zero (pow_ne_zero 2 hNy) hωy)]
    have h1 := congrArg (eval y) hR
    simp only [hP, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at h1
    have h2 : Q.eval y = c * (ω1 - y) := by rw [hQc]; simp
    rw [h2]
    linear_combination (-(1 - ac * y) ^ 2 * (ω1 - y)) * h1

/-! ## Elementary facts on the radial flow -/

theorem radialDomain_subset_D (W : Angle) (t : ℝ≥0) : radialDomain W t ⊆ D := by
  rintro z ⟨y, hy⟩
  have := hy.2.1 ⟨le_refl (0 : ℝ), t.coe_nonneg⟩
  rwa [hy.1] at this

theorem differentiableOn_radialMap {W : Angle} {t : ℝ≥0}
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (t : ℝ))) :
    DifferentiableOn ℂ (radialMap W t) (radialDomain W t) := by
  have h := IGBlueprint.Lib.N28_2.differentiableOn_invFunOn_ball (g := radialInv W t)
    (radialInv_differentiableOn hW) (injOn_radialInv hW)
  rw [show radialInv W t '' ball 0 1 = radialDomain W t from (bijOn_radialInv hW).image_eq] at h
  refine h.congr fun z hz => ?_
  have hex : ∃ v ∈ ball (0 : ℂ) 1, radialInv W t v = z := (bijOn_radialInv hW).surjOn hz
  have h1 := Function.invFunOn_mem hex
  have h2 := Function.invFunOn_eq hex
  have h3 := (invOn_radial hW).1 h1
  rwa [h2] at h3

theorem radialDomain_zero (W : Angle) : radialDomain W 0 = D := by
  refine (radialDomain_subset_D W 0).antisymm fun z hz => ⟨fun _ => z, rfl, fun _ _ => hz, ?_⟩
  intro u hu
  have e : Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ) = {0} := by simp
  rw [e] at hu ⊢
  rw [mem_singleton_iff] at hu
  subst hu
  exact HasFDerivWithinAt.singleton

theorem radialMap_zero_time {W : Angle} {z : ℂ} (hz : z ∈ D) : radialMap W 0 z = z := by
  rw [← radialDomain_zero W] at hz
  obtain ⟨y, hy⟩ := hz
  rw [radialMap_eq hy, NNReal.coe_zero, hy.1]

theorem re_radQ_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (radQ z).re := by
  have hne : 1 - z ≠ 0 := sub_ne_zero.2 fun h => by rw [← h, norm_one] at hz; exact lt_irrefl _ hz
  have hn : normSq z < 1 := by
    rw [normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
  have e : (radQ z).re = (1 - normSq z) / normSq (1 - z) := by
    rw [radQ, div_re, ← add_div]
    congr 1
    simp only [normSq_apply, add_re, one_re, add_im, one_im, sub_re, sub_im]
    ring
  rw [e]
  exact div_pos (sub_pos.2 hn) (normSq_pos.2 hne)

theorem radQ_mul_cis (y : ℂ) (w : ℝ) : radQ (y * cis (-w)) = (cis w + y) / (cis w - y) := by
  have h : cis (-w) = (cis w)⁻¹ := by
    unfold cis; rw [ofReal_neg, neg_mul, exp_neg]
  have h0 : cis w ≠ 0 := exp_ne_zero _
  rw [radQ, h]
  field_simp

theorem norm_cis_one (w : ℝ) : ‖cis w‖ = 1 := by unfold cis; exact norm_exp_ofReal_mul_I w

theorem cis_add (u v : ℝ) : cis (u + v) = cis u * cis v := by
  unfold cis; rw [ofReal_add, add_mul, exp_add]

theorem radQ_cis {θ : ℝ} (h : cis θ ≠ 1) :
    (1 + cis θ) / (1 - cis θ) = I * (Real.cot (θ / 2) : ℂ) := by
  set e := exp ((θ / 2 : ℝ) * I) with he
  have he0 : e ≠ 0 := exp_ne_zero _
  have hsq : cis θ = e ^ 2 := by
    rw [he, ← exp_nat_mul]; unfold cis; congr 1; push_cast; ring
  have h1 : 1 - e ^ 2 ≠ 0 := by rw [← hsq]; exact sub_ne_zero.2 (Ne.symm h)
  have hinv : e⁻¹ - e ≠ 0 := by
    have : e⁻¹ - e = (1 - e ^ 2) / e := by field_simp
    rw [this]; exact div_ne_zero h1 he0
  have hcot : (Real.cot (θ / 2) : ℂ) = cos (θ / 2 : ℝ) / sin (θ / 2 : ℝ) := by
    rw [Real.cot_eq_cos_div_sin, ofReal_div, ofReal_cos, ofReal_sin]
  have hcos : cos (θ / 2 : ℝ) = (e + e⁻¹) / 2 := by
    rw [cos, he, neg_mul, exp_neg]
  have hsin : sin (θ / 2 : ℝ) = (e⁻¹ - e) * I / 2 := by
    rw [sin, he, neg_mul, exp_neg]
  rw [hcot, hcos, hsin, hsq]
  have h2 : (e⁻¹ - e) * I ≠ 0 := mul_ne_zero hinv I_ne_zero
  field_simp
  ring

/-- `cot` is decreasing on `(0, π)`. -/
theorem sub_mul_cot_sub_nonpos {x y : ℝ} (hx : x ∈ Ioo 0 π) (hy : y ∈ Ioo 0 π) :
    (x - y) * (Real.cot x - Real.cot y) ≤ 0 := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have h2 := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have e : Real.cot x - Real.cot y = -(Real.sin (x - y) / (Real.sin x * Real.sin y)) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_sub]
    field_simp
    ring
  rw [e, mul_neg, neg_nonpos, mul_div_assoc']
  refine div_nonneg ?_ (mul_pos h1 h2).le
  rcases le_total y x with h | h
  · exact mul_nonneg (sub_nonneg.2 h)
      (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 h) (by linarith [hx.2, hy.1]))
  · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) ?_
    have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 h) (by linarith [hy.2, hx.1])
    rw [show x - y = -(y - x) by ring, Real.sin_neg]; linarith

theorem lipschitzOnWith_of_C1 {f f' : ℝ → ℂ} {a b : ℝ}
    (h : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x) (hc : ContinuousOn f' (Icc a b)) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨M.toNNReal, (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le h fun x hx => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  exact (hM x hx).trans (Real.le_coe_toNNReal M)

/-! ## The change of target -/

/-- If `μ` carries the domains of the first chain to those of the second after the time change `σ`,
then the gap of the second chain is the image of the gap of the first under the lift of the disk
automorphism `g₂ ∘ μ ∘ g₁⁻¹`; in particular the two gaps are at `0`, at `2π` or inside at the same
times. -/
theorem change_of_target {W1 W2 X1 X2 : Angle} {t : ℝ≥0} {σ : ℝ≥0 → ℝ≥0} {μ : ℂ → ℂ} {c1 c2 : ℝ}
    (hW1 : Continuous W1) (hW2 : Continuous W2) (hX1 : Continuous X1) (hX2 : Continuous X2)
    (hσ : ContinuousOn σ (Icc 0 t)) (hmono : MonotoneOn σ (Icc 0 t)) (hσ0 : σ 0 = 0)
    (hμd : DifferentiableOn ℂ μ D) (hμ : BijOn μ D D)
    (hdom : ∀ s ≤ t, BijOn μ (radialDomain W1 s) (radialDomain W2 (σ s)))
    (hV1 : ∀ s ≤ t, W1 s + X1 s = c1 + cotInt X1 s) (hn1 : (∀ᵐ u ∂volume.restrict (Icc 0 (t : ℝ)), X1 u.toNNReal ∈ Ioo 0 (2 * π)) ∧
      IntervalIntegrable (fun u : ℝ => Real.cot (X1 u.toNNReal / 2)) volume 0 t)
    (hV2 : ∀ r ≤ σ t, W2 r + X2 r = c2 + cotInt X2 r) (hn2 : (∀ᵐ u ∂volume.restrict (Icc 0 (σ t : ℝ)), X2 u.toNNReal ∈ Ioo 0 (2 * π)) ∧
      IntervalIntegrable (fun u : ℝ => Real.cot (X2 u.toNNReal / 2)) volume 0 (σ t))
    (hinit : (X1 0 = X2 0 ∧ (X1 0 = 0 ∨ X1 0 = 2 * π)) ∨
      (Tendsto μ (𝓝[D] (cis (W1 0 + X1 0))) (𝓝 (cis (W2 0 + X2 0))) ∧
        X1 0 ∈ Ioo 0 (2 * π) ∧ X2 0 ∈ Ioo 0 (2 * π))) :
    (∀ s ≤ t, (X1 s = 0 ↔ X2 (σ s) = 0) ∧ (X1 s = 2 * π ↔ X2 (σ s) = 2 * π) ∧
      (X1 s ∈ Ioo 0 (2 * π) ↔ X2 (σ s) ∈ Ioo 0 (2 * π))) ∧
    (0 < t → ∀ s ≤ t, ∃ l a : ℂ, ‖l‖ = 1 ∧ ‖a‖ < 1 ∧
      (∀ z ∈ radialDomain W1 s, radialMap W2 (σ s) (μ z) = l * diskMob a (radialMap W1 s z)) ∧
      cis (W2 (σ s) + X2 (σ s)) = l * diskMob a (cis (W1 s + X1 s))) := by
  rcases eq_zero_or_pos t with ht | ht0
  · refine ⟨?_, fun h => absurd h (ht ▸ lt_irrefl _)⟩
    intro s hs
    have hs0 : s = 0 := nonpos_iff_eq_zero.1 (ht ▸ hs)
    subst hs0
    rw [hσ0]
    rcases hinit with ⟨h, -⟩ | ⟨-, h1, h2⟩
    · rw [h]; exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
    · exact ⟨⟨fun h => absurd h h1.1.ne', fun h => absurd h h2.1.ne'⟩,
        ⟨fun h => absurd h h1.2.ne, fun h => absurd h h2.2.ne⟩,
        ⟨fun _ => h2, fun _ => h1⟩⟩
  have htR : (0 : ℝ) < t := ht0
  set T : ℝ := (t : ℝ) with hTdef
  set S : ℝ := (σ t : ℝ) with hSdef
  set σr : ℝ → ℝ := fun x => (σ x.toNNReal : ℝ) with hσr
  have hW1c : ∀ b : ℝ≥0, ContinuousOn (fun r : ℝ => W1 r.toNNReal) (Icc 0 (b : ℝ)) := fun b =>
    (hW1.comp continuous_real_toNNReal).continuousOn
  have hW2c : ∀ b : ℝ≥0, ContinuousOn (fun r : ℝ => W2 r.toNNReal) (Icc 0 (b : ℝ)) := fun b =>
    (hW2.comp continuous_real_toNNReal).continuousOn
  have hNN : ∀ x ∈ Icc (0 : ℝ) T, x.toNNReal ≤ t := fun x hx => by
    rw [Real.toNNReal_le_iff_le_coe]; exact hx.2
  have hσle : ∀ x ∈ Icc (0 : ℝ) T, σ x.toNNReal ≤ σ t := fun x hx =>
    hmono ⟨zero_le, hNN x hx⟩ ⟨zero_le, le_rfl⟩ (hNN x hx)
  have hσmaps : MapsTo σr (Icc 0 T) (Icc 0 S) := fun x hx =>
    ⟨(σ _).coe_nonneg, NNReal.coe_le_coe.2 (hσle x hx)⟩
  have hσnn : ∀ x : ℝ, (σr x).toNNReal = σ x.toNNReal := fun x => Real.toNNReal_coe
  have hσrc : ContinuousOn σr (Icc 0 T) :=
    NNReal.continuous_coe.comp_continuousOn (hσ.comp continuous_real_toNNReal.continuousOn
      fun x hx => ⟨zero_le, hNN x hx⟩)
  have hσr0 : σr 0 = 0 := by simp [hσr, hσ0]
  -- the point sent to the second target and an auxiliary point
  have h0D : (0 : ℂ) ∈ D := mem_D_iff.2 (by simp)
  obtain ⟨p, hpD, hp0⟩ := hμ.surjOn h0D
  have hpU : ∀ s ≤ t, p ∈ radialDomain W1 s := by
    intro s hs
    obtain ⟨q, hq, hq0⟩ := (hdom s hs).surjOn (zero_mem_radialDomain (hW2c (σ s)))
    have : q = p := hμ.injOn (radialDomain_subset_D _ _ hq) hpD (hq0.trans hp0.symm)
    exact this ▸ hq
  have hUo : IsOpen (radialDomain W1 t) := isOpen_radialDomain (hW1c t)
  have hUinf : (radialDomain W1 t).Infinite :=
    infinite_of_mem_nhds p (hUo.mem_nhds (hpU t le_rfl))
  obtain ⟨z1, hz1U, hz1p⟩ := (hUinf.diff (finite_singleton p)).nonempty
  rw [mem_singleton_iff] at hz1p
  have hz1D := radialDomain_subset_D _ _ hz1U
  set w1 := μ z1 with hw1
  have hw10 : w1 ≠ 0 := fun h => hz1p (hμ.injOn hz1D hpD (h.trans hp0.symm))
  have hw1U : w1 ∈ radialDomain W2 (σ t) := (hdom t le_rfl).mapsTo hz1U
  obtain ⟨yp, hyp⟩ := hpU t le_rfl
  obtain ⟨yz, hyz⟩ := hz1U
  obtain ⟨Yw, hYw⟩ := hw1U
  have hsub : ∀ x ∈ Icc (0 : ℝ) T, ∀ (z : ℂ) (y : ℝ → ℂ), DiskSol W1 t z y →
      radialMap W1 x.toNNReal z = y x := fun x hx z y hy => by
    rw [IGBlueprint.Lib.N21_3.radialMap_eq_of_le hy (hNN x hx), Real.coe_toNNReal _ hx.1]
  have hYsub : ∀ x ∈ Icc (0 : ℝ) T, ∀ (z : ℂ) (y : ℝ → ℂ), DiskSol W2 (σ t) z y →
      radialMap W2 (σ x.toNNReal) z = y (σr x) := fun x hx z y hy =>
    IGBlueprint.Lib.N21_3.radialMap_eq_of_le hy (hσle x hx)
  have hypD : ∀ x ∈ Icc (0 : ℝ) T, ‖yp x‖ < 1 := fun x hx => mem_D_iff.1 (hyp.2.1 hx)
  have hyzD : ∀ x ∈ Icc (0 : ℝ) T, ‖yz x‖ < 1 := fun x hx => mem_D_iff.1 (hyz.2.1 hx)
  have hYwD : ∀ x ∈ Icc (0 : ℝ) T, ‖Yw (σr x)‖ < 1 := fun x hx =>
    mem_D_iff.1 (hYw.2.1 (hσmaps hx))
  have hzU : ∀ x ∈ Icc (0 : ℝ) T, z1 ∈ radialDomain W1 x.toNNReal := fun x hx => by
    refine ⟨yz, hyz.1, hyz.2.1.mono_left (Icc_subset_Icc_right ?_) , fun u hu => ?_⟩
    · exact NNReal.coe_le_coe.2 (hNN x hx)
    have h1 : ((x.toNNReal : ℝ≥0) : ℝ) ≤ T := NNReal.coe_le_coe.2 (hNN x hx)
    exact (hyz.2.2 u ⟨hu.1, hu.2.trans h1⟩).mono (Icc_subset_Icc_right h1)
  have hm0 : ∀ x ∈ Icc (0 : ℝ) T, diskMob (yp x) (yz x) ≠ 0 := fun x hx => by
    rw [diskMob]
    refine div_ne_zero (sub_ne_zero.2 fun h => hz1p ?_) (diskMob_den (hypD x hx) (hyzD x hx).le)
    rw [← radialInv_radialMap (hzU x hx), ← radialInv_radialMap (hpU _ (hNN x hx)),
      hsub x hx z1 yz hyz, hsub x hx p yp hyp, h]
  -- the conjugating automorphism at each time
  have haut : ∀ x ∈ Icc (0 : ℝ) T, ∃ l : ℂ, ‖l‖ = 1 ∧ ∀ z ∈ radialDomain W1 x.toNNReal,
      radialMap W2 (σ x.toNNReal) (μ z) = l * diskMob (yp x) (radialMap W1 x.toNNReal z) := by
    intro x hx
    set s := x.toNNReal with hs
    have hst := hNN x hx
    have hb1 := bijOn_radialInv (hW1c s)
    have hb3 : BijOn (radialMap W2 (σ s)) (radialDomain W2 (σ s)) D :=
      (invOn_radial (hW2c (σ s))).symm.bijOn
        (fun z hz => IGBlueprint.Lib.radialMap_mem hz)
        (bijOn_radialInv (hW2c (σ s))).mapsTo
    set N := radialMap W2 (σ s) ∘ (μ ∘ radialInv W1 s) with hN
    have hNb : BijOn N D D := hb3.comp ((hdom s hst).comp hb1)
    have hNd : DifferentiableOn ℂ N D := by
      refine (differentiableOn_radialMap (hW2c (σ s))).comp ?_ ((hdom s hst).mapsTo.comp hb1.mapsTo)
      exact hμd.comp (radialInv_differentiableOn (hW1c s))
        (fun z hz => radialDomain_subset_D _ _ (hb1.mapsTo hz))
    have haD : radialMap W1 s p ∈ D := IGBlueprint.Lib.radialMap_mem (hpU s hst)
    have hNa : N (radialMap W1 s p) = 0 := by
      rw [hN, Function.comp_apply, Function.comp_apply, radialInv_radialMap (hpU s hst), hp0,
        radialMap_zero (hW2c (σ s))]
    obtain ⟨l, hl, h⟩ := disk_automorphism hNd hNb haD hNa
    refine ⟨l, hl, fun z hz => ?_⟩
    have := h _ (IGBlueprint.Lib.radialMap_mem hz)
    rw [hN, Function.comp_apply, Function.comp_apply, radialInv_radialMap hz] at this
    rw [this, hsub x hx p yp hyp]
  set lam : ℝ → ℂ := fun x => Yw (σr x) / diskMob (yp x) (yz x) with hlam
  have hlamY : ∀ x ∈ Icc (0 : ℝ) T, Yw (σr x) = lam x * diskMob (yp x) (yz x) := fun x hx => by
    rw [hlam]; exact (div_mul_cancel₀ _ (hm0 x hx)).symm
  have hlam1 : ∀ x ∈ Icc (0 : ℝ) T, ‖lam x‖ = 1 ∧ ∀ z ∈ radialDomain W1 x.toNNReal,
      radialMap W2 (σ x.toNNReal) (μ z) =
        lam x * diskMob (yp x) (radialMap W1 x.toNNReal z) := by
    intro x hx
    obtain ⟨l, hl, h⟩ := haut x hx
    have e : lam x = l := by
      have h1 := h z1 (hzU x hx)
      rw [← hw1, hYsub x hx w1 Yw hYw, hsub x hx z1 yz hyz] at h1
      rw [hlam]; simp only []; rw [h1, mul_div_cancel_right₀ _ (hm0 x hx)]
    rw [e]; exact ⟨hl, h⟩
  -- derivatives of the first chain
  set ω1 : ℝ → ℂ := fun x => cis (W1 x.toNNReal) with hω1
  set ω2 : ℝ → ℂ := fun x => cis (W2 (σ x.toNNReal)) with hω2
  have hω1c : ContinuousOn ω1 (Icc 0 T) :=
    (continuous_exp.comp ((continuous_ofReal.comp
      (hW1.comp continuous_real_toNNReal)).mul continuous_const)).continuousOn
  have hω2c : ContinuousOn ω2 (Icc 0 T) :=
    continuous_exp.comp_continuousOn ((continuous_ofReal.comp_continuousOn
      (hW2.comp_continuousOn (hσ.comp continuous_real_toNNReal.continuousOn
        fun x hx => ⟨zero_le, hNN x hx⟩))).mul continuousOn_const)
  have hflow : ∀ (z : ℂ) (y : ℝ → ℂ), DiskSol W1 t z y → ∀ x ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt y (y x * (ω1 x + y x) / (ω1 x - y x)) (Icc 0 T) x := fun z y hy x hx => by
    have h := hy.2.2 x hx
    rwa [radQ_mul_cis, mul_div_assoc'] at h
  set vel : (ℝ → ℂ) → ℝ → ℂ := fun y x => y x * (ω1 x + y x) / (ω1 x - y x) with hvel
  have hvelc : ∀ (z : ℂ) (y : ℝ → ℂ), DiskSol W1 t z y → ContinuousOn (vel y) (Icc 0 T) := by
    intro z y hy
    have hyc : ContinuousOn y (Icc 0 T) := fun x hx => (hflow z y hy x hx).continuousWithinAt
    refine (hyc.mul (hω1c.add hyc)).div (hω1c.sub hyc) fun x hx => sub_ne_zero.2 fun h => ?_
    have := mem_D_iff.1 (hy.2.1 hx)
    rw [← h] at this
    simp only [hω1, norm_cis_one, lt_self_iff_false] at this
  have hypc : ContinuousOn yp (Icc 0 T) := fun x hx => (hflow p yp hyp x hx).continuousWithinAt
  have hyzc : ContinuousOn yz (Icc 0 T) := fun x hx => (hflow z1 yz hyz x hx).continuousWithinAt
  -- the velocity of `diskMob (yp ·) (y ·)`
  set dm : (ℝ → ℂ) → ℝ → ℂ := fun y x =>
    ((vel y x - vel yp x) * (1 - (starRingEnd ℂ) (yp x) * y x) -
      (y x - yp x) * (-((starRingEnd ℂ) (vel yp x) * y x + (starRingEnd ℂ) (yp x) * vel y x))) /
      (1 - (starRingEnd ℂ) (yp x) * y x) ^ 2 with hdm
  have hmder : ∀ (z : ℂ) (y : ℝ → ℂ), DiskSol W1 t z y → ∀ x ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => diskMob (yp u) (y u)) (dm y x) (Icc 0 T) x := by
    intro z y hy x hx
    have ha := hflow p yp hyp x hx
    have hz := hflow z y hy x hx
    have hstar : HasDerivWithinAt (fun u => (starRingEnd ℂ) (yp u))
        ((starRingEnd ℂ) (vel yp x)) (Icc 0 T) x := ha.star
    have hden := (hstar.mul hz).const_sub 1
    exact (hz.sub ha).div hden (diskMob_den (hypD x hx) (mem_D_iff.1 (hy.2.1 hx)).le)
  have hmc : ContinuousOn (fun x => diskMob (yp x) (yz x)) (Icc 0 T) := fun x hx =>
    (hmder z1 yz hyz x hx).continuousWithinAt
  have hdmc : ContinuousOn (dm yz) (Icc 0 T) := by
    have hsp : ContinuousOn (fun x => (starRingEnd ℂ) (yp x)) (Icc 0 T) :=
      continuous_conj.comp_continuousOn hypc
    have hsv : ContinuousOn (fun x => (starRingEnd ℂ) (vel yp x)) (Icc 0 T) :=
      continuous_conj.comp_continuousOn (hvelc p yp hyp)
    have hv1 := hvelc p yp hyp
    have hv2 := hvelc z1 yz hyz
    have hden : ContinuousOn (fun x => 1 - (starRingEnd ℂ) (yp x) * yz x) (Icc 0 T) :=
      continuousOn_const.sub (hsp.mul hyzc)
    refine (((hv2.sub hv1).mul hden).sub ((hyzc.sub hypc).mul
      ((hsv.mul hyzc).add (hsp.mul hv2)).neg)).div (hden.pow 2) fun x hx => ?_
    exact pow_ne_zero 2 (diskMob_den (hypD x hx) (hyzD x hx).le)
  -- the time change is differentiable
  have hYw0 : ∀ r ∈ Icc (0 : ℝ) S, Yw r ≠ 0 := fun r hr =>
    IGBlueprint.Lib.N21_3.diskSol_ne_zero hYw hw10 hr
  set hfun : ℝ → ℝ := fun r => Real.log ‖Yw r‖ with hhfun
  set hder : ℝ → ℝ := fun r => (radQ (Yw r * cis (-W2 r.toNNReal))).re with hhder
  have hhd : ∀ r ∈ Icc (0 : ℝ) S, HasDerivWithinAt hfun (hder r) (Icc 0 S) r := fun r hr =>
    IGBlueprint.Lib.N21_3.hasDerivWithinAt_log_norm_diskSol hYw hw10 hr
  have hhpos : ∀ r ∈ Icc (0 : ℝ) S, 0 < hder r := fun r hr => by
    refine re_radQ_pos ?_
    rw [norm_mul, norm_cis_one, mul_one]
    exact mem_D_iff.1 (hYw.2.1 hr)
  have hhmono : StrictMonoOn hfun (Icc 0 S) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := hder) (convex_Icc 0 S)
      (fun r hr => (hhd r hr).continuousWithinAt) (fun r hr => ?_) (fun r hr => ?_)
    · exact (hhd r (interior_subset hr)).mono interior_subset
    · exact hhpos r (interior_subset hr)
  set kfun : ℝ → ℝ := fun x => Real.log ‖diskMob (yp x) (yz x)‖ with hkfun
  have hhk : ∀ x ∈ Icc (0 : ℝ) T, hfun (σr x) = kfun x := fun x hx => by
    simp only [hhfun, hkfun]
    rw [hlamY x hx, norm_mul, (hlam1 x hx).1, one_mul]
  have hkd : ∀ x ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt kfun (dm yz x / diskMob (yp x) (yz x)).re (Icc 0 T) x := by
    intro x hx
    have hm := hmder z1 yz hyz x hx
    have hq : HasDerivWithinAt (fun u => diskMob (yp u) (yz u) / diskMob (yp x) (yz x))
        (dm yz x / diskMob (yp x) (yz x)) (Icc 0 T) x := hm.div_const _
    have h1 : diskMob (yp x) (yz x) / diskMob (yp x) (yz x) = 1 := div_self (hm0 x hx)
    have hlog := hq.clog_real (h1 ▸ one_mem_slitPlane)
    rw [h1, div_one] at hlog
    have hre := (reCLM.hasFDerivAt.comp_hasDerivWithinAt x hlog).add_const (kfun x)
    have e : ∀ u ∈ Icc (0 : ℝ) T, kfun u =
        reCLM (log (diskMob (yp u) (yz u) / diskMob (yp x) (yz x))) + kfun x := by
      intro u hu
      simp only [reCLM_apply, log_re, norm_div, hkfun]
      rw [Real.log_div (norm_ne_zero_iff.2 (hm0 u hu)) (norm_ne_zero_iff.2 (hm0 x hx))]
      ring
    exact hre.congr e (e x hx)
  set σ' : ℝ → ℝ := fun x => (dm yz x / diskMob (yp x) (yz x)).re / hder (σr x) with hσ'
  have hσd : ∀ x ∈ Icc (0 : ℝ) T, HasDerivWithinAt σr (σ' x) (Icc 0 T) x := fun x hx =>
    hasDerivWithinAt_of_comp_eq (h := hfun) (k := kfun) (B := Icc 0 S) (hσrc x hx) hσmaps
      hhmono.injOn (hhd _ (hσmaps hx)) (hhpos _ (hσmaps hx)).ne' hhk hx (hkd x hx)
  -- the derivative of the rotation
  set vel2 : ℝ → ℂ := fun x =>
    (σ' x : ℂ) * (Yw (σr x) * (ω2 x + Yw (σr x)) / (ω2 x - Yw (σr x))) with hvel2
  have hflow2 : ∀ (z : ℂ) (y : ℝ → ℂ), DiskSol W2 (σ t) z y → ∀ x ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => y (σr u))
        ((σ' x : ℂ) * (y (σr x) * (ω2 x + y (σr x)) / (ω2 x - y (σr x)))) (Icc 0 T) x := by
    intro z y hy x hx
    have h := hy.2.2 _ (hσmaps hx)
    rw [radQ_mul_cis, mul_div_assoc', hσnn] at h
    have := h.scomp x (hσd x hx) hσmaps
    rwa [Complex.real_smul] at this
  set lam' : ℝ → ℂ := fun x => (vel2 x * diskMob (yp x) (yz x) - Yw (σr x) * dm yz x) /
    diskMob (yp x) (yz x) ^ 2 with hlam'
  have hlamd : ∀ x ∈ Icc (0 : ℝ) T, HasDerivWithinAt lam (lam' x) (Icc 0 T) x := fun x hx =>
    (hflow2 w1 Yw hYw x hx).div (hmder z1 yz hyz x hx) (hm0 x hx)
  -- the conjugacy, differentiated
  have hode : ∀ x ∈ Icc (0 : ℝ) T,
      ω2 x = lam x * diskMob (yp x) (ω1 x) ∧
        σ' x = ((1 - ‖yp x‖ ^ 2) / ‖ω1 x - yp x‖ ^ 2) ^ 2 ∧
        ∀ y : ℂ, ‖y‖ = 1 → y ≠ ω1 x →
          (σ' x : ℂ) * (lam x * diskMob (yp x) y * (ω2 x + lam x * diskMob (yp x) y) /
            (ω2 x - lam x * diskMob (yp x) y)) =
          mobVel (yp x) (vel yp x) (lam x) (lam' x) (ω1 x) y := by
    intro x hx
    have hxU := hNN x hx
    refine mob_ode (S := radialMap W1 x.toNNReal '' radialDomain W1 t) (a' := vel yp x)
      ?_ ?_ (hypD x hx) (hlam1 x hx).1 (norm_cis_one _) (norm_cis_one _) ?_
    · refine hUinf.image fun a ha b hb h => ?_
      have hmem : ∀ z ∈ radialDomain W1 t, z ∈ radialDomain W1 x.toNNReal := by
        rintro z ⟨y, hy⟩
        have h1 : ((x.toNNReal : ℝ≥0) : ℝ) ≤ T := NNReal.coe_le_coe.2 hxU
        exact ⟨y, hy.1, hy.2.1.mono_left (Icc_subset_Icc_right h1),
          fun u hu => (hy.2.2 u ⟨hu.1, hu.2.trans h1⟩).mono (Icc_subset_Icc_right h1)⟩
      rw [← radialInv_radialMap (hmem a ha), ← radialInv_radialMap (hmem b hb), h]
    · rintro y ⟨z, ⟨y0, hy0⟩, rfl⟩
      rw [hsub x hx z y0 hy0]
      exact hy0.2.1 hx
    rintro y ⟨z, hz, rfl⟩
    have hzD := radialDomain_subset_D _ _ hz
    obtain ⟨y0, hy0⟩ := hz
    obtain ⟨Y0, hY0⟩ := (hdom t le_rfl).mapsTo ⟨y0, hy0⟩
    rw [hsub x hx z y0 hy0]
    have heq : ∀ u ∈ Icc (0 : ℝ) T, Y0 (σr u) = lam u * diskMob (yp u) (y0 u) := by
      intro u hu
      have hzu : z ∈ radialDomain W1 u.toNNReal := by
        have h1 : ((u.toNNReal : ℝ≥0) : ℝ) ≤ T := NNReal.coe_le_coe.2 (hNN u hu)
        exact ⟨y0, hy0.1, hy0.2.1.mono_left (Icc_subset_Icc_right h1),
          fun v hv => (hy0.2.2 v ⟨hv.1, hv.2.trans h1⟩).mono (Icc_subset_Icc_right h1)⟩
      have h := (hlam1 u hu).2 z hzu
      rwa [hYsub u hu _ Y0 hY0, hsub u hu z y0 hy0] at h
    have h1 := hflow2 _ Y0 hY0 x hx
    have h2 := (hlamd x hx).mul (hmder z y0 hy0 x hx)
    have h3 := (uniqueDiffOn_Icc htR x hx).eq_deriv _ h1 (h2.congr heq (heq x hx))
    rw [heq x hx] at h3
    exact h3
  -- the lift
  set ℓ : ℝ → ℝ := fun x => W2 (σ x.toNNReal) - circleLift (yp x) (W1 x.toNNReal) with hℓ
  have hexpℓ : ∀ x ∈ Icc (0 : ℝ) T, exp (ℓ x * I) = lam x := by
    intro x hx
    have hne : diskMob (yp x) (ω1 x) ≠ 0 := by
      rw [diskMob]
      refine div_ne_zero (sub_ne_zero.2 fun h => ?_)
        (diskMob_den (hypD x hx) (norm_cis_one _).le)
      have := hypD x hx
      rw [← h] at this
      simp only [hω1, norm_cis_one, lt_self_iff_false] at this
    have e : exp (ℓ x * I) = ω2 x / diskMob (yp x) (ω1 x) := by
      have h1 : exp (circleLift (yp x) (W1 x.toNNReal) * I) = diskMob (yp x) (ω1 x) :=
        exp_circleLift (hypD x hx) _
      rw [← h1]
      simp only [hℓ, hω2, cis, ofReal_sub, sub_mul, exp_sub]
    rw [e, (hode x hx).1, mul_div_cancel_right₀ _ hne]
  set V1f : ℝ → ℝ := fun x => c1 + ∫ u in (0 : ℝ)..x, Real.cot (X1 u.toNNReal / 2) with hV1f
  have hV1eq : ∀ x ∈ Icc (0 : ℝ) T, V1f x = W1 x.toNNReal + X1 x.toNNReal := fun x hx => by
    have h := hV1 _ (hNN x hx)
    rw [cotInt, Real.coe_toNNReal _ hx.1] at h
    exact h.symm
  have hc1 : IntervalIntegrable (fun u : ℝ => Real.cot (X1 u.toNNReal / 2)) volume 0 T :=
    hn1.2
  have hV1ac : AbsolutelyContinuousOnInterval V1f 0 T :=
    (LipschitzWith.const c1).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hc1.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc)
  set Vt : ℝ → ℝ := fun x => ℓ x + circleLift (yp x) (V1f x) with hVt
  have hexpV : ∀ x ∈ Icc (0 : ℝ) T,
      exp (Vt x * I) = lam x * diskMob (yp x) (cis (V1f x)) := fun x hx => by
    simp only [hVt, ofReal_add, add_mul, exp_add]
    rw [hexpℓ x hx, exp_circleLift (hypD x hx)]
    rfl
  -- `Vt` is absolutely continuous
  have hℓc : ContinuousOn ℓ (Icc 0 T) := by
    refine (hW2.comp_continuousOn (hσ.comp continuous_real_toNNReal.continuousOn
      fun x hx => ⟨zero_le, hNN x hx⟩)).sub ?_
    have hf : ContinuousOn (fun x => 1 - yp x * exp (-((W1 x.toNNReal : ℂ) * I))) (Icc 0 T) :=
      continuousOn_const.sub (hypc.mul (continuous_exp.comp (((continuous_ofReal.comp
        (hW1.comp continuous_real_toNNReal)).mul continuous_const).neg)).continuousOn)
    refine (hW1.comp continuous_real_toNNReal).continuousOn.add (continuousOn_const.mul ?_)
    exact fun x hx => (continuousAt_arg (Or.inl (circleLift_re (hypD x hx) _))).comp_continuousWithinAt
      (f := fun y => 1 - yp y * cexp (-(↑(W1 y.toNNReal) * I))) (hf x hx)
  have hlamc : ContinuousOn lam (Icc 0 T) := fun x hx => (hlamd x hx).continuousWithinAt
  have hlam0 : ∀ x ∈ Icc (0 : ℝ) T, lam x ≠ 0 := fun x hx =>
    norm_pos_iff.1 (by rw [(hlam1 x hx).1]; exact one_pos)
  have hσ'c : ContinuousOn σ' (Icc 0 T) := by
    have h : ContinuousOn (fun x => ((1 - ‖yp x‖ ^ 2) / ‖ω1 x - yp x‖ ^ 2) ^ 2) (Icc 0 T) := by
      refine ((continuousOn_const.sub (hypc.norm.pow 2)).div ((hω1c.sub hypc).norm.pow 2)
        fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => ?_))).pow 2
      have := hypD x hx
      rw [← h] at this
      simp only [hω1, norm_cis_one, lt_self_iff_false] at this
    exact h.congr fun x hx => (hode x hx).2.1
  have hlam'c : ContinuousOn lam' (Icc 0 T) := by
    have hY : ContinuousOn (fun x => Yw (σr x)) (Icc 0 T) := fun x hx =>
      (hflow2 w1 Yw hYw x hx).continuousWithinAt
    have hv : ContinuousOn vel2 (Icc 0 T) := by
      refine (continuous_ofReal.comp_continuousOn hσ'c).mul
        ((hY.mul (hω2c.add hY)).div (hω2c.sub hY) fun x hx => sub_ne_zero.2 fun h => ?_)
      have := hYwD x hx
      rw [← h] at this
      simp only [hω2, norm_cis_one, lt_self_iff_false] at this
    exact ((hv.mul hmc).sub (hY.mul hdmc)).div (hmc.pow 2) fun x hx => pow_ne_zero 2 (hm0 x hx)
  have hℓd : ∀ x ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt ℓ (lam' x / lam x).im (Icc 0 T) x := fun x hx =>
    hasDerivWithinAt_of_exp_lift hx (hℓc x hx) hexpℓ (hlamd x hx)
  have huI : uIcc (0 : ℝ) T = Icc 0 T := uIcc_of_le htR.le
  have hℓac : AbsolutelyContinuousOnInterval ℓ 0 T := by
    have hc : ContinuousOn (fun x => (lam' x / lam x).im) (Icc 0 T) :=
      continuous_im.comp_continuousOn (hlam'c.div hlamc hlam0)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    have : LipschitzOnWith M.toNNReal ℓ (Icc 0 T) :=
      (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hℓd fun x hx => by
        rw [← NNReal.coe_le_coe, coe_nnnorm]
        exact (hM x hx).trans (Real.le_coe_toNNReal M)
    exact (huI.symm ▸ this).absolutelyContinuousOnInterval
  obtain ⟨Ka, hKa⟩ := lipschitzOnWith_of_C1 (hflow p yp hyp) (hvelc p yp hyp)
  have hclac : AbsolutelyContinuousOnInterval (fun x => circleLift (yp x) (V1f x)) 0 T := by
    obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 htR.le) hypc.norm
    set r := ‖yp x0‖ with hr
    have hr1 : r < 1 := hypD x0 hx0
    have hre : LipschitzOnWith Ka (fun x => (yp x).re) (uIcc 0 T) := by
      rw [huI]
      exact LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
        rw [Real.dist_eq, ← sub_re]
        exact (abs_re_le_norm _).trans (by rw [← dist_eq_norm]; exact hKa.dist_le_mul x hx y hy)
    have him : LipschitzOnWith Ka (fun x => (yp x).im) (uIcc 0 T) := by
      rw [huI]
      exact LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
        rw [Real.dist_eq, ← sub_im]
        exact (abs_im_le_norm _).trans (by rw [← dist_eq_norm]; exact hKa.dist_le_mul x hx y hy)
    refine absolutelyContinuousOnInterval_of_dist_le (C := 1 + 2 / (1 - r))
      hre.absolutelyContinuousOnInterval him.absolutelyContinuousOnInterval hV1ac
      fun x hx y hy => ?_
    rw [huI] at hx hy
    have h := circleLift_dist_le (a := yp x) (b := yp y) (hmax hx) (hmax hy) hr1 (V1f x) (V1f y)
    simp only [Real.dist_eq]
    refine h.trans ?_
    have h1 : ‖yp x - yp y‖ ≤ |(yp x).re - (yp y).re| + |(yp x).im - (yp y).im| := by
      rw [← sub_re, ← sub_im]; exact norm_le_abs_re_add_abs_im _
    have hr0 : 0 ≤ r := norm_nonneg _
    have hk : 0 ≤ 2 / (1 - r) := div_nonneg two_pos.le (by linarith)
    have h2 : ‖yp x - yp y‖ + r * |V1f x - V1f y| ≤
        |(yp x).re - (yp y).re| + |(yp x).im - (yp y).im| + |V1f x - V1f y| :=
      add_le_add h1 (mul_le_of_le_one_left (abs_nonneg _) hr1.le)
    have h3 := mul_le_mul_of_nonneg_left h2 hk
    nlinarith [abs_nonneg ((yp x).re - (yp y).re), abs_nonneg ((yp x).im - (yp y).im)]
  have hVac : AbsolutelyContinuousOnInterval Vt 0 T := hℓac.add hclac
  -- the second force point, in the time of the first chain
  set g : ℝ → ℝ := fun u => σ' u * Real.cot (X2 (σ u.toNNReal) / 2) with hg
  have hσ'pos : ∀ x ∈ Icc (0 : ℝ) T, 0 < σ' x := fun x hx => by
    rw [(hode x hx).2.1]
    have h1 : 0 < 1 - ‖yp x‖ ^ 2 :=
      sub_pos.2 (pow_lt_one₀ (norm_nonneg _) (hypD x hx) two_ne_zero)
    have h2 : ‖ω1 x - yp x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => by
      have := hypD x hx
      rw [← h] at this
      simp only [hω1, norm_cis_one, lt_self_iff_false] at this)
    exact pow_pos (div_pos h1 (pow_two_pos_of_ne_zero h2)) 2
  have hσmono : StrictMonoOn σr (Icc 0 T) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := σ') (convex_Icc 0 T) hσrc
      (fun x hx => ?_) (fun x hx => ?_)
    · exact (hσd x (interior_subset hx)).mono interior_subset
    · exact hσ'pos x (interior_subset hx)
  have himg : ∀ x ∈ Icc (0 : ℝ) T, σr '' Icc 0 x = Icc 0 (σr x) := by
    intro x hx
    have hsub' : Icc (0 : ℝ) x ⊆ Icc 0 T := Icc_subset_Icc_right hx.2
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨(σ _).coe_nonneg, hσmono.monotoneOn (hsub' hu) hx hu.2⟩
    · have := intermediate_value_Icc hx.1 (hσrc.mono hsub')
      rwa [hσr0] at this
  have hchange : ∀ x ∈ Icc (0 : ℝ) T, ∀ f : ℝ → ℝ,
      (IntegrableOn f (Icc 0 (σr x)) ↔
        IntegrableOn (fun u => σ' u * f (σr u)) (Icc 0 x)) ∧
      ∫ r in Icc 0 (σr x), f r = ∫ u in Icc 0 x, σ' u * f (σr u) := by
    intro x hx f
    have hsub' : Icc (0 : ℝ) x ⊆ Icc 0 T := Icc_subset_Icc_right hx.2
    have hd : ∀ u ∈ Icc (0 : ℝ) x, HasDerivWithinAt σr (σ' u) (Icc 0 x) u := fun u hu =>
      (hσd u (hsub' hu)).mono hsub'
    have hinj := hσmono.injOn.mono hsub'
    have e : EqOn (fun u => |σ' u| • f (σr u)) (fun u => σ' u * f (σr u)) (Icc 0 x) :=
      fun u hu => by simp only [smul_eq_mul, abs_of_pos (hσ'pos u (hsub' hu))]
    constructor
    · rw [← himg x hx, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hd hinj]
      exact integrableOn_congr_fun e measurableSet_Icc
    · rw [← himg x hx, integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd hinj]
      exact setIntegral_congr_fun measurableSet_Icc e
  have hTm : T ∈ Icc (0 : ℝ) T := right_mem_Icc.2 htR.le
  have hσrT : σr T = S := by simp only [hσr, hTdef, hSdef, Real.toNNReal_coe]
  have hc2 : IntervalIntegrable (fun u : ℝ => Real.cot (X2 u.toNNReal / 2)) volume 0 S :=
    hn2.2
  have hgi : IntervalIntegrable g volume 0 T := by
    have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le (σ t).coe_nonneg).1 hc2
    rw [← hSdef, ← hσrT] at h1
    have h2 := (hchange T hTm _).1.1 h1
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le htR.le).2 (h2.congr_fun (fun u _ => ?_)
      measurableSet_Icc)
    simp only [hg, hσnn]
  set G : ℝ → ℝ := fun x => c2 + ∫ u in (0 : ℝ)..x, g u with hG
  have hGV : ∀ x ∈ Icc (0 : ℝ) T,
      G x = W2 (σ x.toNNReal) + X2 (σ x.toNNReal) := by
    intro x hx
    have h := hV2 _ (hσle x hx)
    rw [cotInt] at h
    rw [h, hG]
    show c2 + ∫ u in (0 : ℝ)..x, g u = c2 + ∫ u in (0 : ℝ)..σr x, Real.cot (X2 u.toNNReal / 2)
    congr 1
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le (σ _).coe_nonneg,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
      (hchange x hx (fun r => Real.cot (X2 r.toNNReal / 2))).2]
    refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
    simp only [hg, hσnn]
  have hGac : AbsolutelyContinuousOnInterval G 0 T :=
    (LipschitzWith.const c2).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hgi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc)
  -- the second gap is inside at almost every time of the first chain
  have hX2ae : ∀ᵐ u ∂volume.restrict (Icc 0 T), X2 (σ u.toNNReal) ∈ Ioo 0 (2 * π) := by
    set Nb : Set ℝ := {r | X2 r.toNNReal ∉ Ioo 0 (2 * π)} with hNb
    have hNm : MeasurableSet Nb :=
      ((hX2.comp continuous_real_toNNReal).measurable measurableSet_Ioo).compl
    set f : ℝ → ℝ := Nb.indicator fun _ => 1 with hf
    have hf0 : f =ᵐ[volume.restrict (Icc 0 S)] 0 := by
      filter_upwards [hn2.1] with r hr
      exact indicator_of_notMem (not_not_intro hr) _
    have hfi : IntegrableOn f (Icc 0 (σr T)) := by
      rw [hσrT]
      exact (integrable_zero _ _ _).congr hf0.symm
    have h1 := (hchange T hTm f).1.1 hfi
    have h2 := (hchange T hTm f).2
    rw [hσrT, integral_congr_ae hf0] at h2
    simp only [Pi.zero_apply, integral_zero] at h2
    have h3 : 0 ≤ᵐ[volume.restrict (Icc 0 T)] fun u => σ' u * f (σr u) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact mul_nonneg (hσ'pos u hu).le (indicator_nonneg (fun _ _ => zero_le_one) _)
    filter_upwards [(setIntegral_eq_zero_iff_of_nonneg_ae h3 h1).1 h2.symm,
      ae_restrict_mem measurableSet_Icc] with u hu huI'
    by_contra hc
    have hm : σr u ∈ Nb := by
      simp only [hNb, mem_setOf_eq, hσnn]; exact hc
    simp only [Pi.zero_apply, hf, indicator_of_mem hm, mul_one] at hu
    exact (hσ'pos u huI').ne' hu
  -- uniqueness
  set Df : ℝ → ℝ := fun x => Vt x - G x with hDf
  have hF : ∀ x ∈ Icc (0 : ℝ) T,
      Vt x - W2 (σ x.toNNReal) =
        circleLift (yp x) (V1f x) - circleLift (yp x) (W1 x.toNNReal) := fun x _ => by
    simp only [hVt, hℓ]; ring
  have hinside : ∀ (a : ℂ), ‖a‖ < 1 → ∀ w θ : ℝ,
      (θ = 0 → circleLift a (w + θ) - circleLift a w = 0) ∧
      (circleLift a (w + θ) - circleLift a w = 0 ↔ θ = 0) ∧
      (circleLift a (w + θ) - circleLift a w = 2 * π ↔ θ = 2 * π) ∧
      (circleLift a (w + θ) - circleLift a w ∈ Ioo 0 (2 * π) ↔ θ ∈ Ioo 0 (2 * π)) := by
    intro a ha w θ
    have hsm := circleLift_strictMono ha
    have h2 := circleLift_add_two_pi a w
    refine ⟨fun h => by rw [h, add_zero, sub_self], ?_, ?_, ?_⟩
    · rw [sub_eq_zero, hsm.injective.eq_iff, add_eq_left]
    · rw [sub_eq_iff_eq_add', ← h2, hsm.injective.eq_iff, add_right_inj]
    · rw [mem_Ioo, mem_Ioo, sub_pos, sub_lt_iff_lt_add', ← h2, hsm.lt_iff_lt, hsm.lt_iff_lt,
        lt_add_iff_pos_right, add_lt_add_iff_left]
  have hX1ae : ∀ᵐ u ∂volume.restrict (Icc 0 T), X1 u.toNNReal ∈ Ioo 0 (2 * π) := hn1.1
  have hDd : ∀ᵐ u ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun x => Df x * Df x) (deriv (fun x => Df x * Df x) u) u ∧
        deriv (fun x => Df x * Df x) u ≤ 0 := by
    have hI1 := hc1.ae_hasDerivAt_integral
    have hI2 := hgi.ae_hasDerivAt_integral
    have hne : ∀ᵐ u : ℝ, u ≠ 0 ∧ u ≠ T := by
      have h1 : ∀ᵐ u : ℝ, u ≠ 0 := by simp [ae_iff]
      have h2 : ∀ᵐ u : ℝ, u ≠ T := by simp [ae_iff]
      exact h1.and h2
    filter_upwards [hX1ae, hX2ae, ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hI1,
      ae_restrict_of_ae hI2, ae_restrict_of_ae hne] with u h1 h2 hu h3 h4 h5
    have hint : Icc (0 : ℝ) T ∈ 𝓝 u :=
      Icc_mem_nhds (lt_of_le_of_ne hu.1 (Ne.symm h5.1)) (lt_of_le_of_ne hu.2 h5.2)
    have hV1d : HasDerivAt V1f (Real.cot (X1 u.toNNReal / 2)) u :=
      (h3 (huI.symm ▸ hu) 0 left_mem_uIcc).const_add c1
    have hGd : HasDerivAt G (g u) u := (h4 (huI.symm ▸ hu) 0 left_mem_uIcc).const_add c2
    set θ := X1 u.toNNReal with hθ
    have hcisθ : cis θ ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
      have hn' : θ = n * (2 * π) := by
        have := congrArg im hn
        simpa using this
      have h6 : (0 : ℝ) < n := by
        by_contra hc
        exact absurd h1.1 (not_lt.2 (by
          rw [hn']; exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (by positivity)))
      have h7 : (n : ℝ) < 1 := by
        by_contra hc
        exact absurd h1.2 (not_lt.2 (by
          rw [hn']; exact le_mul_of_one_le_left (by positivity) (not_lt.1 hc)))
      have h8 : 0 < n := by exact_mod_cast h6
      have h9 : n < 1 := by exact_mod_cast h7
      omega
    have hV1u : cis (V1f u) = ω1 u * cis θ := by
      rw [hV1eq u hu, cis_add]
    set y := cis (V1f u) with hy
    have hyω : y ≠ ω1 u := fun h => hcisθ (by
      have h0 : ω1 u ≠ 0 := exp_ne_zero _
      exact mul_left_cancel₀ h0 (by rw [← hV1u, h, mul_one]))
    have hyd : HasDerivAt (fun x => cis (V1f x)) (y * (ω1 u + y) / (ω1 u - y)) u := by
      have h := ((hV1d.ofReal_comp).mul_const I).cexp
      refine h.congr_deriv ?_
      have h0 : ω1 u ≠ 0 := exp_ne_zero _
      have h1' : 1 - cis θ ≠ 0 := sub_ne_zero.2 (Ne.symm hcisθ)
      have e : y * (ω1 u + y) / (ω1 u - y) = y * ((1 + cis θ) / (1 - cis θ)) := by
        rw [mul_div_assoc, hV1u]
        congr 1
        rw [show ω1 u + ω1 u * cis θ = ω1 u * (1 + cis θ) by ring,
          show ω1 u - ω1 u * cis θ = ω1 u * (1 - cis θ) by ring, mul_div_mul_left _ _ h0]
      rw [e, radQ_cis hcisθ, mul_comm I]
      rfl
    have hP : HasDerivWithinAt (fun x => lam x * diskMob (yp x) (cis (V1f x)))
        (mobVel (yp u) (vel yp u) (lam u) (lam' u) (ω1 u) y) (Icc 0 T) u := by
      have ha := hflow p yp hyp u hu
      have hstar : HasDerivWithinAt (fun x => (starRingEnd ℂ) (yp x))
          ((starRingEnd ℂ) (vel yp u)) (Icc 0 T) u := ha.star
      have hz := hyd.hasDerivWithinAt (s := Icc 0 T)
      have hden := (hstar.mul hz).const_sub 1
      have hm := (hz.sub ha).div hden (diskMob_den (hypD u hu) (norm_cis_one _).le)
      have := (hlamd u hu).mul hm
      exact this
    set P := Vt u - W2 (σ u.toNNReal) with hPd
    set Qg := X2 (σ u.toNNReal) with hQg
    have hPI : P ∈ Ioo 0 (2 * π) := by
      rw [hPd, hF u hu, hV1eq u hu]
      exact ((hinside (yp u) (hypD u hu) _ _).2.2.2).2 h1
    have hcisP : cis P ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
      have hn' : P = n * (2 * π) := by
        have := congrArg im hn
        simpa using this
      have h6 : (0 : ℝ) < n := by
        by_contra hc
        exact absurd hPI.1 (not_lt.2 (by
          rw [hn']; exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (by positivity)))
      have h7 : (n : ℝ) < 1 := by
        by_contra hc
        exact absurd hPI.2 (not_lt.2 (by
          rw [hn']; exact le_mul_of_one_le_left (by positivity) (not_lt.1 hc)))
      have h8 : 0 < n := by exact_mod_cast h6
      have h9 : n < 1 := by exact_mod_cast h7
      omega
    have hY : lam u * diskMob (yp u) y = ω2 u * cis P := by
      rw [← hexpV u hu, hPd]
      change cis (Vt u) = cis (W2 (σ u.toNNReal)) * cis (Vt u - W2 (σ u.toNNReal))
      rw [← cis_add]; congr 1; ring
    have hVd : HasDerivWithinAt Vt (σ' u * Real.cot (P / 2)) (Icc 0 T) u := by
      have hcont : ContinuousWithinAt Vt (Icc 0 T) u := by
        have := hVac.continuousOn
        rw [huI] at this
        exact this u hu
      have h := hasDerivWithinAt_of_exp_lift hu hcont hexpV hP
      refine h.congr_deriv ?_
      have hPx : lam u * diskMob (yp u) y ≠ 0 := by
        rw [hY]; exact mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)
      have hode3 := (hode u hu).2.2 y (norm_cis_one _) hyω
      have h0 : ω2 u ≠ 0 := exp_ne_zero _
      have e : (ω2 u + lam u * diskMob (yp u) y) / (ω2 u - lam u * diskMob (yp u) y) =
          I * (Real.cot (P / 2) : ℂ) := by
        rw [hY, show ω2 u + ω2 u * cis P = ω2 u * (1 + cis P) by ring,
          show ω2 u - ω2 u * cis P = ω2 u * (1 - cis P) by ring, mul_div_mul_left _ _ h0,
          radQ_cis hcisP]
      have e2 : mobVel (yp u) (vel yp u) (lam u) (lam' u) (ω1 u) y /
          (lam u * diskMob (yp u) y) = ((σ' u * Real.cot (P / 2) : ℝ) : ℂ) * I := by
        rw [← hode3, div_eq_iff hPx, mul_div_assoc (lam u * diskMob (yp u) y), e]
        push_cast; ring
      rw [e2]; simp
      exact Or.inl (by rw [show ((P : ℂ) / 2) = ((P / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cot, Complex.ofReal_re])
    have hDder : HasDerivAt Df (σ' u * Real.cot (P / 2) - g u) u :=
      (hVd.hasDerivAt hint).sub hGd
    have hsq := hDder.mul hDder
    refine ⟨hsq.differentiableAt.hasDerivAt, ?_⟩
    rw [show (fun x => Df x * Df x) = Df * Df from rfl, hsq.deriv]
    have hDPQ : Df u = P - Qg := by
      simp only [hDf, hPd, hQg, hGV u hu]; ring
    have hmono' := sub_mul_cot_sub_nonpos (x := P / 2) (y := Qg / 2)
      ⟨by linarith [hPI.1], by linarith [hPI.2]⟩ ⟨by linarith [h2.1], by linarith [h2.2]⟩
    have h9 : (P - Qg) * (Real.cot (P / 2) - Real.cot (Qg / 2)) ≤ 0 := by linarith
    have h10 := mul_nonpos_of_nonneg_of_nonpos (hσ'pos u hu).le h9
    rw [hDPQ, show g u = σ' u * Real.cot (Qg / 2) from rfl]
    nlinarith
  -- the initial value
  have h0T : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.2 htR.le
  have hV10 : V1f 0 = c1 := by simp [hV1f]
  have hG0 : G 0 = c2 := by simp [hG]
  have hc1' : c1 = W1 0 + X1 0 := by
    have := hV1eq 0 h0T
    rwa [hV10, Real.toNNReal_zero] at this
  have hc2' : c2 = W2 0 + X2 0 := by
    have := hGV 0 h0T
    rwa [hG0, Real.toNNReal_zero, hσ0] at this
  have hD0 : Df 0 = 0 := by
    have hFz := hF 0 h0T
    rw [Real.toNNReal_zero, hσ0, hV10, hc1'] at hFz
    have hyp0 := hypD 0 h0T
    rw [hDf]; simp only []; rw [hG0, hc2']
    rcases hinit with ⟨heq, h02⟩ | ⟨htend, hI1, hI2⟩
    · have : Vt 0 - W2 0 = X1 0 := by
        rw [hFz]
        rcases h02 with h | h
        · rw [h]; exact (hinside (yp 0) hyp0 _ 0).1 rfl
        · rw [h]; exact (hinside (yp 0) hyp0 _ _).2.2.1.2 rfl
      rw [← heq]; linarith
    · have hPI : Vt 0 - W2 0 ∈ Ioo 0 (2 * π) := by
        rw [hFz]; exact (hinside (yp 0) hyp0 _ _).2.2.2.2 hI1
      have hμ0 : EqOn μ (fun z => lam 0 * diskMob (yp 0) z) D := fun z hz => by
        have hz0 : z ∈ radialDomain W1 (0 : ℝ).toNNReal := by
          rw [Real.toNNReal_zero, radialDomain_zero]; exact hz
        have h := (hlam1 0 h0T).2 z hz0
        rwa [Real.toNNReal_zero, hσ0, radialMap_zero_time (hμ.mapsTo hz),
          radialMap_zero_time hz] at h
      have hcl : cis c1 ∈ closure D := by
        rw [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_cis_one]
      have hne : (𝓝[D] (cis c1)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
      have hlim : Tendsto (fun z => lam 0 * diskMob (yp 0) z) (𝓝[D] (cis c1))
          (𝓝 (lam 0 * diskMob (yp 0) (cis c1))) := by
        refine Tendsto.const_mul _ (tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_))
        exact (continuousAt_id.sub continuousAt_const).div
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
          (diskMob_den hyp0 (norm_cis_one _).le)
      rw [← hc1'] at htend
      have hval : lam 0 * diskMob (yp 0) (cis c1) = cis c2 :=
        tendsto_nhds_unique hlim
          ((hc2' ▸ htend).congr' (eventually_mem_nhdsWithin.mono hμ0))
      have hcisV : cis (Vt 0) = cis c2 := by
        have h := hexpV 0 h0T
        rw [hV10, hval] at h
        exact h
      have hcis : cis (Vt 0 - W2 0) = cis (X2 0) := by
        have h1 : cis (W2 0) * cis (Vt 0 - W2 0) = cis (W2 0) * cis (X2 0) := by
          rw [← cis_add, ← cis_add, ← hc2', ← hcisV]; congr 1; ring
        exact mul_left_cancel₀ (exp_ne_zero _) h1
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hcis
      have hn' : Vt 0 - W2 0 = X2 0 + n * (2 * π) := by
        have := congrArg im hn
        simpa using this
      have hn0 : n = 0 := by
        have h6 : (-1 : ℝ) < n := by
          by_contra hc
          have := mul_le_mul_of_nonneg_right (not_lt.1 hc) (show 0 ≤ 2 * π by positivity)
          linarith [hPI.1, hI2.2]
        have h7 : (n : ℝ) < 1 := by
          by_contra hc
          have := mul_le_mul_of_nonneg_right (not_lt.1 hc) (show 0 ≤ 2 * π by positivity)
          linarith [hPI.2, hI2.1]
        have h8 : -1 < n := by exact_mod_cast h6
        have h9 : n < 1 := by exact_mod_cast h7
        omega
      rw [hn0, Int.cast_zero, zero_mul, add_zero] at hn'
      linarith
  -- conclusion
  have hDac : AbsolutelyContinuousOnInterval Df 0 T := hVac.sub hGac
  suffices key : ∀ s ≤ t, ((X1 s = 0 ↔ X2 (σ s) = 0) ∧ (X1 s = 2 * π ↔ X2 (σ s) = 2 * π) ∧
      (X1 s ∈ Ioo 0 (2 * π) ↔ X2 (σ s) ∈ Ioo 0 (2 * π))) ∧
      ∃ l a : ℂ, ‖l‖ = 1 ∧ ‖a‖ < 1 ∧
      (∀ z ∈ radialDomain W1 s, radialMap W2 (σ s) (μ z) = l * diskMob a (radialMap W1 s z)) ∧
      cis (W2 (σ s) + X2 (σ s)) = l * diskMob a (cis (W1 s + X1 s)) from
    ⟨fun s hs => (key s hs).1, fun _ s hs => (key s hs).2⟩
  intro s hs
  set x : ℝ := (s : ℝ) with hxs
  have hx : x ∈ Icc (0 : ℝ) T := ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs⟩
  have hxN : x.toNNReal = s := Real.toNNReal_coe
  have hsub' : uIcc 0 x ⊆ uIcc 0 T := by
    rw [uIcc_of_le hx.1, huI]; exact Icc_subset_Icc_right hx.2
  have hDx : Df x = 0 := by
    have hac := hDac.mono hsub'
    have hint := (hac.fun_mul hac).integral_deriv_eq_sub
    have hle : ∫ u in (0 : ℝ)..x, deriv (fun z => Df z * Df z) u ≤ 0 := by
      have h := intervalIntegral.integral_nonneg_of_ae_restrict (μ := volume)
        (f := fun u => -deriv (fun z => Df z * Df z) u) hx.1 (by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hx.2) hDd]
            with u hu
          exact neg_nonneg.2 hu.2)
      rw [intervalIntegral.integral_neg] at h
      linarith
    rw [hint, hD0, mul_zero, sub_zero] at hle
    exact mul_self_eq_zero.1 (le_antisymm hle (mul_self_nonneg _))
  have hX : X2 (σ s) = circleLift (yp x) (W1 s + X1 s) - circleLift (yp x) (W1 s) := by
    have h1 := hF x hx
    have h2 := hGV x hx
    have h3 := hV1eq x hx
    rw [hxN] at h1 h2 h3
    rw [← h3, ← h1]
    have : Vt x = G x := sub_eq_zero.1 hDx
    rw [this, h2]; ring
  have hVG : Vt x = G x := sub_eq_zero.1 hDx
  have hforce : cis (W2 (σ s) + X2 (σ s)) = lam x * diskMob (yp x) (cis (W1 s + X1 s)) := by
    have h1 := hexpV x hx
    have h2 := hGV x hx
    have h3 := hV1eq x hx
    rw [hxN] at h2 h3
    rw [← h2, ← hVG, ← h3]
    exact h1
  have hmap : ∀ z ∈ radialDomain W1 s,
      radialMap W2 (σ s) (μ z) = lam x * diskMob (yp x) (radialMap W1 s z) := by
    have h1 := (hlam1 x hx).2
    rwa [hxN] at h1
  have h := hinside (yp x) (hypD x hx) (W1 s) (X1 s)
  refine ⟨?_, lam x, yp x, (hlam1 x hx).1, hypD x hx, hmap, hforce⟩
  rw [hX]
  exact ⟨h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

end IGBlueprint.Lib.N36_3
