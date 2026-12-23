import IGBlueprint.Lib.N72_7FinAbkPic
import IGBlueprint.Lib.N72_7FinAbtWay

/-!
# Node 72.7, `AbsBankN`: the chart of `Near` at the collision point

`near_ex`: for `y` close to the angle `α` of the collision point and small `ρ` the map `z ↦ -1/F (y + ρ mE z)` is a chart as in `Near`, `F` the lifted chart at the time `v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (T)
open IGBlueprint.Lib.N72_3Fin.Lap (dn dn_cont dn_inj cone_dn)
open IGBlueprint.Lib.N72_5Fin (mE mE_mem mE_cont mE_inj mE_open mE_diff)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- The chart. -/
def nf (W : Angle) (v : ℝ≥0) (y ρ : ℝ) : SphereMap := fun z => dn (radialCoverInv W v (y + ρ * mE z))

variable {W : Angle} {v : ℝ≥0} {y ρ : ℝ}

theorem arg_im (ρ y : ℝ) (w : ℂ) : ((y : ℂ) + ρ * w).im = ρ * w.im := by simp

theorem dn_half {w : ℂ} (h : 0 < w.im) : dn w ∈ half ∧ value (dn w) = -w⁻¹ := by
  have h0 : w ≠ 0 := fun e => by rw [e] at h; simp at h
  rw [Abt.dn_pt h0]
  refine ⟨⟨_, ?_, rfl⟩, rfl⟩
  show 0 < (-w⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos h (Complex.normSq_pos.2 h0)

theorem nf_chart (hA : AllGen W) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    Extended (nf W v y ρ) half (nf W v y ρ '' half) ∧ nf W v y ρ '' half ⊆ half ∧ InjOn coneProjection (nf W v y ρ '' half) := by
  obtain ⟨s1, s2, -, s4, s5, -, -⟩ := radialCoverInv_spec hA.cont (hA.gen0 v)
  set F := radialCoverInv W v with hF
  have hcl : half ⊆ closure half := subset_closure
  have hc : ContinuousOn (nf W v y ρ) (closure half) := by
    refine dn_cont.comp_continuousOn (s1.comp (continuousOn_const.add (continuousOn_const.mul mE_cont)) fun z hz => ?_)
    show 0 ≤ ((y : ℂ) + ρ * mE z).im
    rw [arg_im]; exact mul_nonneg hρ.le (mE_mem hz).1
  have hin : ∀ z ∈ half, 0 < ((y : ℂ) + ρ * mE z).im := by
    rintro _ ⟨z, hz, rfl⟩
    rw [arg_im]; exact mul_pos hρ (mE_open hz).1
  have hup : ∀ z ∈ half, 0 < (F (y + ρ * mE z)).im := fun z hz => s4 (hin z hz)
  have hinj : InjOn (nf W v y ρ) half := fun a ha b hb h => by
    have h1 := s5 (hin a ha) (hin b hb) (dn_inj h)
    refine mE_inj (hcl ha) (hcl hb) (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') (add_left_cancel h1))
  have hd : DifferentiableOn ℂ (localCoord (nf W v y ρ)) H := by
    have h1 : DifferentiableOn ℂ (fun z : ℂ => -(F (y + ρ * mE (pt z)))⁻¹) H := fun z hz => by
      have h2 : DifferentiableAt ℂ F (y + ρ * mE (pt z)) := (s2 _ (hin _ ⟨z, hz, rfl⟩)).differentiableAt (N1_1.isOpen_H.mem_nhds (hin _ ⟨z, hz, rfl⟩))
      have h3 : DifferentiableAt ℂ (fun z : ℂ => (y : ℂ) + ρ * mE (pt z)) z := ((mE_diff hz).const_mul _).const_add _
      refine ((h2.comp z h3).inv ?_).neg.differentiableWithinAt
      intro e
      have h4 := hup _ ⟨z, hz, rfl⟩
      have e' : F (y + ρ * mE (pt z)) = 0 := e
      rw [e'] at h4; simp at h4
    exact h1.congr fun z hz => (dn_half (hup _ ⟨z, hz, rfl⟩)).2
  have he : ∀ z ∈ H, nf W v y ρ (pt z) = pt (localCoord (nf W v y ρ) z) := fun z hz => by
    obtain ⟨w, -, e⟩ := (dn_half (hup _ ⟨z, hz, rfl⟩)).1
    show dn _ = pt (value (dn _))
    rw [← e]; rfl
  have hopen : IsOpen (nf W v y ρ '' half) := by
    have h1 : nf W v y ρ '' half = pt '' (localCoord (nf W v y ρ) '' H) := by unfold half; rw [image_image, image_image]; exact image_congr he
    rw [h1]
    refine OnePoint.isOpenMap_coe _ ?_
    have hI : InjOn (localCoord (nf W v y ρ)) H := fun z hz w hw e =>
      OnePoint.coe_injective (hinj ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ (by show nf W v y ρ (pt z) = nf W v y ρ (pt w); rw [he z hz, he w hw, e]))
    rcases (hd.analyticOnNhd N1_1.isOpen_H).is_constant_or_isOpen (convex_halfSpace_im_gt 0).isPreconnected with ⟨w, hw⟩ | ho
    · have h2 : Complex.I ∈ H := by show 0 < Complex.I.im; simp
      have h3 : 2 * Complex.I ∈ H := by show 0 < (2 * Complex.I).im; simp
      have h4 := congrArg Complex.im (hI h2 h3 ((hw _ h2).trans (hw _ h3).symm))
      norm_num at h4
    · exact ho _ Subset.rfl N1_1.isOpen_H
  refine ⟨⟨⟨N1_2.isRegion_half, ⟨hopen, N1_2.isRegion_half.2.image _ (hc.mono hcl)⟩, ⟨mapsTo_image _ _, hinj, subset_rfl⟩, hc.mono hcl, fun z hz _ => ?_⟩, hc⟩, ?_, ?_⟩
  · have hz' : z ∈ H := N36_2Fin.half_mem.1 hz
    exact (hd z hz').differentiableAt (N1_1.isOpen_H.mem_nhds hz')
  · rintro _ ⟨z, hz, rfl⟩
    exact (dn_half (hup z hz)).1
  · -- the projection is one to one: the arc is shorter than a full turn
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    obtain ⟨-, -, -, -, -, s6, s7⟩ := radialCoverInv_spec hA.cont (hA.gen0 v)
    unfold nf at h
    rw [cone_dn, cone_dn] at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h)
    have h1 : F (y + ρ * mE a) = F ((y + ρ * mE b) + 2 * π * n) := by
      rw [hF, s7]; refine mul_left_cancel₀ Complex.I_ne_zero (hn.trans ?_); ring
    have h2 : ((y : ℂ) + ρ * mE b + 2 * π * n).im = ((y : ℂ) + ρ * mE b).im := by
      rw [Complex.add_im, show (2 * (π : ℂ) * n) = ((2 * π * n : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im, add_zero]
    have h2' : (y : ℂ) + ρ * mE b + 2 * π * n ∈ H := by
      show 0 < ((y : ℂ) + ρ * mE b + 2 * π * n).im
      rw [h2]; exact hin b hb
    have h3 := s5 (hin a ha) h2' h1
    refine congrArg _ (dk_inj y hρ hρ1 (hcl ha) (hcl hb) (congrArg pt ?_))
    rw [h3]
    exact Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by ring⟩

/-- **The chart at the collision point.** -/
theorem near_ex {p : ConeProfile} {x : DiskPair} {P : Sph} {α : ℝ} (hA : AllGen x.1.W) (h : Ang p x P v α) : ∃ δ > 0, ∀ y ρ : ℝ, 0 < ρ → ρ < δ → |y - α| < δ →
    ρ < 1 ∧ Near p x v y ρ (nf x.1.W v y ρ) ∧ Beyond p x v y ρ ∧ x.1.W v < y := by
  obtain ⟨s1, -, s3, -, -, s6, -⟩ := radialCoverInv_spec hA.cont (hA.gen0 v)
  set F := radialCoverInv x.1.W v with hF
  -- near `α` the point is not on the circle
  have h1 : ∃ δ > 0, ∀ ζ : ℂ, 0 ≤ ζ.im → ‖ζ - α‖ < δ → 0 < (F ζ).im := by
    have h2 : ContinuousWithinAt (fun ζ => (F ζ).im) {z : ℂ | 0 ≤ z.im} α := Complex.continuous_im.continuousAt.comp_continuousWithinAt (s1 α (by simp))
    obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 (h2 (Ioi_mem_nhds h.up))
    exact ⟨δ, hδ, fun ζ hζ hd => h3 ⟨by rwa [Metric.mem_ball, dist_eq_norm], hζ⟩⟩
  obtain ⟨δ₁, hδ₁, h2⟩ := h1
  have h3 : ∃ δ > 0, ∀ i : (markedWord p).Idx, x.1.V i v < α - δ := by
    have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i : (markedWord p).Idx, x.1.V i v < α - δ := eventually_all.2 fun i => by
      have h4 : Tendsto (fun δ : ℝ => α - δ) (𝓝[>] 0) (𝓝 (α - 0)) := (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
      exact h4 (Ioi_mem_nhds (by rw [sub_zero]; exact (h.mark i).2))
    obtain ⟨δ, h5, h6⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨δ, h6, h5⟩
  obtain ⟨δ₂, hδ₂, h4⟩ := h3
  set δ := min (min (δ₁ / 2) (δ₂ / 2)) (min (1 / 2) (min ((α - x.1.W v) / 2) ((x.1.W v + 2 * π - α) / 2))) with hδ
  have k1 : δ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : δ ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have k4 : δ ≤ (α - x.1.W v) / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k5 : δ ≤ (x.1.W v + 2 * π - α) / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hm := h.mem
  refine ⟨δ, lt_min (lt_min (by linarith) (by linarith)) (lt_min (by norm_num) (lt_min (by linarith [hm.1]) (by linarith [hm.2]))), fun y ρ hρ hρδ hy => ?_⟩
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  have hρ1 : ρ < 1 := by linarith
  have hfar : ∀ z ∈ closure half, 0 ≤ ((y : ℂ) + ρ * mE z).im ∧ 0 < (F (y + ρ * mE z)).im := fun z hz => by
    have h5 : 0 ≤ ((y : ℂ) + ρ * mE z).im := by rw [arg_im]; exact mul_nonneg hρ.le (mE_mem hz).1
    refine ⟨h5, h2 _ h5 ?_⟩
    have h6 : ‖(y : ℂ) + ρ * mE z - α‖ ≤ |y - α| + ρ := by
      rw [show (y : ℂ) + ρ * mE z - α = ((y - α : ℝ) : ℂ) + ρ * mE z by push_cast; ring]
      refine (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_real, Real.norm_eq_abs]) ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      exact mul_le_of_le_one_right hρ.le (mE_mem hz).2
    linarith
  have hcov : ∀ z ∈ closure half, coneProjection (nf x.1.W v y ρ z) = pt (x.1.inv v (Complex.exp (Complex.I * ((y : ℂ) + ρ * mE z)))) := fun z hz => by
    unfold nf; rw [cone_dn, s6 _ (hfar z hz).1]; rfl
  obtain ⟨c1, c2, c3⟩ := nf_chart (v := v) (y := y) hA hρ hρ1
  have hang : ∀ θ ∈ Icc (y - ρ) (y + ρ), α - δ₂ < θ ∧ x.1.W v < θ ∧ θ < x.1.W v + 2 * π := fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.1], by linarith [hθ.2]⟩
  have hcis : ∀ a b : ℝ, a < b → b < a + 2 * π → cis b ≠ cis a := fun a b h5 h6 e => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    have h7 : b = a + n * (2 * π) := by
      have : (b : ℂ) = ((a + n * (2 * π) : ℝ) : ℂ) := by refine mul_right_cancel₀ Complex.I_ne_zero (hn.trans ?_); push_cast; ring
      exact Complex.ofReal_injective this
    have hpi := Real.two_pi_pos
    have h8 : (0 : ℝ) < n := by by_contra h9; nlinarith [not_lt.1 h9]
    have h9 : (n : ℝ) < 1 := by by_contra h10; nlinarith [not_lt.1 h10]
    have h10 : 0 < n := by exact_mod_cast h8
    have h11 : n < 1 := by exact_mod_cast h9
    omega
  refine ⟨hρ1, ⟨hρ, ⟨c1, rfl, rfl⟩, c2, c3, hcov, fun z hz => ?_, fun θ hθ => ?_, fun θ hθ i => ?_⟩, ⟨fun i => ⟨(h.mark i).1, ?_⟩, ?_⟩, by linarith⟩
  · unfold nf
    rw [cone_dn]
    refine ⟨⟨_, ?_, rfl⟩, fun e => Complex.exp_ne_zero _ (OnePoint.coe_injective e)⟩
    rw [D, mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
    have := (hfar z hz).2
    simpa using this
  · exact hcis _ _ (hang θ hθ).2.1 (hang θ hθ).2.2
  · exact hcis _ _ ((h4 i).trans (hang θ hθ).1) (by linarith [(hang θ hθ).2.2, (h.mark i).1])
  · linarith [h4 i]
  · linarith

end IGBlueprint.Lib.N72_7Fin.Abk
