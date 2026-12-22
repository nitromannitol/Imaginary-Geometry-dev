import IGBlueprint.Lib.N25_6FinHar
import IGBlueprint.Lib.N24_1FinCal

/-!
# Node 25.6: branches of the logarithm off a compact set

`exists_log_branch`: the function `w ↦ z - w` has a continuous logarithm on a compact set, when `z`
is joined to a far point off the set. Such a branch is analytic at interior points
(`analyticAt_branch`), and continuous arguments are unique on connected sets (`arg_unique`).
-/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin

theorem argOf_exp (u : ℂ) : ArgOf u.im (Complex.exp u) := by
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [Complex.norm_exp, Complex.ofReal_exp, IGBlueprint.cis, ← Complex.exp_add, Complex.re_add_im]

/-- Continuous arguments of the same function on a connected set are equal once they agree at one
point. -/
theorem arg_unique {S : Set ℂ} (hS : IsPreconnected S) {l l' : ℂ → ℝ} (hl : ContinuousOn l S)
    (hl' : ContinuousOn l' S) {g : ℂ → ℂ} (h : ∀ z ∈ S, ArgOf (l z) (g z))
    (h' : ∀ z ∈ S, ArgOf (l' z) (g z)) {z₀ : ℂ} (hz : z₀ ∈ S) (h0 : l z₀ = l' z₀) : EqOn l l' S := by
  have hT : MapsTo (fun z => l z - l' z) S (AddSubgroup.zmultiples (2 * Real.pi) : Set ℝ) := by
    intro z hzS
    obtain ⟨h1, h2⟩ := h z hzS
    obtain ⟨-, h3⟩ := h' z hzS
    have hn : (‖g z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h1
    have h4 : IGBlueprint.cis (l z) = IGBlueprint.cis (l' z) :=
      mul_left_cancel₀ hn (h2.symm.trans h3)
    unfold IGBlueprint.cis at h4
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩
    have h5 := congrArg Complex.im hk
    simp at h5
    show _ = l z - l' z
    rw [zsmul_eq_mul]
    linarith
  intro z hzS
  have h6 : l z - l' z = l z₀ - l' z₀ := hS.constant_of_mapsTo (isDiscrete_iff_discreteTopology.2
    (inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (2 * Real.pi)))))
    (hl.sub hl') hT hzS hz
  rw [h0, sub_self] at h6
  linarith

/-- **A continuous logarithm on a compact set.** -/
theorem exists_log_branch {K P : Set ℂ} (hK : IsCompact K) (hP : IsPreconnected P)
    (hd : ∀ ζ ∈ P, ζ ∉ K) {ζ₀ z : ℂ} (h0 : ζ₀ ∈ P) (hfar : ∀ w ∈ K, ‖w‖ < ‖ζ₀‖) (hz : z ∈ P) :
    ∃ l : ℂ → ℂ, ContinuousOn l K ∧ ∀ w ∈ K, Complex.exp (l w) = z - w := by
  set S : Set ℂ := {ζ | ∃ l : ℂ → ℂ, ContinuousOn l K ∧ ∀ w ∈ K, Complex.exp (l w) = ζ - w} with hS
  have key : ∀ (a : ℂ) (u : ℂ → ℂ), ContinuousOn u K → (∀ w ∈ K, ‖u w‖ < 1) →
      ContinuousOn (fun w => a + Complex.log (1 - u w)) K ∧
        ∀ w ∈ K, Complex.exp (a + Complex.log (1 - u w)) = Complex.exp a * (1 - u w) := by
    intro a u hu hu1
    have hs : ∀ w ∈ K, 1 - u w ∈ Complex.slitPlane := fun w hw => by
      have := slit_of_norm_lt (a := 1) (w := u w) (by rw [norm_one]; exact hu1 w hw)
      rwa [div_one] at this
    refine ⟨continuousOn_const.add ((continuousOn_const.sub hu).clog hs), fun w hw => ?_⟩
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hs w hw))]
  have step : ∀ {ζ ξ : ℂ} {r : ℝ}, ball ζ r ⊆ Kᶜ → dist ξ ζ < r → ζ ∈ S → ξ ∈ S := by
    rintro ζ ξ r hb hξ ⟨l, hl, hlw⟩
    have hne : ∀ w ∈ K, r ≤ ‖ζ - w‖ := fun w hw => by
      by_contra hc
      exact hb (by rw [mem_ball, dist_comm, dist_eq_norm]; exact not_le.1 hc) hw
    have hr : 0 < r := dist_nonneg.trans_lt hξ
    have hne0 : ∀ w ∈ K, ζ - w ≠ 0 := fun w hw => norm_pos_iff.1 (hr.trans_le (hne w hw))
    have hu : ContinuousOn (fun w => (ζ - ξ) / (ζ - w)) K :=
      continuousOn_const.div (continuousOn_const.sub continuousOn_id) hne0
    have hu1 : ∀ w ∈ K, ‖(ζ - ξ) / (ζ - w)‖ < 1 := fun w hw => by
      rw [norm_div, div_lt_one (hr.trans_le (hne w hw)), ← dist_eq_norm, dist_comm]
      exact hξ.trans_le (hne w hw)
    obtain ⟨h1, h2⟩ := key 0 _ hu hu1
    refine ⟨_, hl.add h1, fun w hw => ?_⟩
    rw [Pi.add_apply, Complex.exp_add, hlw w hw, h2 w hw, Complex.exp_zero, one_mul]
    have := hne0 w hw
    field_simp
    ring
  have hsub : P ⊆ interior S := by
    have hnh : ∀ ζ ∈ P, ∃ r > 0, ball ζ r ⊆ Kᶜ := fun ζ hζ =>
      Metric.isOpen_iff.1 hK.isClosed.isOpen_compl ζ (hd ζ hζ)
    have hint : ∀ ζ ∈ P, ζ ∈ S → ζ ∈ interior S := fun ζ hζ hζS => by
      obtain ⟨r, hr, hb⟩ := hnh ζ hζ
      exact mem_interior.2 ⟨ball ζ r, fun ξ hξ => step hb hξ hζS, isOpen_ball, mem_ball_self hr⟩
    refine hP.subset_of_closure_inter_subset isOpen_interior ⟨ζ₀, h0, hint ζ₀ h0 ?_⟩ ?_
    · rcases K.eq_empty_or_nonempty with rfl | ⟨w₁, hw₁⟩
      · exact ⟨fun _ => 0, continuousOn_const, fun w hw => hw.elim⟩
      have hpos : 0 < ‖ζ₀‖ := (norm_nonneg _).trans_lt (hfar w₁ hw₁)
      have hne : ζ₀ ≠ 0 := norm_pos_iff.1 hpos
      obtain ⟨h1, h2⟩ := key (Complex.log ζ₀) (fun w => w / ζ₀) (by fun_prop) fun w hw => by
        rw [norm_div, div_lt_one hpos]; exact hfar w hw
      refine ⟨_, h1, fun w hw => ?_⟩
      rw [h2 w hw, Complex.exp_log hne]
      field_simp
    · rintro ζ ⟨hζ, hζP⟩
      obtain ⟨r, hr, hb⟩ := hnh ζ hζP
      obtain ⟨ξ, hξS, hξ⟩ := Metric.mem_closure_iff.1 hζ (r / 2) (by linarith)
      refine hint ζ hζP (step (ζ := ξ) (r := r / 2) ?_ hξ (interior_subset hξS))
      refine Subset.trans (fun v hv => ?_) hb
      rw [mem_ball] at hv ⊢
      have := dist_triangle v ξ ζ
      rw [dist_comm ξ ζ] at this
      linarith
  have h : z ∈ S := interior_subset (hsub hz)
  exact h

/-- The branch of the logarithm of `1 - w / z` which vanishes at the origin. -/
theorem exists_unit_branch {K P : Set ℂ} (hK : IsCompact K) (hP : IsPreconnected P)
    (hd : ∀ ζ ∈ P, ζ ∉ K) (h0K : (0 : ℂ) ∈ K) {ζ₀ z : ℂ} (h0 : ζ₀ ∈ P)
    (hfar : ∀ w ∈ K, ‖w‖ < ‖ζ₀‖) (hz : z ∈ P) :
    ∃ l : ℂ → ℂ, ContinuousOn l K ∧ l 0 = 0 ∧ ∀ w ∈ K, Complex.exp (l w) = 1 - w / z := by
  obtain ⟨l, hl, hlw⟩ := exists_log_branch hK hP hd h0 hfar hz
  have hz0 : z ≠ 0 := fun h => hd z hz (h ▸ h0K)
  refine ⟨fun w => l w - l 0, hl.sub continuousOn_const, sub_self _, fun w hw => ?_⟩
  rw [Complex.exp_sub, hlw w hw, hlw 0 h0K, sub_zero, sub_div, div_self hz0]

/-- A continuous branch is analytic at interior points. -/
theorem analyticAt_branch {K : Set ℂ} {z : ℂ} {l : ℂ → ℂ} (hl : ContinuousOn l K)
    (h : ∀ w ∈ K, Complex.exp (l w) = 1 - w / z) {w₀ : ℂ} (hw : K ∈ 𝓝 w₀) : AnalyticAt ℂ l w₀ := by
  set c : ℂ := 1 - w₀ / z with hc
  have hc0 : c ≠ 0 := by rw [hc, ← h w₀ (mem_of_mem_nhds hw)]; exact Complex.exp_ne_zero _
  set g : ℂ → ℂ := fun w => l w₀ + Complex.log ((1 - w / z) / c) with hg
  have hs : (1 - w₀ / z) / c ∈ Complex.slitPlane := by
    rw [← hc, div_self hc0]; exact Complex.one_mem_slitPlane
  have hga : AnalyticAt ℂ g w₀ := by
    refine analyticAt_const.add (AnalyticAt.clog ?_ hs)
    exact ((analyticAt_const.sub analyticAt_id.div_const).div_const)
  refine hga.congr ?_
  have hlc : ContinuousAt l w₀ := hl.continuousAt hw
  have hd0 : Tendsto (fun w => l w - g w) (𝓝 w₀) (𝓝 0) := by
    have h1 := hlc.tendsto.sub hga.continuousAt.tendsto
    have h2 : g w₀ = l w₀ := by rw [hg]; simp only []; rw [← hc, div_self hc0, Complex.log_one, add_zero]
    rwa [h2, sub_self] at h1
  have hnear : ∀ᶠ w in 𝓝 w₀, ‖l w - g w‖ < 1 := by
    have := (hd0.norm).eventually_lt_const (u := 1) (by rw [norm_zero]; exact one_pos)
    exact this
  have hsn : ∀ᶠ w in 𝓝 w₀, (1 - w / z) / c ∈ Complex.slitPlane := by
    have h1 : ContinuousAt (fun w : ℂ => (1 - w / z) / c) w₀ := by fun_prop
    exact h1.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hs)
  filter_upwards [hnear, hsn, hw] with w h1 h2 h3
  have h4 : Complex.exp (l w - g w) = 1 := by
    rw [Complex.exp_sub, h w h3, hg]
    simp only []
    rw [Complex.exp_add, h w₀ (mem_of_mem_nhds hw), Complex.exp_log (Complex.slitPlane_ne_zero h2),
      ← hc, mul_div_cancel₀ _ hc0, div_self]
    exact fun h5 => Complex.slitPlane_ne_zero h2 (by rw [h5, zero_div])
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h4
  have h5 : n = 0 := by
    by_contra hne
    have h6 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h7 : ‖l w - g w‖ = |(n : ℝ)| * (2 * Real.pi) := by
      rw [hn]
      simp [abs_of_pos Real.pi_pos]
    rw [h7] at h1
    nlinarith [Real.pi_gt_three]
  rw [h5, Int.cast_zero, zero_mul] at hn
  exact (sub_eq_zero.1 hn).symm

end IGBlueprint.Lib.N25_6Fin
