import IGBlueprint.Lib.N42_1FinField
import IGBlueprint.Lib.N40_1FinCInf

/-!
# Node 40.1: pulled back fields depend continuously on the conformal map
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Distributions

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin InteractingSLE TopologicalSpace

theorem isOpen_H : IsOpen IGBlueprint.H := QuantumZipper.isOpen_H

/-- The inverse of a conformal map of the half-plane. -/
def cinv (f : ℂ → ℂ) : ℂ → ℂ := Function.invFunOn f IGBlueprint.H

variable {fn : ℕ → ℂ → ℂ} {f : ℂ → ℂ}

theorem cinv_apply (hf : Conf f) {z : ℂ} (hz : z ∈ IGBlueprint.H) : cinv f (f z) = z :=
  hf.inj.leftInvOn_invFunOn hz

/-- The images under nearby conformal maps contain a common neighbourhood. -/
theorem inv_near (hn : ∀ n, Conf (fn n)) (hf : Conf f) (h : CV IGBlueprint.H fn f) {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hb : closedBall z₀ r ⊆ IGBlueprint.H) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (f z₀), ∃ z ∈ closedBall z₀ r, fn p.1 z = p.2 := by
  have hz₀ : z₀ ∈ IGBlueprint.H := hb (mem_closedBall_self hr.le)
  have hsub : sphere z₀ r ⊆ closedBall z₀ r := sphere_subset_closedBall
  obtain ⟨z₁, hz₁, hmin⟩ := (isCompact_sphere z₀ r).exists_isMinOn (NormedSpace.sphere_nonempty.2 hr.le)
    (f := fun z => ‖f z - f z₀‖) ((hf.hol.continuousOn.mono (hsub.trans hb)).sub continuousOn_const).norm
  set m := ‖f z₁ - f z₀‖ with hm
  have hm0 : 0 < m := norm_pos_iff.2 (sub_ne_zero.2 fun h1 => by
    have h2 := hf.inj (hb (hsub hz₁)) hz₀ h1
    rw [h2, mem_sphere, dist_self] at hz₁
    exact hr.ne hz₁)
  have h1 := h.unif isOpen_H (isCompact_closedBall z₀ r) hb (ε := m / 8) (by positivity)
  filter_upwards [prod_mem_prod h1 (ball_mem_nhds (f z₀) (show 0 < m / 8 by positivity))] with p hp
  obtain ⟨hp1, hp2⟩ := hp
  have h2 : ∀ z ∈ closedBall z₀ r, ‖f z - fn p.1 z‖ < m / 8 := fun z hz => by
    rw [← dist_eq_norm]; exact hp1 z hz
  have h3 : ∀ z ∈ sphere z₀ r, m / 2 ≤ ‖fn p.1 z - fn p.1 z₀‖ := fun z hz => by
    have a1 : m ≤ ‖f z - f z₀‖ := hmin hz
    have a2 := h2 z (hsub hz)
    have a3 := h2 z₀ (mem_closedBall_self hr.le)
    have a4 : f z - f z₀ = (f z - fn p.1 z) + (fn p.1 z - fn p.1 z₀) - (f z₀ - fn p.1 z₀) := by ring
    rw [a4] at a1
    have a5 := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le (f z - fn p.1 z) (fn p.1 z - fn p.1 z₀))
      ‖f z₀ - fn p.1 z₀‖)
    linarith
  have h4 : DiffContOnCl ℂ (fn p.1) (ball z₀ r) :=
    ((hn p.1).hol.mono (by rw [closure_ball _ hr.ne']; exact hb)).diffContOnCl
  have h5 : ∃ᶠ z in 𝓝 z₀, fn p.1 z ≠ fn p.1 z₀ := by
    have h6 : ∀ᶠ z in 𝓝[≠] z₀, fn p.1 z ≠ fn p.1 z₀ := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_H.mem_nhds hz₀)] with z hz hzH h7
      exact hz ((hn p.1).inj hzH hz₀ h7)
    exact h6.frequently.filter_mono nhdsWithin_le_nhds
  have h7 := h4.ball_subset_image_closedBall hr h3 h5
  have h8 : p.2 ∈ ball (fn p.1 z₀) (m / 2 / 2) := by
    rw [mem_ball]
    have a3 := h2 z₀ (mem_closedBall_self hr.le)
    rw [← dist_eq_norm] at a3
    have a4 : dist p.2 (f z₀) < m / 8 := hp2
    linarith [dist_triangle p.2 (f z₀) (fn p.1 z₀)]
  obtain ⟨z, hz, he⟩ := h7 h8
  exact ⟨z, hz, he⟩

theorem exists_ball {z₀ : ℂ} (hz₀ : z₀ ∈ IGBlueprint.H) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ closedBall z₀ r ⊆ IGBlueprint.H := by
  obtain ⟨d, hd, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_H.mem_nhds hz₀)
  exact ⟨min d (ε / 2), lt_min hd (half_pos hε), (min_le_right _ _).trans_lt (half_lt_self hε),
    (closedBall_subset_closedBall (min_le_left _ _)).trans h⟩

theorem ev_mem_image (hn : ∀ n, Conf (fn n)) (hf : Conf f) (h : CV IGBlueprint.H fn f) {w : ℂ}
    (hw : w ∈ f '' IGBlueprint.H) :
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 w, p.2 ∈ fn p.1 '' IGBlueprint.H := by
  obtain ⟨z₀, hz₀, rfl⟩ := hw
  obtain ⟨r, hr, -, hb⟩ := exists_ball hz₀ one_pos
  filter_upwards [inv_near hn hf h hr hb] with p hp
  obtain ⟨z, hz, he⟩ := hp
  exact ⟨z, hb hz, he⟩

/-- The inverses converge. -/
theorem cv_cinv (hn : ∀ n, Conf (fn n)) (hf : Conf f) (h : CV IGBlueprint.H fn f) :
    CV (f '' IGBlueprint.H) (fun n => cinv (fn n)) (cinv f) := by
  rintro _ ⟨z₀, hz₀, rfl⟩
  rw [cinv_apply hf hz₀]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨r, hr, hrε, hb⟩ := exists_ball hz₀ hε
  filter_upwards [inv_near hn hf h hr hb] with p hp
  obtain ⟨z, hz, he⟩ := hp
  rw [← he, cinv_apply (hn _) (hb hz)]
  exact lt_of_le_of_lt hz hrε

/-- Compact subsets of the limit image are covered eventually. -/
theorem ev_subset (hn : ∀ n, Conf (fn n)) (hf : Conf f) (h : CV IGBlueprint.H fn f) {K : Set ℂ}
    (hK : IsCompact K) (hKf : K ⊆ f '' IGBlueprint.H) : ∀ᶠ n in atTop, K ⊆ fn n '' IGBlueprint.H := by
  refine hK.induction_on (p := fun s => ∀ᶠ n in atTop, s ⊆ fn n '' IGBlueprint.H)
    (.of_forall fun _ => empty_subset _) (fun s t hst ht => ht.mono fun n hn => hst.trans hn)
    (fun s t hs ht => (hs.and ht).mono fun n hn => union_subset hn.1 hn.2) fun w hw => ?_
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 (ev_mem_image hn hf h (hKf hw))
  refine ⟨B, mem_nhdsWithin_of_mem_nhds hB, ?_⟩
  filter_upwards [hA] with n hnA y hy
  exact hAB (mk_mem_prod hnA hy)

theorem holo_cinv (hf : Conf f) : DifferentiableOn ℂ (cinv f) (f '' IGBlueprint.H) := by
  have h := (hf.chart fun _ => 0).differentiableOn_fwd
  rw [hf.coe_dom] at h
  exact h

/-- The formula of the transported test. -/
theorem push_apply (hf : Conf f) (φ : HTest) {w : ℂ} (hw : w ∈ f '' IGBlueprint.H) :
    hf.push φ w = ‖deriv (cinv f) w‖ ^ 2 * φ (cinv f w) :=
  Chart.pushTest_apply_of_mem (hf.chart fun _ => 0) φ (by
    rw [← SetLike.mem_coe, hf.coe_dom]; exact hw)

theorem push_apply_not (hf : Conf f) (φ : HTest) {w : ℂ} (hw : w ∉ f '' IGBlueprint.H) : hf.push φ w = 0 :=
  Chart.pushTest_apply_of_notMem (hf.chart fun _ => 0) φ (by
    rw [← SetLike.mem_coe, hf.coe_dom]; exact hw)

/-- Pairings with converging tests. -/
theorem tendsto_pair (h : HField) {ψn : ℕ → HTest} {ψ : HTest} {K : Compacts ℂ}
    (hK : (K : Set ℂ) ⊆ hWin) (h1 : ∀ n, tsupport (ψn n) ⊆ K) (h2 : tsupport ψ ⊆ K)
    (h3 : ∀ j : ℕ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ j (fun y => ψn n y - ψ y) z‖ ≤ ε) :
    Tendsto (fun n => h (ψn n)) atTop (𝓝 (h ψ)) := by
  let un : ℕ → 𝓓^{⊤}_{K}(ℂ, ℝ) := fun n => .of_support_subset (ψn n).contDiff (subset_closure.trans (h1 n))
  let u : 𝓓^{⊤}_{K}(ℂ, ℝ) := .of_support_subset ψ.contDiff (subset_closure.trans h2)
  have h4 : Tendsto un atTop (𝓝 u) := by
    refine ((ContDiffMapSupportedIn.withSeminorms ℝ ℂ ℝ ⊤ K).tendsto_nhds _ _).2 fun j ε hε => ?_
    filter_upwards [h3 j (ε / 2) (half_pos hε)] with n hn
    refine lt_of_le_of_lt ((ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (half_pos hε).le j _).2 hn)
      (half_lt_self hε)
  have h5 : Continuous fun v : 𝓓^{⊤}_{K}(ℂ, ℝ) => h (TestFunction.ofSupportedIn hK v) :=
    h.continuous.comp (TestFunction.continuous_ofSupportedIn hK)
  exact (h5.tendsto u).comp h4

theorem cv_deriv {V : Set ℂ} (hV : IsOpen V) (h : CV V fn f) (hn : ∀ n, DifferentiableOn ℂ (fn n) V) :
    CV V (fun n => deriv (fn n)) (deriv f) := by
  have h1 := h.tluo hV
  exact cv_of_tluo (h1.deriv (.of_forall hn) hV) hV
    ((h1.differentiableOn (.of_forall hn) hV).deriv hV).continuousOn

theorem tsupport_push (hf : Conf f) (φ : HTest) {K : Set ℂ} (hK : IsClosed K)
    (h : f '' tsupport φ ⊆ K) : tsupport (hf.push φ) ⊆ K := by
  refine closure_minimal (fun w hw => ?_) hK
  by_cases h1 : w ∈ f '' IGBlueprint.H
  · obtain ⟨z, hz, rfl⟩ := h1
    rw [Function.mem_support, push_apply hf φ ⟨z, hz, rfl⟩, cinv_apply hf hz] at hw
    exact h ⟨z, subset_tsupport _ (right_ne_zero_of_mul hw), rfl⟩
  · exact absurd (push_apply_not hf φ h1) hw

/-- **The transported tests converge**, against every field. -/
theorem push_tendsto (hn : ∀ n, Conf (fn n)) (hf : Conf f) (h : CV IGBlueprint.H fn f) (T : HField)
    (φ : HTest) : Tendsto (fun n => T ((hn n).push φ)) atTop (𝓝 (T (hf.push φ))) := by
  have hS : IsCompact (tsupport φ) := φ.hasCompactSupport
  have hSH : tsupport φ ⊆ IGBlueprint.H := φ.tsupport_subset
  have hS' : IsCompact (f '' tsupport φ) := hS.image_of_continuousOn (hf.hol.continuousOn.mono hSH)
  have hD : IsOpen (f '' IGBlueprint.H) := hf.isOpen isOpen_H subset_rfl
  have hDH : f '' IGBlueprint.H ⊆ IGBlueprint.H := hf.maps.image_subset
  obtain ⟨K, hK, hSK, hKD⟩ := exists_compact_between hS' hD (image_mono hSH)
  obtain ⟨L, hL, hKL, hLD⟩ := exists_compact_between hK hD hKD
  obtain ⟨d, hd, hdK⟩ := hS'.exists_thickening_subset_open isOpen_interior hSK
  have e1 := ev_subset hn hf h hL hLD
  have e2 := h.unif isOpen_H hS hSH hd
  obtain ⟨N, hN⟩ := eventually_atTop.1 (e1.and e2)
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  set V := interior L with hV
  have hVo : IsOpen V := isOpen_interior
  have hsub : ∀ n, V ⊆ fn (n + N) '' IGBlueprint.H := fun n =>
    interior_subset.trans (hN (n + N) (Nat.le_add_left _ _)).1
  have hc : CV V (fun n => cinv (fn (n + N))) (cinv f) :=
    ((cv_cinv hn hf h).tail (tendsto_add_atTop_nat N)).mono (interior_subset.trans hLD)
  have hh : ∀ n, DifferentiableOn ℂ (cinv (fn (n + N))) V := fun n => (holo_cinv (hn _)).mono (hsub n)
  refine tendsto_pair T (K := ⟨K, hK⟩) (hKD.trans hDH) (fun n => ?_)
    (tsupport_push hf φ hK.isClosed (hSK.trans interior_subset)) fun j ε hε => ?_
  · refine tsupport_push (hn _) φ hK.isClosed ?_
    rintro _ ⟨z, hz, rfl⟩
    refine interior_subset (hdK ?_)
    exact mem_thickening_iff.2 ⟨f z, ⟨z, hz, rfl⟩, by
      rw [dist_comm]; exact (hN (n + N) (Nat.le_add_left _ _)).2 z hz⟩
  · have h1 : CU j V (fun n w => φ (cinv (fn (n + N)) w)) fun w => φ (cinv f w) :=
      (CU.holo hVo hc hh).smooth hVo φ.contDiff
    have h2 : CU j V (fun n w => ‖deriv (cinv (fn (n + N))) w‖ ^ 2) fun w => ‖deriv (cinv f) w‖ ^ 2 :=
      (CU.holo hVo (cv_deriv hVo hc hh) fun n => (hh n).deriv hVo).smooth hVo
        (Φ := fun z : ℂ => ‖z‖ ^ 2) (contDiff_norm_sq ℝ)
    have h3 : CU j V (fun n w => (hn (n + N)).push φ w) fun w => hf.push φ w :=
      (h2.bilin hVo (ContinuousLinearMap.mul ℝ ℝ) h1).congr hVo
        (fun n w hw => (push_apply (hn _) φ (hsub n hw)).symm)
        fun w hw => (push_apply hf φ (hLD (interior_subset hw))).symm
    exact h3.small hVo hK hKL hε

/-- **Continuity of the pulled back field** in the map and in the additive term. -/
theorem pull_tendsto (hn : ∀ n, Conf (fn n)) (hf : Conf f) (h : CV IGBlueprint.H fn f)
    {An : ℕ → ℂ → ℝ} {A : ℂ → ℝ} (hAn : ∀ n, ContinuousOn (An n) IGBlueprint.H) (hA : CV IGBlueprint.H An A)
    (T : HField) (φ : HTest) :
    Tendsto (fun n => pullAdd hWin (fn n) (An n) T φ) atTop (𝓝 (pullAdd hWin f A T φ)) := by
  have hAc := hA.continuousOn isOpen_H
  simp only [fun n => (hn n).pull (hAn n) T φ, hf.pull hAc T φ]
  refine (push_tendsto hn hf h T φ).add ?_
  have hi : ∀ {B : ℂ → ℝ}, ContinuousOn B IGBlueprint.H → Integrable fun z => B z * φ z := fun hB =>
    N4_6FieldCompose.integrable_mul_test (U := hWin) hB φ
  have hφ : Integrable fun z => |φ z| :=
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).abs
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hM : 0 ≤ ∫ z, |φ z| := integral_nonneg fun _ => abs_nonneg _
  set d := ε / (2 * ((∫ z, |φ z|) + 1)) with hd
  have hd0 : 0 < d := by positivity
  filter_upwards [hA.unif isOpen_H φ.hasCompactSupport φ.tsupport_subset hd0] with n hn'
  rw [dist_eq_norm, ← integral_sub (hi (hAn n)) (hi hAc)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hφ.const_mul d) (ae_of_all _ fun z => ?_)) ?_
  · rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hz : z ∈ tsupport φ
    · have h1 := (hn' z hz).le
      rw [dist_comm, Real.dist_eq] at h1
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hz]
      simp
  · rw [integral_const_mul, hd]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith

end IGBlueprint.Lib.N40_1Fin
