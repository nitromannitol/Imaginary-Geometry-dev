import IGBlueprint.Lib.ExtMillerWuZs
import IGBlueprint.Lib.ExtMillerWuSc
import IGBlueprint.Lib.ExtYuPairLaw

/-!
# Miller–Wu, intersection dimension: germs of the two lines at the origin
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory Metric
open InteractingSLE LQGMetric LQGMetric.MarkovZB
open scoped NNReal ENNReal ComplexConjugate Laplacian

namespace IGBlueprint.Lib.ExtMillerWu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1Fin
open InteractingSLE.Restart InteractingSLE.Restart.FlowStopIdentCM InteractingSLE.Restart.FlowStopIdentCMI
open InteractingSLE.Supp9B (IsProperCurve)
open InteractingSLE.Restart.FlowLocalityGen InteractingSLE.RLC

theorem exit_pos {V : Set ℂ} (hV : IsOpen V) {γ : ℝ≥0 → ℂ} (hc : Continuous γ) (h0 : γ 0 ∈ V) :
    ∃ δ : ℝ≥0, 0 < δ ∧ (δ : ℝ≥0∞) ≤ exitTime V γ ⊤ := by
  obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 (hV.preimage hc) 0 h0
  lift δ to ℝ≥0 using hδ.le
  refine ⟨δ, NNReal.coe_pos.1 hδ, le_min le_top (le_iInf₂ fun s hs => ?_)⟩
  by_contra h2
  have h2 := ENNReal.coe_lt_coe.1 (not_le.1 h2)
  refine hs (h1 ?_)
  rw [mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]
  exact h2

/-- The late part of a proper curve from the origin stays away from the origin. -/
theorem away {γ : ℝ≥0 → ℂ} (hγ : IsProperCurve γ) (h0 : γ 0 = 0) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s, δ ≤ s → ε ≤ ‖γ s‖ := by
  have h1 : IsClosed (γ '' Ici δ) := Supp9B.isClosed_image hγ isClosed_Ici
  have h2 : (0 : ℂ) ∉ γ '' Ici δ := by
    rintro ⟨s, hs, h3⟩
    exact absurd (hγ.2.1 (h3.trans h0.symm)) (hδ.trans_le hs).ne'
  obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 h1.isOpen_compl 0 h2
  refine ⟨ε, hε, fun s hs => ?_⟩
  by_contra h4
  exact h3 (by rwa [mem_ball, dist_zero_right, ← not_le]) ⟨s, hs, rfl⟩

/-- **Germs.** Near the origin the full line lies on every path which agrees with it up to an exit. -/
theorem germ {α Γ : ℝ≥0 → ℂ} {U : ℝ≥0∞} (hα : IsProperCurve α) (h0 : α 0 = 0) (hr : N5_2.Regular Γ U) {V : Set ℂ} (hV : IsOpen V)
    (h0V : (0 : ℂ) ∈ V) (hS : StoppedAgree V Γ U α ⊤) :
    ∃ ε : ℝ, 0 < ε ∧ (completedTrace α ⊤).finiteTrace ∩ ball 0 ε ⊆ (completedTrace Γ U).finiteTrace := by
  obtain ⟨δ, hδ, h1⟩ := exit_pos hV hα.1 (by rwa [h0])
  obtain ⟨ε, hε, h2⟩ := away hα h0 hδ
  refine ⟨ε, hε, ?_⟩
  rw [ExtYu.finiteTrace_ct hα, N5_2.finiteTrace_completed hr]
  rintro _ ⟨⟨s, rfl⟩, hs⟩
  rw [mem_ball, dist_zero_right] at hs
  have h3 : s < δ := lt_of_not_ge fun h => absurd (h2 s h) (not_le.2 hs)
  have h4 : (s : ℝ≥0∞) ≤ exitTime V Γ U := by rw [hS.1]; exact (ENNReal.coe_le_coe.2 h3.le).trans h1
  exact ⟨s, h4.trans (min_le_left _ _), hS.2 s h4⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k θ : ℝ} {b : Steps} {h : Ω → HField}

theorem legal_proper (hk : flowing k) (hb : b.valid) (hl : (b.word k 0 θ).legal) (hh : IsGFFWithBoundaryData P h b.value b.changes)
    {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞} (hF : IsFlowLine k b.value b.changes 0 θ P h η ζ) :
    ∀ᵐ ω ∂P, ζ ω = ⊤ ∧ IsProperCurve (η ω) ∧ η ω 0 = 0 := by
  obtain ⟨u₀, hu₀, -⟩ := PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hb
  obtain ⟨η', M, -, -, h1, -⟩ := ExtYu.exists_arm hk.1 hk.2 hb hl hh hF hu₀
  exact h1.mono fun ω h => ⟨h.1, h.2.2.1, h.2.2.2.1⟩

theorem flow_regular (hk : flowing k) {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞} (hF : IsFlowLine k b.value b.changes 0 θ P h η ζ) :
    ∀ᵐ ω ∂P, N5_2.Regular (η ω) (ζ ω) := by
  filter_upwards [N5_2.ae_continuousOn hF, N5_2.ae_transient hk.1 (N5_2.word_ordered b k 0 θ) hF] with ω h1 h2
  exact ⟨h1, h2⟩

/-- **A shift supported away from the origin does not change a line near the origin.** -/
theorem agree_shift (hk : flowing k) (hb : b.valid) (ϑ : HZ) {R r : ℝ} (hrR : r < R)
    (h0 : ∀ z ∈ ball (0 : ℂ) R, ϑ.1 z = 0) {Γ α : HField → ℝ≥0 → ℂ} {U ζ : HField → ℝ≥0∞}
    (hΓ : IsFlowLine k b.value b.changes 0 θ b.law id Γ U)
    (hα : IsFlowLine k b.value b.changes 0 θ (tilt b ϑ) (fun g => g + tl ϑ) α ζ) :
    ∀ᵐ g ∂b.law, StoppedAgree (ball 0 r) (Γ g) (U g) (α g) (ζ g) := by
  have hprob := N42_1Fin.prob_law hk hb
  obtain ⟨hint, hE, hp⟩ := tilt_spec hk hb ϑ
  have h13 : Exist.Theorem13Statement.{0} := AuditFix.ContactInputs.theorem13
  have h12 : Exist.Theorem12Statement.{0} := AuditFix.ContactInputs.theorem12
  have h12p := Exist.Param12.theorem12ParamStatement_of_thm12_thm13 h12 h13
  have hCM := flowLineStopIdentGStatement_of_pocketMeanIdent.{0} pocketMeanIdentStatement
  have hext : ∀ κ : ℝ, 0 < κ → κ < 4 → Restart.StoppedExtendWF.StoppedHullExtendGKStatement.{0} κ :=
    fun κ hκ _ => WFS.stoppedHullExtendGKStatement_of_through hκ (WFS.throughKernelStatement h12 h13 hκ)
  have hf0 : ∀ z ∈ ball (0 : ℂ) R, (oddCut ϑ).f z = 0 := fun z hz => by
    show -(ϑ.1 z - ϑ.1 (conj z)) = 0
    rw [h0 z hz, h0 (conj z) (by rw [mem_ball, dist_zero_right, Complex.norm_conj]; rwa [mem_ball, dist_zero_right] at hz)]
    simp
  refine FlowLocalityGen.ae_stoppedAgree_of_G hCM hext h12p h13 hk.1 hk.2 hb hb isOpen_univ (fun _ _ => rfl)
    (N := ball 0 R) isOpen_ball (fun _ _ _ => trivial) isOpen_ball isBounded_ball
    ((closure_ball_subset_closedBall).trans (closedBall_subset_ball hrR)) (F := oddCut ϑ) (q := fun _ => 0)
    (FlowLocalityGen.isBoundedHarmonicExtension_sub_self _ _) (fun z hz _ => hf0 z hz) (fun z hz => ?_) 0 θ
    (N27_4Fin.gff_law hb) (s := fun _ => lapU ϑ)
    (fun _ z => by rw [oddCut_src]) (fun z => by rw [oddCut_src]; exact tendsto_const_nhds)
    (meas_lap ϑ) (Eventually.of_forall fun g => tendsto_const_nhds) (inv_pos.2 hE) hp hΓ (by rw [tl_eq ϑ]; exact hα)
  have h1 : (oddCut ϑ).f =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hf0 y hy
  show -(2 * Real.pi)⁻¹ * Laplacian.laplacian (oddCut ϑ).f z = 0
  rw [(InnerProductSpace.laplacian_congr_nhds h1).eq_of_nhds]
  simp

/-- The germ of a line at the origin is invariant under compactly supported shifts. -/
theorem germ_shift (hk : flowing k) (hb : b.valid) (hl : (b.word k 0 θ).legal) (ϑ : HZ) : ∀ᵐ g ∂b.law, ∃ ε : ℝ, 0 < ε ∧
    (b.line k 0 θ g).finiteTrace ∩ ball 0 ε = (b.line k 0 θ (g + tl ϑ)).finiteTrace ∩ ball 0 ε := by
  have hprob := N42_1Fin.prob_law hk hb
  have hp := (tilt_spec hk hb ϑ).2.2
  obtain ⟨Γ, U, hΓ⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := 0) (θ := θ) (N27_4Fin.gff_law hb)
  obtain ⟨α, ζ, hα⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := 0) (θ := θ) (tilt_gff hk hb ϑ)
  have hac := (tilt_ac hk hb ϑ).2
  have h0 : ∃ R : ℝ, 0 < R ∧ ∀ z ∈ ball (0 : ℂ) R, ϑ.1 z = 0 := by
    obtain ⟨R, hR, h1⟩ := Metric.isOpen_iff.1 (isClosed_tsupport ϑ.1).isOpen_compl 0
      fun h => absurd (show 0 < (0 : ℂ).im from ϑ.2.2.2 h) (by simp)
    exact ⟨R, hR, fun z hz => image_eq_zero_of_notMem_tsupport (h1 hz)⟩
  obtain ⟨R, hR, h0⟩ := h0
  filter_upwards [agree_shift hk hb ϑ (half_lt_self hR) h0 hΓ hα, line_ae hk.1 hΓ, hac.ae_le (line_ae hk.1 hα),
    legal_proper hk hb hl (N27_4Fin.gff_law hb) hΓ, hac.ae_le (legal_proper hk hb hl (tilt_gff hk hb ϑ) hα)] with g h1 h2 h3 h4 h5
  have h2' : (completedTrace (Γ g) (U g)) = b.line k 0 θ g := h2
  have h3' : (completedTrace (α g) (ζ g)) = b.line k 0 θ (g + tl ϑ) := h3
  rw [h4.1] at h1 h2'
  rw [h5.1] at h1 h3'
  have hV : (0 : ℂ) ∈ ball (0 : ℂ) (R / 2) := mem_ball_self (half_pos hR)
  obtain ⟨ε₁, he₁, i₁⟩ := germ h5.2.1 h5.2.2 (ExtYu.regular_of_proper h4.2.1) isOpen_ball hV h1
  obtain ⟨ε₂, he₂, i₂⟩ := germ h4.2.1 h4.2.2 (ExtYu.regular_of_proper h5.2.1) isOpen_ball hV
    ⟨h1.1.symm, fun s hs => (h1.2 s (by rw [h1.1]; exact hs)).symm⟩
  rw [h2', h3'] at i₁ i₂
  refine ⟨min ε₁ ε₂, lt_min he₁ he₂, Subset.antisymm (fun z hz => ⟨i₂ ⟨hz.1, ball_subset_ball (min_le_right _ _) hz.2⟩, hz.2⟩)
    fun z hz => ⟨i₁ ⟨hz.1, ball_subset_ball (min_le_left _ _) hz.2⟩, hz.2⟩⟩

theorem Gm_congr {θ₁ θ₂ a' : ℝ} {g g' : HField} {ε₁ ε₂ : ℝ} (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (e1 : (b.line k 0 θ₁ g).finiteTrace ∩ ball 0 ε₁ = (b.line k 0 θ₁ g').finiteTrace ∩ ball 0 ε₁)
    (e2 : (b.line k 0 θ₂ g).finiteTrace ∩ ball 0 ε₂ = (b.line k 0 θ₂ g').finiteTrace ∩ ball 0 ε₂)
    (hg : g ∈ Gm k b θ₁ θ₂ a') : g' ∈ Gm k b θ₁ θ₂ a' := by
  refine mem_iInter.2 fun n hn => ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min h1 h2)
  have hm' := mem_iInter.1 hg (max m n)
  have l1 : 1 / (((max m n : ℕ) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by have : (m : ℝ) ≤ ((max m n : ℕ) : ℝ) := Nat.cast_le.2 (le_max_left _ _); linarith)
  have l2 : 1 / (((max m n : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by have : (n : ℝ) ≤ ((max m n : ℕ) : ℝ) := Nat.cast_le.2 (le_max_right _ _); linarith)
  refine hm' ((dimH_mono ?_).trans hn)
  rintro z ⟨⟨z1, z2⟩, z3, z4⟩
  have b1 := ball_subset_ball (l1.trans (hm.le.trans (min_le_left _ _))) z4
  have b2 := ball_subset_ball (l1.trans (hm.le.trans (min_le_right _ _))) z4
  exact ⟨⟨(e2.subset ⟨z1, b2⟩).1, (e1.subset ⟨z2, b1⟩).1⟩, z3, ball_subset_ball l2 z4⟩

/-- **Near the origin the dimension is almost surely large.** -/
theorem Gm_one {v a c θ₁ θ₂ ρ a' : ℝ} (L : Leg k (two v a c) θ₁ θ₂ ρ) (ha : a' < dI k ρ) :
    (two v a c).law (Gm k (two v a c) θ₁ θ₂ a') = 1 := by
  refine (zero_one_of_shift L.fl L.val (meas_Gm L.fl _ _ _ _) fun ϑ => ?_).resolve_left (Gm_pos L ha)
  filter_upwards [germ_shift L.fl L.val L.l1 ϑ, germ_shift L.fl L.val L.l2 ϑ] with g ⟨ε₁, h1, e1⟩ ⟨ε₂, h2, e2⟩
  exact ⟨Gm_congr h1 h2 e1 e2, Gm_congr h1 h2 e1.symm e2.symm⟩

end IGBlueprint.Lib.ExtMillerWu
