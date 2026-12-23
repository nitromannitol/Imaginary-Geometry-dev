import IGBlueprint.Lib.N79_1FsdCut
import IGBlueprint.Lib.N79_1FgrRoot
import IGBlueprint.Lib.N26_1FinField

/-!
# Node 79.1, `DiskStep`: small tests

`Small P φ ζ`: the values of the field on the tests `ζ n` go to 0 in L¹. This holds for `ψ - u n` with a hole `u` (`small_hole`), and for the Laplacians of these tests (`small_dir`).
Then the characters converge on every event (`Small.set`), and given a σ-algebra along a subsequence (`Small.cond`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N79_1Fsd

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N24_2Fin

/-- The first moment of a free field. -/
theorem free_l1 {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {X : Ω → DiskField} (hX : GFF P X fun _ => 0) (ζ : DiskTest) :
    ∫ x, |X x ζ| ∂P ≤ √(greenCov (points dWin) ζ ζ) := by
  have hP := hX.1
  have hm : Measurable fun x => X x ζ := (N25_2.measurable_eval ζ).comp hX.2.1
  have hv := N26_1Fin.greenCov_nonneg diskWin_admissible le_rfl ζ
  have h1 := N26_1Fin.gff_law hX ζ
  simp only [zero_mul, integral_zero] at h1
  set v := (greenCov (points dWin) ζ ζ).toNNReal with hvd
  have h2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have h3 : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
    have h4 := variance_eq_sub h2
    rw [variance_id_gaussianReal, show ∫ x : ℝ, id x ∂gaussianReal 0 v = 0 from integral_id_gaussianReal] at h4
    simpa using h4.symm
  have h5 : MemLp (fun x : ℝ => |x|) 2 (gaussianReal 0 v) := h2.abs
  have h6 := variance_nonneg (fun x : ℝ => |x|) (gaussianReal 0 v)
  rw [variance_eq_sub h5] at h6
  have h7 : ∫ x, ((fun x : ℝ => |x|) ^ 2) x ∂gaussianReal 0 v = v := by
    rw [← h3]; exact integral_congr_ae (ae_of_all _ fun x => sq_abs x)
  rw [h7] at h6
  have h8 : ∫ x, |X x ζ| ∂P = ∫ x, |x| ∂gaussianReal 0 v := by
    rw [← h1, integral_map hm.aemeasurable continuous_abs.aestronglyMeasurable]
  rw [h8]
  refine Real.le_sqrt_of_sq_le ?_
  have h9 : (v : ℝ) = greenCov (points dWin) ζ ζ := Real.coe_toNNReal _ hv
  linarith

/-- The values on the tests `ζ n` go to 0 in L¹. -/
structure Small {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → DiskField) (ζ : ℕ → DiskTest) : Prop where
  int : ∀ n, Integrable (fun x => φ x (ζ n)) P
  lim : Tendsto (fun n => ∫ x, |φ x (ζ n)| ∂P) atTop (𝓝 0)

section
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → DiskField} {m : Ω → ℂ → ℝ} {B : ℝ}

theorem small_of (hφ : Measurable φ) (hX : GFF P (fun x => φ x - regular dWin (m x)) fun _ => 0) {ζ : ℕ → DiskTest} {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hm : ∀ n, ∀ᵐ x ∂P, |regular dWin (m x) (ζ n)| ≤ c n) (hv : Tendsto (fun n => greenCov (points dWin) (ζ n) (ζ n)) atTop (𝓝 0)) : Small P φ ζ := by
  have hP := hX.1
  have i1 : ∀ n, Integrable (fun x => |(φ x - regular dWin (m x)) (ζ n)| + c n) P := fun n => (N26_1Fin.gff_integrable hX (ζ n)).abs.add (integrable_const _)
  have b1 : ∀ n, ∀ᵐ x ∂P, |φ x (ζ n)| ≤ |(φ x - regular dWin (m x)) (ζ n)| + c n := fun n => (hm n).mono fun x hx => by
    have e : φ x (ζ n) = (φ x - regular dWin (m x)) (ζ n) + regular dWin (m x) (ζ n) := by
      show _ = φ x (ζ n) - regular dWin (m x) (ζ n) + _
      ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  have hi : ∀ n, Integrable (fun x => φ x (ζ n)) P := fun n => (i1 n).mono' ((N25_2.measurable_eval (ζ n)).comp hφ).aestronglyMeasurable (b1 n)
  refine ⟨hi, ?_⟩
  have h1 : Tendsto (fun n => √(greenCov (points dWin) (ζ n) (ζ n)) + c n) atTop (𝓝 0) := by
    have := hv.sqrt.add hc
    simpa using this
  refine squeeze_zero (fun n => integral_nonneg fun x => abs_nonneg _) (fun n => ?_) h1
  refine (integral_mono_ae (hi n).abs (i1 n) (b1 n)).trans ?_
  rw [integral_add (N26_1Fin.gff_integrable hX (ζ n)).abs (integrable_const _), integral_const, probReal_univ, one_smul]
  exact add_le_add_left (free_l1 hX _) _

/-- A test minus a test with a hole is small. -/
theorem small_hole (hφ : Measurable φ) (hX : GFF P (fun x => φ x - regular dWin (m x)) fun _ => 0) (hm : ∀ᵐ x ∂P, ContinuousOn (m x) D ∧ ∀ z ∈ D, |m x z| ≤ B)
    {ψ : DiskTest} {u : ℕ → DiskTest} (hu : Hole ψ u) : Small P φ fun n => ψ - u n := by
  have hl : Tendsto (fun n => |B| * ∫ z, |ψ z - u n z|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∫ z, |ψ z - u n z|) atTop (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun z => 2 * |ψ z|) (fun n => (ψ.continuous.sub (u n).continuous).abs.aestronglyMeasurable)
        ((N21_2Fin.integrable_test ψ).abs.const_mul 2) (fun n => ae_of_all _ fun z => ?_) ?_
      · rw [Real.norm_eq_abs, abs_abs]
        linarith [abs_sub (ψ z) (u n z), hu.dom n z]
      · have h0 : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [h0] with z hz
        have := ((tendsto_const_nhds (x := ψ z)).sub (hu.lim z hz)).abs
        simpa using this
    rw [integral_zero] at h1
    simpa using h1.const_mul |B|
  refine small_of hφ hX hl (fun n => hm.mono fun x hx => ?_) hu.cov
  rw [N79_1Fgr.reg_apply hx.1, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _)
    ((((N21_2Fin.integrable_test ψ).sub (N21_2Fin.integrable_test (u n))).abs).const_mul _) (ae_of_all _ fun z => ?_))
  show |m x z * (ψ z - u n z)| ≤ |B| * |ψ z - u n z|
  rw [abs_mul]
  by_cases hz : z ∈ D
  · exact mul_le_mul_of_nonneg_right ((hx.2 z hz).trans (le_abs_self B)) (abs_nonneg _)
  · have h1 : z ∉ tsupport ψ := fun h => hz (by rw [← points_diskWin]; exact ψ.tsupport_subset h)
    have h2 := hu.dom n z
    rw [image_eq_zero_of_notMem_tsupport h1, abs_zero] at h2
    rw [image_eq_zero_of_notMem_tsupport h1, abs_nonpos_iff.1 h2]; simp

/-- The Laplacian of such a test is small. -/
theorem small_dir (hφ : Measurable φ) (hX : GFF P (fun x => φ x - regular dWin (m x)) fun _ => 0) (hm : ∀ᵐ x ∂P, Harmonic D (m x))
    {ψ : DiskTest} {u : ℕ → DiskTest} (hu : Hole ψ u) : Small P φ fun n => dirTest ψ - dirTest (u n) := by
  have e : ∀ n, dirTest ψ - dirTest (u n) = dirTest (ψ - u n) := fun n => by
    rw [← N21_1Sealed.dirCLM_apply, ← N21_1Sealed.dirCLM_apply, ← N21_1Sealed.dirCLM_apply, map_sub]
  simp only [e]
  refine small_of hφ hX (tendsto_const_nhds (x := (0 : ℝ))) (fun n => hm.mono fun x hx => by rw [reg_dir hx, abs_zero]) ?_
  refine hu.energy.congr fun n => ?_
  exact (N24_2Fin.cov_dir le_rfl (ψ - u n).tsupport_subset _).symm

theorem Small.add {ζ ξ : ℕ → DiskTest} (h1 : Small P φ ζ) (h2 : Small P φ ξ) : Small P φ fun n => ζ n + ξ n := by
  have e : ∀ n x, φ x (ζ n + ξ n) = φ x (ζ n) + φ x (ξ n) := fun n x => map_add _ _ _
  refine ⟨fun n => by simp only [e]; exact (h1.int n).add (h2.int n), ?_⟩
  have h := h1.lim.add h2.lim
  rw [add_zero] at h
  refine squeeze_zero (fun n => integral_nonneg fun x => abs_nonneg _) (fun n => ?_) h
  rw [← integral_add (h1.int n).abs (h2.int n).abs]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) ((h1.int n).abs.add (h2.int n).abs) (ae_of_all _ fun x => ?_)
  show |φ x (ζ n + ξ n)| ≤ _
  rw [e]; exact abs_add_le _ _

theorem int_cis [IsProbabilityMeasure P] (hφ : Measurable φ) (α : DiskTest) : Integrable (fun x => cis (φ x α)) P :=
  (integrable_const (1 : ℝ)).mono' ((N24_2Fin.measurable_cis'.comp ((N25_2.measurable_eval α).comp hφ)).aestronglyMeasurable)
    (ae_of_all _ fun x => (N27_1Fin.norm_cis_one _).le)

/-- The characters converge in L¹. -/
theorem Small.l1 {α : DiskTest} {a : ℕ → DiskTest} (h : Small P φ fun n => α - a n) :
    Tendsto (fun n => ∫ x, ‖cis (φ x (a n)) - cis (φ x α)‖ ∂P) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => integral_nonneg fun x => norm_nonneg _) (fun n => ?_) h.lim
  refine integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) (h.int n).abs (ae_of_all _ fun x => ?_)
  show _ ≤ |φ x (α - a n)|
  rw [map_sub, abs_sub_comm]
  exact N20_1T.norm_cis_sub_le _ _

theorem Small.set [IsProbabilityMeasure P] (hφ : Measurable φ) {α : DiskTest} {a : ℕ → DiskTest} (h : Small P φ fun n => α - a n) (E : Set Ω) :
    Tendsto (fun n => ∫ x in E, cis (φ x (a n)) ∂P) atTop (𝓝 (∫ x in E, cis (φ x α) ∂P)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h.l1
  rw [← integral_sub (int_cis hφ _).integrableOn (int_cis hφ _).integrableOn]
  exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral ((int_cis hφ _).sub (int_cis hφ _)).norm (ae_of_all _ fun x => norm_nonneg _))
end

theorem Small.cond {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → DiskField} (hφ : Measurable φ) {α : DiskTest} {a : ℕ → DiskTest} (h : Small P φ fun n => α - a n) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ x ∂P, Tendsto (fun n => condExp G P (fun y => cis (φ y (a (s n)))) x) atTop (𝓝 (condExp G P (fun y => cis (φ y α)) x)) := by
  have h1 : TendstoInMeasure P (fun n => condExp G P (fun y => cis (φ y (a n)))) atTop (condExp G P fun y => cis (φ y α)) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 1) one_ne_zero ENNReal.one_ne_top (fun n => integrable_condExp.1) integrable_condExp.1 ?_
    have h2 : Tendsto (fun n => ENNReal.ofReal (∫ x, ‖cis (φ x (a n)) - cis (φ x α)‖ ∂P)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal h.l1
      rwa [ENNReal.ofReal_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n => bot_le) fun n => ?_
    show eLpNorm (condExp G P (fun y => cis (φ y (a n))) - condExp G P fun y => cis (φ y α)) 1 P ≤ _
    rw [eLpNorm_congr_ae (condExp_sub (int_cis hφ _) (int_cis hφ _) G).symm]
    refine (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans ?_
    rw [eLpNorm_one_eq_lintegral_enorm]
    exact (ofReal_integral_norm_eq_lintegral_enorm ((int_cis hφ (a n)).sub (int_cis hφ α))).ge
  obtain ⟨s, hs, h2⟩ := h1.exists_seq_tendsto_ae
  exact ⟨s, hs, h2⟩

end IGBlueprint.Lib.N79_1Fsd
