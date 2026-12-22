import IGBlueprint.Lib.N35_2FinTip
import IGBlueprint.Lib.N21_2FinShift
import IGBlueprint.Lib.N21_1Final

/-!
# Node 35.2: the disk kernel at a fused word

For a word `d` whose gaps all vanish, the disk kernel is the image of the disk kernel with one
force of the total weight, with the constant `d.fusedConstant q C`, under `fus` on the path and
the identity on the field (`kernel_fused`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2Fin

open IGBlueprint IGBlueprint.Lib N21_2Fin LQGMetric
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)

variable {a d : CircleWord} {ε q b C : ℝ} {L L' : CircleWord → Measure DiskPair}

/-- The disk kernels exist, so the chosen kernel is one. -/
theorem diskK_spec (q b C : ℝ) (hq : 0 < q) : DiskKernels q b C (diskK q b C) :=
  Classical.epsilon_spec (p := DiskKernels q b C) (N21_1Final.n21_1 q b C hq).2

/-- The kernel data of a word whose life is infinite. -/
theorem exists_data (hL : DiskKernels q b C L) (ha : a.ordered)
    (hlife : ∀ᵐ r ∂radial q (b/Real.sqrt q) a, r.life = ⊤) : ∃ M, KernelData q b C L a M := by
  have hp := hL.1.2 _ ha
  obtain ⟨⟨h1, h2⟩, -, M, hM, hτ⟩ := hL.2 _ ha
  have hlife : ∀ᵐ x ∂L a, x.1.life = ⊤ := by
    rw [← h1] at hlife
    exact ae_of_ae_map measurable_fst.aemeasurable hlife
  have hr : ∀ τ : Radial → ℝ≥0, (L a).restrict {x | (τ x.1 : ℝ≥0∞) < x.1.life} = L a := fun τ =>
    Measure.restrict_eq_self_of_ae_mem (by
      filter_upwards [hlife] with x h
      show _ < _
      rw [h]; exact ENNReal.coe_lt_top)
  refine ⟨M, hp, h1, h2, hM, fun τ h => ?_, fun τ h => ?_, fun τ h => ?_⟩
  · have := (hτ τ h).1; simp only [hr] at this; exact this
  · have := (hτ τ h).2.1; simp only [hr] at this; exact this
  · have := (hτ τ h).2.2; simp only [hr] at this; exact this

/-- The word with one force at the driver. -/
def ow (d : CircleWord) : CircleWord := .one d.w d.w d.total

theorem ow_eq (d : CircleWord) : ow d = .one d.w (d.w + 0) d.total := by rw [add_zero]; rfl

theorem radial_ow (q μ : ℝ) (d : CircleWord) : radial q μ (ow d) = OneRadial q d.total μ d.w 0 := by
  rw [ow_eq]; rfl

theorem ow_ordered (d : CircleWord) : (ow d).ordered := by
  have hg : ∀ i, (ow d).gap i = 0 := fun i => by
    have hi : i = i1 _ _ _ := Subsingleton.elim (α := Fin 1) _ _
    subst hi
    show d.w + 2 * π * ((0 : ℤ) : ℝ) - d.w = 0
    simp
  exact ⟨fun i j _ => by rw [hg, hg], fun i => by rw [hg]; exact ⟨le_rfl, Real.two_pi_pos.le⟩⟩

/-! ### The field quantities under `fus` -/

theorem v_fused (hd0 : ∀ i, d.gap i = 0) (i : d.Idx) : d.v i = d.w - d.offset i := by
  have : d.v i + d.offset i - d.w = 0 := hd0 i
  linarith

theorem harmonic_fused (hd0 : ∀ i, d.gap i = 0) (z : ℂ) :
    d.harmonic q C z = (ow d).harmonic q (d.fusedConstant q C) z := by
  have hcis : ∀ i, cis (-d.v i) = cis (-d.w) := fun i => by
    rw [v_fused hd0, show -(d.w - d.offset i) = -d.w + 2 * π * (d.turns i : ℝ) by
      unfold CircleWord.offset; ring, N21_2.cis_add, N21_2.cis_int, mul_one]
  have h1 : ∑ i, d.ρ i * d.v i = d.total * d.w - ∑ i, d.ρ i * d.offset i := by
    simp only [v_fused hd0, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]; rfl
  have h2 : ∑ i, d.ρ i / Real.sqrt q * (1 - z * cis (-d.v i)).arg =
      d.total / Real.sqrt q * (1 - z * cis (-d.w)).arg := by
    simp only [hcis]
    rw [← Finset.sum_mul, ← Finset.sum_div]; rfl
  have h3 : ∑ i, (ow d).ρ i * (ow d).v i = d.total * d.w := one_sum _ _ _ _
  have h4 : ∑ i, (ow d).ρ i / Real.sqrt q * (1 - z * cis (-(ow d).v i)).arg =
      d.total / Real.sqrt q * (1 - z * cis (-d.w)).arg := one_sum _ _ _ _
  unfold CircleWord.harmonic CircleWord.fusedConstant
  rw [h1, h2, h3, h4]
  show C - (d.w + (d.total * d.w - ∑ i, d.ρ i * d.offset i) / 2) / Real.sqrt q - _ - _ =
    C + (∑ i, d.ρ i * d.offset i) / (2 * Real.sqrt q) - (d.w + d.total * d.w / 2) / Real.sqrt q
      - _ - _
  rcases eq_or_ne (Real.sqrt q) 0 with h | h
  · simp [h]
  · have e : (d.w + (d.total * d.w - ∑ i, d.ρ i * d.offset i) / 2) / Real.sqrt q =
        (d.w + d.total * d.w / 2) / Real.sqrt q - (∑ i, d.ρ i * d.offset i) / (2 * Real.sqrt q) := by
      field_simp; ring
    rw [e]
    show _ - _ - 2 / Real.sqrt q * (1 - z * cis (-d.w)).arg - _ =
      _ - 2 / Real.sqrt q * (1 - z * cis (-d.w)).arg - _
    ring

theorem innovation_fused {f : Radial} (hf : f ∈ Cset) (t : ℝ≥0) :
    (fus d f).innovation d q b t = f.innovation (ow d) q b t := by
  rw [fus_eq d hf]
  unfold Radial.innovation
  rw [sum_gap_fusR]
  have : ∑ i, (ow d).ρ i * cotInt (f.gap (ow d) i) t = d.total * cotInt f.oneGap t := by
    have := one_sum d.w d.w d.total fun i => (ow d).ρ i * cotInt (f.gap (ow d) i) t
    rw [show f.gap (ow d) (i1 _ _ _) = f.oneGap from one_gap f _ _ _ _] at this
    exact this
  rw [this]; rfl

theorem poisson_fused {f : Radial} (hf : f ∈ Cset) (t : ℝ≥0) :
    (fus d f).poisson t = f.poisson t := by rw [fus_eq d hf]; rfl

theorem residual_fused {f : Radial} (hf : f ∈ Cset) (t : ℝ≥0) :
    (fus d f).residual t = f.residual t := by rw [fus_eq d hf]; rfl

section Kernel

variable (hq : 0 < q) (hd : d.ordered) (hd0 : ∀ i, d.gap i = 0) (hc : -2 < d.total)
include hq hd hd0 hc

omit hd hd0 in
theorem ae_ow : ∀ᵐ f ∂radial q (b/Real.sqrt q) (ow d), f.life = ⊤ ∧ f ∈ Cset := by
  rw [radial_ow]
  filter_upwards [ae_one_mem (μ := b/Real.sqrt q) (w := d.w) hq hc
    ⟨le_rfl, Real.two_pi_pos.le⟩] with f hf
  exact ⟨hf.1, hf.2.1⟩

theorem radial_ow_map : radial q (b/Real.sqrt q) d = (radial q (b/Real.sqrt q) (ow d)).map (fus d) := by
  rw [radial_ow]; exact radial_fused hq hd hd0 hc

theorem ae_fused_mem : ∀ᵐ r ∂radial q (b/Real.sqrt q) d, r.life = ⊤ ∧ r ∈ Cset := by
  rw [radial_ow_map hq hd hd0 hc]
  refine (ae_map_iff (measurable_fus d).aemeasurable
    ((OneUnique.measurable_life (measurableSet_singleton _)).inter measurableSet_Cset)).2 ?_
  filter_upwards [ae_ow (b := b) hq hc] with f hf
  exact ⟨by rw [fus_eq d hf.2]; exact hf.1, fus_mem d f⟩

/-- The conditional means agree. -/
theorem mean_fused {M M' : Radial → ℝ≥0 → DiskField}
    (h : KernelData q b (d.fusedConstant q C) L' (ow d) M) (h' : KernelData q b C L d M')
    (φ : DiskTest) (t : ℝ≥0) :
    ∀ᵐ f ∂radial q (b/Real.sqrt q) (ow d), M' (fus d f) t φ = M f t φ := by
  have := h.prob
  have := h'.prob
  let S : CircleWord → ℕ → Radial → ℝ := fun a => predictableSum
    (fun r t => against (r.poisson t) φ) (fun t r => r.innovation a q b t) (fun _ => (t : ℝ≥0∞))
  have h1 : TendstoInMeasure (radial q (b/Real.sqrt q) (ow d)) (S (ow d)) atTop
      (fun r => against ((ow d).harmonic q (d.fusedConstant q C)) φ - M r t φ) := by
    rw [← h.fst]
    exact tendstoInMeasure_fst ((h.mart _ (N21_2Fin.recordStop_const t)).1 φ)
  have h2 : TendstoInMeasure (radial q (b/Real.sqrt q) d) (S d) atTop
      (fun r => against (d.harmonic q C) φ - M' r t φ) := by
    rw [← h'.fst]
    exact tendstoInMeasure_fst ((h'.mart _ (N21_2Fin.recordStop_const t)).1 φ)
  have h3 : TendstoInMeasure (radial q (b/Real.sqrt q) (ow d)) (S (ow d)) atTop
      (fun r => against (d.harmonic q C) φ - M' (fus d r) t φ) := by
    intro e he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2 e he)
      (fun _ => zero_le) fun n => ?_
    rw [radial_ow_map hq hd hd0 hc]
    refine (measure_mono_ae ?_).trans (Measure.le_map_apply (measurable_fus d).aemeasurable _)
    filter_upwards [ae_ow (b := b) hq hc] with r hr hrS
    show _ ≤ edist (S d n (fus d r)) _
    have e1 : S d n (fus d r) = S (ow d) n r := by
      simp only [S, predictableSum, poisson_fused hr.2, innovation_fused hr.2]
    rw [e1]; exact hrS
  filter_upwards [tendstoInMeasure_ae_unique h1 h3] with r hr
  have e : against (d.harmonic q C) φ = against ((ow d).harmonic q (d.fusedConstant q C)) φ := by
    unfold against
    simp only [harmonic_fused hd0]
  rw [e] at hr
  linarith

/-- **The disk kernel at a fused word.** -/
theorem kernel_fused (hL : DiskKernels q b C L) (hL' : DiskKernels q b (d.fusedConstant q C) L') :
    L d = (L' (ow d)).map fun x => (fus d x.1, x.2) := by
  obtain ⟨M, h⟩ := exists_data hL' (ow_ordered d) ((ae_ow hq hc).mono fun _ h => h.1)
  obtain ⟨M', h'⟩ := exists_data hL hd ((ae_fused_mem hq hd hd0 hc).mono fun _ h => h.1)
  have := h.prob
  have := h'.prob
  let Φ : DiskPair → DiskPair := fun x => (fus d x.1, x.2)
  have hΦ : Measurable Φ := ((measurable_fus d).comp measurable_fst).prodMk measurable_snd
  have : IsProbabilityMeasure ((L' (ow d)).map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  have hgood := ae_ow (b := b) hq hc
  refine diskPair_ext (Q := (L' (ow d)).map Φ) ?_ ?_ fun φ t B hB => ?_
  · have hgood' := ae_fused_mem (b := b) hq hd hd0 hc
    rw [← h'.fst] at hgood'
    exact ae_of_ae_map measurable_fst.aemeasurable hgood'
  · have hS : MeasurableSet {x : DiskPair | x.1.life = ⊤ ∧ x.1 ∈ Cset} :=
      measurable_fst ((OneUnique.measurable_life (measurableSet_singleton _)).inter
        measurableSet_Cset)
    refine (ae_map_iff hΦ.aemeasurable hS).2 ?_
    have hg := hgood
    rw [← h.fst] at hg
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hg] with x hx
    exact ⟨by show (fus d x.1).life = ⊤; rw [fus_eq d hx.2]; exact hx.1, fus_mem d x.1⟩
  have hm : Measurable fun r : Radial => r.past t := N20_1Z.measurable_past t
  have hsetR : (fus d ⁻¹' ((fun r : Radial => r.past t) ⁻¹' B) : Set Radial)
      =ᵐ[radial q (b/Real.sqrt q) (ow d)]
        ((fun r : Radial => r.past t) ⁻¹' (fusP d ⁻¹' B) : Set Radial) := by
    filter_upwards [hgood] with r hr
    apply propext
    show (fus d r).past t ∈ B ↔ fusP d (r.past t) ∈ B
    rw [fus_eq d hr.2, past_fusR]
  have hset : (Φ ⁻¹' (Prod.fst ⁻¹' ((fun r : Radial => r.past t) ⁻¹' B)) : Set DiskPair)
      =ᵐ[L' (ow d)] (Prod.fst ⁻¹' ((fun r : Radial => r.past t) ⁻¹' (fusP d ⁻¹' B)) :
        Set DiskPair) := by
    rw [← h.fst] at hsetR
    exact ae_of_ae_map measurable_fst.aemeasurable hsetR
  rw [h'.char_past φ t hB, setIntegral_map (f := fun x : DiskPair => cis (x.2 φ))
    (measurable_fst (hm hB))
    ((measurable_cis_pair φ).comp measurable_snd).aestronglyMeasurable hΦ.aemeasurable,
    setIntegral_congr_set hset]
  show _ = ∫ x in (Prod.fst ⁻¹' ((fun r : Radial => r.past t) ⁻¹' (fusP d ⁻¹' B)) : Set DiskPair),
    cis (x.2 φ) ∂(L' (ow d))
  rw [h.char_past φ t (measurable_fusP d hB), radial_ow_map hq hd hd0 hc,
    setIntegral_map (hm hB) (by
      rw [← radial_ow_map hq hd hd0 hc]; exact h'.pastChar_meas φ t)
      (measurable_fus d).aemeasurable, setIntegral_congr_set hsetR]
  refine setIntegral_congr_ae (hm (measurable_fusP d hB)) ?_
  filter_upwards [mean_fused hq hd hd0 hc h h' φ t, hgood] with r hr hg _
  unfold pastChar
  rw [hr, residual_fused hg.2]

end Kernel

end IGBlueprint.Lib.N35_2Fin
