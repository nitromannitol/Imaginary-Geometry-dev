import MoT.S09B2AD
import MoT.S03A8
import MoT.S05M6

/-!
# Piece 9b2a, part E: vertical sections of the strip have area zero

`secNull`: the event of a field `y` that no vertical line has positive area, written with countably many integrals; `secNull_borel`: it is Borel;
`secNull_iff`: it is that event, because the area is finite on compact sets of the window.
`sect_random`: 3.A8 for a chart which depends on the ray: 3.A8 for each fixed chart, then freezing (5.M6, `freeze_ae`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09B2A

open Anc Anc6 Anc7 S03S2 S03A8

/-- The horizontal coordinate of the area in the compact set `K`. -/
def reArea (γ : ℝ) {U : Window} (K : Set ℂ) (y : Fld U) : Measure ℝ := ((qArea γ y).restrict K).map Complex.re

/-- No vertical line has positive area, tested in the compact sets `K i`. -/
def secNull (γ : ℝ) {U : Window} (K : ℕ → Set ℂ) : Set (Fld U) :=
  {y | ∀ i n : ℕ, ∫⁻ c, cutK n (reArea γ (K i) y) {c} ∂(cutK n (reArea γ (K i) y)) = 0}

theorem meas_reArea (γ : ℝ) (U : Window) {K : Set ℂ} (hK : MeasurableSet K) : Measurable (reArea γ K : Fld U → Measure ℝ) :=
  by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e : ∀ y : Fld U, reArea γ K y s = qArea γ y (Complex.re ⁻¹' s ∩ K) := fun y => by
    rw [reArea, Measure.map_apply Complex.measurable_re hs, Measure.restrict_apply (Complex.measurable_re hs)]
  simp only [e]
  exact (Measure.measurable_coe ((Complex.measurable_re hs).inter hK)).comp (S03A2M.area_borel γ U).1

theorem secNull_borel (γ : ℝ) (U : Window) {K : ℕ → Set ℂ} (hK : ∀ i, MeasurableSet (K i)) :
    MeasurableSet (secNull γ K : Set (Fld U)) := by
  have e : (secNull γ K : Set (Fld U)) = ⋂ i, ⋂ n : ℕ, {y | ∫⁻ c, cutK n (reArea γ (K i) y) {c} ∂(cutK n (reArea γ (K i) y)) = 0} := by
    ext y; simp [secNull]
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun n => ?_
  have hG : Measurable fun m : Measure ℝ => ∫⁻ c, cutK n m {c} ∂(cutK n m) :=
    Measurable.lintegral_kernel_prod_right (κ := cutK n) (f := fun m c => cutK n m {c}) (measurable_atom n)
  exact (hG.comp (meas_reArea γ U (hK i))) (measurableSet_singleton 0)

/-- Compact sets which fill an open set. -/
theorem fill (U : Window) : ∃ K : ℕ → Set ℂ, (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ points U) ∧ points U = ⋃ i, K i := by
  obtain ⟨F, h1, h2, h3, h4⟩ := U.isOpen.exists_iUnion_isClosed
  refine ⟨fun i => F i ∩ Metric.closedBall 0 i, fun i => (isCompact_closedBall _ _).inter_left (h1 i), fun i => inter_subset_left.trans (h2 i), ?_⟩
  refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun i => inter_subset_left.trans (h2 i))
  have hz' : z ∈ ⋃ n, F n := h3 ▸ hz
  obtain ⟨n, hn⟩ := mem_iUnion.1 hz'
  obtain ⟨m, hm⟩ := exists_nat_ge ‖z‖
  refine mem_iUnion.2 ⟨max n m, h4 (le_max_left _ _) hn, ?_⟩
  rw [mem_closedBall_zero_iff]
  exact hm.trans (by exact_mod_cast le_max_right n m)

theorem reArea_single (γ : ℝ) {U : Window} {K : Set ℂ} (y : Fld U) (x : ℝ) :
    reArea γ K y {x} = qArea γ y ({z | z.re = x} ∩ K) := by
  have h : MeasurableSet {z : ℂ | z.re = x} := Complex.measurable_re (measurableSet_singleton x)
  rw [reArea, Measure.map_apply Complex.measurable_re (measurableSet_singleton x)]
  exact Measure.restrict_apply h

theorem secNull_of {γ : ℝ} {U : Window} (K : ℕ → Set ℂ) {y : Fld U} (h : ∀ x : ℝ, qArea γ y {z | z.re = x} = 0) : y ∈ secNull γ K := by
  intro i n
  refine (lintegral_congr fun c => ?_).trans lintegral_zero
  rw [cutK_apply]; split_ifs
  · rw [reArea_single]; exact measure_mono_null inter_subset_left (h c)
  · rfl

theorem of_secNull {γ : ℝ} {U : Window} {K : ℕ → Set ℂ} (hK : ∀ i, IsCompact (K i)) (hU : ∀ i, K i ⊆ points U)
    (hf : points U = ⋃ i, K i) {y : Fld U} (h0 : qArea γ y (points U)ᶜ = 0) (h : y ∈ secNull γ K) (x : ℝ) :
    qArea γ y {z | z.re = x} = 0 := by
  have h1 : ∀ i, qArea γ y ({z | z.re = x} ∩ K i) = 0 := fun i => by
    have fin : reArea γ (K i) y univ < ⊤ := by
      rw [reArea, Measure.map_apply Complex.measurable_re MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
      exact area_fin γ y (hK i) (hU i)
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt fin.ne
    have h2 := h i n
    have e : cutK n (reArea γ (K i) y) = reArea γ (K i) y := by rw [cutK_apply, ite_eq_left hn.le]
    rw [e] at h2
    have h3 : reArea γ (K i) y {x} * reArea γ (K i) y {x} ≤ 0 := by
      rw [← h2, ← lintegral_singleton (fun c => reArea γ (K i) y {c}) x]
      exact setLIntegral_le_lintegral _ _
    rw [← reArea_single]
    exact mul_self_eq_zero.1 (le_antisymm h3 bot_le)
  refine measure_mono_null (t := (⋃ i, {z : ℂ | z.re = x} ∩ K i) ∪ (points U)ᶜ) (fun z hz => ?_)
    (measure_union_null (measure_iUnion_null h1) h0)
  by_cases hu : z ∈ points U
  · rw [hf] at hu
    obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    exact Or.inl (mem_iUnion.2 ⟨i, hz, hi⟩)
  · exact Or.inr hu

theorem conf_top {ψ : ℂ → ℂ} {V U : Window} (h : Conf ψ V U) : Conf ψ V ⊤ := ⟨h.diff, h.inj, fun _ _ => mem_univ _⟩

theorem compl_null (γ : ℝ) {U : Window} (y : Fld U) : qArea γ y (points U)ᶜ = 0 := by
  by_cases H : ∃ μ, QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ y) μ
  · obtain ⟨μ, hμ⟩ := H
    exact (qArea_eq hμ).1
  · unfold qArea; rw [dite_eq_right H]; simp

/-- A Borel property of the field in a chart known from `𝒟` is an event of `𝒟` and the field, off a null set of charts. -/
theorem version_event {Ω : Type} {𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (γ : ℝ)
    {U V : Window} {ψ : Ω → ℂ → ℂ} (hψ : ∀ᵐ ω ∂P, Conf (ψ ω) V U) (hk : ∀ z ∈ points V, S05M6.KnownBy 𝒟 P fun ω => ψ ω z)
    {s : Set (Fld V)} (hs : MeasurableSet s) :
    ∃ B : Set (Ω × Fld U), MeasurableSet[𝒟.prod inferInstance] B ∧ ∀ᵐ ω ∂P, ∀ y, (ω, y) ∈ B ↔ chg γ V (ψ ω) y ∈ s := by
  obtain ⟨ω₀, h₀⟩ := hψ.exists
  have h1 : Measurable[(S05M6.star 𝒟 P).prod inferInstance] fun q : Ω × Fld U =>
      chg γ V (ψ (S05M6.move {ω | Conf (ψ ω) V U} ω₀ q.1)) q.2 :=
    Measurable.comp (g := fun q : Fld U × Ω => chg γ V (ψ (S05M6.move {ω | Conf (ψ ω) V U} ω₀ q.2)) q.1)
      (@S05M6.meas_family Ω (S05M6.star 𝒟 P) γ U V (fun ω => ψ (S05M6.move {ω | Conf (ψ ω) V U} ω₀ ω))
        (fun ω => S05M6.move_mem (C := {ω | Conf (ψ ω) V U}) h₀ ω) fun z hz => (hk z hz).move hψ ω₀)
      (@measurable_swap Ω (Fld U) (S05M6.star 𝒟 P) _)
  have h2 : Measurable (s.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hs
  obtain ⟨g, hg, hg'⟩ := S05M6.prod_version (h2.comp h1)
  refine ⟨g ⁻¹' {1}, hg (measurableSet_singleton 1), ?_⟩
  filter_upwards [hg', hψ] with ω h3 h4 y
  have h5 := h3 y
  simp only [Function.comp, S05M6.move_eq (C := {ω | Conf (ψ ω) V U}) h4] at h5
  rw [mem_preimage, mem_singleton_iff, ← h5]
  by_cases h6 : chg γ V (ψ ω) y ∈ s
  · simp [h6]
  · simp [h6]

/-- **3.A8 for a chart known from the ray.** -/
theorem sect_random {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {a : Ω → PlaneRay}
    {h : Ω → PlaneField} (E : InwardPair γ w P a h) {V : Window} {ψ : Ω → ℂ → ℂ} (hψ : ∀ᵐ ω ∂P, Conf (ψ ω) V deletedPlane)
    (hk : ∀ z ∈ points V, S05M6.KnownBy (MeasurableSpace.comap a inferInstance) P fun ω => ψ ω z) :
    ∀ᵐ ω ∂P, ∀ x : ℝ, qArea γ (chg γ V (ψ ω) (h ω)) {z | z.re = x} = 0 := by
  have hP := E.field.prob
  obtain ⟨K, hK, hU, hf⟩ := fill V
  obtain ⟨B, hBm, hB⟩ := version_event γ (hψ.mono fun _ h => conf_top h) hk (secNull_borel γ V fun i => (hK i).measurableSet)
  have h3 := S05M6.freeze_ae E.field (S03F1.ker_kerC ⊤) (Eventually.of_forall fun _ _ => locInt_planeMean γ w ⊤) hBm (by
      filter_upwards [hB, hψ] with ω h4 h5 _ ν hν
      have h6 := (sections_null hγ _ _ (locGFF_chg γ h5 (locGFF_free hν))).1
      have hr := Lib.N2_3R.measurable_restrictField (V := deletedPlane) (U := ⊤) le_top
      have h7 := ae_of_ae_map hr.aemeasurable (ae_of_ae_map (measurable_chg γ h5).aemeasurable h6)
      filter_upwards [h7] with y hy
      refine (h4 y).2 (secNull_of K ?_)
      rwa [chg_rest γ h5 le_top] at hy)
  filter_upwards [h3, hB] with ω h4 h5
  exact of_secNull hK hU hf (compl_null γ _) ((h5 _).1 (h4 (mem_univ ω)))

end MoT.S09B2A
