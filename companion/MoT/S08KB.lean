import IGBlueprint.Lib.N22_1FinRay
import QuantumZipper.Proofs.Zipper.FieldLawler3Refl
import MoT.S03A5
import MoT.Sk08Def

/-!
# Piece 8k2, part A: null sets of the plane have no quantum area, also if they are random and independent of the field

* `null_fixed`: for a Gaussian field with kernel `-log|z-w| + g`, `g` continuous on the window `V`, a set of Lebesgue measure zero has
  no area on `V` (first moment, 3.A5b), and the rule of additions holds (3.A2).
* `measurableSet_null`: the event "the area of `h` does not charge `A x`" is Borel in `(x, h)`, if `{(x, z) : z ∈ A x}` is.
* `null_prod`: so by Fubini the same for a random set which is independent of the field.
* `measurableSet_ray`, `measurableSet_chord`: the ranges of the curves are measurable in the curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S08K

open MoT.Anc MoT.S03A2

variable {γ : ℝ} {U V : Window}

theorem area_meas (γ : ℝ) (U : Window) : Measurable (qArea γ : Fld U → Measure ℂ) := ((S03A2M.choice_borel γ).1 U).1

/-- The area is finite on compact sets of the window and does not charge the complement, whether the limit exists or not. -/
theorem area_basic (γ : ℝ) (h : Fld U) :
    qArea γ h (points U)ᶜ = 0 ∧ ∀ K, IsCompact K → K ⊆ points U → qArea γ h K < ⊤ := by
  by_cases H : ∃ μ, QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) μ
  · obtain ⟨μ, hμ⟩ := H
    exact ⟨(qArea_eq hμ).1, (qArea_eq hμ).2.1⟩
  · unfold qArea; rw [dite_eq_right H]; simp

/-- Compact sets which exhaust a window. -/
theorem exists_exhaust (U : Window) : ∃ K : ℕ → Set ℂ, (∀ n, IsCompact (K n) ∧ K n ⊆ points U) ∧ ⋃ n, K n = points U := by
  obtain ⟨F, hF, hFU, hU, hm⟩ := U.isOpen.exists_iUnion_isClosed
  refine ⟨fun n => F n ∩ Metric.closedBall 0 n, fun n => ⟨(isCompact_closedBall _ _).inter_left (hF n), inter_subset_left.trans (hFU n)⟩, ?_⟩
  refine Subset.antisymm (iUnion_subset fun n => inter_subset_left.trans (hFU n)) fun z hz => ?_
  rw [show points U = (U : Set ℂ) from rfl, ← hU] at hz
  obtain ⟨n, hn⟩ := mem_iUnion.1 hz
  obtain ⟨m, hm'⟩ := exists_nat_ge ‖z‖
  refine mem_iUnion.2 ⟨max n m, hm (le_max_left _ _) hn, mem_closedBall_zero_iff.2 (hm'.trans ?_)⟩
  exact_mod_cast le_max_right n m

/-- A family of measures, each finite, which is measurable in the parameter: null sections form a measurable set. -/
theorem measurableSet_section {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {m : Y → Measure ℂ} (hm : Measurable m)
    (hf : ∀ y, m y univ < ⊤) {S : Set (X × ℂ)} (hS : MeasurableSet S) :
    MeasurableSet {q : X × Y | m q.2 {z | (q.1, z) ∈ S} = 0} := by
  -- normalize, so that the family is a finite kernel
  let c : Y → ℝ≥0∞ := fun y => (1 + m y univ)⁻¹
  have hc : Measurable c := (measurable_const.add ((Measure.measurable_coe MeasurableSet.univ).comp hm)).inv
  have hc0 : ∀ y, c y ≠ 0 := fun y => ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, (hf y).ne⟩)
  have hκ : Measurable fun q : X × Y => c q.2 • m q.2 := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact (hc.comp measurable_snd).mul ((Measure.measurable_coe hs).comp (hm.comp measurable_snd))
  let κ : Kernel (X × Y) ℂ := ⟨fun q => c q.2 • m q.2, hκ⟩
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun q => by
    show (c q.2 • m q.2) univ ≤ 1
    rw [Measure.smul_apply, smul_eq_mul]
    calc c q.2 * m q.2 univ ≤ c q.2 * (1 + m q.2 univ) := by gcongr; exact le_add_self
      _ ≤ 1 := ENNReal.inv_mul_le_one _⟩⟩
  have hT : MeasurableSet {p : (X × Y) × ℂ | (p.1.1, p.2) ∈ S} :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd) hS
  have h1 := Kernel.measurable_kernel_prodMk_left (κ := κ) hT
  have e : {q : X × Y | m q.2 {z | (q.1, z) ∈ S} = 0} =
      {q : X × Y | κ q (Prod.mk q ⁻¹' {p : (X × Y) × ℂ | (p.1.1, p.2) ∈ S}) = 0} := by
    ext q
    show _ ↔ (c q.2 • m q.2) {z | (q.1, z) ∈ S} = 0
    rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero]
    exact ⟨Or.inr, fun h => h.resolve_left (hc0 _)⟩
  rw [e]
  exact h1 (measurableSet_singleton 0)

/-- **The null event is Borel** in the parameter of the set and in the field. -/
theorem measurableSet_null (γ : ℝ) (U : Window) {X : Type} [MeasurableSpace X] {A : X → Set ℂ}
    (hA : MeasurableSet {q : X × ℂ | q.2 ∈ A q.1}) : MeasurableSet {q : X × Fld U | qArea γ q.2 (A q.1) = 0} := by
  obtain ⟨K, hK, hKU⟩ := exists_exhaust U
  have e : {q : X × Fld U | qArea γ q.2 (A q.1) = 0} =
      ⋂ n, {q : X × Fld U | (qArea γ q.2).restrict (K n) {z | (q.1, z) ∈ {q : X × ℂ | q.2 ∈ A q.1}} = 0} := by
    ext q
    have hs : MeasurableSet (A q.1) := measurable_prodMk_left hA
    simp only [mem_iInter, mem_ofPred_eq]
    have h2 : ∀ n, (qArea γ q.2).restrict (K n) (A q.1) = qArea γ q.2 (A q.1 ∩ K n) := fun n => Measure.restrict_apply hs
    constructor
    · intro h n
      exact (h2 n).trans (measure_mono_null inter_subset_left h)
    · intro h
      refine measure_mono_null (t := (points U)ᶜ ∪ ⋃ n, A q.1 ∩ K n) (fun z hz => ?_)
        (measure_union_null (area_basic γ q.2).1 (measure_iUnion_null fun n => (h2 n).symm.trans (h n)))
      by_cases hzU : z ∈ points U
      · rw [← hKU] at hzU
        obtain ⟨n, hn⟩ := mem_iUnion.1 hzU
        exact Or.inr (mem_iUnion.2 ⟨n, hz, hn⟩)
      · exact Or.inl hzU
  rw [e]
  refine MeasurableSet.iInter fun n => measurableSet_section (m := fun h : Fld U => (qArea γ h).restrict (K n)) ?_ (fun h => ?_) hA
  · refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.restrict_apply hs]
    exact (Measure.measurable_coe (hs.inter (hK n).1.measurableSet)).comp (area_meas γ U)
  · rw [Measure.restrict_apply_univ]; exact (area_basic γ h).2 _ (hK n).1 (hK n).2

/-- **Fubini.** If for almost every field each fixed null set of the plane has no area, the same holds for an independent random null set. -/
theorem null_prod {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν] {μ : Measure (Fld U)} [SFinite μ] {A : X → Set ℂ}
    (hA : MeasurableSet {q : X × ℂ | q.2 ∈ A q.1}) (h0 : ∀ᵐ x ∂ν, volume (A x) = 0)
    (hμ : ∀ B, MeasurableSet B → volume B = 0 → ∀ᵐ h ∂μ, qArea γ h B = 0) : ∀ᵐ q ∂ν.prod μ, qArea γ q.2 (A q.1) = 0 := by
  have hm := measurableSet_null γ U hA
  refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
  filter_upwards [h0] with x hx using hμ _ (measurable_prodMk_left hA) hx

/-- **A fixed null set has no area**, and the rule of additions holds, for the restriction to `V` of a Gaussian field with the kernel
`-log|z-w| + g`, `g` continuous on `V`. -/
theorem null_fixed (hγ : γ ∈ Ioo 0 2) (hVU : V ≤ U) {g : ℂ → ℂ → ℝ} {μ : Measure (Fld U)} (hg : Cont2 g (points V))
    (hμ : IsGaussField U (bulkKer g) μ) (hl : LocGFF V (μ.map (restrictField V))) :
    (∀ᵐ h ∂μ, AreaWeyl γ (restrictField V h)) ∧
    ∀ B, MeasurableSet B → volume B = 0 → ∀ᵐ h ∂μ, qArea γ (restrictField V h) B = 0 := by
  have hr : Measurable (restrictField V : Fld U → Fld V) := Lib.N2_3R.measurable_restrictField hVU
  have := hμ.1
  have hμV : IsGaussField V (bulkKer g) (μ.map (restrictField V)) := by
    refine ⟨inferInstance, fun φ => ?_⟩
    have e : ∫ h, cis (h φ) ∂(μ.map (restrictField V)) = ∫ h, cis (restrictField V h φ) ∂μ :=
      integral_map hr.aemeasurable (S03F1.continuous_cis.measurable.comp (Lib.N25_2.measurable_eval φ)).aestronglyMeasurable
    rw [e]
    simp only [S03F1.restrict_eval hVU]
    rw [hμ.2 (asTest U φ)]
    simp only [S03F1.asTest_apply hVU]
  refine ⟨ae_of_ae_map hr.aemeasurable (area_class hγ V _ hl), fun B hB h0 => ?_⟩
  have h1 := (S03A5.mean hγ).1 V g _ hg hμV hl (B ∩ points V) inter_subset_right (hB.inter V.isOpen.measurableSet)
  rw [setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_left h0)] at h1
  have h2 := (lintegral_eq_zero_iff ((Measure.measurable_coe (hB.inter V.isOpen.measurableSet)).comp (area_meas γ V))).1 h1
  refine ae_of_ae_map (p := fun h : Fld V => qArea γ h B = 0) hr.aemeasurable (h2.mono fun h hh => ?_)
  refine measure_mono_null (t := (B ∩ points V) ∪ (points V)ᶜ) (fun z hz => ?_) (measure_union_null hh (area_basic γ h).1)
  by_cases hzV : z ∈ points V
  exacts [Or.inl ⟨hz, hzV⟩, Or.inr hzV]

/-! ## The curves are measurable sets -/

/-- The range of a random path is measurable in the parameter and the point, on the event `C` on which the path is continuous. -/
theorem measurableSet_range {X T : Type} [MeasurableSpace X] [MetricSpace T] [ProperSpace T] [Nonempty T]
    {f : X → T → ℂ} (hf : ∀ t, Measurable fun x => f x t) {C : Set X} (hC : MeasurableSet C) (hc : ∀ x ∈ C, Continuous (f x)) :
    MeasurableSet {q : X × ℂ | q.2 ∈ {z | q.1 ∈ C ∧ z ∈ range (f q.1)}} := by
  let o : T := Classical.arbitrary T
  have hD : ∀ n : ℕ, ∃ D ⊆ Metric.closedBall o n, D.Countable ∧ Metric.closedBall o n ⊆ closure D := fun n =>
    (TopologicalSpace.IsSeparable.of_separableSpace _).exists_countable_dense_subset
  choose D hDs hDc hDd using hD
  have e : {q : X × ℂ | q.2 ∈ {z | q.1 ∈ C ∧ z ∈ range (f q.1)}} =
      {q : X × ℂ | q.1 ∈ C} ∩ ⋃ n, ⋂ j : ℕ, ⋃ t ∈ D n, {q : X × ℂ | dist (f q.1 t) q.2 < 1 / ((j : ℝ) + 1)} := by
    ext ⟨x, z⟩
    simp only [mem_inter_iff, mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop]
    refine and_congr_right fun hx => ⟨?_, ?_⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (dist t o)
      refine ⟨n, fun j => ?_⟩
      have h1 : t ∈ closure (D n) := hDd n hn
      have h2 : {s | dist (f x s) (f x t) < 1 / ((j : ℝ) + 1)} ∈ 𝓝 t :=
        (isOpen_lt ((hc x hx).dist continuous_const) continuous_const).mem_nhds (by
          show dist (f x t) (f x t) < _; rw [dist_self]; positivity)
      obtain ⟨s, hs, hsD⟩ := mem_closure_iff_nhds.1 h1 _ h2
      exact ⟨s, hsD, hs⟩
    · rintro ⟨n, hn⟩
      have hK : IsClosed (f x '' Metric.closedBall o n) := ((isCompact_closedBall o n).image (hc x hx)).isClosed
      have hz : z ∈ closure (f x '' Metric.closedBall o n) := by
        refine Metric.mem_closure_iff.2 fun ε hε => ?_
        obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
        obtain ⟨t, ht, h1⟩ := hn j
        exact ⟨f x t, mem_image_of_mem _ (hDs n ht), by rw [dist_comm]; exact h1.trans hj⟩
      rw [hK.closure_eq] at hz
      obtain ⟨t, -, rfl⟩ := hz
      exact ⟨t, rfl⟩
  rw [e]
  refine (measurable_fst hC).inter (.iUnion fun n => .iInter fun j => .biUnion (hDc n) fun t _ => ?_)
  exact measurableSet_lt (((hf t).comp measurable_fst).dist measurable_snd) measurable_const

/-- The ray: a measurable random set which is `range a.η` for continuous rays. -/
def raySet (a : PlaneRay) : Set ℂ := {z | a ∈ {a : PlaneRay | Continuous a.U ∧ Continuous a.η} ∧ z ∈ range a.η}

/-- The same for the chord. -/
def chordSet (a : Stage) : Set ℂ := {z | a ∈ {a : Stage | Continuous a.η} ∧ z ∈ range a.η}

open scoped Classical in
theorem measurableSet_ray : MeasurableSet {q : PlaneRay × ℂ | q.2 ∈ raySet q.1} := by
  refine measurableSet_range (f := fun a : PlaneRay => a.η) Lib.N22_1Fin.measurable_rayη ?_ fun a ha => ha.2
  have h : Measurable fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η) :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp (comap_measurable _)
  have h1 := h (measurableSet_singleton true)
  convert h1 using 1
  ext a
  simp

theorem measurableSet_inray : MeasurableSet {q : PlaneRay × ℂ | q.2 ∈ {z | z⁻¹ ∈ raySet q.1}} :=
  (measurable_fst.prodMk measurable_snd.inv) measurableSet_ray

theorem measurableSet_chord : MeasurableSet {q : Stage × ℂ | q.2 ∈ chordSet q.1} := by
  refine measurableSet_range (f := fun a : Stage => a.η) Lib.PathMeasurable.measurable_eta_at
    Lib.PathMeasurable.measurableSet_cont fun a ha => ha

/-- `1/z ∈ range` describes the inward ray. -/
theorem inTrace_iff {a : PlaneRay} {z : ℂ} : z ∈ Sk08.inTrace a ↔ z⁻¹ ∈ range a.η := by
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨t, (inv_inv _).symm⟩
  · rintro ⟨t, h⟩; exact ⟨t, show (a.η t)⁻¹ = z by rw [h, inv_inv]⟩

end MoT.S08K
