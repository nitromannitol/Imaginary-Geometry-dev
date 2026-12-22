import IGBlueprint.Lib.N21_2FinBase
import IGBlueprint.Lib.N21_2FinDisk
import IGBlueprint.Lib.N21_2FinRC
import IGBlueprint.Lib.N21_2FinChart
import IGBlueprint.Lib.N21_2FinKnown

/-! # Node 21.2: the disk field after a stop

A record stop of the entrance ray after the time `s`, read on the fiber over the record at `s`, is
a record stop of the radial path (`ae_recordStop_delay`). So the restart of the disk kernels
transfers to the plane ray: given the record at the stop, the inward path and the recharted disk
field have the law of the disk kernel at the word of the stop (`stop_jt`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N20_0

theorem known_mono {Ω : Type} {m m' : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    (h : m ≤ m') {A : Set Ω} (hA : Known P m A) : Known P m' A := by
  obtain ⟨B, hB, he⟩ := hA
  exact ⟨B, h _ hB, he⟩

theorem known_iInter {Ω : Type} {m : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type} [Countable ι] {A : ι → Set Ω}
    (h : ∀ i, Known P m (A i)) : Known P m (⋂ i, A i) := by
  choose B hB he using h
  refine ⟨⋂ i, B i, MeasurableSet.iInter hB, ?_⟩
  filter_upwards [ae_all_iff.2 he] with ω hω
  simp only [mem_iInter]
  exact forall_congr' hω

theorem observed_radPast_mono {s t : ℝ≥0} (h : s ≤ t) :
    observed (fun r : Radial => r.past s) ≤ observed (fun r : Radial => r.past t) := by
  rintro A ⟨B, hB, rfl⟩
  refine ⟨N20_1Z.cut s ⁻¹' B, N20_1Z.measurable_cut s hB, ?_⟩
  ext r
  show N20_1Z.cut s (r.past t) ∈ B ↔ r.past s ∈ B
  rw [N20_1Z.cut_past h]

theorem ae_gap {q μ w v ρ : ℝ} (hρ : -2 < ρ) (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂radial q μ (CircleWord.reciprocal w v ρ), r ∈ N21_3.Cset ∧ r.life = ⊤ ∧
      ∀ t : ℝ≥0, r.V 0 t + 2 * π - r.W t ∈ Icc 0 (2 * π) := by
  have h1 : ∀ᵐ r ∂radial q μ (CircleWord.reciprocal w v ρ), ∀ n : ℕ,
      r.V 0 (TopologicalSpace.denseSeq ℝ≥0 n) + 2 * π - r.W (TopologicalSpace.denseSeq ℝ≥0 n) ∈
        Icc 0 (2 * π) := by
    obtain ⟨e, F, X, B, ⟨hP, hX, hB, hA, hs⟩, hXm, hmap⟩ := radialLaw_recip (q := q) (μ := μ) hρ hx
    rw [ae_all_iff]
    intro n
    have hG : MeasurableSet {r : Radial | r.V 0 (TopologicalSpace.denseSeq ℝ≥0 n) + 2 * π -
        r.W (TopologicalSpace.denseSeq ℝ≥0 n) ∈ Icc 0 (2 * π)} :=
      (((measurable_radV 0 _).add_const _).sub (measurable_radW _)) measurableSet_Icc
    rw [← hmap, ae_map_iff hXm hG]
    filter_upwards [hs] with ω hω
    have hl := N21_3.life_eq_top_of_solves_sw (w := w) (v := v) (k := 1) hρ hω
    have h2 := (hω.2 (TopologicalSpace.denseSeq ℝ≥0 n) (by rw [hl]; exact le_top)).1.2 ⟨0, by
      show 0 < 1; norm_num⟩
    have h3 : ((X ω).V 0 (TopologicalSpace.denseSeq ℝ≥0 n) + 2 * π * ((1 : ℤ) : ℝ)) -
      (X ω).W (TopologicalSpace.denseSeq ℝ≥0 n) ∈ Icc 0 (2 * π) := h2
    simpa using h3
  filter_upwards [h1, ae_recip (q := q) (μ := μ) hρ hx] with r hr hr'
  refine ⟨⟨hr'.2.1, hr'.2.2.1⟩, hr'.1, fun t => ?_⟩
  have hc : Continuous fun t => r.V 0 t + 2 * π - r.W t :=
    ((hr'.2.2.1 0).add continuous_const).sub hr'.2.1
  have hcl : IsClosed ((fun t => r.V 0 t + 2 * π - r.W t) ⁻¹' Icc 0 (2 * π)) := isClosed_Icc.preimage hc
  have hd : Dense ((fun t => r.V 0 t + 2 * π - r.W t) ⁻¹' Icc 0 (2 * π)) :=
    (TopologicalSpace.denseRange_denseSeq ℝ≥0).mono (by rintro _ ⟨n, rfl⟩; exact hr n)
  exact (hcl.closure_eq ▸ hd t : t ∈ _)

section Delay

variable {p : Seed} [hg : Fact p.good] {τ : PlaneRay → ℝ} {g : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) → ℝ}

/-- A real function of the ray is read from its three paths. -/
theorem exists_stopRead (hτ : AEMeasurable τ p.rayLaw) :
    ∃ g : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) → ℝ, Measurable g ∧
      ∀ᵐ e ∂p.rayLaw, τ e = g (e.U, e.X, e.η) := by
  refine N21_2FinK.known_factor fun B hB => ?_
  obtain ⟨C, hC, hCB⟩ := hτ.measurable_mk hB
  refine ⟨(fun x => (x.1, x.2.1, x.2.2, true, true)) ⁻¹' C, ?_, ?_⟩
  · have h : Measurable fun x : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) => (x.1, x.2.1, x.2.2, true, true) := by
      fun_prop
    exact h hC
  · filter_upwards [hτ.ae_eq_mk, ae_cont hg.out] with e he hc
    have h1 : e ∈ (fun a : PlaneRay => (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η),
        decide (Continuous a.X))) ⁻¹' C ↔ e ∈ hτ.mk τ ⁻¹' B := by rw [← hCB]
    rw [mem_preimage, he]
    refine h1.symm.trans ?_
    show (e.U, e.X, e.η, decide (Continuous e.U ∧ Continuous e.η), decide (Continuous e.X)) ∈ C ↔ _
    rw [decide_eq_true hc.1, decide_eq_true hc.2]
    exact Iff.rfl

/-- The time from the cut at `s` to the stop, read from the record at `s` and the inward path. -/
def delay (g : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℂ) → ℝ) (s : ℝ) (x : PlaneRecord × Radial) : ℝ≥0 :=
  (g (rayGlue s x) - s).toNNReal

theorem measurable_delay (hgm : Measurable g) (s : ℝ) : Measurable (delay g s) :=
  ((hgm.comp (measurable_rayGlue s)).sub_const s).real_toNNReal

omit hg in
theorem delay_eq {e : PlaneRay} (he : FineRay e) (hgτ : τ e = g (e.U, e.X, e.η)) (s : ℝ) :
    delay g s (cutPair p s e) = (τ e - s).toNNReal := by
  unfold delay cutPair
  rw [rayGlue_eq he, hgτ]

variable {L : CircleWord → Measure DiskPair} (K : Kernel CircleWord DiskPair) [IsMarkovKernel K]

/-- Transfer of Borel properties of the ray to the fibers over the record at `s`. -/
theorem ae_fiber (hL : DiskKernels p.q p.b p.C L) (hK : ∀ a : CircleWord, a.ordered → K a = L a)
    (s : ℝ) {A : Set (PlaneRecord × Radial)} (hA : MeasurableSet A)
    (h : ∀ᵐ e ∂p.rayLaw, cutPair p s e ∈ A) :
    ∀ᵐ z ∂p.rayLaw.map (fun e => e.record p.ρ s),
      ∀ᵐ r ∂radial p.q (p.b/Real.sqrt p.q) (word z), (z, r) ∈ A := by
  have h1 : ∀ᵐ x ∂p.rayLaw.map (cutPair p s), x ∈ A := (ae_map_iff (aem_cutPair hg.out s) hA).2 h
  have h2 : p.rayLaw.map (cutPair p s) =
      (p.rayLaw.map fun e => e.record p.ρ s) ⊗ₘ (wordK K).map Prod.fst :=
    (ray_givenL K hL hK (recordStop_time _ s)).map_eq
  rw [h2] at h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h1, ae_legal hg.out s] with z hz hl
  rwa [Kernel.map_apply _ measurable_fst, show wordK K z = K (word z) from rfl,
    fst_kernel K hL hK hl.ordered] at hz

theorem ae_recordStop_delay (hL : DiskKernels p.q p.b p.C L)
    (hK : ∀ a : CircleWord, a.ordered → K a = L a) (hτ : RecordStop p.rayLaw PlaneRay.past τ)
    {s : ℝ} (hs : ∀ᵐ e ∂p.rayLaw, s ≤ τ e) (hgm : Measurable g)
    (hgτ : ∀ᵐ e ∂p.rayLaw, τ e = g (e.U, e.X, e.η)) :
    ∀ᵐ z ∂p.rayLaw.map (fun e => e.record p.ρ s),
      RecordStop (radial p.q (p.b/Real.sqrt p.q) (word z)) Radial.past (fun r => delay g s (z, r)) := by
  have h1 : ∀ u : ℚ, ∃ C : Set (ℝ → ℂ × ℝ × ℂ), MeasurableSet C ∧ ∀ᵐ e ∂p.rayLaw,
      τ e ≤ s + (Real.toNNReal u : ℝ) ↔ e.past (s + (Real.toNNReal u : ℝ)) ∈ C := fun u =>
    N21_2FinK.known_iff.1 (hτ.2 (s + (Real.toNNReal u : ℝ)))
  choose C hC hCe using h1
  have h2 : ∀ᵐ z ∂p.rayLaw.map (fun e => e.record p.ρ s), ∀ u : ℚ,
      ∀ᵐ r ∂radial p.q (p.b/Real.sqrt p.q) (word z),
        delay g s (z, r) ≤ Real.toNNReal u ↔ pastGlue s (Real.toNNReal u) (z, r.past (Real.toNNReal u)) ∈ C u := by
    rw [ae_all_iff]
    intro u
    have hA : MeasurableSet {x : PlaneRecord × Radial | delay g s x ≤ Real.toNNReal u ↔
        pastGlue s (Real.toNNReal u) (x.1, x.2.past (Real.toNNReal u)) ∈ C u} := by
      have e1 : MeasurableSet {x : PlaneRecord × Radial | delay g s x ≤ Real.toNNReal u} :=
        measurableSet_le (measurable_delay hgm s) measurable_const
      have e2 : MeasurableSet {x : PlaneRecord × Radial |
          pastGlue s (Real.toNNReal u) (x.1, x.2.past (Real.toNNReal u)) ∈ C u} :=
        ((measurable_pastGlue s _).comp (measurable_fst.prodMk
          ((N20_1Z.measurable_past _).comp measurable_snd))) (hC u)
      exact e1.iff e2
    refine ae_fiber K hL hK s hA ?_
    filter_upwards [ae_fine hg.out, hs, hgτ, hCe u] with e he hse hge hce
    show delay g s (cutPair p s e) ≤ _ ↔ pastGlue s _ (e.record p.ρ s, (e.inward s).past _) ∈ C u
    rw [delay_eq he hge, pastGlue_eq he, ← hce, Real.toNNReal_le_iff_le_coe]
    constructor <;> intro h <;> linarith
  filter_upwards [h2, ae_legal hg.out s] with z hz hl
  obtain ⟨w, v, hx, hwz⟩ := hl
  rw [hwz] at hz ⊢
  refine ⟨((measurable_delay hgm s).comp measurable_prodMk_left).aemeasurable, fun t => ?_⟩
  have hk : ∀ u : ℚ, Known (radial p.q (p.b/Real.sqrt p.q) (CircleWord.reciprocal w v p.ρ))
      (observed fun r : Radial => r.past (Real.toNNReal u)) {r | delay g s (z, r) ≤ Real.toNNReal u} :=
    fun u => N21_2FinK.known_iff.2 ⟨(fun y => pastGlue s (Real.toNNReal u) (z, y)) ⁻¹' C u,
      ((measurable_pastGlue s _).comp measurable_prodMk_left) (hC u), hz u⟩
  refine known_past_right hg.out.1 hg.out.2 hx fun t' ht => ?_
  have he : {r : Radial | delay g s (z, r) ≤ t} =
      ⋂ u : {u : ℚ // t < Real.toNNReal u ∧ Real.toNNReal u ≤ t'},
        {r | delay g s (z, r) ≤ Real.toNNReal u} := by
    ext r
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h u => h.trans u.2.1.le, fun h => ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 (lt_min hlt ht))
    have hu0 : (0 : ℝ) ≤ u := t.coe_nonneg.trans hu1.le
    have h3 : t < Real.toNNReal u := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu0]; exact hu1
    have h4 : Real.toNNReal u < min (delay g s (z, r)) t' := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu0]; exact hu2
    exact absurd (h ⟨u, h3, (h4.trans_le (min_le_right _ _)).le⟩)
      (not_le.2 (h4.trans_le (min_le_left _ _)))
  rw [he]
  exact known_iInter fun u => known_mono (observed_radPast_mono u.2.2) (hk u)

end Delay

end IGBlueprint.Lib.N21_2Fin
