import MoT.Pf.S02_B7
import MoT.LevGoodDef

/-!
# 2.B7: Lemma 2.2 in its two other forms

`lemma_2_2` (continuous observed process, marks in `C(ℝ≥0, E)`, statement in `LevRegen`) and `lemma_2_2_cadlag` (marks in the space of
all functions, statement in `LevGood`) follow from `S02_B7.lemma_2_2_cadlagPath`: the Poisson process of the càdlàg marks is mapped by
a measurable map of the marks.
-/

set_option autoImplicit false

noncomputable section

namespace MoT.Pf.S02_B7m

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open MoT.Lev MoT.POIA

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-! ## A Poisson process of marks under a map of the marks -/

section map

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

theorem isPoisson_congr {P : Measure Ω} {N N' : Ω → Measure S} {M : Measure S} (h : IsPoisson N M P)
    (e : ∀ᵐ ω ∂P, N ω = N' ω) : IsPoisson N' M P where
  law A hA hM := (h.law A hA hM).congr (e.mono fun ω hω => by simp only [hω])
  indep n A hA hM hd := (h.indep n A hA hM hd).congr fun i => e.mono fun ω hω => by simp only [hω]

theorem map_markMeasure {φ : S → T} (hφ : Measurable φ) (J : Set ℝ≥0) (m : ℝ≥0 → S) :
    (markMeasure J m).map (Prod.map id φ) = markMeasure J fun v => φ (m v) := by
  have h : Measurable (Prod.map (id : ℝ≥0 → ℝ≥0) φ) := measurable_id.prodMap hφ
  unfold markMeasure
  rw [Measure.map_sum h.aemeasurable]
  congr 1
  funext v
  rw [Measure.map_dirac' h]
  rfl

theorem isPoisson_mapMarks {P : Measure Ω} {φ : S → T} (hφ : Measurable φ) {J : Ω → Set ℝ≥0} {m : Ω → ℝ≥0 → S} {n : Measure S}
    [SigmaFinite n] [SFinite (n.map φ)] (h : IsPoisson (fun ω => markMeasure (J ω) (m ω)) (leb.prod n) P) :
    IsPoisson (fun ω => markMeasure (J ω) fun v => φ (m ω v)) (leb.prod (n.map φ)) P := by
  have h1 := isPoisson_map h (measurable_id.prodMap hφ : Measurable (Prod.map (id : ℝ≥0 → ℝ≥0) φ))
  have e : (leb.prod n).map (Prod.map id φ) = leb.prod (n.map φ) := by
    have : SFinite leb := by unfold leb; infer_instance
    have h := Measure.map_prod_map leb n measurable_id hφ
    rw [Measure.map_id] at h
    exact h.symm
  rw [e] at h1
  exact isPoisson_congr h1 (Eventually.of_forall fun ω => map_markMeasure hφ _ _)

/-- A map of the paths which keeps the lifetimes keeps the tail of the lifetimes, and the image is σ-finite. -/
theorem sigmaFinite_mapMarks {n : Measure (S × ℝ≥0)} {g : S → T} (hg : Measurable g) (h0 : n {q | q.2 = 0} = 0) {f : ℝ → ℝ}
    (ht : ∀ t : ℝ, 0 < t → n {q | t < q.2} = ENNReal.ofReal (f t)) : SigmaFinite (n.map (Prod.map g (id : ℝ≥0 → ℝ≥0))) := by
  have hφ : Measurable (Prod.map g (id : ℝ≥0 → ℝ≥0)) := hg.prodMap measurable_id
  set A : ℕ → Set (T × ℝ≥0) := fun k => {q | q.2 = 0} ∪ {q | 1 / ((k : ℝ≥0) + 1) < q.2} with hA
  have hAm : ∀ k, MeasurableSet (A k) := fun k =>
    (measurableSet_eq_fun measurable_snd measurable_const).union (measurableSet_lt measurable_const measurable_snd)
  refine ⟨⟨⟨A, fun _ => trivial, fun k => ?_, ?_⟩⟩⟩
  · rw [Measure.map_apply hφ (hAm k)]
    have hsub : Prod.map g id ⁻¹' A k ⊆ {q : S × ℝ≥0 | q.2 = 0} ∪ {q | (1 / ((k : ℝ) + 1)) < (q.2 : ℝ)} := by
      rintro q (h | h)
      · exact Or.inl h
      · refine Or.inr ?_
        have h' := NNReal.coe_lt_coe.2 (show 1 / ((k : ℝ≥0) + 1) < q.2 from h)
        push_cast at h'
        exact h'
    refine (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt ?_)
    rw [h0, zero_add, ht _ (by positivity)]
    exact ENNReal.ofReal_lt_top
  · refine eq_univ_of_forall fun q => mem_iUnion.2 ?_
    rcases eq_or_ne q.2 0 with h | h
    · exact ⟨0, Or.inl h⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (pos_iff_ne_zero.2 h)
    exact ⟨k, Or.inr hk⟩

end map

/-! ## Càdlàg marks as continuous marks -/

/-- A dense sequence of times. -/
def dq : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0

open Classical in
/-- A continuous path is read as it is, any other path as zero. -/
def toCp (q : CadPath E) : C(ℝ≥0, E) := if h : Continuous q.1 then ⟨q.1, h⟩ else 0

/-- A càdlàg path which is uniformly continuous on a dense set of each `[0,N]` is continuous. -/
lemma continuous_iff_dense (q : CadPath E) :
    Continuous q.1 ↔ ∀ N m : ℕ, ∃ k : ℕ, ∀ i j : ℕ, dq i ≤ N → dq j ≤ N → dist (dq i) (dq j) < 1 / (k + 1 : ℝ) →
      dist (q.1 (dq i)) (q.1 (dq j)) ≤ 1 / (m + 1 : ℝ) := by
  constructor
  · intro h N m
    have hu := (isCompact_Icc (a := (0 : ℝ≥0)) (b := N)).uniformContinuousOn_of_continuous h.continuousOn
    obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1 hu (1 / (m + 1 : ℝ)) (by positivity)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    exact ⟨k, fun i j hi hj hd => (H _ ⟨zero_le, hi⟩ _ ⟨zero_le, hj⟩ (hd.trans hk)).le⟩
  · intro h
    have hne : ∀ x : ℝ≥0, (𝓝[Ioi x ∩ range dq] x).NeBot := by
      intro x
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      have h1 : Ioi x ⊆ closure (Ioi x ∩ range dq) :=
        (TopologicalSpace.denseRange_denseSeq ℝ≥0).open_subset_closure_inter isOpen_Ioi
      have h2 := closure_mono h1
      rw [closure_closure, closure_Ioi] at h2
      exact h2 self_mem_Ici
    have hlim : ∀ x : ℝ≥0, Tendsto q.1 (𝓝[Ioi x ∩ range dq] x) (𝓝 (q.1 x)) := fun x =>
      (q.2.isRightContinuous x).tendsto.mono_left (nhdsWithin_mono _ inter_subset_left)
    refine continuous_iff_continuousAt.2 fun x₀ => Metric.continuousAt_iff.2 fun ε hε => ?_
    set N : ℕ := ⌈x₀⌉₊ + 2 with hN
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨k, hk⟩ := h N m
    have hk0 : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    refine ⟨min (1 / (k + 1 : ℝ)) 1, lt_min hk0 one_pos, fun {x} hx => ?_⟩
    have hxN : ∀ y : ℝ≥0, dist y x₀ < 1 → y < N := by
      intro y hy
      have h1 : (y : ℝ) - x₀ < 1 := (le_abs_self _).trans_lt hy
      have h2 : (x₀ : ℝ) ≤ (⌈x₀⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil x₀
      rw [← NNReal.coe_lt_coe, hN]; push_cast; linarith
    have hx1 := hxN x (hx.trans_le (min_le_right _ _))
    have hx0 := hxN x₀ (by simp)
    have := hne x
    have := hne x₀
    have hd : dist x x₀ < 1 / (k + 1 : ℝ) := hx.trans_le (min_le_left _ _)
    have h1 : Tendsto (fun p : ℝ≥0 × ℝ≥0 => dist (q.1 p.1) (q.1 p.2))
        ((𝓝[Ioi x ∩ range dq] x) ×ˢ (𝓝[Ioi x₀ ∩ range dq] x₀)) (𝓝 (dist (q.1 x) (q.1 x₀))) :=
      ((hlim x).comp tendsto_fst).dist ((hlim x₀).comp tendsto_snd)
    have h2 : dist (q.1 x) (q.1 x₀) ≤ 1 / (m + 1 : ℝ) := by
      refine le_of_tendsto h1 ?_
      have h3 : ∀ᶠ p in (𝓝[Ioi x ∩ range dq] x) ×ˢ (𝓝[Ioi x₀ ∩ range dq] x₀), dist p.1 p.2 < 1 / (k + 1 : ℝ) := by
        have h4 : Tendsto (fun p : ℝ≥0 × ℝ≥0 => dist p.1 p.2)
            ((𝓝[Ioi x ∩ range dq] x) ×ˢ (𝓝[Ioi x₀ ∩ range dq] x₀)) (𝓝 (dist x x₀)) :=
          (tendsto_fst.mono_right nhdsWithin_le_nhds).dist (tendsto_snd.mono_right nhdsWithin_le_nhds)
        exact h4.eventually_lt_const hd
      have h5 : ∀ y : ℝ≥0, y < N → ∀ᶠ d in 𝓝[Ioi y ∩ range dq] y, d ∈ range dq ∧ d ≤ N := fun y hy => by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hy)] with d h1 h2
        exact ⟨h1.2, le_of_lt h2⟩
      filter_upwards [h3, (h5 x hx1).prod_mk (h5 x₀ hx0)] with p hp hp'
      obtain ⟨⟨⟨i, hi⟩, hiN⟩, ⟨j, hj⟩, hjN⟩ := hp'
      rw [← hi, ← hj] at hp ⊢
      exact hk i j (hi ▸ hiN) (hj ▸ hjN) hp
    exact h2.trans_lt (hm.trans (half_lt_self hε))

lemma measurableSet_continuous_cad [BorelSpace E] [SecondCountableTopology E] : MeasurableSet {q : CadPath E | Continuous q.1} := by
  have he : ∀ t, Measurable fun q : CadPath E => q.1 t := fun t =>
    (measurable_pi_apply t).comp measurable_subtype_coe
  have e : {q : CadPath E | Continuous q.1} = ⋂ N : ℕ, ⋂ m : ℕ, ⋃ k : ℕ, ⋂ i : ℕ, ⋂ j : ℕ,
      {q | dq i ≤ N → dq j ≤ N → dist (dq i) (dq j) < 1 / (k + 1 : ℝ) →
        dist (q.1 (dq i)) (q.1 (dq j)) ≤ 1 / (m + 1 : ℝ)} := by
    ext q
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    exact continuous_iff_dense q
  rw [e]
  refine MeasurableSet.iInter fun N => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  refine MeasurableSet.imp (MeasurableSet.const _) (MeasurableSet.imp (MeasurableSet.const _)
    (MeasurableSet.imp (MeasurableSet.const _) (measurableSet_le ((he _).dist (he _)) measurable_const)))

lemma measurable_toCp [BorelSpace E] [SecondCountableTopology E] : Measurable (toCp (E := E)) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have e : (fun q : CadPath E => toCp q t) = {q | Continuous q.1}.indicator fun q => q.1 t := by
    funext q
    by_cases h : Continuous q.1
    · rw [indicator_of_mem (show q ∈ {q : CadPath E | Continuous q.1} from h), toCp, dite_eq_left h]; rfl
    · rw [indicator_of_notMem (show q ∉ {q : CadPath E | Continuous q.1} from h), toCp, dite_eq_right h]; rfl
  rw [e]
  exact ((measurable_pi_apply t).comp measurable_subtype_coe).indicator measurableSet_continuous_cad

lemma toCp_toD {f : ℝ≥0 → E} (hf : Continuous f) : toCp (toD f) = toC f := by
  have h1 : (toD f).1 = f := by rw [toD, dite_eq_left hf.isCadlag]
  rw [toCp, toC, dite_eq_left hf, dite_eq_left (h1.symm ▸ hf : Continuous (toD f).1)]
  ext1 t
  exact congrFun h1 t

/-! ## The two forms of Lemma 2.2 -/

theorem lemma_2_2 {P : Measure Ω} [IsProbabilityMeasure P] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E} (h : IsRegen 𝓕 F X P) (hX : ∀ᵐ ω ∂P, Continuous (path X ω))
    {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 F X β ℓ P) :
    ∃ n : Measure (C(ℝ≥0, E) × ℝ≥0), SigmaFinite n ∧ n {q | q.2 = 0} = 0 ∧
      (∀ t : ℝ, 0 < t → n {q | t < q.2} = ENNReal.ofReal (t ^ (-β) / Real.Gamma (1 - β))) ∧
      (∀ r : ℝ, 0 < r → n {q | ∃ u, r < ‖q.1 u‖} < ⊤) ∧
      IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path X ω))) (leb.prod n) P := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : SecondCountableTopology E := inferInstance
  obtain ⟨m, hm, hm0, ht, -, hs, hp⟩ := MoT.Pf.S02_B7.lemma_2_2_cadlagPath h h0 h1 hℓ
  have hg : Measurable (toCp (E := E)) := measurable_toCp
  have hφ : Measurable (Prod.map (toCp (E := E)) (id : ℝ≥0 → ℝ≥0)) := hg.prodMap measurable_id
  have := sigmaFinite_mapMarks hg hm0 ht
  refine ⟨m.map (Prod.map toCp id), inferInstance, ?_, fun t h => ?_, fun r hr => ?_, ?_⟩
  · rw [Measure.map_apply hφ (measurableSet_eq_fun measurable_snd measurable_const)]
    exact hm0
  · rw [Measure.map_apply hφ (measurableSet_lt measurable_const measurable_snd.coe_nnreal_real)]
    exact ht t h
  · refine lt_of_le_of_lt ?_ (hs r hr)
    have hmeas : MeasurableSet {q : C(ℝ≥0, E) × ℝ≥0 | ∃ u, r < ‖q.1 u‖} := by
      have e : {q : C(ℝ≥0, E) × ℝ≥0 | ∃ u, r < ‖q.1 u‖} = Prod.fst ⁻¹' {e : C(ℝ≥0, E) | ∃ u, r < ‖e u‖} := rfl
      rw [e]
      refine measurable_fst (IsOpen.measurableSet ?_)
      simp only [setOf_exists]
      exact isOpen_iUnion fun u => isOpen_lt continuous_const (ContinuousEvalConst.continuous_eval_const u).norm
    rw [Measure.map_apply hφ hmeas]
    refine measure_mono ?_
    rintro q ⟨u, hu⟩
    refine ⟨u, ?_⟩
    change r < ‖toCp q.1 u‖ at hu
    by_cases hc : Continuous q.1.1
    · rw [toCp, dite_eq_left hc] at hu
      exact hu
    · rw [toCp, dite_eq_right hc] at hu
      simp only [ContinuousMap.zero_apply, norm_zero] at hu
      exact absurd hr hu.not_gt
  · refine isPoisson_congr (isPoisson_mapMarks hφ hp) (hX.mono fun ω hω => ?_)
    congr 1
    funext v
    have hc : Continuous (piece (path X ω) (invL (path ℓ ω) v) (invR (path ℓ ω) v)) :=
      (hω.comp (continuous_const.add (continuous_id.min continuous_const))).sub continuous_const
    exact Prod.ext (toCp_toD hc) rfl

theorem lemma_2_2_cadlag {P : Measure Ω} [IsProbabilityMeasure P] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E} (h : IsRegen 𝓕 F X P)
    {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 F X β ℓ P) :
    ∃ n : Measure ((ℝ≥0 → E) × ℝ≥0), SigmaFinite n ∧ n {q | q.2 = 0} = 0 ∧
      (∀ t : ℝ, 0 < t → n {q | t < q.2} = ENNReal.ofReal (t ^ (-β) / Real.Gamma (1 - β))) ∧
      IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMarkD (path ℓ ω) (path X ω))) (leb.prod n) P := by
  obtain ⟨m, hm, hm0, ht, -, -, hp⟩ := MoT.Pf.S02_B7.lemma_2_2_cadlagPath h h0 h1 hℓ
  have hg : Measurable (Subtype.val : CadPath E → ℝ≥0 → E) := measurable_subtype_coe
  have hφ : Measurable (Prod.map (Subtype.val : CadPath E → ℝ≥0 → E) (id : ℝ≥0 → ℝ≥0)) := hg.prodMap measurable_id
  have := sigmaFinite_mapMarks hg hm0 ht
  refine ⟨m.map (Prod.map Subtype.val id), inferInstance, ?_, fun t h => ?_, ?_⟩
  · rw [Measure.map_apply hφ (measurableSet_eq_fun measurable_snd measurable_const)]
    exact hm0
  · rw [Measure.map_apply hφ (measurableSet_lt measurable_const measurable_snd.coe_nnreal_real)]
    exact ht t h
  · refine isPoisson_congr (isPoisson_mapMarks hφ hp) ?_
    filter_upwards [h.cadlag] with ω hω
    congr 1
    funext v
    exact Prod.ext (MoT.Pf.S02_B7.toD_piece hω _ _) rfl

end MoT.Pf.S02_B7m
