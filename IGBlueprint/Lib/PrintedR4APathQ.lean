import IGBlueprint.Lib.PrintedR4ALaw
import InteractingSLE.Spec.Exist.Param12FamilyRel

/-!
# The path properties of the drive under the limit law

The properties of an integrated drive on `[0, s]` form a measurable property of the pair of the
stopped path and the time `s`, so they pass from the ordinary law to the limit law.

-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Topology Metric InteractingSLE InteractingSLE.StoppedPath
  InteractingSLE.Coupling QuantumZipper
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.R4A

universe v

variable {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {nL nR : ℕ} {X : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
  {Br : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {M : ℝ≥0 → Ω → ℝ} {σ : ℕ → Ω → ℝ≥0} {κ : ℝ} {z : ℂ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {Q : Measure (SkelObs (DState nL nR))} {Z : ℕ → SkelObs (DState nL nR) → C(ℝ≥0, DState nL nR)}
  {c : ℕ → SkelObs (DState nL nR) → ℝ≥0} {Y : ℕ → Ω → C(ℝ≥0, DState nL nR)}

/-! ### The sets of states -/

/-- The sides of the force points. -/
def orderSet (nL nR : ℕ) : Set (DState nL nR) :=
  {p | (∀ i j, i ≤ j → p.2.1 j ≤ p.2.1 i) ∧ (∀ i, p.2.1 i ≤ p.1) ∧ (∀ i, p.1 ≤ p.2.2 i) ∧
    ∀ i j, i ≤ j → p.2.2 i ≤ p.2.2 j}

theorem isClosed_orderSet : IsClosed (orderSet nL nR) := by
  have h1 : ∀ i : Fin nL, Continuous fun p : DState nL nR => p.2.1 i := fun i =>
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have h2 : ∀ i : Fin nR, Continuous fun p : DState nL nR => p.2.2 i := fun i =>
    (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  simp only [orderSet, setOf_and, setOf_forall]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun _ => isClosed_le (h1 j) (h1 i))
    (IsClosed.inter (isClosed_iInter fun i => isClosed_le (h1 i) continuous_fst)
      (IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_fst (h2 i))
        (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le (h2 i) (h2 j))))

/-- Exactly the left points of `A` collide, the others by a margin. -/
def colL (nR : ℕ) (A : Finset (Fin nL)) (m : ℕ) : Set (DState nL nR) :=
  {p | (∀ i ∈ A, p.2.1 i = p.1) ∧ ∀ i ∉ A, 1 / ((m : ℝ) + 1) ≤ |p.2.1 i - p.1|}

/-- Exactly the right points of `A` collide, the others by a margin. -/
def colR (nL : ℕ) (A : Finset (Fin nR)) (m : ℕ) : Set (DState nL nR) :=
  {p | (∀ i ∈ A, p.2.2 i = p.1) ∧ ∀ i ∉ A, 1 / ((m : ℝ) + 1) ≤ |p.2.2 i - p.1|}

theorem isClosed_colL (A : Finset (Fin nL)) (m : ℕ) : IsClosed (colL nR A m) := by
  have h1 : ∀ i : Fin nL, Continuous fun p : DState nL nR => p.2.1 i := fun i =>
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  simp only [colL, setOf_and, setOf_forall]
  exact IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (h1 i) continuous_fst)
    (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((h1 i).sub continuous_fst).abs)

theorem isClosed_colR (A : Finset (Fin nR)) (m : ℕ) : IsClosed (colR nL A m) := by
  have h1 : ∀ i : Fin nR, Continuous fun p : DState nL nR => p.2.2 i := fun i =>
    (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  simp only [colR, setOf_and, setOf_forall]
  exact IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (h1 i) continuous_fst)
    (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((h1 i).sub continuous_fst).abs)

/-- A finite family of nonzero numbers has a common margin, which may be chosen large. -/
theorem eventually_margin {ι : Type*} [Finite ι] (f : ι → ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ i, f i ≠ 0 → 1 / ((m : ℝ) + 1) ≤ |f i| := by
  refine eventually_all.2 fun i => ?_
  by_cases hi : f i = 0
  · exact Eventually.of_forall fun m h => absurd hi h
  · exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const
      (abs_pos.2 hi)).mono fun m h _ => h

theorem filterL_of_mem_colL {A : Finset (Fin nL)} {m : ℕ} {p : DState nL nR} (h : p ∈ colL nR A m) :
    Finset.univ.filter (fun i => p.2.1 i = p.1) = A := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hi => ?_, h.1 i⟩
  by_contra hA
  have h1 := h.2 i hA
  rw [hi, sub_self, abs_zero] at h1
  exact absurd h1 (not_le.2 (by positivity))

theorem filterR_of_mem_colR {A : Finset (Fin nR)} {m : ℕ} {p : DState nL nR} (h : p ∈ colR nL A m) :
    Finset.univ.filter (fun i => p.2.2 i = p.1) = A := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hi => ?_, h.1 i⟩
  by_contra hA
  have h1 := h.2 i hA
  rw [hi, sub_self, abs_zero] at h1
  exact absurd h1 (not_le.2 (by positivity))

theorem eventually_mem_col (p : DState nL nR) : ∀ᶠ m : ℕ in atTop,
    p ∈ colL nR (Finset.univ.filter fun i => p.2.1 i = p.1) m ∧
      p ∈ colR nL (Finset.univ.filter fun i => p.2.2 i = p.1) m := by
  filter_upwards [eventually_margin fun i => p.2.1 i - p.1,
    eventually_margin fun i => p.2.2 i - p.1] with m h1 h2
  refine ⟨⟨fun i hi => (Finset.mem_filter.1 hi).2, fun i hi => h1 i fun h => hi ?_⟩,
    fun i hi => (Finset.mem_filter.1 hi).2, fun i hi => h2 i fun h => hi ?_⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_eq_zero.1 h⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_eq_zero.1 h⟩

/-- **The states below the threshold are a countable union of compact sets.** -/
theorem exists_compacts_belowThreshold (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) :
    ∃ K : ℕ → Set (DState nL nR), (∀ k, IsCompact (K k)) ∧ (∀ k, K k ⊆ belowThreshold ρL ρR) ∧
      belowThreshold ρL ρR ⊆ ⋃ k, K k := by
  classical
  set good : Finset (Fin nL) × Finset (Fin nR) → Prop :=
    fun q => -2 < ∑ i ∈ q.1, ρL i ∧ -2 < ∑ i ∈ q.2, ρR i with hgood
  set C : (Finset (Fin nL) × Finset (Fin nR)) × ℕ → Set (DState nL nR) := fun k =>
    if good k.1 then colL nR k.1.1 k.2 ∩ colR nL k.1.2 k.2 ∩ closedBall 0 k.2 else ∅ with hC
  obtain ⟨e, he⟩ := exists_surjective_nat ((Finset (Fin nL) × Finset (Fin nR)) × ℕ)
  refine ⟨fun k => C (e k), fun k => ?_, fun k p hp => ?_, fun p hp => ?_⟩
  · show IsCompact (C (e k))
    simp only [hC]
    split_ifs
    · exact (isCompact_closedBall _ _).inter_left
        ((isClosed_colL _ _).inter (isClosed_colR _ _))
    · exact isCompact_empty
  · simp only [hC] at hp
    split_ifs at hp with h
    · show ¬ ForceWord.ThresholdCondition ρL ρR p.1 p.2.1 p.2.2
      unfold ForceWord.ThresholdCondition
      rw [filterL_of_mem_colL hp.1.1, filterR_of_mem_colR hp.1.2, not_or, not_le, not_le]
      exact h
    · exact absurd hp (notMem_empty p)
  · have hg : good (Finset.univ.filter (fun i => p.2.1 i = p.1),
        Finset.univ.filter (fun i => p.2.2 i = p.1)) := by
      have h : ¬ ForceWord.ThresholdCondition ρL ρR p.1 p.2.1 p.2.2 := hp
      unfold ForceWord.ThresholdCondition at h
      rw [not_or, not_le, not_le] at h
      exact h
    obtain ⟨m, hm, hmb⟩ := ((eventually_mem_col p).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (dist p 0))).exists
    obtain ⟨k, hk⟩ := he (((Finset.univ.filter (fun i => p.2.1 i = p.1)),
      (Finset.univ.filter (fun i => p.2.2 i = p.1))), m)
    refine mem_iUnion.2 ⟨k, ?_⟩
    simp only [hC, hk, if_pos hg]
    exact ⟨⟨hm.1, hm.2⟩, hmb⟩

/-! ### A closed set met before a time -/

theorem isClosed_exists_le {E : Type*} [TopologicalSpace E] {F : Set E} (hF : IsClosed F) :
    IsClosed {p : C(ℝ≥0, E) × ℝ≥0 | ∃ t ≤ p.2, p.1 t ∈ F} := by
  have hc : Continuous fun q : (C(ℝ≥0, E) × ℝ≥0) × unitInterval => q.1.1 ((q.2 : ℝ).toNNReal * q.1.2) :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_snd)).mul
        (continuous_snd.comp continuous_fst)))
  have h := isClosedMap_fst_of_compactSpace (X := C(ℝ≥0, E) × ℝ≥0) (Y := unitInterval) _ (hF.preimage hc)
  convert h using 1
  ext p
  constructor
  · rintro ⟨t, ht, htF⟩
    have h1 : (t : ℝ) / p.2 ∈ unitInterval :=
      ⟨div_nonneg t.coe_nonneg p.2.coe_nonneg,
        div_le_one_of_le₀ (NNReal.coe_le_coe.2 ht) p.2.coe_nonneg⟩
    refine ⟨(p, ⟨_, h1⟩), ?_, rfl⟩
    have h2 : ((t : ℝ) / p.2).toNNReal * p.2 = t := by
      rw [← NNReal.coe_div, Real.toNNReal_coe]
      rcases eq_or_ne p.2 0 with h0 | h0
      · have : t = 0 := le_antisymm (h0 ▸ ht) zero_le
        simp [h0, this]
      · exact div_mul_cancel₀ t h0
    show p.1 (((t : ℝ) / p.2).toNNReal * p.2) ∈ F
    rw [h2]
    exact htF
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(q.2 : ℝ).toNNReal * q.1.2, mul_le_of_le_one_left zero_le ?_, hq⟩
    exact Real.toNNReal_le_one.2 q.2.2.2

theorem measurableSet_forall_below (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) :
    MeasurableSet {p : C(ℝ≥0, DState nL nR) × ℝ≥0 | ∀ t ≤ p.2, p.1 t ∈ belowThreshold ρL ρR} := by
  classical
  set F : (Finset (Fin nL) × ℕ) ⊕ (Finset (Fin nR) × ℕ) → Set (DState nL nR) :=
    Sum.elim (fun q => if ∑ i ∈ q.1, ρL i ≤ -2 then colL nR q.1 q.2 else ∅)
      (fun q => if ∑ i ∈ q.1, ρR i ≤ -2 then colR nL q.1 q.2 else ∅) with hF
  have hFc : ∀ k, IsClosed (F k) := by
    rintro (q | q)
    · simp only [hF, Sum.elim_inl]
      split_ifs
      exacts [isClosed_colL _ _, isClosed_empty]
    · simp only [hF, Sum.elim_inr]
      split_ifs
      exacts [isClosed_colR _ _, isClosed_empty]
  have hmem : ∀ p : DState nL nR, p ∈ belowThreshold ρL ρR ↔ ∀ k, p ∉ F k := by
    intro p
    constructor
    · intro h k hk
      have h' : ¬ ForceWord.ThresholdCondition ρL ρR p.1 p.2.1 p.2.2 := h
      apply h'
      unfold ForceWord.ThresholdCondition
      rcases k with q | q
      · simp only [hF, Sum.elim_inl] at hk
        split_ifs at hk with hb
        · exact Or.inl (by rwa [filterL_of_mem_colL hk])
        · exact absurd hk (notMem_empty p)
      · simp only [hF, Sum.elim_inr] at hk
        split_ifs at hk with hb
        · exact Or.inr (by rwa [filterR_of_mem_colR hk])
        · exact absurd hk (notMem_empty p)
    · intro h hth
      unfold ForceWord.ThresholdCondition at hth
      obtain ⟨m, hm⟩ := (eventually_mem_col p).exists
      rcases hth with hb | hb
      · refine h (Sum.inl (Finset.univ.filter (fun i => p.2.1 i = p.1), m)) ?_
        simp only [hF, Sum.elim_inl, if_pos hb]
        exact hm.1
      · refine h (Sum.inr (Finset.univ.filter (fun i => p.2.2 i = p.1), m)) ?_
        simp only [hF, Sum.elim_inr, if_pos hb]
        exact hm.2
  have e : {p : C(ℝ≥0, DState nL nR) × ℝ≥0 | ∀ t ≤ p.2, p.1 t ∈ belowThreshold ρL ρR}
      = (⋃ k, {p : C(ℝ≥0, DState nL nR) × ℝ≥0 | ∃ t ≤ p.2, p.1 t ∈ F k})ᶜ := by
    ext p
    simp only [mem_setOf_eq, mem_compl_iff, mem_iUnion, not_exists, not_and]
    constructor
    · exact fun h k t ht => (hmem _).1 (h t ht) k
    · exact fun h t ht => (hmem _).2 fun k => h k t ht
  rw [e]
  exact (MeasurableSet.iUnion fun k => (isClosed_exists_le (hFc k)).measurableSet).compl

theorem measurableSet_forall_order :
    MeasurableSet {p : C(ℝ≥0, DState nL nR) × ℝ≥0 | ∀ t ≤ p.2, p.1 t ∈ orderSet nL nR} := by
  have e : {p : C(ℝ≥0, DState nL nR) × ℝ≥0 | ∀ t ≤ p.2, p.1 t ∈ orderSet nL nR}
      = {p : C(ℝ≥0, DState nL nR) × ℝ≥0 | ∃ t ≤ p.2, p.1 t ∈ (orderSet nL nR)ᶜ}ᶜ := by
    ext p
    simp
  rw [e]
  refine MeasurableSet.compl ?_
  obtain ⟨G, hGc, -, hGU, -⟩ :=
    (isClosed_orderSet (nL := nL) (nR := nR)).isOpen_compl.exists_iUnion_isClosed
  have e' : {p : C(ℝ≥0, DState nL nR) × ℝ≥0 | ∃ t ≤ p.2, p.1 t ∈ (orderSet nL nR)ᶜ}
      = ⋃ k, {p : C(ℝ≥0, DState nL nR) × ℝ≥0 | ∃ t ≤ p.2, p.1 t ∈ G k} := by
    ext p
    simp only [← hGU, mem_setOf_eq, mem_iUnion]
    exact ⟨fun ⟨t, ht, k, hk⟩ => ⟨k, t, ht, hk⟩, fun ⟨k, t, ht, hk⟩ => ⟨t, ht, k, hk⟩⟩
  rw [e']
  exact .iUnion fun k => (isClosed_exists_le (hGc k)).measurableSet

/-! ### The integral equations and the collisions -/

/-- The integral equation, integrability and null collisions of one force point on `[0, s]`, for a
force point read by `g` with start `x`. -/
structure PointSLE (x : ℝ) (g : DState nL nR → ℝ) (f : C(ℝ≥0, DState nL nR)) (s : ℝ≥0) :
    Prop where
  int : IntervalIntegrable (fun r : ℝ => ((f r.toNNReal).1 - g (f r.toNNReal))⁻¹) volume 0 s
  eq : ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ 1 → g (f ((q : ℝ).toNNReal * s))
    = x + ∫ r in (0 : ℝ)..(((q : ℝ).toNNReal * s : ℝ≥0) : ℝ),
        2 / (g (f r.toNNReal) - (f r.toNNReal).1)
  null : volume {r : ℝ | 0 ≤ r ∧ r.toNNReal ≤ s ∧ (f r.toNNReal).1 = g (f r.toNNReal)} = 0

theorem measurableSet_pointSLE (x : ℝ) {g : DState nL nR → ℝ} (hg : Continuous g) :
    MeasurableSet {p : C(ℝ≥0, DState nL nR) × ℝ≥0 | PointSLE x g p.1 p.2} := by
  have hev : Measurable fun q : C(ℝ≥0, DState nL nR) × ℝ≥0 => q.1 q.2 :=
    continuous_eval.measurable
  have hf : Measurable fun q : (C(ℝ≥0, DState nL nR) × ℝ≥0) × ℝ => q.1.1 q.2.toNNReal :=
    hev.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_real_toNNReal.comp measurable_snd))
  have hw : Measurable fun q : (C(ℝ≥0, DState nL nR) × ℝ≥0) × ℝ => (q.1.1 q.2.toNNReal).1 :=
    measurable_fst.comp hf
  have hv : Measurable fun q : (C(ℝ≥0, DState nL nR) × ℝ≥0) × ℝ => g (q.1.1 q.2.toNNReal) :=
    hg.measurable.comp hf
  have hI : ∀ (k : (C(ℝ≥0, DState nL nR) × ℝ≥0) × ℝ → ℝ), Measurable k →
      ∀ e : C(ℝ≥0, DState nL nR) × ℝ≥0 → ℝ, Measurable e →
      Measurable fun p => ∫ r in Ioc 0 (e p), k (p, r) := by
    intro k hk e he
    have hm : Measurable fun q : (C(ℝ≥0, DState nL nR) × ℝ≥0) × ℝ =>
        (Ioc 0 (e q.1)).indicator (fun r => k (q.1, r)) q.2 := by
      have h1 : MeasurableSet {q : (C(ℝ≥0, DState nL nR) × ℝ≥0) × ℝ | 0 < q.2 ∧ q.2 ≤ e q.1} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd (he.comp measurable_fst))
      exact hk.indicator h1
    have h := (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    have e' : (fun p => ∫ r in Ioc 0 (e p), k (p, r))
        = fun p => ∫ r, (Ioc 0 (e p)).indicator (fun r => k (p, r)) r :=
      funext fun p => (integral_indicator measurableSet_Ioc).symm
    rw [e']
    exact h
  have hint : MeasurableSet {p : C(ℝ≥0, DState nL nR) × ℝ≥0 |
      IntervalIntegrable (fun r : ℝ => ((p.1 r.toNNReal).1 - g (p.1 r.toNNReal))⁻¹)
        volume 0 p.2} := by
    have hk : Measurable fun q : (C(ℝ≥0, DState nL nR) × ℝ≥0) × ℝ =>
        ((q.1.1 q.2.toNNReal).1 - g (q.1.1 q.2.toNNReal))⁻¹ := (hw.sub hv).inv
    have hm : Measurable fun q : (C(ℝ≥0, DState nL nR) × ℝ≥0) × ℝ =>
        (Ioc 0 (q.1.2 : ℝ)).indicator
          (fun r => ‖((q.1.1 r.toNNReal).1 - g (q.1.1 r.toNNReal))⁻¹‖ₑ) q.2 := by
      have h1 : MeasurableSet
          {q : (C(ℝ≥0, DState nL nR) × ℝ≥0) × ℝ | 0 < q.2 ∧ q.2 ≤ (q.1.2 : ℝ)} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd
            (NNReal.continuous_coe.measurable.comp (measurable_snd.comp measurable_fst)))
      exact hk.enorm.indicator h1
    have h := hm.lintegral_prod_right' (ν := volume)
    have e : {p : C(ℝ≥0, DState nL nR) × ℝ≥0 |
          IntervalIntegrable (fun r : ℝ => ((p.1 r.toNNReal).1 - g (p.1 r.toNNReal))⁻¹)
            volume 0 p.2}
        = {p | (∫⁻ r, (Ioc 0 (p.2 : ℝ)).indicator
            (fun r => ‖((p.1 r.toNNReal).1 - g (p.1 r.toNNReal))⁻¹‖ₑ) r) < ∞} := by
      ext p
      rw [mem_setOf_eq, mem_setOf_eq, intervalIntegrable_iff_integrableOn_Ioc_of_le p.2.coe_nonneg,
        lintegral_indicator measurableSet_Ioc, IntegrableOn, Integrable, hasFiniteIntegral_iff_enorm]
      have hk' : Measurable fun r : ℝ => ((p.1 r.toNNReal).1 - g (p.1 r.toNNReal))⁻¹ :=
        hk.comp measurable_prodMk_left
      exact and_iff_right hk'.aestronglyMeasurable
    rw [e]
    exact measurableSet_lt h measurable_const
  have heq : MeasurableSet {p : C(ℝ≥0, DState nL nR) × ℝ≥0 |
      ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ 1 → g (p.1 ((q : ℝ).toNNReal * p.2))
        = x + ∫ r in (0 : ℝ)..(((q : ℝ).toNNReal * p.2 : ℝ≥0) : ℝ),
            2 / (g (p.1 r.toNNReal) - (p.1 r.toNNReal).1)} := by
    have e : {p : C(ℝ≥0, DState nL nR) × ℝ≥0 |
          ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ 1 → g (p.1 ((q : ℝ).toNNReal * p.2))
            = x + ∫ r in (0 : ℝ)..(((q : ℝ).toNNReal * p.2 : ℝ≥0) : ℝ),
                2 / (g (p.1 r.toNNReal) - (p.1 r.toNNReal).1)}
        = ⋂ q : ℚ, ⋂ _ : 0 ≤ (q : ℝ), ⋂ _ : (q : ℝ) ≤ 1,
          {p : C(ℝ≥0, DState nL nR) × ℝ≥0 | g (p.1 ((q : ℝ).toNNReal * p.2))
            = x + ∫ r in Ioc (0 : ℝ) (((q : ℝ).toNNReal * p.2 : ℝ≥0) : ℝ),
                2 / (g (p.1 r.toNNReal) - (p.1 r.toNNReal).1)} := by
      ext p
      simp only [mem_setOf_eq, mem_iInter]
      refine forall_congr' fun q => forall_congr' fun _ => forall_congr' fun _ => ?_
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _)]
    rw [e]
    refine .iInter fun q => .iInter fun _ => .iInter fun _ => ?_
    have h1 : Measurable fun p : C(ℝ≥0, DState nL nR) × ℝ≥0 => (q : ℝ).toNNReal * p.2 :=
      measurable_const.mul measurable_snd
    refine measurableSet_eq_fun (hg.measurable.comp (hev.comp (measurable_fst.prodMk h1))) ?_
    exact measurable_const.add (hI (fun q => 2 / (g (q.1.1 q.2.toNNReal) - (q.1.1 q.2.toNNReal).1))
      (measurable_const.div (hv.sub hw)) _ (NNReal.continuous_coe.measurable.comp h1))
  have hnull : MeasurableSet {p : C(ℝ≥0, DState nL nR) × ℝ≥0 |
      volume {r : ℝ | 0 ≤ r ∧ r.toNNReal ≤ p.2 ∧ (p.1 r.toNNReal).1 = g (p.1 r.toNNReal)} = 0} := by
    have hA : MeasurableSet {q : (C(ℝ≥0, DState nL nR) × ℝ≥0) × ℝ |
        0 ≤ q.2 ∧ q.2.toNNReal ≤ q.1.2 ∧ (q.1.1 q.2.toNNReal).1 = g (q.1.1 q.2.toNNReal)} :=
      (measurableSet_le measurable_const measurable_snd).inter
        ((measurableSet_le (measurable_real_toNNReal.comp measurable_snd)
          (measurable_snd.comp measurable_fst)).inter (measurableSet_eq_fun hw hv))
    have h := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hA
    exact h (measurableSet_singleton 0)
  have e : {p : C(ℝ≥0, DState nL nR) × ℝ≥0 | PointSLE x g p.1 p.2}
      = _ ∩ (_ ∩ _) := Set.ext fun p =>
    (⟨fun h => ⟨h.int, h.eq, h.null⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩ :
      PointSLE x g p.1 p.2 ↔ _ ∧ _ ∧ _)
  rw [e]
  exact hint.inter (heq.inter hnull)

/-- The path properties of an integrated drive on `[0, s]`. -/
structure StoppedSLE (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ)
    (f : C(ℝ≥0, DState nL nR)) (s : ℝ≥0) : Prop where
  order : ∀ t ≤ s, f t ∈ orderSet nL nR
  below : ∀ t ≤ s, f t ∈ belowThreshold ρL ρR
  left : ∀ i, PointSLE (xL i) (fun p => p.2.1 i) f s
  right : ∀ i, PointSLE (xR i) (fun p => p.2.2 i) f s

theorem measurableSet_stoppedSLE (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ)
    (ρR : Fin nR → ℝ) :
    MeasurableSet {p : C(ℝ≥0, DState nL nR) × ℝ≥0 | StoppedSLE xL xR ρL ρR p.1 p.2} := by
  have h1 : ∀ i : Fin nL, Continuous fun p : DState nL nR => p.2.1 i := fun i =>
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have h2 : ∀ i : Fin nR, Continuous fun p : DState nL nR => p.2.2 i := fun i =>
    (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  have e : {p : C(ℝ≥0, DState nL nR) × ℝ≥0 | StoppedSLE xL xR ρL ρR p.1 p.2}
      = {p | ∀ t ≤ p.2, p.1 t ∈ orderSet nL nR} ∩
        ({p | ∀ t ≤ p.2, p.1 t ∈ belowThreshold ρL ρR} ∩
          ((⋂ i, {p | PointSLE (xL i) (fun p => p.2.1 i) p.1 p.2}) ∩
            ⋂ i, {p | PointSLE (xR i) (fun p => p.2.2 i) p.1 p.2})) := by
    ext p
    simp only [mem_inter_iff, mem_setOf_eq, mem_iInter]
    exact ⟨fun h => ⟨h.order, h.below, h.left, h.right⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  rw [e]
  exact measurableSet_forall_order.inter ((measurableSet_forall_below ρL ρR).inter
    ((MeasurableSet.iInter fun i => measurableSet_pointSLE _ (h1 i)).inter
      (MeasurableSet.iInter fun i => measurableSet_pointSLE _ (h2 i))))

/-- An integrated drive, stopped before its lifetime, has these properties. -/
theorem stoppedSLE_of_integrated {w br : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ}
    {vR : Fin nR → ℝ≥0 → ℝ} {z' : ℝ≥0∞}
    (h : IsIntegratedSLEPath κ xL xR ρL ρR w vL vR br z') {s : ℝ≥0} (hs : (s : ℝ≥0∞) < z')
    {f : C(ℝ≥0, DState nL nR)}
    (hf : ∀ t ≤ s, f t = (w t, (fun i => vL i t), fun i => vR i t)) :
    StoppedSLE xL xR ρL ρR f s := by
  obtain ⟨-, -, -, -, -, -, hAL, hLw, hwR, hMR, hiL, hiR, -, hLeq, hReq, hcL, hcR, hnt, -⟩ := h
  have hlt : ∀ t ≤ s, (t : ℝ≥0∞) < z' := fun t ht => lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht) hs
  have hr : ∀ t ≤ s, ∀ r ∈ uIcc (0 : ℝ) t, r.toNNReal ≤ s := by
    intro t ht r hr
    rw [uIcc_of_le t.coe_nonneg] at hr
    exact (Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht
  have hq : ∀ q : ℚ, (q : ℝ) ≤ 1 → (q : ℝ).toNNReal * s ≤ s := fun q hq =>
    mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 hq)
  have hnull : ∀ (v : ℝ≥0 → ℝ) (g : DState nL nR → ℝ),
      (∀ t ≤ s, g (f t) = v t) →
      volume {r : ℝ | 0 ≤ r ∧ (r.toNNReal : ℝ≥0∞) < z' ∧ w r.toNNReal = v r.toNNReal} = 0 →
      volume {r : ℝ | 0 ≤ r ∧ r.toNNReal ≤ s ∧ (f r.toNNReal).1 = g (f r.toNNReal)} = 0 := by
    intro v g hg h0
    refine measure_mono_null (t := {r : ℝ | 0 ≤ r ∧ (r.toNNReal : ℝ≥0∞) < z' ∧
      w r.toNNReal = v r.toNNReal}) (fun r hr => ?_) h0
    refine ⟨hr.1, hlt _ hr.2.1, ?_⟩
    rw [← hg _ hr.2.1, ← hr.2.2, hf _ hr.2.1]
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hf t ht]
    exact ⟨fun i j hij => hAL t (hlt t ht) hij, hLw t (hlt t ht), hwR t (hlt t ht),
      fun i j hij => hMR t (hlt t ht) hij⟩
  · rw [hf t ht]
    exact hnt t (hlt t ht)
  · have hg : ∀ t ≤ s, (f t).2.1 i = vL i t := fun t ht => by rw [hf t ht]
    refine ⟨(hiL s hs i).congr_uIoo fun r hr' => ?_, fun q _ hq1 => ?_,
      hnull (vL i) (fun p => p.2.1 i) hg (hcL i)⟩
    · show (w r.toNNReal - vL i r.toNNReal)⁻¹ = _
      rw [hf _ (hr s le_rfl r (Ioo_subset_Icc_self hr'))]
    · have hqs := hq q hq1
      show (f _).2.1 i = _
      rw [hg _ hqs, hLeq _ (hlt _ hqs) i]
      congr 1
      refine intervalIntegral.integral_congr fun r hr' => ?_
      show 2 / (vL i r.toNNReal - w r.toNNReal) = _
      rw [hf _ (hr _ hqs r hr')]
  · have hg : ∀ t ≤ s, (f t).2.2 i = vR i t := fun t ht => by rw [hf t ht]
    refine ⟨(hiR s hs i).congr_uIoo fun r hr' => ?_, fun q _ hq1 => ?_,
      hnull (vR i) (fun p => p.2.2 i) hg (hcR i)⟩
    · show (w r.toNNReal - vR i r.toNNReal)⁻¹ = _
      rw [hf _ (hr s le_rfl r (Ioo_subset_Icc_self hr'))]
    · have hqs := hq q hq1
      show (f _).2.2 i = _
      rw [hg _ hqs, hReq _ (hlt _ hqs) i]
      congr 1
      refine intervalIntegral.integral_congr fun r hr' => ?_
      show 2 / (vR i r.toNNReal - w r.toNNReal) = _
      rw [hf _ (hr _ hqs r hr')]

end IGBlueprint.PrintedIV.R4A
