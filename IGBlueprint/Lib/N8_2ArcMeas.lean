import IGBlueprint.Lib.N8_2ArcDefs

/-! Measurability of the data read from an up arc (node 8.2). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Geometry (CodedCursor stepCode idCode remCode CursorGeom)
open IGBlueprint.Lib.N8_2PassPrem (codedArc PassCont)
open IGBlueprint.Lib.N8_2TV (TVLe)
open IGBlueprint.Lib.N8_2Prox (Near)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode)

theorem measurable_obs (u : Wall) : Measurable (obs u) := by
  have h1 : Measurable fun c : Curve =>
      compCode (N7_3Pocket.wallChartAt Side.left.opp Side.left.opp.sign c, N8_2From73.exCode) :=
    N42_1RecordOperations.measurable_compCode.comp
      ((N7_3Pocket.measurable_wallChartAt _ _).prodMk measurable_const)
  have h2 : Measurable fun c : Curve => remOf u c := by
    have hh : Measurable fun c : Curve =>
        (fun _ : ℕ => (c, (default : Word), true, (id : Sph → Sph))) :=
      measurable_pi_iff.2 fun _ => measurable_id.prodMk measurable_const
    exact (N7_3Geometry.measurable_remCode .left u).comp hh
  exact h1.prodMk h2

private theorem measurable_steps : Measurable fun u : Wall => u.steps :=
  measurable_snd.comp (comap_measurable (fun w : Wall => (w.bottom, w.steps)))

private theorem measurable_bottom : Measurable fun u : Wall => u.bottom :=
  measurable_fst.comp (comap_measurable (fun w : Wall => (w.bottom, w.steps)))

private theorem measurable_len : Measurable fun u : Wall => u.steps.length :=
  N7_3Base.measurable_marks_length.comp measurable_steps

private theorem measurable_topW : Measurable fun u : Wall => u.top := by
  have h : (fun u : Wall => u.top) = fun u => -(u.flip.bottom) := by
    funext u
    simp [Wall.flip, Wall.change, Wall.reverse]
  rw [h]
  exact (measurable_bottom.comp N7_3Base.measurable_wall_flip).neg

private theorem measurable_fstD (j : ℕ) : Measurable fun u : Wall => (u.steps.getD j (0,0)).1 := by
  have h : Measurable fun o : Option (ℝ × ℝ) => (o.getD (0,0)).1 := by
    convert N7_3Base.measurable_option_fst using 1
    funext o; cases o <;> rfl
  convert h.comp ((N42_1ListCode.measurable_get j).comp measurable_steps) using 1
  funext u; simp [List.getD_eq_getElem?_getD]

private theorem measurable_sndD (j : ℕ) : Measurable fun u : Wall => (u.steps.getD j (0,0)).2 := by
  have h : Measurable fun o : Option (ℝ × ℝ) => (o.getD (0,0)).2 := by
    convert N7_3Base.measurable_option_snd using 1
    funext o; cases o <;> rfl
  convert h.comp ((N42_1ListCode.measurable_get j).comp measurable_steps) using 1
  funext u; simp [List.getD_eq_getElem?_getD]

private theorem valid_iff_getD (v : Wall) : v.valid ↔
    (∀ j, j < v.steps.length → 0 < (v.steps.getD j (0,0)).1) ∧
    ∀ i j, i < j → j < v.steps.length → (v.steps.getD i (0,0)).1 < (v.steps.getD j (0,0)).1 := by
  have hpos : ∀ i : v.Idx, v.pos i = (v.steps.getD i.val (0,0)).1 := by
    intro i
    rw [List.getD_eq_getElem _ _ i.isLt]
    rfl
  constructor
  · rintro ⟨hm, hp⟩
    refine ⟨fun j hj => ?_, fun i j hij hj => ?_⟩
    · have := hp ⟨j, hj⟩
      rwa [hpos] at this
    · have := hm (show (⟨i, hij.trans hj⟩ : v.Idx) < ⟨j, hj⟩ from hij)
      rwa [hpos, hpos] at this
  · rintro ⟨hp, hm⟩
    refine ⟨fun a b hab => ?_, fun a => ?_⟩
    · rw [hpos, hpos]; exact hm _ _ hab b.isLt
    · rw [hpos]; exact hp _ a.isLt

private theorem measurableSet_valid : MeasurableSet {v : Wall | v.valid} := by
  have h : {v : Wall | v.valid} =
      (⋂ j : ℕ, {v : Wall | j < v.steps.length → 0 < (v.steps.getD j (0,0)).1}) ∩
      ⋂ i : ℕ, ⋂ j : ℕ, {v : Wall | i < j → j < v.steps.length →
        (v.steps.getD i (0,0)).1 < (v.steps.getD j (0,0)).1} := by
    ext v
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, valid_iff_getD]
  rw [h]
  have hl : ∀ j : ℕ, MeasurableSet {v : Wall | j < v.steps.length} := fun j =>
    measurableSet_lt measurable_const measurable_len
  refine MeasurableSet.inter (MeasurableSet.iInter fun j => ?_)
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
  · have : {v : Wall | j < v.steps.length → 0 < (v.steps.getD j (0,0)).1} =
        {v : Wall | j < v.steps.length}ᶜ ∪ {v | 0 < (v.steps.getD j (0,0)).1} := by
      ext v; simp [imp_iff_not_or]
    rw [this]
    exact (hl j).compl.union (measurableSet_lt measurable_const (measurable_fstD j))
  · by_cases hij : i < j
    · have : {v : Wall | i < j → j < v.steps.length →
          (v.steps.getD i (0,0)).1 < (v.steps.getD j (0,0)).1} =
          {v : Wall | j < v.steps.length}ᶜ ∪
            {v | (v.steps.getD i (0,0)).1 < (v.steps.getD j (0,0)).1} := by
        ext v; simp [hij, imp_iff_not_or]
      rw [this]
      exact (hl j).compl.union (measurableSet_lt (measurable_fstD i) (measurable_fstD j))
    · have : {v : Wall | i < j → j < v.steps.length →
          (v.steps.getD i (0,0)).1 < (v.steps.getD j (0,0)).1} = univ := by
        ext v; simp [hij]
      rw [this]
      exact MeasurableSet.univ

private theorem measurableSet_wallClose (ρ : ℝ) :
    MeasurableSet {p : Wall × Wall | WallClose ρ p.1 p.2} := by
  have h1 : Measurable fun p : Wall × Wall => p.1 := measurable_fst
  have h2 : Measurable fun p : Wall × Wall => p.2 := measurable_snd
  have hA : MeasurableSet {p : Wall × Wall | p.1.valid} := h1 measurableSet_valid
  have hB : MeasurableSet {p : Wall × Wall | p.2.valid} := h2 measurableSet_valid
  have hC : MeasurableSet {p : Wall × Wall | p.2.top < 0} :=
    measurableSet_lt (measurable_topW.comp h2) measurable_const
  have hD : MeasurableSet {p : Wall × Wall | ∀ x ∈ p.2.steps, x.2 ≠ 0} := by
    have : {p : Wall × Wall | ∀ x ∈ p.2.steps, x.2 ≠ 0} =
        ⋂ j : ℕ, {p : Wall × Wall | j < p.2.steps.length → (p.2.steps.getD j (0,0)).2 ≠ 0} := by
      ext p
      simp only [mem_setOf_eq, mem_iInter]
      constructor
      · intro h j hj
        rw [List.getD_eq_getElem _ _ hj]
        exact h _ (List.getElem_mem hj)
      · intro h x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have := h j hj
        rwa [List.getD_eq_getElem _ _ hj] at this
    rw [this]
    refine MeasurableSet.iInter fun j => ?_
    have : {p : Wall × Wall | j < p.2.steps.length → (p.2.steps.getD j (0,0)).2 ≠ 0} =
        {p : Wall × Wall | j < p.2.steps.length}ᶜ ∪ {p | (p.2.steps.getD j (0,0)).2 = 0}ᶜ := by
      ext p; simp [imp_iff_not_or]
    rw [this]
    exact (measurableSet_lt measurable_const (measurable_len.comp h2)).compl.union
      (measurableSet_eq_fun ((measurable_sndD j).comp h2) measurable_const).compl
  have hE : MeasurableSet {p : Wall × Wall | p.1.steps.length = p.2.steps.length + 1} :=
    measurableSet_eq_fun (measurable_len.comp h1)
      ((measurable_of_countable fun n : ℕ => n + 1).comp (measurable_len.comp h2))
  have hF : MeasurableSet {p : Wall × Wall | p.1.bottom = p.2.bottom} :=
    measurableSet_eq_fun (measurable_bottom.comp h1) (measurable_bottom.comp h2)
  have hG : MeasurableSet {p : Wall × Wall | ∀ j < p.2.steps.length,
      (p.1.steps.getD j (0,0)).2 = (p.2.steps.getD j (0,0)).2 ∧
        |(p.1.steps.getD j (0,0)).1 - (p.2.steps.getD j (0,0)).1| < ρ} := by
    have : {p : Wall × Wall | ∀ j < p.2.steps.length,
        (p.1.steps.getD j (0,0)).2 = (p.2.steps.getD j (0,0)).2 ∧
          |(p.1.steps.getD j (0,0)).1 - (p.2.steps.getD j (0,0)).1| < ρ} =
        ⋂ j : ℕ, ({p : Wall × Wall | j < p.2.steps.length}ᶜ ∪
          ({p | (p.1.steps.getD j (0,0)).2 = (p.2.steps.getD j (0,0)).2} ∩
            {p | |(p.1.steps.getD j (0,0)).1 - (p.2.steps.getD j (0,0)).1| < ρ})) := by
      ext p
      simp only [mem_setOf_eq, mem_iInter, mem_union, mem_compl_iff, mem_inter_iff]
      exact forall_congr' fun j => imp_iff_not_or
    rw [this]
    refine MeasurableSet.iInter fun j => ?_
    refine (measurableSet_lt measurable_const (measurable_len.comp h2)).compl.union
      ((measurableSet_eq_fun ((measurable_sndD j).comp h1) ((measurable_sndD j).comp h2)).inter
        (measurableSet_lt ?_ measurable_const))
    exact continuous_abs.measurable.comp
      (((measurable_fstD j).comp h1).sub ((measurable_fstD j).comp h2))
  have hH : MeasurableSet {p : Wall × Wall |
      (p.1.steps.getD p.2.steps.length (0,0)).2 = -p.2.top ∧
        ρ⁻¹ < (p.1.steps.getD p.2.steps.length (0,0)).1} := by
    have : {p : Wall × Wall | (p.1.steps.getD p.2.steps.length (0,0)).2 = -p.2.top ∧
        ρ⁻¹ < (p.1.steps.getD p.2.steps.length (0,0)).1} =
        ⋃ n : ℕ, ({p : Wall × Wall | p.2.steps.length = n} ∩
          ({p | (p.1.steps.getD n (0,0)).2 = -p.2.top} ∩
            {p | ρ⁻¹ < (p.1.steps.getD n (0,0)).1})) := by
      ext p
      simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
      constructor
      · intro h; exact ⟨_, rfl, h⟩
      · rintro ⟨n, rfl, h⟩; exact h
    rw [this]
    refine MeasurableSet.iUnion fun n => ?_
    exact (measurableSet_eq_fun (measurable_len.comp h2) measurable_const).inter
      ((measurableSet_eq_fun ((measurable_sndD n).comp h1) (measurable_topW.comp h2).neg).inter
        (measurableSet_lt measurable_const ((measurable_fstD n).comp h1)))
  exact hA.inter (hB.inter (hC.inter (hD.inter (hE.inter (hF.inter (hG.inter hH))))))

section Charts

local instance : CompactSpace N42_1ChartRead.K :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact

private theorem continuous_sdist_pair {X : Type*} [TopologicalSpace X] {f g : X → Sph}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => sdist (f x) (g x) :=
  CurveRepMeasurable.continuous_sdist.comp (hf.prodMk hg)

private theorem isOpen_chartClose (ρ : ℝ) :
    IsOpen {p : C(K,Sph) × C(K,Sph) | ∀ z : K, sdist (p.1 z) (p.2 z) < ρ} := by
  have hc : IsClosed {q : (C(K,Sph) × C(K,Sph)) × K | ρ ≤ sdist (q.1.1 q.2) (q.1.2 q.2)} := by
    refine isClosed_le continuous_const ?_
    exact continuous_sdist_pair
      (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hp := isClosedMap_fst_of_compactSpace _ hc
  have h : {p : C(K,Sph) × C(K,Sph) | ∀ z : K, sdist (p.1 z) (p.2 z) < ρ} =
      (Prod.fst '' {q : (C(K,Sph) × C(K,Sph)) × K | ρ ≤ sdist (q.1.1 q.2) (q.1.2 q.2)})ᶜ := by
    ext p
    simp only [mem_image, mem_setOf_eq, mem_compl_iff, not_exists, not_and]
    constructor
    · rintro h q hq rfl; exact absurd (h q.2) (not_lt.2 hq)
    · intro h z
      exact not_le.1 fun hz => h (p, z) hz rfl
  rw [h]
  exact hp.isOpen_compl

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

theorem measurableSet_close (ρ : ℝ) :
    MeasurableSet {l : (C(K,Sph) × Wall) × (C(K,Sph) × Wall) | Close ρ l.1 l.2} := by
  have h1 : MeasurableSet {l : (C(K,Sph) × Wall) × (C(K,Sph) × Wall) |
      ∀ z : K, sdist (l.1.1 z) (l.2.1 z) < ρ} :=
    (measurable_fst.comp measurable_fst |>.prodMk (measurable_fst.comp measurable_snd))
      (isOpen_chartClose ρ).measurableSet
  have h2 : MeasurableSet {l : (C(K,Sph) × Wall) × (C(K,Sph) × Wall) | WallClose ρ l.1.2 l.2.2} :=
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
      (measurableSet_wallClose ρ)
  exact h1.inter h2

end Charts

end IGBlueprint.Lib.N8_2Arc
