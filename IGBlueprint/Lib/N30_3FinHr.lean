import IGBlueprint.Lib.N30_3FinPre
import IGBlueprint.Lib.N30_3FinPl
import IGBlueprint.Lib.N30_3FinGeo
import IGBlueprint.Lib.N25_4FinSel
import IGBlueprint.Lib.N30_2FinE

/-!
# Node 30.3: events and energies read from the record (`HitRead`)

`ae_pre`: the requests of a run are requests of its prolongation. `gd_read`: the event `Gd` is read from the record.
`plateQ_read`: the energy left outside the observed sets is read from the record. `hit_read`: the statement `HitRead`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3FinHr

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_2Meas
  IGBlueprint.Lib.N30_2Cpl IGBlueprint.Lib.N30_2FinG IGBlueprint.Lib.N30_3Fin LQGMetric LQGMetric.MarkovHarm
  LQGMetric.MarkovZB QuantumZipper.K3

variable {n m m' : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}

/-! ### The requests of a prolongation -/

/-- A prolongation has at least as many requests, and begins with the same requests. -/
theorem pre_eq {s : Schedule n m} {s' : Schedule n m'} (h : (List.ofFn s).IsPrefix (List.ofFn s')) :
    ∃ hm : m ≤ m', ∀ i, s' (i.castLE hm) = s i := by
  have hm : m ≤ m' := by simpa using h.length_le
  refine ⟨hm, fun i => ?_⟩
  have h1 : (List.ofFn s)[(i : ℕ)]'(by simp) = (List.ofFn s')[(i : ℕ)]'(by simp; omega) := h.getElem _
  rw [List.getElem_ofFn, List.getElem_ofFn] at h1
  exact h1.symm

theorem ae_pre [IsProbabilityMeasure P] {r : SurveyRun d m Ω} {r' : SurveyRun d m' Ω} (hE : Ext P r r') :
    ∃ hm : m ≤ m', ∀ᵐ x ∂P, ∀ i, r'.s x (i.castLE hm) = r.s x i := by
  obtain ⟨x, hx⟩ := hE.pre.exists
  exact ⟨(pre_eq hx).1, hE.pre.mono fun y hy => (pre_eq hy).2⟩

theorem ae_positive [IsProbabilityMeasure P] {r : SurveyRun d m Ω} {r' : SurveyRun d m' Ω} (hE : Ext P r r')
    (hpos : ∀ᵐ x ∂P, x ∈ r.positive) : ∀ᵐ x ∂P, x ∈ r'.positive := by
  obtain ⟨hm, h⟩ := ae_pre hE
  filter_upwards [h, hpos] with x h1 h2
  obtain ⟨i, hi⟩ := h2
  exact ⟨i.castLE hm, by rw [h1]; exact hi⟩

theorem neZero_of [IsProbabilityMeasure P] {r : SurveyRun d m Ω} (hpos : ∀ᵐ x ∂P, x ∈ r.positive) : NeZero n := by
  obtain ⟨x, i, -⟩ := hpos.exists
  exact ⟨(Fin.pos (r.s x i).label).ne'⟩

/-! ### Flags and labels -/

section Read

variable [NeZero n]

omit [MeasurableSpace Ω] in
theorem fl_Z (r : SurveyRun d m Ω) (x : Ω) : fl (m := m) (r.Z x) = flags (r.s x) := by
  funext k
  show (if (entry (Schedule.record d.b.U d.z (r.γ x) (r.s x) .geometric) k).2.1 = .seed then true else false) = _
  rw [entry_record]; rfl

omit [MeasurableSpace Ω] in
theorem lb_Z (r : SurveyRun d m Ω) (x : Ω) (k : Fin m) : lb (m := m) (r.Z x) k = (r.s x k).label := by
  show (entry (Schedule.record d.b.U d.z (r.γ x) (r.s x) .geometric) k).1 = _
  rw [entry_record]; rfl

omit [MeasurableSpace Ω] in
theorem chg_Z (r : SurveyRun d m Ω) (v : ℂ → ℝ) (x : Ω) (k : Fin m) :
    chg r v x k = if fl (m := m) (r.Z x) k = false then ⌊v (d.z (lb (m := m) (r.Z x) k))⌋ else 0 := by
  rw [fl_Z, lb_Z]
  unfold chg
  by_cases h : r.active x k
  · rw [ite_eq_left h, ite_eq_left ((flags_iff _ _).2 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((flags_iff _ _).1 h')]

/-! ### The event `Gd` -/

/-- The records whose observed sets lie in the flat part of `v`. -/
def wallS (d : Survey n) (v : ℂ → ℝ) : Set (Reports n) :=
  readWin d.b.U d.z ⁻¹' {V : Window | points d.b.U \ points V ⊆ points (flatW v d.b.U)}

omit [NeZero n] in
theorem measurableSet_wallS (v : ℂ → ℝ) : MeasurableSet (wallS d v) :=
  measurable_readWin d.b.U d.z (measurableSet_wall_sub _ _)

/-- The condition on flags and labels for `Hit`. -/
def flagS (d : Survey n) (hm : m ≤ m') (v : ℂ → ℝ) (a : Charges m) : Set ((Fin m' → Bool) × (Fin m' → Fin n)) :=
  {q | (d.b.U = ⊤ → ∀ i, q.1 i = false → (∀ j < i, q.1 j = true) → ⌊v (d.z (q.2 i))⌋ = 0) ∧
    ∀ i : Fin m, (if q.1 (i.castLE hm) = false then ⌊v (d.z (q.2 (i.castLE hm)))⌋ else 0) = a i}

/-- The records of `Hit`. -/
def hitS (d : Survey n) (hm : m ≤ m') (v : ℂ → ℝ) (a : Charges m) : Set (Reports n) :=
  wallS d v ∩ (fun L => (fl (m := m') L, lb (m := m') L)) ⁻¹' flagS d hm v a

theorem measurableSet_hitS (hm : m ≤ m') (v : ℂ → ℝ) (a : Charges m) : MeasurableSet (hitS d hm v a) :=
  (measurableSet_wallS v).inter ((measurable_fl.prodMk measurable_lb) (Set.to_countable _).measurableSet)

end Read

/-- The wall of the record lies in the flat part if and only if all observed sets do. -/
theorem ae_wall [NeZero n] (r : SurveyRun d m Ω) (hs : d.samples P r.h r.γ) (hg : r.geometric P) (hc : r.compact P)
    (v : ℂ → ℝ) : ∀ᵐ x ∂P, r.Z x ∈ wallS d v ↔ ∀ i, (r.s x i).seen d.b.U d.z (r.γ x) ⊆ Flat v := by
  have hz : ∀ l, d.z l ∈ points d.b.U := fun l => (hs.2.2.2.2.2.2.1 l).1
  filter_upwards [(ae_rays hs).2, ae_all_iff.2 fun j => (hg.2 j).1, hc] with x h1 h2 h3
  have e : readWin d.b.U d.z (r.Z x) = Schedule.outside d.b.U d.z (r.γ x) (r.s x) :=
    (outside_eq_readWin' .geometric h2 h1).symm
  show points d.b.U \ points (readWin d.b.U d.z (r.Z x)) ⊆ _ ↔ _
  rw [e]
  refine ⟨fun h i w hw => (wall_sub_imp h2 h1 hz h i hw).1, fun h => ?_⟩
  have hcl : IsClosed (⋃ i, (r.s x i).seen d.b.U d.z (r.γ x)) := isClosed_iUnion_of_finite fun i =>
    (N30_2FinE.seen_compact (h1 _) (h2 i) (h3 i)).isClosed
  rintro w ⟨hw, hw'⟩
  rw [points_outside, hcl.closure_eq] at hw'
  have hw2 : w ∈ ⋃ i, (r.s x i).seen d.b.U d.z (r.γ x) := by
    by_contra h4; exact hw' ⟨hw, h4⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hw2
  exact ⟨h i hi, hw⟩

/-! ### The energy -/

/-- The energy left, from a window. -/
def qW (d : Survey n) (v : zsSub (d.b.U : Set ℂ)) (L : Reports n) : ℝ :=
  energy (points d.b.U) v.1 - greenCov (points (readWin d.b.U d.z L)) (negLap v.1) (negLap v.1)

theorem measurable_qW (v : zsSub (d.b.U : Set ℂ)) : Measurable (qW d v) :=
  measurable_const.sub ((IGBlueprint.Lib.N25_4Fin.measurable_gc _).comp (measurable_readWin _ _))

theorem proj_congr {A B : Submodule ℝ HH} [A.HasOrthogonalProjection] [B.HasOrthogonalProjection] (h : A = B) (x : HH) :
    A.starProjection x = B.starProjection x := by
  subst h; rfl

/-- The energy left does not change when finitely many points are taken from the window. -/
theorem green_points {U W W' : Window} (hW : ZBAdmissible W) (hW' : ZBAdmissible W') {F : Set ℂ} (hF : F.Finite)
    (h : points W' = points W \ F) (v : zsSub (U : Set ℂ)) :
    greenCov (points W') (negLap v.1) (negLap v.1) = greenCov (points W) (negLap v.1) (negLap v.1) := by
  rw [N30_3FinPl.green_lp hW, N30_3FinPl.green_lp hW']
  rw [proj_congr (N30_3FinPl.point_polar W W' F hF h)]

/-- **The energy left is read from the record.** -/
theorem ae_plateQ (r : SurveyRun d m Ω) (hs : d.samples P r.h r.γ) (hg : r.geometric P) (hc : r.compact P)
    (hpos : ∀ᵐ x ∂P, x ∈ r.positive) (v : zsSub (d.b.U : Set ℂ)) :
    ∀ᵐ x ∂P, qW d v (r.Z x) = plateQ d.b.U (hole r x) v.1 := by
  have hreg := reg_outside h21 h22 hs.1 hs.2.2.2 (s := r.s) hpos
  filter_upwards [(ae_rays hs).2, ae_all_iff.2 fun j => (hg.2 j).1, hreg.adm, stage_geo P r hs hg hc hpos]
    with x h1 h2 h3 h4
  obtain ⟨h5, h6, ⟨W, hW, hWa⟩, -⟩ := h4
  have e : readWin d.b.U d.z (r.Z x) = Schedule.outside d.b.U d.z (r.γ x) (r.s x) :=
    (outside_eq_readWin' .geometric h2 h1).symm
  let F : Set ℂ := (fun i => d.z (r.s x i).label) '' {i | (r.s x i).atCut = .seed}
  have hF : F.Finite := (toFinite _).image _
  have hcl : IsClosed (hole r x) := isClosed_iUnion_of_finite fun i => by
    by_cases h : r.active x i
    · exact (h5 i h).1.isClosed
    · rw [h6 i h]; exact isClosed_empty
  have hu : (⋃ i, (r.s x i).seen d.b.U d.z (r.γ x)) = hole r x ∪ F := by
    have hseed : ∀ i, (r.s x i).atCut = .seed → (r.s x i).seen d.b.U d.z (r.γ x) = {d.z (r.s x i).label} :=
      fun i hi => by unfold Request.seen; rw [hi]; rfl
    ext w
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      by_cases ha : (r.s x i).atCut = .seed
      · rw [hseed i ha] at hi; exact Or.inr ⟨i, ha, hi.symm⟩
      · exact Or.inl (mem_iUnion.2 ⟨i, (show r.pieces x i = _ from ite_eq_left ha) ▸ hi⟩)
    · rintro (h | ⟨i, ha, rfl⟩)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        by_cases ha : r.active x i
        · rw [show r.pieces x i = _ from ite_eq_left ha] at hi; exact mem_iUnion.2 ⟨i, hi⟩
        · rw [h6 i ha] at hi; exact absurd hi (notMem_empty _)
      · exact mem_iUnion.2 ⟨i, by rw [hseed i ha]; rfl⟩
  have hp : points (Schedule.outside d.b.U d.z (r.γ x) (r.s x)) = points W \ F := by
    rw [points_outside, hu, (hcl.union hF.isClosed).closure_eq, hW, sdiff_sdiff]
  unfold qW plateQ plateVar
  rw [e, green_points hWa h3 hF hp v, hW]

/-! ### The statement -/

/-- **The event `Hit` and the energies are read from the record of the prolongation.** -/
theorem hit_read : N30_3Fin.HitRead := by
  intro n m m' Ω _ d P r r' hs hpos hE v _
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  have hn : NeZero n := neZero_of hpos
  have hs' : d.samples P r'.h r'.γ := by rw [hE.h, hE.γ]; exact hs
  obtain ⟨hm, hpre⟩ := ae_pre hE
  refine ⟨fun a => ⟨hitS d hm v.1 a, measurableSet_hitS hm v.1 a, ?_⟩, qW d v, measurable_qW v,
    ae_plateQ r' hs' hE.geo hE.cpt (ae_positive hE hpos) v⟩
  filter_upwards [ae_wall r' hs' hE.geo hE.cpt v.1, hpre] with x h1 h2
  have h3 : chg r v.1 x = a ↔ ∀ i : Fin m, (if fl (m := m') (r'.Z x) (i.castLE hm) = false then
      ⌊v.1 (d.z (lb (m := m') (r'.Z x) (i.castLE hm)))⌋ else 0) = a i := by
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    rw [← chg_Z]
    unfold chg SurveyRun.active
    rw [h2 i]
  have h4 : (d.b.U = ⊤ → ∀ i, r'.active x i → (∀ j < i, ¬ r'.active x j) → chg r' v.1 x i = 0) ↔
      (d.b.U = ⊤ → ∀ i, fl (m := m') (r'.Z x) i = false → (∀ j < i, fl (m := m') (r'.Z x) j = true) →
        ⌊v.1 (d.z (lb (m := m') (r'.Z x) i))⌋ = 0) := by
    refine imp_congr_right fun _ => forall_congr' fun i => ?_
    have h5 : ∀ j, fl (m := m') (r'.Z x) j = flags (r'.s x) j := congrFun (fl_Z r' x)
    by_cases hi : r'.active x i
    · have hf : fl (m := m') (r'.Z x) i = false := (h5 i).trans ((flags_iff _ _).2 hi)
      rw [chg_Z, ite_eq_left hf]
      exact imp_congr ⟨fun _ => hf, fun _ => hi⟩ (imp_congr (forall_congr' fun j =>
        imp_congr_right fun _ => by rw [h5]; exact (flags_iff' _ _).symm) Iff.rfl)
    · exact ⟨fun _ h => absurd ((flags_iff _ _).1 ((h5 i).symm.trans h)) hi, fun _ h => absurd h hi⟩
  constructor
  · rintro ⟨h5, h6, h7⟩
    exact ⟨⟨h1.1 h5, h4.2 h6⟩, h3.2 h7⟩
  · rintro ⟨⟨h5, h6⟩, h7⟩
    exact ⟨h1.2 h5, h4.1 h6, h3.1 h7⟩

end IGBlueprint.Lib.N30_3FinHr
