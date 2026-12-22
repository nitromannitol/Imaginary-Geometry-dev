import IGBlueprint.Lib.N30_3FinHr

/-!
# Node 30.3: the integers of a prolongation (`ExtBack`)

`origin_pre`: a prolongation of a run with a positive request has the same origin. `bk`: the integers of the
prolongation from its record and the integers of the run: every positive request has the label of a positive request of
the run, and the difference of the two integers is read from the two entries of the record (`N30_2Rec.pairJ`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3FinEb

open IGBlueprint IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_2Meas
  IGBlueprint.Lib.N30_2FinG IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinHr

variable {n m m' : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}

/-- **The origin of a prolongation.** -/
theorem origin_pre (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) {s : Schedule n m} {s' : Schedule n m'}
    (h : (List.ofFn s).IsPrefix (List.ofFn s')) (hs : Schedule.positive s) :
    Request.origin U z γ (List.ofFn s') = Request.origin U z γ (List.ofFn s) := by
  obtain ⟨t, ht⟩ := h
  unfold Request.origin
  rw [← ht, List.find?_append]
  cases hf : (List.ofFn s).find? (fun r => r.atCut != .seed) with
  | some r => rfl
  | none =>
    obtain ⟨i, hi⟩ := hs
    have := List.find?_eq_none.1 hf (s i) (List.mem_ofFn.2 ⟨i, rfl⟩)
    simp [hi] at this

section Read

variable [NeZero n]

/-- The positive request of the run with the label of the request `l`, from flags and labels. -/
def src (hm : m ≤ m') (q : (Fin m' → Bool) × (Fin m' → Fin n)) (l : Fin m') : Option (Fin m) :=
  if h : q.1 l = false ∧ ∃ i : Fin m, q.1 (i.castLE hm) = false ∧ q.2 l = q.2 (i.castLE hm) then some h.2.choose
  else none

/-- One integer, from the record, the integers of the run, and the request `src`. -/
def bk1 (hm : m ≤ m') (l : Fin m') (p : Reports n × (Fin m → ℤ)) : Option (Fin m) → ℤ
  | none => 0
  | some i => p.2 i + pairJ [entry p.1 l, entry p.1 (i.castLE hm)]

/-- The integers of the prolongation from its record and the integers of the run. -/
def bk (hm : m ≤ m') (p : Reports n × (Fin m → ℤ)) : Fin m' → ℤ := fun l =>
  bk1 hm l p (src hm (fl (m := m') p.1, lb (m := m') p.1) l)

theorem measurable_bk (hm : m ≤ m') : Measurable (bk (n := n) hm) := by
  refine measurable_pi_iff.2 fun l => ?_
  have h1 : Measurable fun q : (Reports n × (Fin m → ℤ)) × ((Fin m' → Bool) × (Fin m' → Fin n)) =>
      bk1 hm l q.1 (src hm q.2 l) := by
    refine measurable_from_prod_countable_left fun q => ?_
    show Measurable fun p => bk1 hm l p (src hm q l)
    cases src hm q l with
    | none => exact measurable_const
    | some i =>
      have h2 : Measurable fun p : Reports n × (Fin m → ℤ) => p.2 i := (measurable_pi_apply i).comp measurable_snd
      have h3 : Measurable fun p : Reports n × (Fin m → ℤ) => pairJ [entry p.1 l, entry p.1 (i.castLE hm)] :=
        measurable_pairJ.comp ((measurable_pairOf (l : ℕ) (i.castLE hm : ℕ)).comp measurable_fst)
      exact h2.add h3
  exact h1.comp (measurable_id.prodMk ((measurable_fl.prodMk measurable_lb).comp measurable_fst))

omit [MeasurableSpace Ω] in
theorem bk_eq (hm : m ≤ m') (r : SurveyRun d m Ω) (r' : SurveyRun d m' Ω) (x : Ω)
    (hJ : ∀ i, r'.J x (i.castLE hm) = r.J x i) (hact : ∀ i, r'.active x (i.castLE hm) ↔ r.active x i)
    (hlab : ∀ i, (r'.s x (i.castLE hm)).label = (r.s x i).label)
    (hl : ∀ l, r'.active x l → ∃ i, r.active x i ∧ (r'.s x l).label = (r.s x i).label) :
    bk hm (r'.Z x, r.J x) = r'.J x := by
  funext l
  have hf : ∀ j, fl (m := m') (r'.Z x) j = false ↔ r'.active x j := fun j => by rw [fl_Z]; exact flags_iff _ _
  unfold bk
  by_cases ha : r'.active x l
  · have he : fl (m := m') (r'.Z x) l = false ∧ ∃ i : Fin m, fl (m := m') (r'.Z x) (i.castLE hm) = false ∧
        lb (m := m') (r'.Z x) l = lb (m := m') (r'.Z x) (i.castLE hm) := by
      obtain ⟨i, h1, h2⟩ := hl l ha
      exact ⟨(hf l).2 ha, i, (hf _).2 ((hact i).2 h1), by rw [lb_Z, lb_Z, hlab, h2]⟩
    have h0 : src hm (fl (m := m') (r'.Z x), lb (m := m') (r'.Z x)) l = some he.2.choose := dite_eq_left he
    obtain ⟨h1, h2⟩ := he.2.choose_spec
    show bk1 hm l (r'.Z x, r.J x) (src hm (fl (m := m') (r'.Z x), lb (m := m') (r'.Z x)) l) = _
    rw [h0]
    generalize he.2.choose = i at h1 h2
    show r.J x i + pairJ [entry (r'.Z x) l, entry (r'.Z x) (i.castLE hm)] = _
    rw [lb_Z, lb_Z] at h2
    have h3 : pairJ [entry (r'.Z x) l, entry (r'.Z x) (i.castLE hm)] = r'.J x l - r'.J x (i.castLE hm) := by
      have h4 := pairJ_eq d.b.U d.z (r'.γ x) (r'.s x) l (i.castLE hm)
      rw [pair_eq_of_record, ite_eq_left ⟨ha, (hf _).1 h1, h2⟩, ← run_J] at h4
      exact h4
    rw [h3, hJ]; ring
  · have h0 : src hm (fl (m := m') (r'.Z x), lb (m := m') (r'.Z x)) l = none :=
      dite_eq_right fun h => ha ((hf l).1 h.1)
    show bk1 hm l (r'.Z x, r.J x) (src hm (fl (m := m') (r'.Z x), lb (m := m') (r'.Z x)) l) = _
    rw [h0]
    exact (ite_eq_right ha).symm

end Read

/-- The integers of a geometric run are measurable. -/
theorem aemeasurable_J [NeZero n] (r : SurveyRun d m Ω) (hs : d.samples P r.h r.γ) (hg : r.geometric P) (hc : r.compact P) :
    AEMeasurable r.Z P ∧ AEMeasurable r.J P := by
  have hZ : AEMeasurable r.Z P := aemeasurable_record_geometric hg
  have hR : AEMeasurable (r.record .all) P := N30_2Rec.aemeasurable_record_all (geomAll d m P r.h r.γ r.s hs hc hg)
  refine ⟨hZ, ?_⟩
  have h1 : r.J = fun x => toJ (r.record .all x, r.Z x) := funext fun x => by
    rw [run_J]; exact (toJ_eq d.b.U d.z (r.γ x) (r.s x)).symm
  rw [h1]
  exact measurable_toJ.comp_aemeasurable (hR.prodMk hZ)

/-- **The integers of a prolongation** are known from its record and the integers of the run. -/
theorem ext_back : N30_3Fin.ExtBack := by
  intro n m m' Ω _ d P r r' hs hpos hE
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  have hn : NeZero n := neZero_of hpos
  have hs' : d.samples P r'.h r'.γ := by rw [hE.h, hE.γ]; exact hs
  obtain ⟨hm, hpre⟩ := ae_pre hE
  have horg : ∀ᵐ x ∂P, r'.origin x = r.origin x := by
    filter_upwards [hE.pre, hpos] with x h1 h2
    show Request.origin d.b.U d.z (r'.γ x) _ = Request.origin d.b.U d.z (r.γ x) _
    rw [hE.γ]; exact origin_pre _ _ _ h1 h2
  have hJ : ∀ᵐ x ∂P, ∀ i, r'.J x (i.castLE hm) = r.J x i := by
    filter_upwards [hpre, horg] with x h1 h2 i
    unfold SurveyRun.J SurveyRun.active
    rw [h1, h2, hE.γ]
  refine ⟨?_, ⟨fun i => i.castLE hm, ?_⟩, ?_⟩
  · filter_upwards [ae_positive hE hpos, horg] with x h1 h2
    refine ⟨h1, ?_⟩
    unfold SurveyRun.field
    rw [h2, hE.h]
  · filter_upwards [hpre, hJ] with x h1 h2 i using ⟨h1 i, h2 i⟩
  · obtain ⟨hZ, hJ'⟩ := aemeasurable_J r' hs' hE.geo hE.cpt
    have hJm : AEMeasurable r.J P := by
      refine AEMeasurable.congr (f := fun x i => r'.J x (i.castLE hm)) ?_ (hJ.mono fun x hx => funext hx)
      exact (measurable_pi_iff.2 fun i : Fin m => measurable_pi_apply (i.castLE hm)).comp_aemeasurable hJ'
    refine ⟨hZ.prodMk hJm, bk hm, measurable_bk hm, ?_⟩
    filter_upwards [hpre, hJ, hE.lab] with x h1 h2 h3
    exact bk_eq hm r r' x h2 (fun i => by unfold SurveyRun.active; rw [h1]) (fun i => by rw [h1]) h3

end IGBlueprint.Lib.N30_3FinEb
