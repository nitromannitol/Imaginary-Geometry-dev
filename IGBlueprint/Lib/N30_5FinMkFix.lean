import IGBlueprint.Lib.N30_5FinMkRec

/-!
# Node 30.5, `MarkedOn`: schedules whose last requests are fixed

`Fixed U z γ s j`: from the position `j` on, each request is a seed or the cut of a fixed ray at `min hi e`, `e` the exit
from a fixed stage. The requests of an adapted schedule from `j` on may be replaced by such requests
(`adapted_fixed`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMk

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_2FinG IGBlueprint.Lib.N30_5FinHel

variable {n m : ℕ} {Ω : Type}

/-- The exit of the ray `i` from its stage `l`. -/
def et (U : Window) (z : Fin n → ℂ) (g : Fin n → Ray) (i : Fin n) (l : ℕ) : ℝ := Ray.endTime (around U (z i)) (g i) l

/-- The cut which is a seed, or a constant time or an exit. -/
def FixCut (U : Window) (z : Fin n → ℂ) (γ : Ω → Fin n → Ray) (i : Fin n) (c : Ω → RayCut) : Prop :=
  (∀ x, c x = .seed) ∨ ∃ (hi : ℝ) (l : ℕ), ∀ x, c x = .cut (min hi (et U z (γ x) i l))

/-- From the position `j` on the requests are fixed. -/
def Fixed (U : Window) (z : Fin n → ℂ) (γ : Ω → Fin n → Ray) (s : Ω → Schedule n m) (j : ℕ) : Prop :=
  ∀ k : Fin m, j ≤ k.val → ∃ (i : Fin n) (c : Ω → RayCut), FixCut U z γ i c ∧ ∀ x, s x k = ⟨i, c x, true⟩

variable [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {z : Fin n → ℂ} {γ : Ω → Fin n → Ray}
  {s s' : Ω → Schedule n m} {p : Seed}

theorem aemeasurable_et (hγ : AEMeasurable γ P) (hrg : ∀ᵐ x ∂P, ∀ i, Rg p (around U (z i)) (γ x i)) (i : Fin n)
    (l : ℕ) : AEMeasurable (fun x => et U z (γ x) i l) P := by
  have h1 : Measurable fun g : Fin n → Ray => endP U z l (g i l, i) :=
    (measurable_endP U z l).comp (((measurable_pi_apply l).comp (measurable_pi_apply i)).prodMk measurable_const)
  refine (h1.comp_aemeasurable hγ).congr (hrg.mono fun x hx => ?_)
  exact onGood_eq (f := fun e => e.exitTime (exhauster (around U (z i)) l)) ((hx i).adm l).good

/-- The exit is seen in a report whose last request is the cut of the ray at `t`. -/
def seesExit [NeZero n] (U : Window) (z : Fin n → ℂ) (j l : ℕ) : Set (Reports n) :=
  {L | entry (toGeo U z L) j ∈ OutE U z (Wx U z) l}

theorem measurableSet_seesExit [NeZero n] (j l : ℕ) : MeasurableSet (seesExit U z j l) :=
  ((measurable_entry j).comp (measurable_toGeo U z)) (measurableSet_OutE U z (Wx U z) l)

omit [MeasurableSpace Ω] in
theorem mem_seesExit [NeZero n] {g : Fin n → Ray} (hN : ∀ i, Rg p (around U (z i)) (g i)) (L : RequestList n)
    (i : Fin n) (t : ℝ) (b : Bool) (j l : ℕ) (hj : L.length = j) :
    Request.report U z g (L ++ [⟨i, .cut t, b⟩]) .all ∈ seesExit U z j l ↔ et U z g i l ≤ t := by
  have h1 := mem_OutE (W := Wx U z) (i := i) (b := b) hN (fun k i => ((hN i).ex.1 k).1) l t 0
  rw [ex_Wx hN] at h1
  rw [← show _ ↔ et U z g i l ≤ t from h1]
  unfold seesExit
  rw [mem_ofPred_eq, ← report_geo hN, report_geometric]
  have e : entry ((L ++ [(⟨i, .cut t, b⟩ : Request n)]).map (rep1 U z g .geometric 0)) j = rep1 U z g .geometric 0 ⟨i, .cut t, b⟩ := by
    unfold entry
    rw [List.map_append, List.getElem?_append_right (by simp [hj])]
    simp [hj]
  rw [e]

/-- **Fixed requests after the position `j`.** -/
theorem adapted_fixed [NeZero n] (hγ : AEMeasurable γ P) (hrg : ∀ᵐ x ∂P, ∀ i, Rg p (around U (z i)) (γ x i))
    (ha : Schedule.adapted U z P γ s .all) (j : ℕ) (hpre : ∀ x (k : Fin m), k.val < j → s' x k = s x k)
    (hfix : Fixed U z γ s' j) : Schedule.adapted U z P γ s' .all := by
  have hs' : AEMeasurable s' P := by
    refine aemeasurable_pi_iff.2 fun k => ?_
    by_cases hk : k.val < j
    · have e : (fun x => s' x k) = fun x => s x k := funext fun x => hpre x k hk
      rw [e]
      exact (measurable_pi_apply k).comp_aemeasurable ha.1
    · obtain ⟨i, c, hc, he⟩ := hfix k (not_lt.1 hk)
      have e : (fun x => s' x k) = fun x => (⟨i, c x, true⟩ : Request n) := funext fun x => he x
      rw [e]
      refine measurable_mkReq.comp_aemeasurable (aemeasurable_const.prodMk ?_)
      rcases hc with hc | ⟨hi, l, hc⟩
      · rw [show c = fun _ => .seed from funext hc]; exact aemeasurable_const
      · rw [show c = _ from funext hc]
        exact measurable_cutOf.comp_aemeasurable (aemeasurable_const.min (aemeasurable_et hγ hrg i l))
  refine ⟨hs', fun k => ?_⟩
  by_cases hk : k.val < j
  · have e1 : (fun x => s' x k) = fun x => s x k := funext fun x => hpre x k hk
    have e2 : (fun x => (List.ofFn (s' x)).take k.val) = fun x => (List.ofFn (s x)).take k.val := funext fun x => by
      rw [take_ofFn', take_ofFn']
      congr 1
      funext i
      exact hpre x _ (i.2.trans hk)
    have e1' := fun x => congrFun e1 x
    have e2' := fun x => congrFun e2 x
    beta_reduce at e1' e2'
    simp only [e1', e2']
    exact ha.2 k
  · obtain ⟨i, c, hc, he⟩ := hfix k (not_lt.1 hk)
    obtain ⟨F, hF, hFe⟩ := exists_old U z (m := m) k
    obtain ⟨N, hN, hNe⟩ := exists_now U z (m := m) k
    have hold : AEMeasurable (fun x => Request.report U z (γ x) ((List.ofFn (s' x)).take k) .all) P :=
      (hF.comp_aemeasurable (hγ.prodMk hs')).congr (hrg.mono fun x hx => hFe _ (gfam_of_rg hx) _)
    have hck : AEMeasurable (fun x => (s' x k).atCut) P :=
      measurable_atCut.comp_aemeasurable ((measurable_pi_apply k).comp_aemeasurable hs')
    have hnow : AEMeasurable (fun x => Request.report U z (γ x) (nowL (s' x) k (s' x k).atCut) .all) P :=
      (hN.comp_aemeasurable ((hγ.prodMk hs').prodMk hck)).congr (hrg.mono fun x hx => hNe _ (gfam_of_rg hx) _ _)
    have hl : ∀ x, (s' x k).label = i := fun x => by rw [he x]
    have hcu : ∀ x, (s' x k).atCut = c x := fun x => by rw [he x]
    have hval : ∀ᵐ x ∂P, (c x).valid (around U (z i)) (γ x i) := by
      refine hrg.mono fun x _ => ?_
      rcases hc with hc | ⟨hi, l, hc⟩
      · rw [hc x]; trivial
      · rw [hc x]; exact ⟨l, min_le_right _ _⟩
    refine ⟨?_, ⟨hold, fun _ => (i, if ∀ x, c x = .seed then true else false), measurable_const, ?_⟩,
      ⟨hnow, fun _ => true, measurable_const, ae_of_all _ fun x => by beta_reduce; rw [he x]⟩, fun t => ?_⟩
    · filter_upwards [hval] with x hx
      rw [hl x, hcu x]; exact hx
    · refine ae_of_all _ fun x => ?_
      show _ = ((s' x k).label, decide ((s' x k).atCut = .seed))
      rw [hl x, hcu x]
      rcases hc with hc | ⟨hi, l, hc⟩
      · rw [ite_eq_left hc, hc x]; simp
      · rw [ite_eq_right fun h => by have := (hc x).symm.trans (h x); simp at this, hc x]; simp
    · refine known_iff.2 ?_
      rcases hc with hc | ⟨hi, l, hc⟩
      · refine ⟨univ, MeasurableSet.univ, ae_of_all _ fun x => ?_⟩
        rw [mem_ofPred_eq]
        beta_reduce
        rw [hcu x, hc x]
        exact iff_of_true trivial trivial
      · by_cases hh : hi ≤ t
        · refine ⟨univ, MeasurableSet.univ, ae_of_all _ fun x => ?_⟩
          rw [mem_ofPred_eq]
          beta_reduce
          rw [hcu x, hc x]
          exact iff_of_true ((min_le_left _ _).trans hh) trivial
        · refine ⟨seesExit U z k l, measurableSet_seesExit _ _, hrg.mono fun x hx => ?_⟩
          rw [mem_ofPred_eq]
          beta_reduce
          rw [hcu x, hc x]
          have h1 := mem_seesExit hx ((List.ofFn (s' x)).take k) (s' x k).label t true k l
            (by simp [k.2.le])
          rw [h1, hl x]
          show min hi _ ≤ t ↔ _
          rw [min_le_iff]
          exact ⟨fun h => h.resolve_left hh, Or.inr⟩

omit [MeasurableSpace Ω] in
/-- One more fixed request. -/
theorem fixed_upd {j : Fin m} (hfix : Fixed U z γ s (j.val + 1)) {i : Fin n} {c : Ω → RayCut} (hc : FixCut U z γ i c) :
    Fixed U z γ (fun x => upd (s x) j i (c x)) j.val := by
  intro k hk
  by_cases h : k = j
  · subst h
    exact ⟨i, c, hc, fun x => Function.update_self _ _ _⟩
  · obtain ⟨i', c', h1, h2⟩ := hfix k (lt_of_le_of_ne hk fun e => h (Fin.ext e.symm))
    exact ⟨i', c', h1, fun x => (Function.update_of_ne h _ _).trans (h2 x)⟩

omit [MeasurableSpace Ω] in
theorem upd_pre (s : Ω → Schedule n m) (j : Fin m) (i : Fin n) (c : Ω → RayCut) (x : Ω) (k : Fin m) (hk : k.val < j.val) :
    upd (s x) j i (c x) k = s x k := Function.update_of_ne (fun h => by subst h; exact lt_irrefl _ hk) _ _

end IGBlueprint.Lib.N30_5FinMk
