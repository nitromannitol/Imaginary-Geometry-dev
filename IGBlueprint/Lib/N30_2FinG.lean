import IGBlueprint.Lib.N30_2FinAsm
import IGBlueprint.Lib.N25_1FinDisc
import IGBlueprint.Lib.N27_3K2Rec
import IGBlueprint.S21Entrance
import IGBlueprint.S22

/-!
# Node 30.2: a geometric schedule is adapted to the full records

* `exists_all`: for rays whose stages are continuous, the full report of the first requests of a schedule, also
  with one more cut, is a measurable function of the rays, the schedule and the cut.
* `report_geo`: the geometric report is a measurable function of the full report.
* `geomAll`: a schedule adapted to the geometric records is adapted to the full records.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_2FinG
open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas

variable {n m : ℕ}

/-! ### Families of continuous rays -/

/-- All stages of all rays are continuous. -/
def GFam (n : ℕ) : Set (Fin n → Ray) := {g | ∀ i k, g i k ∈ Good}

theorem measurableSet_gfam : MeasurableSet (GFam n) := by
  have : GFam n = ⋂ (i : Fin n) (k : ℕ), (fun g : Fin n → Ray => g i k) ⁻¹' Good := by
    ext g; simp [GFam]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
    ((measurable_pi_apply k).comp (measurable_pi_apply i)) measurableSet_good

theorem gfam_of_rg {p : Seed} {U : Window} {z : Fin n → ℂ} {g : Fin n → Ray}
    (h : ∀ i, Rg p (around U (z i)) (g i)) : g ∈ GFam n := fun i k => ((h i).adm k).good

theorem measurable_pick {A : Type} [MeasurableSpace A] : Measurable fun q : (Fin n → A) × Fin n => q.1 q.2 :=
  measurable_from_prod_countable_left fun l => by exact measurable_pi_apply l

/-- The ray of a request. -/
def rayOf (q : (Fin n → Ray) × Request n) : Ray := q.1 q.2.label

theorem measurable_rayOf : Measurable (rayOf (n := n)) :=
  measurable_pick.comp (measurable_fst.prodMk (measurable_label.comp measurable_snd))

/-- The end of a stage of a ray with a label. -/
def endP (U : Window) (z : Fin n → ℂ) (k : ℕ) (q : PlaneRay × Fin n) : ℝ :=
  onGood (fun e => e.exitTime (exhauster (around U (z q.2)) k)) q.1

theorem measurable_endP (U : Window) (z : Fin n → ℂ) (k : ℕ) : Measurable (endP U z k) := by
  have h0 : ∀ i : Fin n, Measurable fun a : PlaneRay => endP U z k (a, i) := fun i =>
    measurable_onGood (f := fun e => e.exitTime (exhauster (around U (z i)) k))
      (N22_1Fin.measurable_exitTime (exhauster (around U (z i)) k))
  exact measurable_from_prod_countable_left h0

/-- The end of a stage of the ray of a request. -/
def endM (U : Window) (z : Fin n → ℂ) (k : ℕ) (q : (Fin n → Ray) × Request n) : ℝ :=
  endP U z k (rayOf q k, q.2.label)

theorem measurable_endM (U : Window) (z : Fin n → ℂ) (k : ℕ) : Measurable (endM U z k) := by
  have h1 : Measurable fun q : (Fin n → Ray) × Request n => (rayOf q k, q.2.label) :=
    ((measurable_pi_apply k).comp measurable_rayOf).prodMk (measurable_label.comp measurable_snd)
  exact (measurable_endP U z k).comp h1

theorem endM_eq {U : Window} {z : Fin n → ℂ} {k : ℕ} {q : (Fin n → Ray) × Request n} (h : q.1 ∈ GFam n) :
    endM U z k q = Ray.endTime (around U (z q.2.label)) (q.1 q.2.label) k :=
  onGood_eq (f := fun e => e.exitTime (exhauster (around U (z q.2.label)) k)) (h _ _)

theorem measurable_cutq : Measurable fun q : (Fin n → Ray) × Request n => q.2.atCut :=
  measurable_atCut.comp measurable_snd

/-- The data of one request, as a measurable function. -/
def enM (U : Window) (z : Fin n → ℂ) (q : (Fin n → Ray) × Request n) : En n :=
  (q.2.label, q.2.atCut,
    if q.2.atCut = .seed then default else if q.2.atCut = .full then rayOf q else
      fun k => N27_3K2.absR (tcv q.2.atCut, rayOf q k),
    if q.2.atCut = .seed then 0 else idxv (evalU (rayOf q 0,
      if q.2.atCut = .full then endM U z 0 q else min (tcv q.2.atCut) (endM U z 0 q))))

theorem measurable_enM (U : Window) (z : Fin n → ℂ) : Measurable (enM U z) := by
  have hc := measurable_cutq (n := n)
  have ht : Measurable fun q : (Fin n → Ray) × Request n => tcv q.2.atCut := measurable_tcv.comp hc
  have hs := hc measurableSet_seed
  have hf := hc measurableSet_fullCut
  have hr : ∀ k, Measurable fun q : (Fin n → Ray) × Request n => rayOf q k := fun k =>
    (measurable_pi_apply k).comp measurable_rayOf
  refine (measurable_label.comp measurable_snd).prodMk (hc.prodMk (Measurable.prodMk ?_ ?_))
  · refine Measurable.ite hs measurable_const (Measurable.ite hf measurable_rayOf ?_)
    exact measurable_pi_iff.2 fun k => N27_3K2.meas_absR.comp (ht.prodMk (hr k))
  · refine Measurable.ite hs measurable_const (measurable_idxv.comp (measurable_evalU.comp ((hr 0).prodMk ?_)))
    exact Measurable.ite hf (measurable_endM U z 0) (ht.min (measurable_endM U z 0))

theorem enM_eq {U : Window} {z : Fin n → ℂ} {q : (Fin n → Ray) × Request n} (h : q.1 ∈ GFam n) :
    enM U z q = en U z q.1 q.2 := by
  obtain ⟨g, i, c, b⟩ := q
  have h0 : Cont (g i 0) := ⟨(h i 0).1, (h i 0).2.1⟩
  have he : endM U z 0 (g, ⟨i, c, b⟩) = Ray.endTime (around U (z i)) (g i) 0 := endM_eq h
  have hi : ∀ t : ℝ, idxv (evalU (g i 0, t)) = (g i 0).index t := fun t => by
    rw [index_eq_idxv]; unfold evalU; rw [ite_eq_left h0]
  unfold enM en
  rw [he]
  cases c with
  | seed => rfl
  | cut t =>
    have h1 : (RayCut.cut t) ≠ .full := by simp
    have h2 : (RayCut.cut t) ≠ .seed := by simp
    simp only [ite_eq_right h1, ite_eq_right h2]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun k => N27_3K2.absR_eq (r := (t, g i k)) (h i k)) ?_))
    exact hi _
  | full =>
    have h2 : RayCut.full ≠ .seed := by simp
    simp only [ite_true, ite_eq_right h2]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (hi _)))

/-! ### The state of a list -/

/-- The state of a list of requests, as a measurable function. -/
theorem exists_state (U : Window) (z : Fin n → ℂ) (k : ℕ) :
    ∃ F : (Fin n → Ray) × (Fin k → Request n) → St n, Measurable F ∧
      ∀ g ∈ GFam n, ∀ r, F (g, r) = state U z g (List.ofFn r) := by
  induction k with
  | zero =>
    refine ⟨fun _ => ([], 0, true), measurable_const, fun g _ r => ?_⟩
    unfold state Request.origin Request.report
    simp
  | succ k ih =>
    obtain ⟨F, hF, hFe⟩ := ih
    refine ⟨fun q => upd U (F (q.1, fun i => q.2 i.castSucc), enM U z (q.1, q.2 (Fin.last k))), ?_, ?_⟩
    · have h1 : ∀ i, Measurable fun q : (Fin n → Ray) × (Fin (k + 1) → Request n) => q.2 i := fun i =>
        (measurable_pi_apply i).comp measurable_snd
      exact (measurable_upd U).comp ((hF.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
        h1 i.castSucc))).prodMk ((measurable_enM U z).comp (measurable_fst.prodMk (h1 (Fin.last k)))))
    · intro g hg r
      rw [List.ofFn_succ', List.concat_eq_append, state_append, ← hFe g hg]
      exact congrArg (fun e => upd U (F (g, fun i => r i.castSucc), e)) (enM_eq (q := (g, r (Fin.last k))) hg)

theorem take_ofFn' (s : Schedule n m) (j : Fin m) :
    (List.ofFn s).take j = List.ofFn fun i : Fin j => s (i.castLE j.2.le) := by
  refine List.ext_getElem (by simp [j.2.le]) fun i h1 h2 => ?_
  simp

/-- The requests before `j`, and one more cut of the ray `j`. -/
def nowL (s : Schedule n m) (j : Fin m) (c : RayCut) : RequestList n :=
  (List.ofFn s).take j ++ [⟨(s j).label, c, true⟩]

theorem measurable_mkReq : Measurable fun q : Fin n × RayCut => (⟨q.1, q.2, true⟩ : Request n) := by
  refine measurable_comap_iff.2 ?_
  exact measurable_fst.prodMk (measurable_snd.prodMk measurable_const)

/-- **The full reports are measurable functions of the rays and the schedule.** -/
theorem exists_old (U : Window) (z : Fin n → ℂ) (j : Fin m) :
    ∃ F : (Fin n → Ray) × Schedule n m → Reports n, Measurable F ∧
      ∀ g ∈ GFam n, ∀ s, F (g, s) = Request.report U z g ((List.ofFn s).take j) .all := by
  obtain ⟨F, hF, hFe⟩ := exists_state U z (n := n) j
  refine ⟨fun q => (F (q.1, fun i => q.2 (i.castLE j.2.le))).1, measurable_fst.comp (hF.comp
    (measurable_fst.prodMk (measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp measurable_snd))), ?_⟩
  intro g hg s
  rw [take_ofFn']
  exact congrArg Prod.fst (hFe g hg _)

theorem exists_now (U : Window) (z : Fin n → ℂ) (j : Fin m) :
    ∃ F : ((Fin n → Ray) × Schedule n m) × RayCut → Reports n, Measurable F ∧
      ∀ g ∈ GFam n, ∀ s c, F ((g, s), c) = Request.report U z g (nowL s j c) .all := by
  obtain ⟨F, hF, hFe⟩ := exists_state U z (n := n) j
  refine ⟨fun q => (upd U (F (q.1.1, fun i => q.1.2 (i.castLE j.2.le)),
    enM U z (q.1.1, ⟨(q.1.2 j).label, q.2, true⟩))).1, ?_, ?_⟩
  · have h1 : Measurable fun q : ((Fin n → Ray) × Schedule n m) × RayCut => q.1.1 :=
      measurable_fst.comp measurable_fst
    have h2 : ∀ i, Measurable fun q : ((Fin n → Ray) × Schedule n m) × RayCut => q.1.2 i := fun i =>
      (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
    refine measurable_fst.comp ((measurable_upd U).comp ((hF.comp (h1.prodMk (measurable_pi_iff.2 fun i =>
      h2 _))).prodMk ((measurable_enM U z).comp (h1.prodMk ?_))))
    exact measurable_mkReq.comp ((measurable_label.comp (h2 j)).prodMk measurable_snd)
  · intro g hg s c
    unfold nowL
    rw [take_ofFn', report_append, ← hFe g hg]
    exact congrArg (fun e => (upd U (F (g, fun i => s (i.castLE j.2.le)), e)).1)
      (enM_eq (q := (g, ⟨(s j).label, c, true⟩)) hg)

/-! ### The geometric report -/

/-- The geometric report from the full one. -/
def toGeo (U : Window) (z : Fin n → ℂ) (L : Reports n) : Reports n := L.map fun e => geo U z (e, false)

theorem measurable_toGeo (U : Window) (z : Fin n → ℂ) : Measurable (toGeo U z) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : toGeo U z = fun _ => [] := funext fun L => by
      cases L with
      | nil => rfl
      | cons e L => exact e.1.elim0
    rw [this]; exact measurable_const
  have : NeZero n := ⟨hn.ne'⟩
  have hg : Measurable fun e : Entry n => geo U z (e, false) :=
    (measurable_geo U z).comp (measurable_id.prodMk measurable_const)
  refine measurable_list_of fun k => ?_
  have e : (fun L : Reports n => (toGeo U z L)[k]?) = fun L => if L[k]? = none then none else
      some (geo U z (entry L k, false)) := by
    funext L
    unfold toGeo entry
    rw [List.getElem?_map]
    cases L[k]? <;> simp
  rw [e]
  exact Measurable.ite ((measurable_getElem?' k) N2_3.measurableSet_none_opt) measurable_const
    (measurable_some'.comp (hg.comp (measurable_entry k)))

theorem report_geo {p : Seed} {U : Window} {z : Fin n → ℂ} {g : Fin n → Ray}
    (hN : ∀ i, Rg p (around U (z i)) (g i)) (l : RequestList n) :
    Request.report U z g l .geometric = toGeo U z (Request.report U z g l .all) := by
  have h : ∀ d, Request.report U z g l d = l.map (rep1 U z g d (Request.origin U z g l)) := fun d => rfl
  rw [h, h, toGeo, List.map_map]
  exact List.map_congr_left fun r _ => geo_rep1 hN _ r .geometric

/-! ### The step -/

theorem h21 : H21 := fun p hp => IGBlueprint.n21_2 p hp

theorem h22 : H22 := @IGBlueprint.n22_1

theorem ae_rays {d : Survey n} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld d.b.U}
    {γ : Ω → Fin n → Ray} (hs : d.samples P h γ) :
    AEMeasurable γ P ∧ ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (γ x i) :=
  ⟨aemeasurable_pi_iff.2 fun i => (hs.2.2.2.2.2.2.1 i).2.1, ae_rg h21 h22 hs.1 hs.2.2.2⟩

/-- **A schedule adapted to the geometric records is adapted to the full records.** -/
theorem geomAll {n : ℕ} (d : Survey n) (m : ℕ) : N30_2Fin.GeomAll d m := by
  intro Ω _ P h γ s hs _ ha
  obtain ⟨hγ, hrg⟩ := ae_rays hs
  refine ⟨ha.1, fun j => ?_⟩
  obtain ⟨h1, ⟨-, f, hf, hfe⟩, ⟨-, f', hf', hfe'⟩, h4⟩ := ha.2 j
  obtain ⟨F, hF, hFe⟩ := exists_old d.b.U d.z (m := m) j
  obtain ⟨N, hN, hNe⟩ := exists_now d.b.U d.z (m := m) j
  have hG := measurable_toGeo d.b.U d.z
  have hc : AEMeasurable (fun x => (s x j).atCut) P :=
    measurable_atCut.comp_aemeasurable ((measurable_pi_apply j).comp_aemeasurable ha.1)
  refine ⟨h1, ⟨?_, f ∘ toGeo d.b.U d.z, hf.comp hG, ?_⟩, ⟨?_, f' ∘ toGeo d.b.U d.z, hf'.comp hG, ?_⟩, fun t => ?_⟩
  · refine (hF.comp_aemeasurable (hγ.prodMk ha.1)).congr (hrg.mono fun x hx => ?_)
    exact hFe _ (gfam_of_rg hx) _
  · filter_upwards [hrg, hfe] with x hx h5
    rw [Function.comp, ← report_geo hx]; exact h5
  · refine (hN.comp_aemeasurable ((hγ.prodMk ha.1).prodMk hc)).congr (hrg.mono fun x hx => ?_)
    exact hNe _ (gfam_of_rg hx) _ _
  · filter_upwards [hrg, hfe'] with x hx h5
    rw [Function.comp, ← report_geo hx]; exact h5
  · obtain ⟨C, hC, hCe⟩ := known_iff.1 (h4 t)
    refine known_iff.2 ⟨toGeo d.b.U d.z ⁻¹' C, hG hC, ?_⟩
    filter_upwards [hrg, hCe] with x hx h5
    rw [mem_preimage, ← report_geo hx]; exact h5

end IGBlueprint.Lib.N30_2FinG
