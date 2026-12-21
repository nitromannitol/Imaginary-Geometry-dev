import IGBlueprint.Schedules
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1LocalExistence
import IGBlueprint.Lib.N22_1Exhaust
import IGBlueprint.Lib.N22_1PosteriorRead
import IGBlueprint.Lib.N22_1AbsoluteLaw
import IGBlueprint.Lib.N30_2Trace

/-! Measurability of `Schedule.record` (`AEMeasurable Z P`), measurable
recovery of `Schedule.outside` from `Schedule.record` (`Recovers P Z A`),
and recovery of `Z_d` from `Z_all` for every `d : Disclosure`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N25_1

open IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N22_1 IGBlueprint.Lib.N21_2

/-- Basic helper: `RayCut.seed` is a measurable singleton in `RayCut`. -/
theorem measurableSet_rayCut_seed : MeasurableSet ({RayCut.seed} : Set RayCut) := by
  have he : ({RayCut.seed} : Set RayCut) = RayCut.encode ⁻¹' {none} := by
    ext c; cases c <;> simp [RayCut.encode]
  rw [he]
  exact (comap_measurable RayCut.encode) (measurableSet_singleton none)

/-- `RayCut.full` is a measurable singleton in `RayCut`. -/
theorem measurableSet_rayCut_full : MeasurableSet ({RayCut.full} : Set RayCut) := by
  have he : ({RayCut.full} : Set RayCut) = RayCut.encode ⁻¹' {some none} := by
    ext c; cases c <;> simp [RayCut.encode]
  rw [he]
  exact (comap_measurable RayCut.encode) (measurableSet_singleton (some none))

/-- Extracting the real time from a `RayCut` (defaulting to `0` on `.seed` / `.full`) is measurable. -/
def cutTimeOrZero : RayCut → ℝ
  | .cut s => s
  | _ => 0

theorem measurable_cutTimeOrZero : Measurable cutTimeOrZero := by
  let dec : Option (Option ℝ) → ℝ
    | some (some s) => s
    | _ => 0
  have hdec : Measurable dec := by
    refine measurable_of_isOpen fun U hU => ?_
    have he : dec ⁻¹' U =
        (if (0 : ℝ) ∈ U then {none, some none} else ∅) ∪
        (Option.some ∘ Option.some) '' U := by
      ext x
      rcases x with _ | (_ | s)
      · by_cases h0 : (0 : ℝ) ∈ U <;> simp [dec, h0]
      · by_cases h0 : (0 : ℝ) ∈ U <;> simp [dec, h0]
      · by_cases h0 : (0 : ℝ) ∈ U <;> simp [dec, h0]
    rw [he]
    have h1 : MeasurableSet (if (0 : ℝ) ∈ U then ({none, some none} : Set (Option (Option ℝ))) else ∅) := by
      split_ifs
      · exact (measurableSet_singleton none).union (measurableSet_singleton (some none))
      · exact MeasurableSet.empty
    have h2 : MeasurableSet ((Option.some ∘ Option.some) '' U) := by
      rw [Set.image_comp]
      exact MeasurableSet.image_some (MeasurableSet.image_some hU.measurableSet)
    exact h1.union h2
  exact hdec.comp (comap_measurable RayCut.encode)

/-- List indexing `l ↦ l[i]?` is measurable for `listSigma`. -/
theorem measurable_list_getElem? {α : Type} [MeasurableSpace α] (i : ℕ) :
    Measurable (fun l : List α => l[i]?) :=
  (measurable_pi_apply i).comp (comap_measurable fun l : List α => fun j : ℕ => l[j]?)

/-- `List.ofFn` is measurable on `Fin m → α`. -/
theorem measurable_list_ofFn {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α] {m : ℕ}
    {f : Fin m → Ω → α} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => List.ofFn fun i : Fin m => f i x) := by
  rw [show (inferInstance : MeasurableSpace (List α)) =
      MeasurableSpace.comap (fun l : List α => fun j : ℕ => l[j]?) inferInstance from rfl]
  refine measurable_comap_iff.2 (measurable_pi_iff.2 fun j => ?_)
  by_cases hj : j < m
  · have he : (fun x => (List.ofFn fun i : Fin m => f i x)[j]?) =
        fun x => some (f ⟨j, hj⟩ x) := by
      funext x; simp [hj]
    rw [he]
    exact measurable_some.comp (hf ⟨j, hj⟩)
  · have he : (fun x => (List.ofFn fun i : Fin m => f i x)[j]?) = fun _ => none := by
      funext x; simp [List.getElem?_eq_none (Nat.le_of_not_lt hj)]
    rw [he]
    exact measurable_const

/-- `PlaneRay.addIndex e j` agrees with `liftRay e j`. -/
theorem planeRay_addIndex_eq_liftRay (e : PlaneRay) (j : ℤ) :
    e.addIndex j = liftRay e j := rfl

/-- Measurable version of `Ray.addIndex` acting on continuous plane rays. -/
theorem measurable_ray_addIndex_cont {Ω : Type} [MeasurableSpace Ω]
    {R : Ω → Ray} (hR : Measurable R) {J : Ω → ℤ} (hJ : Measurable J) :
    Measurable (fun x => Ray.addIndex (fun m => planeContinuous (R x m)) (J x)) := by
  refine measurable_pi_iff.2 fun m => ?_
  have hm : Measurable (fun x => planeContinuous (R x m)) :=
    measurable_planeContinuous.comp ((measurable_pi_apply m).comp hR)
  exact measurable_liftRay hm (fun x => planeContinuous_cont _) hJ

/-- Measurable version of `e.absolute s` for continuous `e`. -/
theorem measurable_absolute_cont {Ω : Type} [MeasurableSpace Ω]
    {R : Ω → PlaneRay} (hR : Measurable R) (hc : ∀ x, R x ∈ planeCont)
    {s : Ω → ℝ} (hs : Measurable s) :
    Measurable (fun x => (R x).absolute (s x)) := by
  have hV (u : ℝ) := measurable_planeEval hR hc (hs.min (measurable_const : Measurable (fun _ : Ω => u)))
  let f (x : Ω) := (R x).absolute (s x)
  have h1 (x : Ω) : Continuous (f x).U := (hc x).1.1.comp (continuous_const.min continuous_id)
  have h2 (x : Ω) : Continuous (f x).X := (hc x).2.comp (continuous_const.min continuous_id)
  have h3 (x : Ω) : Continuous (f x).η := (hc x).1.2.comp (continuous_const.min continuous_id)
  refine measurable_comap_iff.2 ?_
  change Measurable (fun x => ((f x).U, (f x).X, (f x).η,
    decide (Continuous (f x).U ∧ Continuous (f x).η), decide (Continuous (f x).X)))
  simp only [h1, h2, h3, true_and, decide_true]
  exact (Measurable.of_eval fun u => (hV u).1).prodMk
    ((Measurable.of_eval fun u => (hV u).2.1).prodMk
      ((Measurable.of_eval fun u => (hV u).2.2).prodMk (measurable_const.prodMk measurable_const)))

/-- Measurable version of `Schedule.record` agreeing with the frozen definition whenever
every `γ i m ∈ planeCont`. -/
theorem aemeasurable_schedule_record {Ω : Type} [MeasurableSpace Ω] {n l : ℕ}
    {U : Window} {z : Fin n → ℂ} {P : Measure Ω} {γ : Ω → Fin n → Ray}
    {s : Ω → Schedule n l} (hγ : AEMeasurable γ P) (hs : AEMeasurable s P)
    (hcont : ∀ᵐ x ∂P, ∀ i : Fin n, ∀ m : ℕ, γ x i m ∈ planeCont) (d : Disclosure) :
    AEMeasurable (fun x => Schedule.record U z (γ x) (s x) d) P := by
  let γ' : (Fin n → Ray) → Fin n → Ray := fun g i m => planeContinuous (g i m)
  have hγ'_m : Measurable γ' :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun m =>
      measurable_planeContinuous.comp ((measurable_pi_apply m).comp (measurable_pi_apply i))
  have hγ'_c : ∀ g i m, γ' g i m ∈ planeCont := fun g i m => planeContinuous_cont _
  let F : (Fin n → Ray) × Schedule n l → Reports n := fun p =>
    Schedule.record U z (γ' p.1) p.2 d
  -- Component-wise measurability of `Request` fields
  have hreq_lab (j : Fin l) : Measurable (fun p : (Fin n → Ray) × Schedule n l => (p.2 j).label) :=
    measurable_fst.comp ((comap_measurable fun r : Request n => (r.label, r.atCut, r.showMark)).comp
      ((measurable_pi_apply j).comp measurable_snd))
  have hreq_cut (j : Fin l) : Measurable (fun p : (Fin n → Ray) × Schedule n l => (p.2 j).atCut) :=
    (measurable_fst.comp measurable_snd).comp
      ((comap_measurable fun r : Request n => (r.label, r.atCut, r.showMark)).comp
        ((measurable_pi_apply j).comp measurable_snd))
  have hreq_mark (j : Fin l) : Measurable (fun p : (Fin n → Ray) × Schedule n l => (p.2 j).showMark) :=
    (measurable_snd.comp measurable_snd).comp
      ((comap_measurable fun r : Request n => (r.label, r.atCut, r.showMark)).comp
        ((measurable_pi_apply j).comp measurable_snd))
  have hreq_shows (j : Fin l) : Measurable (fun p : (Fin n → Ray) × Schedule n l => (p.2 j).shows d) := by
    cases d with
    | all => exact measurable_const
    | geometric => exact measurable_const
    | selected => exact hreq_mark j
  have hray_at (j : Fin l) (m : ℕ) : Measurable (fun p : (Fin n → Ray) × Schedule n l => γ' p.1 (p.2 j).label m) := by
    refine Measurable.eval_fin (hreq_lab j) fun i => ?_
    exact (measurable_pi_apply m).comp ((measurable_pi_apply i).comp (hγ'_m.comp measurable_fst))
  have hbaseTime (j : Fin l) : Measurable (fun p : (Fin n → Ray) × Schedule n l =>
      (p.2 j).atCut.baseTime (around U (z (p.2 j).label)) (γ' p.1 (p.2 j).label)) := by
    let e0 : (Fin n → Ray) × Schedule n l → ℝ := fun p =>
      (γ' p.1 (p.2 j).label 0).exitTime (exhauster (around U (z (p.2 j).label)) 0)
    have he0 : Measurable e0 := by
      refine Measurable.eval_fin (hreq_lab j) fun i => ?_
      have h1 := (measurable_exitTime_version (exhauster (around U (z i)) 0)).comp
        ((measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_fst))
      exact h1
    have hcut_set : MeasurableSet {p : (Fin n → Ray) × Schedule n l |
        (p.2 j).atCut ≠ .seed ∧ (p.2 j).atCut ≠ .full} :=
      ((hreq_cut j measurableSet_rayCut_seed).compl).inter ((hreq_cut j measurableSet_rayCut_full).compl)
    have heq : (fun p : (Fin n → Ray) × Schedule n l =>
        (p.2 j).atCut.baseTime (around U (z (p.2 j).label)) (γ' p.1 (p.2 j).label)) =
        fun p => if (p.2 j).atCut ≠ .seed ∧ (p.2 j).atCut ≠ .full
          then min (cutTimeOrZero (p.2 j).atCut) (e0 p) else e0 p := by
      funext p
      cases hc : (p.2 j).atCut <;> simp [RayCut.baseTime, Ray.endTime, cutTimeOrZero, e0]
    rw [heq]
    exact Measurable.ite hcut_set ((measurable_cutTimeOrZero.comp (hreq_cut j)).min he0) he0
  have hidx (j : Fin l) : Measurable (fun p : (Fin n → Ray) × Schedule n l =>
      (p.2 j).index U z (γ' p.1)) := by
    have heq : (fun p : (Fin n → Ray) × Schedule n l => (p.2 j).index U z (γ' p.1)) =
        fun p => turnIndex ((γ' p.1 (p.2 j).label 0).U
          ((p.2 j).atCut.baseTime (around U (z (p.2 j).label)) (γ' p.1 (p.2 j).label))) := by
      funext p; exact turnIndex_eq _ _
    rw [heq]
    exact measurable_turnIndex.comp
      (measurable_planeEval (hray_at j 0) (fun p => hγ'_c _ _ _) (hbaseTime j)).1
  have horigin : Measurable (fun p : (Fin n → Ray) × Schedule n l =>
      Request.origin U z (γ' p.1) (List.ofFn p.2)) := by
    unfold Request.origin
    by_cases hU : U = ⊤
    · simp only [hU, ↓reduceIte]
      -- Find first j with (p.2 j).atCut ≠ .seed by finite induction on Fin l!
      let go : (k : ℕ) → k ≤ l → (Fin n → Ray) × Schedule n l → Option (Request n)
        | 0, _, _ => none
        | k + 1, hk, p =>
          match go k (Nat.le_of_succ_le hk) p with
          | some r => some r
          | none => if (p.2 ⟨k, hk⟩).atCut ≠ .seed then some (p.2 ⟨k, hk⟩) else none
      -- Even simpler: compute origin directly by recursion on k ≤ l!
      let origRec : (k : ℕ) → k ≤ l → (Fin n → Ray) × Schedule n l → Option ℤ
        | 0, _, _ => none
        | k + 1, hk, p =>
          match origRec k (Nat.le_of_succ_le hk) p with
          | some i => some i
          | none => if (p.2 ⟨k, hk⟩).atCut ≠ .seed then some ((p.2 ⟨k, hk⟩).index U z (γ' p.1)) else none
      have horigRec_meas : ∀ k (hk : k ≤ l), Measurable (origRec k hk) := by
        intro k
        induction k with
        | zero => intro _; exact measurable_const
        | succ k ih =>
          intro hk
          have hprev := ih (Nat.le_of_succ_le hk)
          have hnone : MeasurableSet {p | origRec k (Nat.le_of_succ_le hk) p = none} :=
            hprev (measurableSet_singleton none)
          have hpos : MeasurableSet {p : (Fin n → Ray) × Schedule n l | (p.2 ⟨k, hk⟩).atCut ≠ .seed} :=
            (hreq_cut ⟨k, hk⟩ measurableSet_rayCut_seed).compl
          have heq : origRec (k + 1) hk = fun p =>
              if origRec k (Nat.le_of_succ_le hk) p = none then
                if (p.2 ⟨k, hk⟩).atCut ≠ .seed then some ((p.2 ⟨k, hk⟩).index U z (γ' p.1)) else none
              else origRec k (Nat.le_of_succ_le hk) p := by
            funext p; dsimp only [origRec]
            cases origRec k (Nat.le_of_succ_le hk) p <;> simp
          rw [heq]
          exact Measurable.ite hnone
            (Measurable.ite hpos (measurable_some.comp (hidx ⟨k, hk⟩)) measurable_const) hprev
      have horigRec_eq : ∀ k (hk : k ≤ l) p,
          origRec k hk p = (((List.ofFn p.2).take k).find? (fun r => r.atCut != .seed)).map
            (fun r => r.index U z (γ' p.1)) := by
        intro k
        induction k with
        | zero => intro _ p; simp [origRec]
        | succ k ih =>
          intro hk p
          have htake : (List.ofFn p.2).take (k + 1) = (List.ofFn p.2).take k ++ [p.2 ⟨k, hk⟩] := by
            rw [List.take_succ_eq_append_getElem (by simp [hk])]
            simp
          rw [htake, List.find?_append, ← ih (Nat.le_of_succ_le hk)]
          dsimp only [origRec]
          cases hfind : ((List.ofFn p.2).take k).find? (fun r => r.atCut != .seed) with
          | some r => simp
          | none =>
            simp only [Option.map_none, Option.none_or, List.find?_cons, List.find?_nil]
            by_cases hc : (p.2 ⟨k, hk⟩).atCut = .seed
            · simp [hc]
            · simp [hc]
      have hfinal : (fun p : (Fin n → Ray) × Schedule n l =>
          match (List.ofFn p.2).find? (fun r => r.atCut != .seed) with
          | none => 0
          | some r => r.index U z (γ' p.1)) =
          fun p => (origRec l le_rfl p).getD 0 := by
        funext p
        have h1 := horigRec_eq l le_rfl p
        rw [List.take_of_length_le (by simp)] at h1
        rw [h1]
        cases (List.ofFn p.2).find? (fun r => r.atCut != .seed) <;> simp
      rw [hfinal]
      have hgetD : Measurable (fun o : Option ℤ => o.getD 0) := measurable_from_top
      exact hgetD.comp (horigRec_meas l le_rfl)
    · simp only [hU, ↓reduceIte]; exact measurable_const
  have hsample (j : Fin l) : Measurable (fun p : (Fin n → Ray) × Schedule n l =>
      (p.2 j).atCut.sample (γ' p.1 (p.2 j).label)) := by
    have hseed : MeasurableSet {p : (Fin n → Ray) × Schedule n l | (p.2 j).atCut = .seed} :=
      hreq_cut j measurableSet_rayCut_seed
    have hfull : MeasurableSet {p : (Fin n → Ray) × Schedule n l | (p.2 j).atCut = .full} :=
      hreq_cut j measurableSet_rayCut_full
    have hfull_m : Measurable (fun p : (Fin n → Ray) × Schedule n l => γ' p.1 (p.2 j).label) :=
      measurable_pi_iff.2 fun m => hray_at j m
    have hcut_m : Measurable (fun p : (Fin n → Ray) × Schedule n l =>
        fun m => (γ' p.1 (p.2 j).label m).absolute (cutTimeOrZero (p.2 j).atCut)) :=
      measurable_pi_iff.2 fun m =>
        measurable_absolute_cont (hray_at j m) (fun p => hγ'_c _ _ _)
          (measurable_cutTimeOrZero.comp (hreq_cut j))
    have heq : (fun p : (Fin n → Ray) × Schedule n l =>
        (p.2 j).atCut.sample (γ' p.1 (p.2 j).label)) =
        fun p => if (p.2 j).atCut = .seed then default
          else if (p.2 j).atCut = .full then γ' p.1 (p.2 j).label
          else fun m => (γ' p.1 (p.2 j).label m).absolute (cutTimeOrZero (p.2 j).atCut) := by
      funext p
      cases hc : (p.2 j).atCut <;> simp [RayCut.sample, cutTimeOrZero]
    rw [heq]
    exact Measurable.ite hseed measurable_const (Measurable.ite hfull hfull_m hcut_m)
  have hFm : Measurable F := by
    have heq : F = fun p => List.ofFn fun j : Fin l =>
        let ref := Request.origin U z (γ' p.1) (List.ofFn p.2)
        let r := p.2 j
        let k := if r.shows d then ref else r.index U z (γ' p.1)
        let v := if r.atCut = .seed then default else Ray.addIndex (r.atCut.sample (γ' p.1 r.label)) (-k)
        (r.label, r.atCut, r.shows d, v) := by
      funext p
      unfold F Schedule.record Request.report
      rw [List.map_ofFn]
      rfl
    rw [heq]
    refine measurable_list_ofFn fun j => ?_
    have hk : Measurable (fun p : (Fin n → Ray) × Schedule n l =>
        if (p.2 j).shows d then Request.origin U z (γ' p.1) (List.ofFn p.2)
        else (p.2 j).index U z (γ' p.1)) :=
      Measurable.ite ((hreq_shows j) (measurableSet_singleton true)) horigin (hidx j)
    have hv_seed : MeasurableSet {p : (Fin n → Ray) × Schedule n l | (p.2 j).atCut = .seed} :=
      hreq_cut j measurableSet_rayCut_seed
    have hv : Measurable (fun p : (Fin n → Ray) × Schedule n l =>
        if (p.2 j).atCut = .seed then (default : Ray)
        else Ray.addIndex ((p.2 j).atCut.sample (γ' p.1 (p.2 j).label))
          (-(if (p.2 j).shows d then Request.origin U z (γ' p.1) (List.ofFn p.2)
             else (p.2 j).index U z (γ' p.1)))) := by
      have heq_ite : (fun p : (Fin n → Ray) × Schedule n l =>
          if (p.2 j).atCut = .seed then (default : Ray)
          else Ray.addIndex ((p.2 j).atCut.sample (γ' p.1 (p.2 j).label))
            (-(if (p.2 j).shows d then Request.origin U z (γ' p.1) (List.ofFn p.2)
               else (p.2 j).index U z (γ' p.1)))) =
          fun p => if (p.2 j).atCut = .seed then (default : Ray)
          else Ray.addIndex (fun m => planeContinuous ((p.2 j).atCut.sample (γ' p.1 (p.2 j).label) m))
            (-(if (p.2 j).shows d then Request.origin U z (γ' p.1) (List.ofFn p.2)
               else (p.2 j).index U z (γ' p.1))) := by
        funext p
        by_cases hs : (p.2 j).atCut = .seed
        · simp [hs]
        · simp only [hs, ↓reduceIte]
          congr 1; funext m
          cases hc : (p.2 j).atCut with
          | seed => exact absurd hc hs
          | full =>
            simp only [RayCut.sample, planeContinuous, hγ'_c, ↓reduceIte]
          | cut t =>
            have habs_cont : (γ' p.1 (p.2 j).label m).absolute t ∈ planeCont := by
              have h0 := hγ'_c p.1 (p.2 j).label m
              exact ⟨⟨h0.1.1.comp (continuous_const.min continuous_id),
                h0.1.2.comp (continuous_const.min continuous_id)⟩,
                h0.2.comp (continuous_const.min continuous_id)⟩
            simp only [RayCut.sample, planeContinuous, habs_cont, ↓reduceIte]
      rw [heq_ite]
      exact Measurable.ite hv_seed measurable_const (measurable_ray_addIndex_cont (hsample j) hk.neg)
    exact (hreq_lab j).prodMk ((hreq_cut j).prodMk ((hreq_shows j).prodMk hv))
  refine (hFm.comp_aemeasurable (hγ.prodMk hs)).congr ?_
  filter_upwards [hcont] with x hx
  have hγeq : γ' (γ x) = γ x := by
    funext i m
    simp [γ', planeContinuous, hx i m]
  simp [F, hγeq]

/-- Countable rational-time trace set of a reported ray. -/
private def reportRayPts (v : Ray) : Set ℂ :=
  ⋃ m : ℕ, range fun q : ℚ => (v m).η q

/-- Countable dense subset of the observed trace for a single report entry. -/
private def entryTracePts {n : ℕ} (z : Fin n → ℂ) (e : Fin n × RayCut × Bool × Ray) : Set ℂ :=
  if e.2.1 = .seed then {z e.1}
  else (fun w => w + z e.1) '' insert 0 (reportRayPts e.2.2.2)

/-- Outside window recovered purely from `rep : Reports n`. -/
def outsideFromReports {n : ℕ} (U : Window) (z : Fin n → ℂ) (rep : Reports n) : Window :=
  win (points U \ (points U ∩ closure (⋃ e ∈ rep, entryTracePts z e)))

theorem measurable_outsideFromReports {n : ℕ} (U : Window) (z : Fin n → ℂ) :
    Measurable (outsideFromReports U z) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨W, hW, rfl⟩
  have hpts : ∀ rep : Reports n,
      points (outsideFromReports U z rep) = points U \ closure (⋃ e ∈ rep, entryTracePts z e) := fun rep => by
    unfold outsideFromReports win points
    have hs : (U : Set ℂ) \ ((U : Set ℂ) ∩ closure (⋃ e ∈ rep, entryTracePts z e)) =
        (U : Set ℂ) \ closure (⋃ e ∈ rep, entryTracePts z e) := by
      ext w; simp only [mem_diff, mem_inter_iff, not_and]; tauto
    rw [hs]
    exact (U.isOpen.sdiff isClosed_closure).interior_eq
  have hpre : outsideFromReports U z ⁻¹' {A : Window | (W \ points A).Nonempty} =
      if (W \ points U).Nonempty then Set.univ
      else {rep : Reports n | ((W ∩ points U) ∩ ⋃ e ∈ rep, entryTracePts z e).Nonempty} := by
    ext rep
    simp only [mem_preimage, mem_setOf_eq, hpts]
    by_cases hWU : (W \ points U).Nonempty
    · simp only [hWU, ↓reduceIte, mem_univ, iff_true]
      obtain ⟨w, hwW, hwnU⟩ := hWU
      exact ⟨w, hwW, fun h => hwnU h.1⟩
    · simp only [hWU, ↓reduceIte, mem_setOf_eq]
      have hWsub : W ⊆ points U := fun w hw => by
        by_contra hwnU; exact hWU ⟨w, hw, hwnU⟩
      have hWopen : IsOpen (W ∩ points U) := hW.inter U.isOpen
      constructor
      · rintro ⟨w, hwW, hwn⟩
        have hwcl : w ∈ closure (⋃ e ∈ rep, entryTracePts z e) := by
          by_contra hnc; exact hwn ⟨hWsub hwW, hnc⟩
        exact (hWopen.inter_closure_nonempty_iff.1 ⟨w, ⟨hwW, hWsub hwW⟩, hwcl⟩)
      · rintro ⟨w, ⟨hwW, _⟩, hwU⟩
        exact ⟨w, hwW, fun h => h.2 (subset_closure hwU)⟩
  rw [hpre]
  split_ifs
  · exact MeasurableSet.univ
  · let O := W ∩ points U
    have hOm : MeasurableSet O := (hW.inter U.isOpen).measurableSet
    let E_set : Set (Fin n × RayCut × Bool × Ray) := {e | (O ∩ entryTracePts z e).Nonempty}
    have hE_meas : MeasurableSet E_set := by
      have heq : E_set =
          ({e : Fin n × RayCut × Bool × Ray | e.2.1 = .seed} ∩ {e | z e.1 ∈ O}) ∪
          ({e : Fin n × RayCut × Bool × Ray | e.2.1 ≠ .seed} ∩
            ({e | z e.1 ∈ O} ∪ ⋃ m : ℕ, ⋃ q : ℚ, {e | (e.2.2.2 m).η q + z e.1 ∈ O})) := by
        ext e
        simp only [E_set, entryTracePts, reportRayPts, mem_setOf_eq, mem_union, mem_inter_iff,
          mem_iUnion]
        by_cases hs : e.2.1 = .seed
        · simp only [hs, ↓reduceIte, true_and, ne_eq, not_true_eq_false, false_and, or_false]
          exact ⟨fun ⟨w, hwO, hwe⟩ => by simpa [hwe] using hwO, fun h => ⟨z e.1, h, rfl⟩⟩
        · simp only [hs, ↓reduceIte, false_and, false_or, ne_eq, not_false_eq_true, true_and]
          constructor
          · rintro ⟨w, hwO, u, hu, rfl⟩
            rcases hu with rfl | hu
            · exact Or.inl (by simpa using hwO)
            · obtain ⟨m, hm⟩ := mem_iUnion.1 hu
              obtain ⟨q, rfl⟩ := hm
              exact Or.inr ⟨m, q, hwO⟩
          · rintro (h | ⟨m, q, h⟩)
            · exact ⟨0 + z e.1, by simpa using h, 0, mem_insert _ _, rfl⟩
            · exact ⟨(e.2.2.2 m).η q + z e.1, h, (e.2.2.2 m).η q,
                mem_insert_of_mem _ (mem_iUnion.2 ⟨m, q, rfl⟩), rfl⟩
      rw [heq]
      have hlab : Measurable (fun e : Fin n × RayCut × Bool × Ray => z e.1) :=
        (measurable_from_top (f := z)).comp measurable_fst
      have hseed : MeasurableSet {e : Fin n × RayCut × Bool × Ray | e.2.1 = .seed} :=
        (measurable_fst.comp measurable_snd) measurableSet_rayCut_seed
      have hη (m : ℕ) (q : ℚ) : Measurable (fun e : Fin n × RayCut × Bool × Ray => (e.2.2.2 m).η q) := by
        have h1 : Measurable (fun a : PlaneRay => a.η q) :=
          (measurable_pi_apply (q : ℝ)).comp (measurable_fst.comp (measurable_snd.comp
            (measurable_snd.comp (comap_measurable fun a : PlaneRay =>
              (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X))))))
        exact h1.comp ((measurable_pi_apply m).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      exact (hseed.inter (hlab hOm)).union (hseed.compl.inter ((hlab hOm).union
        (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun q => ((hη m q).add hlab) hOm)))
    have hlist : {rep : Reports n | (O ∩ ⋃ e ∈ rep, entryTracePts z e).Nonempty} =
        ⋃ k : ℕ, (fun rep : Reports n => rep[k]?) ⁻¹' (Option.some '' E_set) := by
      ext rep
      simp only [mem_setOf_eq, mem_iUnion, mem_preimage, mem_image]
      constructor
      · rintro ⟨w, hwO, hwu⟩
        obtain ⟨e, he, hwe⟩ := mem_iUnion₂.1 hwu
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
        exact ⟨k, rep[k], ⟨w, hwO, hwe⟩, (List.getElem?_eq_getElem hk).symm⟩
      · rintro ⟨k, e, ⟨w, hwO, hwe⟩, hget⟩
        exact ⟨w, hwO, mem_iUnion₂.2 ⟨e, List.mem_of_getElem? hget.symm, hwe⟩⟩
    rw [hlist]
    refine MeasurableSet.iUnion fun k => (measurable_list_getElem? k) ?_
    exact MeasurableSet.image_some hE_meas

/-- For any continuous `a.η` tending to `0` at `-∞`, the finite trace of `(a.prefixTo s).map (translate z)`
is `insert z ((fun t => a.η t + z) '' Iic s)`. -/
theorem finiteTrace_prefixTo_map_of_cont {a : PlaneRay} {s : ℝ} (hcont : Continuous a.η)
    (hlim : Tendsto a.η atBot (𝓝 0)) (z : ℂ) :
    ((a.prefixTo s).map (translate z)).finiteTrace =
      insert z ((fun t => a.η t + z) '' Iic s) := by
  let f : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else pt (a.η (s + Real.log t))
  have hf_cont : ContinuousOn f unitInterval := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      rw [ContinuousWithinAt, show f 0 = pt 0 by simp [f]]
      have hlog : Tendsto (fun u : ℝ => s + Real.log u) (𝓝[>] 0) atBot :=
        Filter.Tendsto.const_add s Real.tendsto_log_nhdsGT_zero
      have hη0 : Tendsto (fun u : ℝ => pt (a.η (s + Real.log u))) (𝓝[>] 0) (𝓝 (pt 0)) :=
        (continuous_pt.tendsto 0).comp (hlim.comp hlog)
      rw [Metric.tendsto_nhdsWithin_iff] at hη0
      refine Metric.tendsto_nhdsWithin_iff.2 fun ε hε => ?_
      obtain ⟨δ, hδ, hball⟩ := hη0 ε hε
      refine ⟨δ, hδ, fun u hu hd => ?_⟩
      by_cases hu0 : u ≤ 0
      · simp [f, hu0, hε]
      · have hpos : 0 < u := lt_of_not_ge hu0
        simpa [f, hu0] using hball hpos hd
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hloc : f =ᶠ[𝓝 t] fun u => pt (a.η (s + Real.log u)) := by
        filter_upwards [(isOpen_Ioi.mem_nhds htpos)] with u hu
        simp [f, not_le.2 hu]
      refine (ContinuousAt.continuousWithinAt ?_)
      refine ContinuousAt.congr ?_ hloc.symm
      exact (continuous_pt.continuousAt).comp
        ((hcont.continuousAt).comp (continuousAt_const.add (Real.continuousAt_log htpos.ne')))
  have htr : (a.prefixTo s).trace = f '' unitInterval := N30_2Trace.trace_ofFun hf_cont
  have hmap : ((a.prefixTo s).map (translate z)).trace = translate z '' (f '' unitInterval) := by
    rw [N30_2Trace.trace_map _ (N30_2Trace.continuous_translate z), htr]
  ext w
  simp only [Curve.finiteTrace, mem_preimage, hmap, mem_image, mem_insert_iff]
  constructor
  · rintro ⟨y, ⟨t, ht, rfl⟩, hty⟩
    by_cases ht0 : t ≤ 0
    · have : translate z (pt 0) = pt w := by simpa [f, ht0] using hty
      have hzw : z = w := by
        have h1 : translate z (pt 0) = pt (0 + z) := rfl
        rw [h1, zero_add] at this
        exact OnePoint.coe_injective this
      exact Or.inl hzw.symm
    · have hpos : 0 < t := lt_of_not_ge ht0
      have : translate z (pt (a.η (s + Real.log t))) = pt w := by simpa [f, ht0] using hty
      have h1 : translate z (pt (a.η (s + Real.log t))) = pt (a.η (s + Real.log t) + z) := rfl
      rw [h1] at this
      exact Or.inr ⟨s + Real.log t, by linarith [Real.log_nonpos hpos.le ht.2],
        OnePoint.coe_injective this⟩
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · refine ⟨pt 0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [f]⟩, ?_⟩
      change pt (0 + z) = pt z; rw [zero_add]
    · let t := Real.exp (u - s)
      have ht_pos : 0 < t := Real.exp_pos _
      have ht_le : t ≤ 1 := Real.exp_le_one_iff.2 (by linarith [mem_Iic.1 hu])
      refine ⟨pt (a.η u), ⟨t, ⟨ht_pos.le, ht_le⟩, ?_⟩, rfl⟩
      simp [f, not_le.2 ht_pos, t, Real.log_exp]

/-- Consistency of a ray along an exhaustion implies monotonicity of exit times and
exact agreement of earlier coordinates with the frozen later coordinates. -/
theorem consistent_endTime_le_and_eta {V : ℕ → Window} {g : Ray}
    (hc : Ray.consistent V g) {m k : ℕ} (hmk : m ≤ k) :
    (g m).exitTime (V m) ≤ (g k).exitTime (V k) ∧
    ∀ t : ℝ, (g m).η t = (g k).η (min t ((g m).exitTime (V m))) := by
  have hstep : ∀ j : ℕ, (g j).exitTime (V j) ≤ (g (j + 1)).exitTime (V (j + 1)) ∧
      ∀ t : ℝ, (g j).η t = (g (j + 1)).η (min t ((g j).exitTime (V j))) := fun j => by
    have hstopj := (hc j).1
    have hstopj1 := (hc (j + 1)).1
    have hprev := (hc j).2
    have hηeq : ∀ t : ℝ, (g j).η t = (g (j + 1)).η (min t ((g (j + 1)).exitTime (V j))) := fun t => by
      have := congrArg (fun r : PlaneRay => r.η t) hprev
      simpa [PlaneRay.exitRay, PlaneRay.absolute] using this.symm
    -- Show `(g (j + 1)).exitTime (V j) = (g j).exitTime (V j)`
    have hteq : (g (j + 1)).exitTime (V j) = (g j).exitTime (V j) := by
      have h1 : (g j).exitTime (V j) ≤ (g (j + 1)).exitTime (V j) := by
        by_contra hlt; push_neg at hlt
        have hnot : (g j).η ((g (j + 1)).exitTime (V j)) ∈ points (V j) :=
          hstopj.2.1 _ hlt
        have hmem : (g j).η ((g (j + 1)).exitTime (V j)) = (g (j + 1)).η ((g (j + 1)).exitTime (V j)) := by
          rw [hηeq, min_self]
        -- Wait: from `hprev`, `(g (j + 1)).exitRay (V j) = g j` has `η t = (g (j + 1)).η (min t T)`
        -- so for `t = (g j).exitTime (V j)`, `hstopj.1` says `(g (j + 1)).η (min t T) ∉ points (V j)`,
        -- hence `T ≤ t` by `csInf_le`! Let's show both directions directly!
        have hmin_eq : min ((g j).exitTime (V j)) ((g (j + 1)).exitTime (V j)) = (g (j + 1)).exitTime (V j) :=
          min_eq_right hlt.le
        have := hstopj.1
        rw [hηeq, hmin_eq] at this
        exact this (by rwa [← hmem])
      have h2 : (g (j + 1)).exitTime (V j) ≤ (g j).exitTime (V j) := by
        by_contra hlt; push_neg at hlt
        have hnot : (g j).η ((g j).exitTime (V j)) ∉ points (V j) := hstopj.1
        rw [hηeq, min_eq_left hlt.le] at hnot
        have hbd : BddBelow {s | (g (j + 1)).η s ∉ points (V j)} := by
          -- If `(g (j + 1)).η s ∉ points (V j)` and `s < (g j).exitTime (V j)` then `(g j).η s ∉ points (V j)`!
          refine ⟨(g j).exitTime (V j), fun s hs => ?_⟩
          by_contra hslt; push_neg at hslt
          have hmem := hstopj.2.1 s hslt
          rw [hηeq, min_eq_left (hslt.trans hlt).le] at hmem
          exact hs hmem
        exact not_le.2 hlt (csInf_le hbd hnot)
      exact le_antisymm h2 h1
    have hη_min : ∀ t : ℝ, (g j).η t = (g (j + 1)).η (min t ((g j).exitTime (V j))) := fun t => by
      rw [hηeq t, hteq]
    have hle : (g j).exitTime (V j) ≤ (g (j + 1)).exitTime (V (j + 1)) := by
      -- Since `g (j + 1)` is stopped at `V (j + 1)`, if `t > exitTime (V (j+1))` then `(g (j+1)).η` is constant on `[exitTime (V (j+1)), ∞)`.
      -- Wait: if `exitTime (V (j+1)) < exitTime (V j)`, then at `s = exitTime (V (j+1))`,
      -- `(g j).η s = (g (j+1)).η s`, and for all `u ≥ s`, `(g (j+1)).η u = (g (j+1)).η s ∈ points (V j)` (since `s < exitTime (V j)`),
      -- contradicting `(g j).η (exitTime (V j)) ∉ points (V j)`!
      by_contra hlt; push_neg at hlt
      have hconst : ∀ u ≥ (g (j + 1)).exitTime (V (j + 1)),
          (g (j + 1)).η u = (g (j + 1)).η ((g (j + 1)).exitTime (V (j + 1))) := fun u hu => by
        have := congrArg (fun r : PlaneRay => r.η u) hstopj1.2.2
        simpa [PlaneRay.exitRay, PlaneRay.absolute, min_eq_right hu] using this.symm
      have hmem : (g j).η ((g (j + 1)).exitTime (V (j + 1))) ∈ points (V j) := hstopj.2.1 _ hlt
      rw [hη_min, min_eq_left hlt.le] at hmem
      have hnot := hstopj.1
      rw [hη_min, min_self, hconst _ hlt.le] at hnot
      exact hnot hmem
    exact ⟨hle, hη_min⟩
  induction k, hmk using Nat.le_induction with
  | base =>
    refine ⟨le_rfl, fun t => ?_⟩
    have := congrArg (fun r : PlaneRay => r.η t) (hc m).1.2.2
    simpa [PlaneRay.exitRay, PlaneRay.absolute] using this.symm
  | succ k hmk ih =>
    obtain ⟨hle1, hη1⟩ := ih
    obtain ⟨hle2, hη2⟩ := hstep k
    refine ⟨hle1.trans hle2, fun t => ?_⟩
    rw [hη1 t, hη2, min_assoc, min_eq_left hle1]

/-- For consistent continuous rays, `closure (entryTracePts z e)` agrees with
`closure (r.seen U z γ)` for every valid request entry `e` of `Request.report`. -/
theorem closure_entryTracePts_eq_seen {n : ℕ} (U : Window) (z : Fin n → ℂ)
    {γ : Fin n → Ray}
    (hcont : ∀ i m, γ i m ∈ planeCont ∧ Tendsto (γ i m).η atBot (𝓝 0))
    (hcons : ∀ i, Ray.consistent (exhauster (around U (z i))) (γ i))
    (r : Request n) (hval : r.atCut.valid (around U (z r.label)) (γ r.label))
    (b : Bool) (j : ℤ) :
    let v := if r.atCut = .seed then default else Ray.addIndex (r.atCut.sample (γ r.label)) (-j)
    closure (entryTracePts z (r.label, r.atCut, b, v)) = closure (r.seen U z γ) := by
  dsimp only
  set i := r.label
  set V := exhauster (around U (z i))
  cases hc : r.atCut with
  | seed =>
    simp [entryTracePts, Request.seen, RayCut.pointsSeen]
  | cut s =>
    have hlive : Ray.live (around U (z i)) (γ i) s := by simpa [hc, RayCut.valid] using hval
    set m₀ := sInf {m | s ≤ Ray.endTime (around U (z i)) (γ i) m}
    have hm₀ : s ≤ (γ i m₀).exitTime (V m₀) := Nat.sInf_mem hlive
    have hη_add : ∀ m q, (Ray.addIndex (RayCut.sample (γ i) (.cut s)) (-j) m).η q =
        (γ i m).η (min s q) := fun m q => rfl
    have hseen : r.seen U z γ = insert (z i) ((fun t => (γ i m₀).η t + z i) '' Iic s) := by
      change (Ray.front U (z i) (γ i) s).finiteTrace = _
      unfold Ray.front Ray.atClock
      have hcont_at : Continuous ((γ i m₀).absolute s).η :=
        (hcont i m₀).1.1.2.comp (continuous_const.min continuous_id)
      have hlim_at : Tendsto ((γ i m₀).absolute s).η atBot (𝓝 0) := by
        refine (hcont i m₀).2.comp ?_
        rw [tendsto_atBot]
        intro a
        refine ⟨min s a, fun t ht => min_le_of_right_le (ht.trans (min_le_right _ _))⟩
      rw [finiteTrace_prefixTo_map_of_cont hcont_at hlim_at (z i)]
      congr 1
      ext w
      simp only [mem_image, mem_Iic, PlaneRay.absolute, Function.comp_apply]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ht, by rw [min_eq_right ht]⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ht, by rw [min_eq_right ht]⟩
    have hentry : entryTracePts z (i, .cut s, b, Ray.addIndex (RayCut.sample (γ i) (.cut s)) (-j)) =
        insert (z i) ((fun w => w + z i) '' ⋃ m : ℕ, range fun q : ℚ => (γ i m).η (min s (q : ℝ))) := by
      simp only [entryTracePts, reduceCtorEq, ↓reduceIte, image_insert_eq, zero_add, reportRayPts,
        hη_add]
    rw [show (if RayCut.cut s = .seed then default else _) =
        Ray.addIndex (RayCut.sample (γ i) (.cut s)) (-j) by simp, hentry, hseen]
    apply le_antisymm
    · refine closure_minimal ?_ isClosed_closure
      rintro w (rfl | ⟨u, hu, rfl⟩)
      · exact subset_closure (mem_insert _ _)
      · obtain ⟨m, hm⟩ := mem_iUnion.1 hu
        obtain ⟨q, rfl⟩ := hm
        refine subset_closure (mem_insert_of_mem _ ?_)
        rcases le_total m m₀ with hle | hle
        · obtain ⟨_, hηeq⟩ := consistent_endTime_le_and_eta (hcons i) hle
          rw [hηeq]
          exact ⟨min (min s q) ((γ i m).exitTime (V m)),
            (min_le_left _ _).trans (min_le_left _ _), rfl⟩
        · obtain ⟨_, hηeq⟩ := consistent_endTime_le_and_eta (hcons i) hle
          have hmin : min s (q : ℝ) ≤ (γ i m₀).exitTime (V m₀) := (min_le_left _ _).trans hm₀
          have he : (γ i m).η (min s (q : ℝ)) = (γ i m₀).η (min s (q : ℝ)) := by
            rw [hηeq, min_eq_left hmin]
          rw [he]
          exact ⟨min s (q : ℝ), min_le_left _ _, rfl⟩
    · refine closure_minimal ?_ isClosed_closure
      rintro w (rfl | ⟨t, ht, rfl⟩)
      · exact subset_closure (mem_insert _ _)
      · have hlim_seq : ∃ q : ℕ → ℚ, Tendsto (fun k => (q k : ℝ)) atTop (𝓝 t) := by
          obtain ⟨q, hq⟩ := exists_seq_tendsto_of_mem_closure (Rat.denseRange_cast t)
          choose r hr using fun k => hq.1 k
          exact ⟨r, by simpa [hr] using hq.2⟩
        obtain ⟨q, hq⟩ := hlim_seq
        have hmin_t : Tendsto (fun k => min s (q k : ℝ)) atTop (𝓝 t) := by
          simpa [min_eq_right (mem_Iic.1 ht)] using tendsto_const_nhds.min hq
        have hval_t : Tendsto (fun k => (γ i m₀).η (min s (q k : ℝ)) + z i) atTop (𝓝 ((γ i m₀).η t + z i)) :=
          (((hcont i m₀).1.1.2.tendsto t).comp hmin_t).add tendsto_const_nhds
        exact mem_closure_of_tendsto hval_t (Eventually.of_forall fun k =>
          mem_insert_of_mem _ ⟨_, mem_iUnion.2 ⟨m₀, ⟨q k, rfl⟩⟩, rfl⟩)
  | full =>
    have hη_add : ∀ m q, (Ray.addIndex (RayCut.sample (γ i) .full) (-j) m).η q =
        (γ i m).η q := fun m q => rfl
    have hseen : r.seen U z γ = ⋃ m : ℕ, insert (z i) ((fun t => (γ i m).η t + z i) '' Iic ((γ i m).exitTime (V m))) := by
      change Ray.rangeAt U (z i) (γ i) = _
      unfold Ray.rangeAt Ray.geometry Ray.code PlaneRay.exitPath
      refine iUnion_congr fun m => ?_
      exact finiteTrace_prefixTo_map_of_cont (hcont i m).1.1.2 (hcont i m).2 (z i)
    have hentry : entryTracePts z (i, .full, b, Ray.addIndex (RayCut.sample (γ i) .full) (-j)) =
        insert (z i) ((fun w => w + z i) '' ⋃ m : ℕ, range fun q : ℚ => (γ i m).η (q : ℝ)) := by
      simp only [entryTracePts, reduceCtorEq, ↓reduceIte, image_insert_eq, zero_add, reportRayPts,
        hη_add]
    rw [show (if RayCut.full = .seed then default else _) =
        Ray.addIndex (RayCut.sample (γ i) .full) (-j) by simp, hentry, hseen]
    apply le_antisymm
    · refine closure_minimal ?_ isClosed_closure
      rintro w (rfl | ⟨u, hu, rfl⟩)
      · exact subset_closure (mem_iUnion.2 ⟨0, mem_insert _ _⟩)
      · obtain ⟨m, hm⟩ := mem_iUnion.1 hu
        obtain ⟨q, rfl⟩ := hm
        have hstop := (hcons i m).1.2.2
        have hηq : (γ i m).η (q : ℝ) = (γ i m).η (min (q : ℝ) ((γ i m).exitTime (V m))) := by
          have := congrArg (fun r : PlaneRay => r.η (q : ℝ)) hstop
          simpa [PlaneRay.exitRay, PlaneRay.absolute] using this.symm
        rw [hηq]
        exact subset_closure (mem_iUnion.2 ⟨m, mem_insert_of_mem _
          ⟨min (q : ℝ) ((γ i m).exitTime (V m)), min_le_right _ _, rfl⟩⟩)
    · refine closure_minimal ?_ isClosed_closure
      intro w hw
      obtain ⟨m, hm⟩ := mem_iUnion.1 hw
      rcases hm with rfl | ⟨t, _, rfl⟩
      · exact subset_closure (mem_insert _ _)
      · obtain ⟨q, hq⟩ := exists_seq_tendsto_of_mem_closure (Rat.denseRange_cast t)
        choose r hr using fun k => hq.1 k
        have hqt : Tendsto (fun k => (r k : ℝ)) atTop (𝓝 t) := by simpa [hr] using hq.2
        have hval_t : Tendsto (fun k => (γ i m).η (r k : ℝ) + z i) atTop (𝓝 ((γ i m).η t + z i)) :=
          (((hcont i m).1.1.2.tendsto t).comp hqt).add tendsto_const_nhds
        exact mem_closure_of_tendsto hval_t (Eventually.of_forall fun k =>
          mem_insert_of_mem _ ⟨_, mem_iUnion.2 ⟨m, ⟨r k, rfl⟩⟩, rfl⟩)

/-- `outsideFromReports` agrees identically with `Schedule.outside` on continuous consistent rays
and valid schedules. -/
theorem outsideFromReports_eq_schedule_outside {n l : ℕ} (U : Window) (z : Fin n → ℂ)
    {γ : Fin n → Ray} {s : Schedule n l} (d : Disclosure)
    (hcont : ∀ i m, γ i m ∈ planeCont ∧ Tendsto (γ i m).η atBot (𝓝 0))
    (hcons : ∀ i, Ray.consistent (exhauster (around U (z i))) (γ i))
    (hval : ∀ j : Fin l, (s j).atCut.valid (around U (z (s j).label)) (γ (s j).label)) :
    outsideFromReports U z (Schedule.record U z γ s d) = Schedule.outside U z γ s := by
  unfold outsideFromReports Schedule.outside Schedule.union
  congr 1; congr 1; congr 1
  have hcl : closure (⋃ e ∈ Schedule.record U z γ s d, entryTracePts z e) =
      closure (⋃ j : Fin l, (s j).seen U z γ) := by
    have h1 : (⋃ e ∈ Schedule.record U z γ s d, entryTracePts z e) =
        ⋃ j : Fin l, entryTracePts z (let ref := Request.origin U z γ (List.ofFn s)
          let r := s j
          let k := if r.shows d then ref else r.index U z γ
          let v := if r.atCut = .seed then default else Ray.addIndex (r.atCut.sample (γ r.label)) (-k)
          (r.label, r.atCut, r.shows d, v)) := by
      ext w
      simp only [Schedule.record, Request.report, List.mem_map, List.mem_ofFn, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, hw⟩; exact ⟨j, hw⟩
      · rintro ⟨j, hw⟩; exact ⟨_, ⟨s j, ⟨j, rfl⟩, rfl⟩, hw⟩
    rw [h1]
    have hfin1 : closure (⋃ j : Fin l, entryTracePts z _) = ⋃ j : Fin l, closure (entryTracePts z _) :=
      closure_iUnion_of_finite
    have hfin2 : closure (⋃ j : Fin l, (s j).seen U z γ) = ⋃ j : Fin l, closure ((s j).seen U z γ) :=
      closure_iUnion_of_finite
    rw [hfin1, hfin2]
    refine iUnion_congr fun j => ?_
    exact closure_entryTracePts_eq_seen U z hcont hcons (s j) (hval j) _ _
  rw [hcl]

/-- The outside window `A = Schedule.outside` is measurably recovered from `Z_d = Schedule.record ... d`
for every disclosure `d`. -/
theorem recovers_outside_of_record {Ω : Type} [MeasurableSpace Ω] {n l : ℕ}
    {U : Window} {z : Fin n → ℂ} {P : Measure Ω} {γ : Ω → Fin n → Ray} {s : Ω → Schedule n l}
    (hcont : ∀ᵐ x ∂P, ∀ i m, γ x i m ∈ planeCont ∧ Tendsto (γ x i m).η atBot (𝓝 0))
    (hcons : ∀ᵐ x ∂P, ∀ i, Ray.consistent (exhauster (around U (z i))) (γ x i))
    (hval : ∀ j : Fin l, ∀ᵐ x ∂P, (s x j).atCut.valid (around U (z (s x j).label)) (γ x (s x j).label))
    (d : Disclosure) :
    Recovers P (fun x => Schedule.record U z (γ x) (s x) d)
      (fun x => Schedule.outside U z (γ x) (s x)) := by
  refine ⟨outsideFromReports U z, measurable_outsideFromReports U z, ?_⟩
  filter_upwards [hcont, hcons, ae_all_iff.2 hval] with x hc hco hv
  exact outsideFromReports_eq_schedule_outside U z d hc hco hv

/-- For any `d : Disclosure`, `Schedule.record ... d` is recovered from `Schedule.record ... .all`
under `Schedule.adapted ... .all`. -/
theorem recovers_disclosure_of_all {Ω : Type} [MeasurableSpace Ω] {n l : ℕ}
    {U : Window} {z : Fin n → ℂ} {P : Measure Ω} {γ : Ω → Fin n → Ray} {s : Ω → Schedule n l}
    (had : Schedule.adapted U z P γ s .all)
    (hcont : ∀ᵐ x ∂P, ∀ i m, γ x i m ∈ planeCont)
    (hstop : ∀ᵐ x ∂P, ∀ i, (γ x i 0).stoppedAt (exhauster (around U (z i)) 0)) (d : Disclosure) :
    Recovers P (fun x => Schedule.record U z (γ x) (s x) .all)
      (fun x => Schedule.record U z (γ x) (s x) d) := by
  -- First recover `(s x j).showMark` from `Z_all x` for each `j : Fin l` using `had.2 j`.
  have htake : ∀ (j : Fin l) (x : Ω),
      Request.report U z (γ x) ((List.ofFn (s x)).take j.val ++ [⟨(s x j).label, (s x j).atCut, true⟩]) .all =
        (Schedule.record U z (γ x) (s x) .all).take (j.val + 1) := fun j x => by
    unfold Schedule.record Request.report
    rw [List.take_map]
    have htake_eq : (List.ofFn (s x)).take (j.val + 1) =
        (List.ofFn (s x)).take j.val ++ [s x j] := by
      rw [List.take_succ_eq_append_getElem (by simp [j.isLt])]; simp
    -- Compare the origins entrywise!
    set L₁ := (List.ofFn (s x)).take j.val ++ [⟨(s x j).label, (s x j).atCut, true⟩]
    rw [htake_eq]
    have hlen : L₁.length = j.val + 1 := by simp [L₁, Nat.min_eq_left (Nat.le_of_lt j.isLt)]
    have hlen2 : ((List.ofFn (s x)).take j.val ++ [s x j]).length = j.val + 1 := by
      simp [Nat.min_eq_left (Nat.le_of_lt j.isLt)]
    apply List.ext_getElem (by simp [L₁, Nat.min_eq_left (Nat.le_of_lt j.isLt)])
    intro k hk1 hk2
    simp only [List.getElem_map]
    -- Compare entry `k` of `L₁` and `L₂`!
    have hreq : (L₁[k]'(by simpa using hk1)).label = (((List.ofFn (s x)).take j.val ++ [s x j])[k]'(by simpa using hk2)).label ∧
        (L₁[k]'(by simpa using hk1)).atCut = (((List.ofFn (s x)).take j.val ++ [s x j])[k]'(by simpa using hk2)).atCut := by
      by_cases hkj : k < j.val
      · simp [L₁, List.getElem_append_left, hkj, Nat.min_eq_left (Nat.le_of_lt j.isLt)]
      · have hkeq : k = j.val := by
          have : k < j.val + 1 := by simpa [hlen] using hk1
          omega
        subst hkeq
        simp [L₁, List.getElem_append_right, Nat.min_eq_left (Nat.le_of_lt j.isLt)]
    have hshows : ∀ r : Request n, r.shows .all = true := fun _ => rfl
    simp only [hshows, ↓reduceIte, hreq.1, hreq.2]
    congr 1; congr 1; congr 1
    by_cases hseed : (((List.ofFn (s x)).take j.val ++ [s x j])[k]'(by simpa using hk2)).atCut = .seed
    · simp [hseed]
    · simp only [hseed, ↓reduceIte]
      -- Since entry `k` is non-seed, both `L₁` and `List.ofFn (s x)` have the SAME first non-seed request!
      have horig : Request.origin U z (γ x) L₁ = Request.origin U z (γ x) (List.ofFn (s x)) := by
        unfold Request.origin
        by_cases hU : U = ⊤
        · simp only [hU, ↓reduceIte]
          have hsplit : List.ofFn (s x) = ((List.ofFn (s x)).take j.val ++ [s x j]) ++
              (List.ofFn (s x)).drop (j.val + 1) := by
            rw [← htake_eq, List.take_append_drop]
          rw [hsplit, List.find?_append]
          -- Show `find?` on `L₁` and on `(take j ++ [s x j])` both return `some` with the same `label` and `atCut`!
          cases hf1 : ((List.ofFn (s x)).take j.val).find? (fun r => r.atCut != .seed) with
          | some r0 =>
            rw [List.find?_append, hf1, List.find?_append, hf1]; rfl
          | none =>
            rw [List.find?_append, hf1, List.find?_append, hf1]
            have hkj : k = j.val := by
              by_contra hne
              have hklt : k < j.val := by
                have : k < j.val + 1 := by simpa [hlen2] using hk2
                omega
              have hmem : ((List.ofFn (s x)).take j.val)[k]'(by simp [Nat.min_eq_left (Nat.le_of_lt j.isLt), hklt]) ∈
                  (List.ofFn (s x)).take j.val := List.getElem_mem _
              have hnot := List.find?_eq_none.1 hf1 _ hmem
              have hget : (((List.ofFn (s x)).take j.val ++ [s x j])[k]'(by simpa using hk2)) =
                  ((List.ofFn (s x)).take j.val)[k]'(by simp [Nat.min_eq_left (Nat.le_of_lt j.isLt), hklt]) := by
                rw [List.getElem_append_left]
              rw [hget] at hseed
              simp [hseed] at hnot
            subst hkj
            have hsj_ne : (s x j).atCut ≠ .seed := by
              simpa [List.getElem_append_right, Nat.min_eq_left (Nat.le_of_lt j.isLt)] using hseed
            simp [hsj_ne, Request.index]
        · simp [hU]
      rw [horig]
  -- Now extract measurable `mark_j : Reports n → Bool` for each `j : Fin l`
  choose mark hmark_m hmark_ae using fun j : Fin l => (had.2 j).2.2.1
  have htake_m : ∀ k : ℕ, Measurable (fun rep : Reports n => rep.take k) := fun k => by
    rw [show (inferInstance : MeasurableSpace (Reports n)) =
        MeasurableSpace.comap (fun l : Reports n => fun j : ℕ => l[j]?) inferInstance from rfl]
    refine measurable_comap_iff.2 (measurable_pi_iff.2 fun i => ?_)
    by_cases hik : i < k
    · have he : (fun rep : Reports n => (rep.take k)[i]?) = fun rep => rep[i]? := by
        funext rep; exact List.getElem?_take_of_lt hik
      rw [he]; exact measurable_list_getElem? i
    · have he : (fun rep : Reports n => (rep.take k)[i]?) = fun _ => none := by
        funext rep; rw [List.getElem?_eq_none]; simp; omega
      rw [he]; exact measurable_const
  let showFn (j : Fin l) (rep : Reports n) : Bool :=
    match d with
    | .all => true
    | .geometric => false
    | .selected => mark j (rep.take (j.val + 1))
  have hshowFn_m (j : Fin l) : Measurable (showFn j) := by
    cases d with
    | all => exact measurable_const
    | geometric => exact measurable_const
    | selected => exact (hmark_m j).comp (htake_m (j.val + 1))
  -- Build the re-indexing function for a single entry when `showFn j rep = false`.
  -- For `.cut t`, evaluating at `t` directly equals `baseTime` because `γ 0` is stopped at `V 0`!
  let baseOfEntry (e : Fin n × RayCut × Bool × Ray) : ℝ :=
    if e.2.1 = .full then
      (planeContinuous (e.2.2.2 0)).exitTime (exhauster (around U (z e.1)) 0)
    else cutTimeOrZero e.2.1
  have hbaseOfEntry_m : Measurable baseOfEntry := by
    have hlab : Measurable (fun e : Fin n × RayCut × Bool × Ray => e.1) := measurable_fst
    have hcut : Measurable (fun e : Fin n × RayCut × Bool × Ray => e.2.1) := measurable_fst.comp measurable_snd
    have he0 : Measurable (fun e : Fin n × RayCut × Bool × Ray =>
        (planeContinuous (e.2.2.2 0)).exitTime (exhauster (around U (z e.1)) 0)) := by
      refine Measurable.eval_fin hlab fun i => ?_
      exact (measurable_exitTime_version (exhauster (around U (z i)) 0)).comp
        ((measurable_pi_apply 0).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    exact Measurable.ite (hcut measurableSet_rayCut_full) he0 (measurable_cutTimeOrZero.comp hcut)
  let idxOfEntry (e : Fin n × RayCut × Bool × Ray) : ℤ :=
    turnIndex ((planeContinuous (e.2.2.2 0)).U (baseOfEntry e))
  have hidxOfEntry_m : Measurable idxOfEntry := by
    have h0 : Measurable (fun e : Fin n × RayCut × Bool × Ray => planeContinuous (e.2.2.2 0)) :=
      measurable_planeContinuous.comp ((measurable_pi_apply 0).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    exact measurable_turnIndex.comp (measurable_planeEval h0 (fun _ => planeContinuous_cont _) hbaseOfEntry_m).1
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨id, measurable_id, Eventually.of_forall fun x => ?_⟩
    cases l with
    | zero => simp [Schedule.record, Request.report]
    | succ l => exact Fin.elim0 (s x ⟨0, Nat.succ_pos _⟩).label
  · haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
    let dflt : Fin n × RayCut × Bool × Ray := (Classical.arbitrary (Fin n), .seed, false, default)
    let convert (rep : Reports n) : Reports n :=
      List.ofFn fun j : Fin l =>
        match rep[j.val]? with
        | none => dflt
        | some e =>
          let sh := showFn j rep
          let v := if e.2.1 = .seed then default
            else if sh then e.2.2.2
            else Ray.addIndex (fun m => planeContinuous (e.2.2.2 m)) (-idxOfEntry e)
          (e.1, e.2.1, sh, v)
    have hconvert_m : Measurable convert := by
      refine measurable_list_ofFn fun j => ?_
      let step (p : Reports n × Option (Fin n × RayCut × Bool × Ray)) : Fin n × RayCut × Bool × Ray :=
        match p.2 with
        | none => dflt
        | some e =>
          let sh := showFn j p.1
          let v := if e.2.1 = .seed then default
            else if sh then e.2.2.2
            else Ray.addIndex (fun m => planeContinuous (e.2.2.2 m)) (-idxOfEntry e)
          (e.1, e.2.1, sh, v)
      have hstep_m : Measurable step := by
        have hnone : MeasurableSet {p : Reports n × Option (Fin n × RayCut × Bool × Ray) | p.2 = none} :=
          measurable_snd (measurableSet_singleton none)
        let getE : Reports n × Option (Fin n × RayCut × Bool × Ray) → Fin n × RayCut × Bool × Ray :=
          fun p => p.2.getD dflt
        have hgetE_m : Measurable getE := by
          have hopt : Measurable (fun o : Option (Fin n × RayCut × Bool × Ray) => o.getD dflt) := by
            intro s hs
            have heq : (fun o : Option _ => o.getD dflt) ⁻¹' s =
                (if dflt ∈ s then {none} else ∅) ∪ (Option.some '' s) := by
              ext o; cases o <;> simp
            rw [heq]
            refine MeasurableSet.union ?_ (MeasurableSet.image_some hs)
            split_ifs
            · exact measurableSet_singleton none
            · exact MeasurableSet.empty
          exact hopt.comp measurable_snd
        have hsh_m : Measurable (fun p : Reports n × Option _ => showFn j p.1) :=
          (hshowFn_m j).comp measurable_fst
        have hseed : MeasurableSet {p : Reports n × Option _ | (getE p).2.1 = .seed} :=
          ((measurable_fst.comp measurable_snd).comp hgetE_m) measurableSet_rayCut_seed
        have hv_ray : Measurable (fun p : Reports n × Option _ => (getE p).2.2.2) :=
          (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp hgetE_m
        have hv_m : Measurable (fun p : Reports n × Option _ =>
            if (getE p).2.1 = .seed then (default : Ray)
            else if showFn j p.1 then (getE p).2.2.2
            else Ray.addIndex (fun m => planeContinuous ((getE p).2.2.2 m)) (-idxOfEntry (getE p))) :=
          Measurable.ite hseed measurable_const
            (Measurable.ite (hsh_m (measurableSet_singleton true)) hv_ray
              (measurable_ray_addIndex_cont hv_ray (hidxOfEntry_m.comp hgetE_m).neg))
        have heq : step = fun p =>
            if p.2 = none then dflt
            else ((getE p).1, (getE p).2.1, showFn j p.1,
              if (getE p).2.1 = .seed then default
              else if showFn j p.1 then (getE p).2.2.2
              else Ray.addIndex (fun m => planeContinuous ((getE p).2.2.2 m)) (-idxOfEntry (getE p))) := by
          funext ⟨rep, o⟩; cases o <;> simp [step, getE]
        rw [heq]
        exact Measurable.ite hnone measurable_const
          ((measurable_fst.comp hgetE_m).prodMk
            (((measurable_fst.comp measurable_snd).comp hgetE_m).prodMk (hsh_m.prodMk hv_m)))
      exact hstep_m.comp (measurable_id.prodMk (measurable_list_getElem? j.val))
    refine ⟨convert, hconvert_m, ?_⟩
    filter_upwards [hcont, hstop, ae_all_iff.2 hmark_ae] with x hcx hstx hmx
    unfold convert Schedule.record Request.report
    rw [List.map_ofFn]
    congr 1; funext j
    have hget : (Request.report U z (γ x) (List.ofFn (s x)) .all)[j.val]? =
        some ((s x j).label, (s x j).atCut, true,
          if (s x j).atCut = .seed then default
          else Ray.addIndex ((s x j).atCut.sample (γ x (s x j).label))
            (-Request.origin U z (γ x) (List.ofFn (s x)))) := by
      unfold Request.report
      rw [List.map_ofFn, List.getElem?_ofFn]
      simp [j.isLt, Request.shows]
    rw [hget]
    have hsh_eq : showFn j (Request.report U z (γ x) (List.ofFn (s x)) .all) = (s x j).shows d := by
      cases d with
      | all => rfl
      | geometric => rfl
      | selected =>
        dsimp only [showFn, Request.shows]
        rw [← htake j x]
        exact hmx j
    rw [hsh_eq]
    by_cases hseed : (s x j).atCut = .seed
    · simp [hseed]
    · simp only [hseed, ↓reduceIte]
      by_cases hsh : (s x j).shows d = true
      · simp [hsh]
      · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
        congr 1
        set sample := (s x j).atCut.sample (γ x (s x j).label)
        set ref := Request.origin U z (γ x) (List.ofFn (s x))
        have hsample_cont : ∀ m, sample m ∈ planeCont := fun m => by
          cases hc : (s x j).atCut with
          | seed => exact absurd hc hseed
          | full => exact hcx _ m
          | cut t =>
            have h0 := hcx (s x j).label m
            exact ⟨⟨h0.1.1.comp (continuous_const.min continuous_id),
              h0.1.2.comp (continuous_const.min continuous_id)⟩,
              h0.2.comp (continuous_const.min continuous_id)⟩
        have hadd_cont : ∀ m, (Ray.addIndex sample (-ref) m) ∈ planeCont := fun m =>
          liftRay_cont (hsample_cont m) (-ref)
        have hpc : (fun m => planeContinuous (Ray.addIndex sample (-ref) m)) =
            Ray.addIndex sample (-ref) := by
          funext m; simp [planeContinuous, hadd_cont m]
        rw [hpc]
        have hU_eq : (Ray.addIndex sample (-ref) 0).U
              (baseOfEntry ((s x j).label, (s x j).atCut, true, Ray.addIndex sample (-ref))) =
            (γ x (s x j).label 0).U
              ((s x j).atCut.baseTime (around U (z (s x j).label)) (γ x (s x j).label)) +
              ((-ref : ℤ) : ℝ) * fullTurn := by
          dsimp only [baseOfEntry]
          rw [show planeContinuous (Ray.addIndex sample (-ref) 0) = Ray.addIndex sample (-ref) 0 by
            simp [planeContinuous, hadd_cont 0]]
          cases hc : (s x j).atCut with
          | seed => exact absurd hc hseed
          | full =>
            simp only [↓reduceIte, RayCut.baseTime, Ray.endTime, sample, RayCut.sample]
            rfl
          | cut t =>
            simp only [reduceCtorEq, ↓reduceIte, cutTimeOrZero, RayCut.baseTime, Ray.endTime,
              sample, RayCut.sample, Ray.addIndex, PlaneRay.addIndex, PlaneRay.absolute, min_self]
            have hstop0 := congrArg (fun r : PlaneRay => r.U t) (hstx (s x j).label).2.2
            simp only [PlaneRay.exitRay, PlaneRay.absolute] at hstop0
            rw [← hstop0]
        have hidx_eq : idxOfEntry ((s x j).label, (s x j).atCut, true, Ray.addIndex sample (-ref)) =
            (s x j).index U z (γ x) - ref := by
          unfold idxOfEntry
          rw [show planeContinuous (Ray.addIndex sample (-ref) 0) = Ray.addIndex sample (-ref) 0 by
            simp [planeContinuous, hadd_cont 0], hU_eq]
          -- `turnIndex (u + (-ref) * fullTurn) = turnIndex u - ref`!
          have h1 : turnIndex ((γ x (s x j).label 0).U
              ((s x j).atCut.baseTime (around U (z (s x j).label)) (γ x (s x j).label)) +
              ((-ref : ℤ) : ℝ) * fullTurn) =
              turnIndex ((γ x (s x j).label 0).U
                ((s x j).atCut.baseTime (around U (z (s x j).label)) (γ x (s x j).label))) + (-ref) := by
            unfold turnIndex fullTurn
            have hpi : (2 * π : ℝ) ≠ 0 := by positivity
            rw [add_div, mul_div_cancel_right₀ _ hpi, Int.floor_add_intCast]
          rw [h1, ← turnIndex_eq]
          change (s x j).index U z (γ x) + -ref = _
          ring
        rw [hidx_eq]
        funext m
        unfold Ray.addIndex PlaneRay.addIndex
        congr 1; funext t
        push_cast; ring

end IGBlueprint.Lib.N25_1

