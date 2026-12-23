import IGBlueprint.Lib.N29_8FinWin
import IGBlueprint.Lib.N27_3K1Sched

/-!
# Node 29.8: the survey of the first ray and of the past of the second ray

`two t`: the schedule which discloses the first ray and cuts the second one at the time `t`.
`Smp.rec_two`: its record in terms of the canonical rays. `Smp.adapted_two`: it is adapted.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath rayDecode_good measurable_rayDecode rayDecode_rayCode)
open IGBlueprint.Lib.N30_2Rec (Entry entry measurable_entry measurable_ofFn entry_ofFn)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 2 → Ray} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ}

/-- The turn of a ray at its first exit. -/
def i0 (e : PlaneRay) : ℤ := e.index (e.exitTime (exhauster ⊤ 0))

/-- The full first ray in the record. -/
def fst0 (e : PlaneRay) : Ray := (e.addIndex (-(i0 e))).sequence

/-- The cut second ray in the record. -/
def snd0 (a b : PlaneRay) (s : ℝ) : Ray := fun n => ((b.addIndex (-(i0 a))).sequence n).absolute s

/-- The schedule. -/
def two (t : ℝ) : Schedule 2 2 := ![⟨0, .full, true⟩, ⟨1, .cut t, true⟩]

theorem ofFn_two (t : ℝ) : List.ofFn (two t) = [⟨0, .full, true⟩, ⟨1, .cut t, true⟩] := rfl

theorem org_full (g : Fin 2 → Ray) (b : Bool) (l : RequestList 2) :
    Request.origin ⊤ (fun _ => 0) g (⟨0, .full, b⟩ :: l) = (g 0 0).index (Ray.endTime ⊤ (g 0) 0) := by
  have h1 : ((⟨0, .full, b⟩ : Request 2) :: l).find? (fun r => r.atCut != .seed) = some ⟨0, .full, b⟩ :=
    List.find?_cons_of_pos (by simp)
  unfold Request.origin
  rw [ite_eq_left rfl, h1]
  show ((g 0 0).index (Ray.endTime (around ⊤ 0) (g 0) 0)) = _
  rw [N25_1Fin.around_top rfl]

theorem org_seq {a : PlaneRay} (ha : Nice a) (i : ℤ) {g : Ray} (hg : g = (a.addIndex i).sequence) :
    (g 0).index (Ray.endTime ⊤ g 0) = i0 a + i := by
  subst hg
  rw [ha.endTime i 0]
  have h1 : ((a.addIndex i).sequence 0).index (a.exitTime (exhauster ⊤ 0)) =
      (a.addIndex i).index (a.exitTime (exhauster ⊤ 0)) := by
    show N22_1Fin.turn _ = N22_1Fin.turn _
    exact congrArg (fun s => N22_1Fin.turn ((a.addIndex i).U s)) (min_self _)
  rw [h1, N26_1Fin.index_addIndex]
  rfl

theorem rep_full {a : PlaneRay} (ha : Nice a) (i : ℤ) (g : Fin 2 → Ray) (hg : g 0 = (a.addIndex i).sequence) (b : Bool) :
    Request.report ⊤ (fun _ => 0) g [⟨0, .full, b⟩] .all = [(0, .full, true, fst0 a)] := by
  unfold Request.report
  simp only [org_full, org_seq ha i hg, List.map_cons, List.map_nil]
  refine congrArg (fun r : Ray => [((0 : Fin 2), RayCut.full, true, r)]) ?_
  show Ray.addIndex (g 0) (-(i0 a + i)) = _
  rw [hg, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
  unfold fst0
  congr 2; ring

theorem rep_two {a b : PlaneRay} (ha : Nice a) (i i' : ℤ) (g : Fin 2 → Ray) (hg : g 0 = (a.addIndex i).sequence)
    (hg' : g 1 = (b.addIndex i').sequence) (c c' : Bool) (s : ℝ) :
    Request.report ⊤ (fun _ => 0) g [⟨0, .full, c⟩, ⟨1, .cut s, c'⟩] .all =
      [(0, .full, true, fst0 a), (1, .cut s, true, snd0 a (b.addIndex (i' - i)) s)] := by
  unfold Request.report
  simp only [org_full, org_seq ha i hg, List.map_cons, List.map_nil]
  have e1 : Ray.addIndex (g 0) (-(i0 a + i)) = fst0 a := by
    rw [hg, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
    unfold fst0
    congr 2; ring
  have e2 : Ray.addIndex (fun n => (g 1 n).absolute s) (-(i0 a + i)) = snd0 a (b.addIndex (i' - i)) s := by
    funext n
    show ((g 1 n).addIndex (-(i0 a + i))).absolute s = _
    have h1 : (g 1 n).addIndex (-(i0 a + i)) = Ray.addIndex (g 1) (-(i0 a + i)) n := rfl
    rw [h1, hg', PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
    unfold snd0
    rw [PlaneTurn.addIndex_addIndex]
    congr 3; ring
  refine congrArg₂ (fun r r' : Ray => [((0 : Fin 2), RayCut.full, true, r), (1, RayCut.cut s, true, r')]) e1 e2

/-- The records of the sample. -/
theorem Smp.rec_two (S : Smp P p θ h γ e j) : ∀ᵐ x ∂P,
    (∀ b, Request.report ⊤ (fun _ => 0) (γ x) [⟨0, .full, b⟩] .all = [(0, .full, true, fst0 (e x 0))]) ∧
    ∀ c c' s, Request.report ⊤ (fun _ => 0) (γ x) [⟨0, .full, c⟩, ⟨1, .cut s, c'⟩] .all =
      [(0, .full, true, fst0 (e x 0)), (1, .cut s, true, snd0 (e x 0) (nu e j x) s)] := by
  filter_upwards [S.nice, S.seq] with x h1 h2
  exact ⟨rep_full (h1 0).1 _ _ (h2 0), rep_two (h1 0).1 _ _ _ (h2 0) (h2 1)⟩

theorem aem_i0 {μ : Measure PlaneRay} (hg : ∀ᵐ e ∂μ, e ∈ N22_1Fin.Good) : AEMeasurable i0 μ :=
  N22_1Fin.measurable_turn.comp_aemeasurable (N22_1Fin.aemeasurable_U_at hg (N22_1Fin.aemeasurable_exitTime hg _))

theorem aem_add {a : Ω → PlaneRay} {i : Ω → ℤ} (ha : AEMeasurable a P) (hi : AEMeasurable i P) :
    AEMeasurable (fun x => (a x).addIndex (i x)) P := N22_1Fin.measurable_addIndexP.comp_aemeasurable (hi.prodMk ha)

theorem aem_seqs {a : Ω → PlaneRay} (ha : AEMeasurable a P) (hg : ∀ᵐ x ∂P, a x ∈ N22_1Fin.Good) :
    AEMeasurable (fun x => (a x).sequence) P :=
  (N29_2Seq.aemeasurable_sequence ((ae_map_iff ha N22_1Fin.measurableSet_good).2 hg)).comp_aemeasurable ha

theorem Smp.gd (S : Smp P p θ h γ e j) : ∀ᵐ x ∂P, ∀ k, e x k ∈ N22_1Fin.Good :=
  S.nice.mono fun _ h k => nice_good (h k).1

theorem Smp.aem_i0 (S : Smp P p θ h γ e j) : AEMeasurable (fun x => i0 (e x 0)) P :=
  (N29_8Fin.aem_i0 ((ae_map_iff (S.meas_e 0) N22_1Fin.measurableSet_good).2 (S.gd.mono fun _ h => h 0))).comp_aemeasurable
    (S.meas_e 0)

theorem Smp.aem_nu (S : Smp P p θ h γ e j) : AEMeasurable (nu e j) P := aem_add (S.meas_e 1) ((S.int 1).sub (S.int 0))

theorem Smp.nu_good (S : Smp P p θ h γ e j) : ∀ᵐ x ∂P, nu e j x ∈ N22_1Fin.Good :=
  S.gd.mono fun _ h => N26_1Fin.good_addIndex (h 1) _

theorem Smp.aem_fst (S : Smp P p θ h γ e j) : AEMeasurable (fun x => fst0 (e x 0)) P :=
  aem_seqs (aem_add (S.meas_e 0) S.aem_i0.neg) (S.gd.mono fun _ h => N26_1Fin.good_addIndex (h 0) _)

theorem Smp.aem_snd (S : Smp P p θ h γ e j) (s : ℝ) : AEMeasurable (fun x => snd0 (e x 0) (nu e j x) s) P := by
  have h1 := aem_seqs (aem_add S.aem_nu S.aem_i0.neg) (S.nu_good.mono fun _ h => N26_1Fin.good_addIndex h _)
  refine aemeasurable_pi_iff.2 fun n => N27_3K1.aemeas_absolute ((measurable_pi_apply n).comp_aemeasurable h1) ?_
    aemeasurable_const
  exact S.nu_good.mono fun x h => N22_1Fin.good_absolute (N26_1Fin.good_addIndex h _) _

theorem meas_single : Measurable fun r : Entry 2 => [r] := by
  have : (fun r : Entry 2 => [r]) = fun r => List.ofFn fun _ : Fin 1 => r := rfl
  rw [this]; exact measurable_ofFn fun _ => measurable_id

theorem meas_double : Measurable fun r : Entry 2 × Entry 2 => [r.1, r.2] :=
  N25_1Fin.measurable_append (meas_single.comp measurable_fst) measurable_snd

theorem Smp.aem_one (S : Smp P p θ h γ e j) :
    AEMeasurable (fun x => [((0, .full, true, fst0 (e x 0)) : Entry 2)]) P :=
  meas_single.comp_aemeasurable (aemeasurable_const.prodMk (aemeasurable_const.prodMk (aemeasurable_const.prodMk S.aem_fst)))

theorem Smp.aem_two (S : Smp P p θ h γ e j) (s : ℝ) : AEMeasurable (fun x =>
    [((0, .full, true, fst0 (e x 0)) : Entry 2), (1, .cut s, true, snd0 (e x 0) (nu e j x) s)]) P := by
  refine meas_double.comp_aemeasurable (AEMeasurable.prodMk ?_ ?_)
  · exact aemeasurable_const.prodMk (aemeasurable_const.prodMk (aemeasurable_const.prodMk S.aem_fst))
  · exact aemeasurable_const.prodMk (aemeasurable_const.prodMk (aemeasurable_const.prodMk (S.aem_snd s)))

omit mΩ in
theorem known_const {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {A : Set Ω} {q : Prop} (h : ∀ᵐ x ∂P, x ∈ A ↔ q) : Known P G A := by
  by_cases hq : q
  · exact ⟨univ, @MeasurableSet.univ _ (_), h.mono fun x hx => by simp [hx, hq]⟩
  · exact ⟨∅, @MeasurableSet.empty _ (_), h.mono fun x hx => by simp [hx, hq]⟩

theorem Smp.live (S : Smp P p θ h γ e j) (k : Fin 2) (t : ℝ) : ∀ᵐ x ∂P, Ray.live ⊤ (γ x k) t := by
  filter_upwards [S.nice, S.seq] with x h1 h2
  obtain ⟨n, hn⟩ := (h1 k).1.exit_unbounded t
  refine ⟨n, ?_⟩
  rw [h2 k, (h1 k).1.endTime]
  exact (hn n le_rfl).le

/-- **The schedule is adapted.** -/
theorem Smp.adapted_two (S : Smp P p θ h γ e j) (t : ℝ) :
    Schedule.adapted ⊤ (fun _ => 0) P γ (fun _ => two t) .all := by
  have hA : around ⊤ (0 : ℂ) = ⊤ := N25_1Fin.around_top rfl 0
  have m1 : AEMeasurable (fun x => Request.report ⊤ (fun _ => 0) (γ x) [⟨0, .full, true⟩] .all) P :=
    S.aem_one.congr (S.rec_two.mono fun x h => (h.1 true).symm)
  have m2 : AEMeasurable (fun x => Request.report ⊤ (fun _ => 0) (γ x) [⟨0, .full, true⟩, ⟨1, .cut t, true⟩] .all) P :=
    (S.aem_two t).congr (S.rec_two.mono fun x h => (h.2 true true t).symm)
  refine ⟨aemeasurable_const, fun k => ?_⟩
  fin_cases k
  · refine ⟨ae_of_all _ fun x => trivial, ⟨aemeasurable_const, fun _ => (0, false), measurable_const,
      ae_of_all _ fun x => ?_⟩, ⟨m1, fun _ => true, measurable_const, ae_of_all _ fun x => rfl⟩, fun s => ?_⟩
    · simp [two]
    · refine known_const (q := False) ((S.live 0 s).mono fun x hx => iff_false_intro ?_)
      show ¬ ¬ Ray.live (around ⊤ 0) (γ x 0) s
      rw [hA]; exact not_not_intro hx
  · refine ⟨(S.live 1 t).mono fun x hx => ?_, ⟨m1, fun _ => (1, false), measurable_const,
      ae_of_all _ fun x => ?_⟩, ⟨m2, fun _ => true, measurable_const, ae_of_all _ fun x => rfl⟩, fun s => ?_⟩
    · show Ray.live (around ⊤ 0) (γ x 1) t
      rw [hA]; exact hx
    · simp [two]
    · exact known_const (q := t ≤ s) (ae_of_all _ fun x => Iff.rfl)

end IGBlueprint.Lib.N29_8Fin
