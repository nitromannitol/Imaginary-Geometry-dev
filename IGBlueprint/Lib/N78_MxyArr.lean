import IGBlueprint.Lib.N78_MxyMea

/-!
# Node 78.1, `ReadStep`: `Arrives` is a projection of a Borel relation

`Reads o l s c`: `Arrives` with a coded chart of the disk in place of `o.diskChart`. For a good observation it is the same (`arrives_iff`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mxy
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf
open IGBlueprint.Lib.N77_1Fin (Ana)
open IGBlueprint.Piece IGBlueprint.Piece.GADisk IGBlueprint.Piece.GARing

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- The two lines of an observation. -/
def pa (o : OuterObservation) : Curve := o.paths.1
def pb (o : OuterObservation) : Curve := o.paths.2

theorem meas_pa : Measurable pa := measurable_fst.comp paths_meas
theorem meas_pb : Measurable pb := measurable_snd.comp paths_meas

theorem meas_ends (s : Bool) : Measurable fun o : OuterObservation => o.receiverEnds s := by
  have h : Measurable fun o : OuterObservation => (o.paths, o.receiverEnds, o.jumps, o.offsets, o.seeds, o.spots) := comap_measurable _
  exact (measurable_pi_apply s).comp h.snd.fst

def Reads (o : OuterObservation) (l : Lens) (s : Bool) (c : Curve) : Prop :=
  ∃ f : Maps, (pole ∈ cut pa pb o ∧ DiskGood pa pb o f) ∧ ∃ θ : ℝ, θ ∈ o.receivers s ∧ ∀ n : ℕ, ∃ m : ℕ, ∀ t : ℚ,
    ∃ z : ℂ, 1 - 1 / ((m : ℝ) + 1) < t ∧ (t : ℝ) < 1 → ‖z‖ < 1 ∧ ‖z - cis θ‖ ≤ 1 / ((n : ℝ) + 1) ∧ f (clamp z) = look l (c.run t)

theorem arrives_iff {o : OuterObservation} (ho : o.good) {l : Lens} {s : Bool} {c : Curve} : Arrives o l s c ↔ Reads o l s c := by
  have hp : pole ∈ cut pa pb o := Or.inl (ho.1 ▸ (⟨1, unitInterval.one_mem, rfl⟩ : o.paths.1.finish ∈ o.paths.1.trace))
  obtain ⟨f, hf, he⟩ := GAMarked.exists_chart pa pb o o.diskChart hp ho.2.2.1 ho.2.2.2.1 ho.2.2.2.2.1 ho.2.2.2.2.2.1
  have hz : ∀ z : ℂ, ‖z‖ < 1 → f (clamp z) = o.diskChart (pt z) := fun z hz => by
    rw [he, clamp_of_mem (mem_closedBall_zero_iff.2 hz.le)]
  constructor
  · rintro ⟨-, θ, h1, h2⟩
    refine ⟨f, ⟨hp, hf⟩, θ, h1, fun n => ?_⟩
    obtain ⟨m, hm⟩ := h2 n
    refine ⟨m, fun t => ?_⟩
    by_cases ht : 1 - 1 / ((m : ℝ) + 1) < t ∧ (t : ℝ) < 1
    · obtain ⟨z, a1, a2, a3⟩ := hm t ht.1 ht.2
      exact ⟨z, fun _ => ⟨a1, a2, (hz z a1).trans a3⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  · rintro ⟨f', ⟨-, hf'⟩, θ, h1, h2⟩
    refine ⟨ho, θ, h1, fun n => ?_⟩
    obtain ⟨m, hm⟩ := h2 n
    refine ⟨m, fun t a b => ?_⟩
    obtain ⟨z, h⟩ := hm t
    obtain ⟨a1, a2, a3⟩ := h ⟨a, b⟩
    exact ⟨z, a1, a2, by rw [← hz z a1, diskGood_unique hp hf hf']; exact a3⟩

theorem reads_ana {X : Type} [MeasurableSpace X] {l : Lens} (hl : ContinuousOn (look l) (closure half)) (s : Bool) {O : X → OuterObservation}
    (hO : Measurable O) {C : X → Curve} (hC : Measurable C) : Ana fun x => Reads (O x) l s (C x) := by
  have i1 : StandardBorelSpace Maps := maps_standard
  have hcl : Measurable clamp := by
    unfold clamp
    exact Measurable.dite measurable_id measurable_const Metric.isClosed_closedBall.measurableSet
  have hev : Measurable fun q : Maps × ℂ => q.1 (clamp q.2) :=
    (continuous_eval.measurable (α := Maps × Ball)).comp (measurable_fst.prodMk (hcl.comp measurable_snd))
  refine Ana.ex (P := fun w : X × Maps => (pole ∈ cut pa pb (O w.1) ∧ DiskGood pa pb (O w.1) w.2) ∧ ∃ θ : ℝ, θ ∈ (O w.1).receivers s ∧
    ∀ n : ℕ, ∃ m : ℕ, ∀ t : ℚ, ∃ z : ℂ, 1 - 1 / ((m : ℝ) + 1) < t ∧ (t : ℝ) < 1 →
      ‖z‖ < 1 ∧ ‖z - cis θ‖ ≤ 1 / ((n : ℝ) + 1) ∧ w.2 (clamp z) = look l ((C w.1).run t)) ?_
  refine Ana.and (.of_meas (measurableSet_setOfPred.1 (((hO.comp measurable_fst).prodMk measurable_snd) (measurableSet_good meas_pa meas_pb)))) ?_
  refine Ana.ex (P := fun w : (X × Maps) × ℝ => w.2 ∈ (O w.1.1).receivers s ∧
    ∀ n : ℕ, ∃ m : ℕ, ∀ t : ℚ, ∃ z : ℂ, 1 - 1 / ((m : ℝ) + 1) < t ∧ (t : ℝ) < 1 →
      ‖z‖ < 1 ∧ ‖z - cis w.2‖ ≤ 1 / ((n : ℝ) + 1) ∧ w.1.2 (clamp z) = look l ((C w.1.1).run t)) ?_
  have hr : Measurable fun w : (X × Maps) × ℝ => (O w.1.1).receiverEnds s := (meas_ends s).comp (hO.comp measurable_fst.fst)
  refine Ana.and (.of_meas (measurableSet_setOfPred.1 ((measurableSet_lt hr.fst measurable_snd).inter (measurableSet_lt measurable_snd hr.snd)))) ?_
  refine Ana.forall fun n => Ana.exc fun m => Ana.forall fun t => ?_
  by_cases ht : 1 - 1 / ((m : ℝ) + 1) < t ∧ (t : ℝ) < 1
  · refine Ana.ex (P := fun w : ((X × Maps) × ℝ) × ℂ => 1 - 1 / ((m : ℝ) + 1) < t ∧ (t : ℝ) < 1 →
      ‖w.2‖ < 1 ∧ ‖w.2 - cis w.1.2‖ ≤ 1 / ((n : ℝ) + 1) ∧ w.1.1.2 (clamp w.2) = look l ((C w.1.1.1).run t)) (.of_meas ?_)
    simp only [ht, and_self, true_imp_iff]
    have hcis : Continuous cis := by unfold cis; fun_prop
    refine measurableSet_setOfPred.1 ((measurableSet_lt measurable_snd.norm measurable_const).inter ((measurableSet_le
      (measurable_snd.sub (hcis.measurable.comp measurable_fst.snd)).norm measurable_const).inter
      (measurableSet_eq_fun (hev.comp (measurable_fst.fst.snd.prodMk measurable_snd))
        ((look_meas hl).comp ((N1_1.measurable_run t).comp (hC.comp measurable_fst.fst.fst))))))
  · exact .of_meas (by simp only [ht, false_imp_iff, exists_const]; exact measurable_const)

end IGBlueprint.Lib.N78_Mxy
