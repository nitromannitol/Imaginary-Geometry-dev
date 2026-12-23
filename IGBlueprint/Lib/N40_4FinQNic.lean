import IGBlueprint.Lib.N40_4FinQRec
import IGBlueprint.Lib.N40_4FinQEnt
import IGBlueprint.Lib.N40_4FinVis
import IGBlueprint.Lib.N40_4FinEnt
import IGBlueprint.Lib.N40_3FinPerAll

/-!
# Node 40.4: the fibres of the entry history

`given_map`: a null set of the pair is a null set in almost every fibre. `nic_ae`: the deterministic hypotheses hold almost surely.
`ent_const`: in a fibre of the entry history, the entry history is constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N40_2Rep (cd uncd uncd_cd measurable_cd good_noLift run_good run_rc choice_jointDisk WL)
open IGBlueprint.Lib.N40_2RepGrm (pas_of_nice)
open IGBlueprint.Lib.N40_3Fin (Repaired40_3)
open IGBlueprint.Lib.N22_1Fin (Good)

variable {p : Seed} {u : StrictPlan} {K : ℝ}

section Fibre
variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {κ : X → Measure Y}

theorem given_map [Nonempty Y] [IsFiniteMeasure P] (h : Given P F G κ) {N : Set (X × Y)} (h0 : P.map (fun ω => (F ω, G ω)) N = 0) :
    ∀ᵐ x ∂P.map F, ∀ᵐ y ∂κ x, (x, y) ∉ N := by
  obtain ⟨L, hL, he, hm⟩ := exists_cl h
  have h1 : ∀ᵐ z ∂P.map (fun ω => (F ω, G ω)), z ∉ N := by rw [ae_iff]; simpa using h0
  rw [hm] at h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h1, he] with x a1 a2
  rw [a2]; exact a1

/-- An almost sure property in the fibres. -/
theorem fib_ae [Nonempty Y] {J : Measure Y} [IsFiniteMeasure J] {F : Y → X} (h : Given J F id κ) {q : Y → Prop} (hq : ∀ᵐ y ∂J, q y) : ∀ᵐ x ∂J.map F, ∀ᵐ y ∂κ x, q y := by
  have hm := measurableSet_toMeasurable J {y | ¬ q y}
  have h0 : J (toMeasurable J {y | ¬ q y}) = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hq
  have h1 := given_map h (N := univ ×ˢ toMeasurable J {y | ¬ q y}) (by
    rw [Measure.map_apply_of_aemeasurable (h.1.prodMk h.2.1) (MeasurableSet.univ.prod hm)]
    refine measure_mono_null (fun y hy => ?_) h0
    exact hy.2)
  filter_upwards [h1] with x a1
  filter_upwards [a1] with y a2
  by_contra hn
  exact a2 ⟨mem_univ _, subset_toMeasurable _ _ hn⟩

/-- A code of the condition is constant in the fibres. -/
theorem fib_code [Nonempty Y] {J : Measure Y} [IsFiniteMeasure J] {F : Y → X} (h : Given J F id κ) {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {c : X → Z}
    (hc : Measurable c) : ∀ᵐ x ∂J.map F, ∀ᵐ y ∂κ x, c (F y) = c x := by
  have hN : MeasurableSet {z : X × Y | c (h.1.mk F z.2) ≠ c z.1} :=
    (measurableSet_eq_fun (hc.comp (h.1.measurable_mk.comp measurable_snd)) (hc.comp measurable_fst)).compl
  have h1 := given_map h (N := {z : X × Y | c (h.1.mk F z.2) ≠ c z.1}) (by
    rw [Measure.map_apply_of_aemeasurable (h.1.prodMk h.2.1) hN]
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 h.1.ae_eq_mk)
    intro he
    exact hy (congrArg c he.symm))
  filter_upwards [h1, fib_ae h h.1.ae_eq_mk] with x a1 a2
  filter_upwards [a1, a2] with y b1 b2
  rw [b2]; exact not_not.1 b1

end Fibre

/-- The code of the entry history. -/
def cg (o : Option (ℝ × ℤ × PlaneRay × Instructions × (ℝ → WL))) : ℤ × N40_2Rep.Cd :=
  o.elim (0, cd (0, ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩, [], fun _ => (0, []))) fun y => (y.2.1, cd (y.1, y.2.2))

/-- The data of the ray can be decoded. -/
def Dcd (u : StrictPlan) (p : Seed) (h : PlaneField) : Prop :=
  ∀ s, uncd (cd (s, (run u p h).observedTo s)) = (s, (run u p h).observedTo s)

theorem triple {A B C : Type} {a a' : A} {b b' : B} {c c' : C} (h : (a, c) = (a', c')) (h' : b = b') : (a, b, c) = (a', b', c') := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rw [h']

theorem before_dec {l : Lens} {h h' : PlaneField} (H : Dcd u p h) (H' : Dcd u p h') (e : cg (beforeGap u p l h) = cg (beforeGap u p l h')) :
    beforeGap u p l h = beforeGap u p l h' := by
  unfold beforeGap at e ⊢
  by_cases h0 : l.entry = pt (-1)
  · simp only [h0, ite_true]
  · simp only [h0, ite_false] at e ⊢
    have e1 := congrArg Prod.fst e
    have e2 := congrArg (fun z => uncd z.2) e
    have e3 := (H _).symm.trans (e2.trans (H' _))
    exact congrArg some (triple e3 e1)

theorem good_ae (hp : p.sector K) {v : StrictPlan} (hv : v.valid) : ∀ᵐ x ∂wpField p.r,
    (run v p (sectorField p x)).e ∈ Good ∧ (∀ T, (run v p (sectorField p x)).e.passiveTo T) ∧ Dcd v p (sectorField p x) := by
  have hF := choice_jointDisk (p := p) hp.2.2.1.1
  filter_upwards [run_good hp hF hv, run_rc hp hF hv, shiftStep K p v hp hv] with x ⟨_, S, j, θ, y, hs, hy⟩ h2 h3
  obtain ⟨m, hm⟩ := sector_shift p x
  have hrun : run v p (sectorField p x) = turned m (run v p x.rep) := by rw [hm, h3 m]
  have hg : (run v p x.rep).e ∈ Good := hy.good hs
  rw [hrun]
  refine ⟨N40_2Rep.good_addIndex hg m, fun T => N26_1Fin.passiveTo_addIndex _ _ ((pas_of_nice hy.held.gen hy.held.nice).passiveTo T), fun s => ?_⟩
  rw [hrun, turned_observed]
  exact uncd_cd (good_noLift hg _) (h2.re _ _)

/-- **The hypotheses hold almost surely.** -/
theorem nic_ae (h403 : Repaired40_3) (hp : p.sector K) (hu : u.valid) : ∀ᵐ x ∂wpField p.r,
    (∀ l : Lens, l.occupied p (walls p x) → Nic u p (walls p x) l (sectorField p x)) ∧ Dcd u p (sectorField p x) := by
  have hv := cut_valid hu
  filter_upwards [ae_all_iff.2 fun n => btw_ae h403 hp (hv n), ae_all_iff.2 fun n => visitStep h403 K p _ hp (hv n),
    ae_all_iff.2 fun n => good_ae hp (hv n), good_ae hp hu] with x a1 a2 a3 a4
  exact ⟨fun l hl => ⟨a1, fun n => (a2 n).1 l hl, fun n => (a3 n).1, fun n => (a3 n).2.1⟩, a4.2.2⟩

end IGBlueprint.Lib.N40_4Fin
