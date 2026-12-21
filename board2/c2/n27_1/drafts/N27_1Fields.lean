import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N1_1Cond

/-! Node 27.1 (board draft, igc-c2): field marginals. Under H22 the exit joints satisfy their
prescription, so their field marginal is `gffLaw U m` (GFF laws are unique on admissible windows).
The maximal law projects onto an exit joint, so it has the same field marginal. This is the left
side of the H25.2 corridor comparison. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- Uniqueness of the GFF law on an admissible window (the `hWin` argument of `N4_1.map_eq_gffLaw'`). -/
theorem map_eq_gffLaw_of {W : Window} (hW : LQGMetric.ZBAdmissible W) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → Fld W} {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points W))
    (hG : GFF P h m) : P.map h = gffLaw W m := by
  obtain ⟨-, hh, hZ⟩ := (N25_2.gff_iff hm).1 hG
  obtain ⟨-, -, hZ'⟩ := (N25_2.gff_iff hm).1 (N25_2.gff_gffLaw hW hm)
  have e1 := N25_2.map_eq_gffLaw_zero hW hZ
  have e2 := N25_2.map_eq_gffLaw_zero hW hZ'
  have hs := N25_2.measurable_sub_fld (W := W) (regular W m)
  have ha := N25_2.measurable_add_fld (W := W) (regular W m)
  have e3 : P.map (fun ω => h ω - regular W m) =
      (gffLaw W m).map (fun T => T - regular W m) := by
    rw [e1, ← e2]
    rfl
  calc P.map h = (P.map (fun ω => h ω - regular W m)).map (fun T => T + regular W m) := by
        rw [Measure.map_map (f := fun ω => h ω - regular W m) ha (hs.comp hh)]
        congr 1
        funext ω
        simp
    _ = ((gffLaw W m).map (fun T => T - regular W m)).map (fun T => T + regular W m) := by
        rw [e3]
    _ = gffLaw W m := by
        rw [Measure.map_map ha hs]
        have : ((fun T => T + regular W m) ∘ fun T => T - regular W m) = id := by
          funext T
          simp
        rw [this, Measure.map_id]

theorem exitJoint_spec (h22 : H22) {p : Seed} {U : Window} {m : ℂ → ℝ} (hp : p.good)
    (hU : properData U m) {V : Window} (hV : exitWindow V U) :
    ExitPrescription p m V (exitJoint p m V U) := by
  have h := (h22 p U m hp hU).1 V hV
  exact Classical.epsilon_spec h.1.exists

theorem exitJoint_field (h22 : H22) {p : Seed} {U : Window} {m : ℂ → ℝ} (hp : p.good)
    (hU : properData U m) {V : Window} (hV : exitWindow V U)
    (hm : LocallyIntegrableOn m (points U)) :
    (exitJoint p m V U).map Prod.snd = gffLaw U m :=
  map_eq_gffLaw_of hU.1.2 hm (exitJoint_spec h22 hp hU hV).1

theorem maximal_field (h22 : H22) {p : Seed} {U : Window} {m : ℂ → ℝ} (hp : p.good)
    (hU : properData U m) (hm : LocallyIntegrableOn m (points U)) :
    (maximal p U m).map Prod.snd = gffLaw U m := by
  have hl := (maximal_spec h22 hp hU).2.2 0
  have hV := ((exhausts_exhauster h22 hp hU).1 0).1
  rw [← exitJoint_field h22 hp hU hV hm, ← hl.2,
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hl.1]
  rfl

/-- The field marginal of the `WallTrial` law. -/
theorem wall_field (h22 : H22) {k : ℝ} (hk : flowing k) (m : ℝ) :
    (maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => m)).map Prod.snd =
      gffLaw (around hWin Complex.I) (fun _ => m) :=
  maximal_field h22 (flow_good' hk) (properData_aroundI m) (locallyIntegrableOn_const m)

/-- **I-b, step (b1).** The first marginal of a joint conditional law is the conditional distribution
of the first component. With `a` = the field and `b` = the prefix sequence, this turns the slice
kernel of `wallTrial_of_fieldRoute` into `condDistrib field F`. That is the object of the Lib
domain-Markov readers (`N22_1AmbientGaussian.greenGiven_condDistrib_full`). -/
theorem ae_map_fst_eq_condDistrib {Ω Y A B : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] [MeasurableSpace B] [Nonempty B]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → Y} {a : Ω → A} {b : Ω → B}
    {K : Y → Measure (A × B)} (hG : Given P F (fun x => (a x, b x)) K) :
    ∀ᵐ y ∂P.map F, (K y).map Prod.fst = condDistrib a F P y := by
  obtain ⟨hF, hab, hK, hp, hrect⟩ := hG
  have ha : AEMeasurable a P := hab.fst
  have hG1 : Given P F a (fun y => (K y).map Prod.fst) := by
    refine ⟨hF, ha, (Measure.measurable_map _ measurable_fst).comp_aemeasurable hK, ?_, ?_⟩
    · filter_upwards [hp] with y hy
      haveI := hy
      exact isProbabilityMeasure_map measurable_fst.aemeasurable
    · intro S T hS hT
      have e : {ω | F ω ∈ S ∧ a ω ∈ T} = {ω | F ω ∈ S ∧ (a ω, b ω) ∈ T ×ˢ (univ : Set B)} := by
        ext ω
        simp only [mem_setOf_eq, mem_prod, mem_univ, and_true]
      calc P {ω | F ω ∈ S ∧ a ω ∈ T}
          = P {ω | F ω ∈ S ∧ (a ω, b ω) ∈ T ×ˢ (univ : Set B)} := by rw [e]
        _ = ∫⁻ ω in F ⁻¹' S, K (F ω) (T ×ˢ (univ : Set B)) ∂P :=
          hrect S _ hS (hT.prod MeasurableSet.univ)
        _ = ∫⁻ ω in F ⁻¹' S, (K (F ω)).map Prod.fst T ∂P := lintegral_congr fun ω => by
          rw [Measure.map_apply measurable_fst hT, Set.prod_univ]
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hG1
  haveI := hκ
  have h := condDistrib_ae_eq_of_measure_eq_compProd hF ha hlaw
  filter_upwards [h, hκK] with y hy hyK
  exact hyK.symm.trans hy.symm

end IGBlueprint.Lib.N27_1
