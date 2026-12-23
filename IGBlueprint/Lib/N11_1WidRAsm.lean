import IGBlueprint.Lib.N11_1RepDefs
import IGBlueprint.Lib.N11_1FinAsmC
import IGBlueprint.Lib.N11_1WidRDefs
import IGBlueprint.Lib.N11_1WidAsmB

/-! # Node 11.1 for wider gates with bank means: the density of one comparison -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open ProbabilityTheory
open Set
open Filter
open Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Wid.N11_1Rep

open IGBlueprint.Lib.N11_1Rep

variable [Tall]

open IGBlueprint
open IGBlueprint.Lib.N11_1FinAff
open IGBlueprint.Lib.N11_1FinGeo hiding center_box ct_center gate_pt gate_rail gf gf_eq gf_mem gp
  gp_up mem_nearby nc_gf place_eq rect_eq withRails_eq zn
open IGBlueprint.Lib.Wid.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs (PhaseOne Step pull_meas joint_fst mass_eq)
open IGBlueprint.Lib.Wid.N11_1FinDefs (Row obs Start Finish CapDensity initial measurable_obs)

variable {n N : ℕ} {k δ B : ℝ}

/-- The remaining statements. -/
structure All : Prop where
  start : Start
  one : PhaseOne
  step : Step
  fin : Finish
  cap : CapDensity
  conv : Conv
  read : Read
  unif : Unif
  near : Near

/-- The record `e` in the comparison `C` with the logarithm `x` of the density, the laws `K` of the field and
their means `m`. -/
def Fac (k : ℝ) (C : Comparison n) (e : Curve) (x : ℝ) (K : Bool → Measure HField)
    (m : Bool → ℂ → ℝ) : Prop :=
  (∀ t, Law k (C.A t) e (K t) (m t)) ∧
    af (initial k (C.A true)) ((K false).map (obs k (C.A false))) =
      Real.exp (x / 2) * af (initial k (C.A false)) ((K true).map (obs k (C.A true)))

/-- The pairs of a record and the field, from the coupling of the stage and the field. -/
theorem whole_eq (hk : 0 < k) {P : Partition n} (hw : P.d.w.ordered) {S : PrefixStop}
    (h1 : NullMeasurableSet {c | P.confined S c} (chordal k P.d.w))
    (h2 : AEMeasurable (P.read S) ((chordal k P.d.w).restrict {c | P.confined S c})) :
    AEMeasurable (fun x : Curve × HField => (P.read S x.1, x.2))
      ((paired k P.d.w).restrict {x | P.confined S x.1}) ∧
    NullMeasurableSet {x : Curve × HField | P.confined S x.1} (paired k P.d.w) ∧
    whole k P S = ((coupled k P.d.w).restrict {p | P.confined S p.1.path}).map
      fun p => (P.read S p.1.path, p.2) := by
  have hp := N4_1.aemeasurable_pathPair hk hw
  have hc : (paired k P.d.w).map Prod.fst = chordal k P.d.w := N4_5ZT.paired_fst hk hw
  have n1 : NullMeasurableSet {x : Curve × HField | P.confined S x.1} (paired k P.d.w) :=
    h1.preimage ⟨measurable_fst, by rw [hc]⟩
  have hr : ((paired k P.d.w).restrict {x : Curve × HField | P.confined S x.1}).map Prod.fst =
      (chordal k P.d.w).restrict {c | P.confined S c} := by
    obtain ⟨c', -, hc', hcc⟩ := h1.exists_measurable_superset_ae_eq
    have hq : Measure.QuasiMeasurePreserving Prod.fst (paired k P.d.w) (chordal k P.d.w) :=
      ⟨measurable_fst, by rw [hc]⟩
    rw [show {x : Curve × HField | P.confined S x.1} = Prod.fst ⁻¹' {c | P.confined S c} from rfl,
      ← Measure.restrict_congr_set (hq.preimage_ae_eq hcc), ← Measure.restrict_map measurable_fst hc', hc,
      Measure.restrict_congr_set hcc]
  have a1 : AEMeasurable (fun x : Curve × HField => P.read S x.1)
      ((paired k P.d.w).restrict {x | P.confined S x.1}) :=
    AEMeasurable.comp_measurable (by rw [hr]; exact h2) measurable_fst
  have a2 : AEMeasurable (fun x : Curve × HField => (P.read S x.1, x.2))
      ((paired k P.d.w).restrict {x | P.confined S x.1}) := a1.prodMk measurable_snd.aemeasurable
  refine ⟨a2, n1, ?_⟩
  unfold whole
  ext A hA
  obtain ⟨b1, -, -⟩ := pull_meas hk hw h1 h2
  have a3 : AEMeasurable (fun p : Stage × HField => (P.read S p.1.path, p.2))
      ((coupled k P.d.w).restrict {p | P.confined S p.1.path}) :=
    AEMeasurable.prodMk (pull_meas hk hw h1 h2).2.1 measurable_snd.aemeasurable
  have c1 := (nullMeasurableSet_restrict n1).1 (a2.nullMeasurableSet_preimage hA)
  rw [Measure.map_apply_of_aemeasurable a2 hA, Measure.map_apply_of_aemeasurable a3 hA,
    Measure.restrict_apply₀ (a2.nullMeasurableSet_preimage hA),
    Measure.restrict_apply₀ (a3.nullMeasurableSet_preimage hA)]
  unfold paired at c1 ⊢
  rw [Measure.map_apply₀ hp c1]
  rfl

theorem joint_eq (hk : 0 < k) {P : Partition n} (hP : P.valid N B δ) {S : PrefixStop}
    (h1 : NullMeasurableSet {c | P.confined S c} (chordal k P.d.w))
    (h2 : AEMeasurable (P.read S) ((chordal k P.d.w).restrict {c | P.confined S c}))
    {K : Kernel Curve HField} [IsMarkovKernel K]
    (h : whole k P S = (P.records k S).compProd K) :
    N11_1FinDefs.joint k P S = (P.records k S).compProd (K.map (obs k P)) := by
  have ho : Measurable (obs k P) := measurable_obs hP
  have hw : P.d.w.ordered := hP.1.1.1
  obtain ⟨-, -, e⟩ := whole_eq hk hw h1 h2
  have a3 : AEMeasurable (fun p : Stage × HField => (P.read S p.1.path, p.2))
      ((coupled k P.d.w).restrict {p | P.confined S p.1.path}) :=
    AEMeasurable.prodMk (pull_meas hk hw h1 h2).2.1 measurable_snd.aemeasurable
  have hm : Measurable (Prod.map (id : Curve → Curve) (obs k P)) := measurable_id.prodMap ho
  have e1 : N11_1FinDefs.joint k P S = (whole k P S).map (Prod.map id (obs k P)) := by
    rw [e, AEMeasurable.map_map_of_aemeasurable hm.aemeasurable a3]
    rfl
  have hf : IsFiniteMeasure (P.records k S) := by
    have : IsProbabilityMeasure (chordal k P.d.w) :=
      StageLaw.isProbabilityMeasure_chordal hk hw
    unfold Partition.records
    infer_instance
  have : IsMarkovKernel (K.map (obs k P)) := Kernel.IsMarkovKernel.map K ho
  rw [e1, h]
  ext A hA
  rw [Measure.map_apply hm hA, Measure.compProd_apply (hm hA), Measure.compProd_apply hA]
  refine lintegral_congr fun c => ?_
  rw [Kernel.map_apply' _ ho _ (measurable_prodMk_left hA)]
  rfl

end IGBlueprint.Lib.Wid.N11_1Rep
