import IGBlueprint.Lib.N78_CcdFinAsm
import IGBlueprint.Lib.N56_3FinStrand
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N80_5FinJnMkn4

/-!
# Node 78.1, one cut: the landing event is measurable up to null sets

`lands_measurable`, in the words of the statement. The set of (marked cut, curve which lands in the receiver) is a projection of a Borel set (the
disk lift is coded, `N78_CcdFin.read_ana`), so it differs from a Borel set `M` by a null set of `σ ⊗ K` for a measurable version `K` of `κ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Piece (PhiC Near)
open IGBlueprint.Lib.N77_1Fin (Ana)
open scoped IGBlueprint.Lib.N78_CcdFin

namespace IGBlueprint.Lib.N78_Mok

attribute [-instance] IGBlueprint.curveTopology

theorem edge_mem (I : AnnularCut) (z : Sph) : z ∈ I.oneEdge ↔ z ≠ pole ∧ (value z).re = I.modulus := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨OnePoint.coe_ne_infty w, hw⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h1
    exact ⟨w, h2, rfl⟩

/-- **Landing in the receiver, on marked cuts, is a projection of a Borel set.** -/
theorem lands_ana (s : Bool) : Ana fun w : AnnularCut × Curve => w.1.marked ∧ w.2.finish ∈ w.1.receive s := by
  have hM := N78_CcdFin.marked_ana Piece.rayAnalytic
  have hS : StandardBorelSpace PhiC := inferInstance
  have hS' : StandardBorelSpace N78_CcdFin.Lgp := N78_CcdFin.lgp_std
  have i1 : Measurable fun w : (AnnularCut × Curve) × ((N78_CcdFin.Lgp × PhiC) × ℂ) => w.1.1 := measurable_fst.fst
  have hv : Measurable fun w : (AnnularCut × Curve) × ((N78_CcdFin.Lgp × PhiC) × ℂ) => value w.1.2.finish :=
    N1_1.measurable_value.comp (N1_1.measurable_finish.comp measurable_fst.snd)
  have hf : Measurable fun w : (AnnularCut × Curve) × ((N78_CcdFin.Lgp × PhiC) × ℂ) => w.1.2.finish :=
    N1_1.measurable_finish.comp measurable_fst.snd
  have hm := Piece.measurable_gs.comp i1
  have ho := Piece.measurable_outer_data.comp (Piece.measurable_outer.comp i1)
  have h1 : Measurable fun w : (AnnularCut × Curve) × ((N78_CcdFin.Lgp × PhiC) × ℂ) =>
      (w.1.1.modulus : ℂ) + ((value w.1.2.finish).im : ℂ) * Complex.I :=
    (Complex.measurable_ofReal.comp hm).add ((Complex.measurable_ofReal.comp (Complex.measurable_im.comp hv)).mul_const _)
  have hoff : Measurable fun w : (AnnularCut × Curve) × ((N78_CcdFin.Lgp × PhiC) × ℂ) => (w.1.1.outer.offsets s : ℝ) := by
    have h2 : Measurable fun w : (AnnularCut × Curve) × ((N78_CcdFin.Lgp × PhiC) × ℂ) => w.1.1.outer.offsets s :=
      (measurable_pi_apply s).comp ho.snd.snd.snd.fst
    exact (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp h2
  have hr : Measurable fun w : (AnnularCut × Curve) × ((N78_CcdFin.Lgp × PhiC) × ℂ) => w.1.1.outer.receiverEnds s :=
    (measurable_pi_apply s).comp ho.snd.fst
  have hc : Measurable fun w : (AnnularCut × Curve) × ((N78_CcdFin.Lgp × PhiC) × ℂ) => w.2.2 := measurable_snd.snd
  have hz : Measurable fun w : (AnnularCut × Curve) × ((N78_CcdFin.Lgp × PhiC) × ℂ) => w.2.1.2 := measurable_snd.fst.snd
  have h3 : Measurable fun w : (AnnularCut × Curve) × ((N78_CcdFin.Lgp × PhiC) × ℂ) =>
      w.2.2.im - fullTurn * (w.1.1.outer.offsets s : ℝ) := (Complex.measurable_im.comp hc).sub (hoff.const_mul _)
  have hB : MeasurableSet {w : (AnnularCut × Curve) × ((N78_CcdFin.Lgp × PhiC) × ℂ) |
      (w.1.2.finish ≠ pole ∧ (value w.1.2.finish).re = w.1.1.modulus) ∧
      Near w.1.1.modulus w.2.1.2 ((w.1.1.modulus : ℂ) + ((value w.1.2.finish).im : ℂ) * Complex.I) w.2.2 ∧
        w.2.2.im - fullTurn * (w.1.1.outer.offsets s : ℝ) ∈ w.1.1.outer.receivers s} :=
    ((hf (measurableSet_singleton pole).compl).inter (measurableSet_eq_fun (Complex.measurable_re.comp hv) hm)).inter
      ((Piece.measurableSet_Near hm hz h1 hc).inter ((measurableSet_lt hr.fst h3).inter (measurableSet_lt h3 hr.snd)))
  have hA : Ana fun w : (AnnularCut × Curve) × ((N78_CcdFin.Lgp × PhiC) × ℂ) =>
      w.1.1.marked ∧ N78_CcdFin.Rd w.1.1 w.2.1.1 ∧ N78_CcdFin.Ze w.1.1 w.2.1.2 :=
    (N78_CcdFin.read_ana hM).comp (f := fun w : (AnnularCut × Curve) × ((N78_CcdFin.Lgp × PhiC) × ℂ) => (w.1.1, w.2.1.1, w.2.1.2))
      (i1.prodMk (measurable_snd.fst.fst.prodMk hz))
  refine (Ana.ex (hA.and (.of_meas (measurableSet_setOfPred.1 hB)))).congr fun w => ?_
  constructor
  · rintro ⟨⟨⟨L, ζ⟩, c⟩, ⟨a1, -, a3⟩, a4, a5, a6⟩
    exact ⟨a1, (edge_mem _ _).2 a4, (N78_CcdFin.edge_iff a1 a3 _ fun a => a - fullTurn * w.1.outer.offsets s ∈ w.1.outer.receivers s).2 ⟨c, a5, a6⟩⟩
  · rintro ⟨a1, a2, a3⟩
    obtain ⟨L, hL⟩ := N78_CcdFin.rd_ex a1
    obtain ⟨ζ, hζ⟩ := N78_CcdFin.ze_ex a1
    obtain ⟨c, a5, a6⟩ := (N78_CcdFin.edge_iff a1 hζ _ fun a => a - fullTurn * w.1.outer.offsets s ∈ w.1.outer.receivers s).1 a3
    exact ⟨((L, ζ), c), ⟨a1, hL, hζ⟩, (edge_mem _ _).1 a2, a5, a6⟩

/-- An a.e. measurable family of probability laws has a Markov version. -/
theorem exists_kernel {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y] [Nonempty Y] {σ : Measure A} {κ : A → Measure Y}
    (hκ : ∀ w, IsProbabilityMeasure (κ w)) (hm : AEMeasurable κ σ) : ∃ K : Kernel A Y, IsMarkovKernel K ∧ ∀ᵐ w ∂σ, κ w = K w := by
  classical
  have hN : MeasurableSet {w | hm.mk κ w univ = 1} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hm.measurable_mk) (measurableSet_singleton 1)
  refine ⟨⟨fun w => if hm.mk κ w univ = 1 then hm.mk κ w else Measure.dirac (Classical.arbitrary Y),
    Measurable.ite hN hm.measurable_mk measurable_const⟩, ⟨fun w => ?_⟩, ?_⟩
  · show IsProbabilityMeasure (if hm.mk κ w univ = 1 then hm.mk κ w else Measure.dirac (Classical.arbitrary Y))
    split_ifs with h
    · exact ⟨h⟩
    · infer_instance
  · filter_upwards [hm.ae_eq_mk] with w hw
    have h1 : hm.mk κ w univ = 1 := by rw [← hw]; exact (hκ w).measure_univ
    exact hw.trans (ite_eq_left h1).symm

/-- The restriction to an event which is a projection of a Borel set is a.e. measurable. -/
theorem restrict_aemeasurable {A Y : Type} [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] {σ : Measure A} [IsFiniteMeasure σ] {κ : A → Measure Y} (hκ : ∀ w, IsProbabilityMeasure (κ w)) (hm : AEMeasurable κ σ)
    {m : A → Prop} {E : A → Set Y} (hE : Ana fun w : A × Y => m w.1 ∧ w.2 ∈ E w.1) (h : ∀ᵐ w ∂σ, m w) :
    AEMeasurable (fun w => (κ w).restrict (E w)) σ := by
  obtain ⟨K, hK, hKe⟩ := exists_kernel hκ hm
  obtain ⟨M, -, hM, hMe⟩ := (hE.null (σ.compProd K)).exists_measurable_superset_ae_eq
  have h1 := Measure.ae_ae_of_ae_compProd (Filter.eventuallyEqSet_iff.1 hMe)
  have hmeas : Measurable fun w => (K w).restrict (Prod.mk w ⁻¹' M) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have e : (fun w => (K w).restrict (Prod.mk w ⁻¹' M) s) = fun w => K w (Prod.mk w ⁻¹' (Prod.snd ⁻¹' s ∩ M)) :=
      funext fun w => Measure.restrict_apply hs
    rw [e]
    exact Kernel.measurable_kernel_prodMk_left ((measurable_snd hs).inter hM)
  refine ⟨_, hmeas, ?_⟩
  filter_upwards [hKe, h1, h] with w a1 a2 a3
  rw [a1]
  refine Measure.restrict_congr_set (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [a2] with B hB
  exact ⟨fun hb => hB.2 ⟨a3, hb⟩, fun hb => (hB.1 hb).2⟩

end IGBlueprint.Lib.N78_Mok

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece

attribute [-instance] IGBlueprint.curveTopology

/-- **The restriction of the law of the moving line to the landing event is measurable in the cut and the held crossing.** -/
theorem lands_measurable (j : Bool) (κ : AnnularCut × Curve → Measure Curve) (hκ : ∀ w, IsProbabilityMeasure (κ w))
    (σ : Measure (AnnularCut × Curve)) [IsFiniteMeasure σ] (hm : AEMeasurable κ σ)
    (h : ∀ᵐ w ∂σ, w.1.marked) :
    AEMeasurable (fun w => (κ w).restrict {B : Curve | B.finish ∈ w.1.receive (!j)}) σ := by
  have hC : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
  have hN : Nonempty Curve := ⟨Curve.ofRaw (ContinuousMap.const _ pole)⟩
  exact Lib.N78_Mok.restrict_aemeasurable (m := fun w : AnnularCut × Curve => w.1.marked)
    (E := fun w : AnnularCut × Curve => {B : Curve | B.finish ∈ w.1.receive (!j)}) hκ hm
    ((Lib.N78_Mok.lands_ana (!j)).comp (f := fun w : (AnnularCut × Curve) × Curve => (w.1.1, w.2))
      (measurable_fst.fst.prodMk measurable_snd)) h

end IGBlueprint.E3
