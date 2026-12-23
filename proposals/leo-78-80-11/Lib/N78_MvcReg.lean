import IGBlueprint.Lib.N78_MvcPar
import IGBlueprint.Lib.N2_8Transfer

/-!
# Node 78.1, `PathWideStep'`: the regularity of the run as an event of (word, curve)

`RegQ`: what a run (`IsRunOf`) lacks for `Reg` and a positive life: the marks are the images of the driver, and the path is injective. `um_reg`: this is
universally measurable. `reg_ofQ`, `regQ_of`: the equivalence for a run. `facts_of`: `Reg` gives `Facts`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mvc

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Kme
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N30_2Rec (entry)
open InteractingSLE.MartChar.RealFlow (rightImg)

variable {w : Word} {a : Stage} {R : Word × Curve → Cod}

/-- The marks are the images of the driver; the path is injective; the life is positive. -/
def RegQ (w : Word) (a : Stage) : Prop :=
  ((∀ i, ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → i < w.left.length →
      a.V .left i t = -rightImg (fun r : ℝ => -a.W r.toNNReal) (-(entry w.left i).1) t) ∧
    ∀ i, ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → i < w.right.length →
      a.V .right i t = rightImg (fun r : ℝ => a.W r.toNNReal) (entry w.right i).1 t) ∧
  N2_8Transfer.InjCond a ∧ 0 < a.life

theorem facts_of (h : Reg w a) : Facts w a :=
  ⟨h.fr, h.gen, N2_8Transfer.simpleStage_of_mem (N2_8Transfer.mem_G8 h.fr h.gen h.zero h.inj), h.zero, h.tr⟩

theorem run_gen {c : Curve} (h : IsRunOf w c a) : a ∈ N4_6Gen.Gen :=
  N4_6Gen.mem_gen_of_regular (w := w) ⟨h.1, h.2.1, h.2.2.1.1, h.2.2.1.2.2.2.1, h.2.2.1.2.2.2.2.1⟩

theorem reg_ofQ {c : Curve} (ho : w.ordered) (h : IsRunOf w c a) (hQ : RegQ w a) : Reg w a ∧ 0 < a.life :=
  (reg_iff ho (run_gen h)).2 ⟨fun s i hi t => by rw [h.1.2.2.1 s i hi], fun t ht => (h.1.2.2.2 t ht).1, fun s i t ht => (h.1.2.2.2 t ht).2 s i,
    hQ.1.1, hQ.1.2, hQ.2.1, hQ.2.2⟩

theorem regQ_of {c : Curve} (ho : w.ordered) (h : IsRunOf w c a) (hR : Reg w a) (hl : 0 < a.life) : RegQ w a := by
  obtain ⟨-, -, -, h4, h5, h6, h7⟩ := (reg_iff ho (run_gen h)).1 ⟨hR, hl⟩
  exact ⟨⟨h4, h5⟩, h6, h7⟩

/-- **The regularity of the run** is a universally measurable condition. -/
theorem um_reg (hR : Measurable R) : UMeas {p : Word × Curve | RegQ p.1 (dcd (R p))} := by
  have : StandardBorelSpace Word := standard_word
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have hX : Measurable fun p : Word × Curve => dcd (R p) := meas_dcd.comp hR
  have hXf : Measurable fun y : (Word × Curve) × ℝ≥0 => dcd (R y.1) := hX.comp measurable_fst
  have hc : ∀ c : Cod, Cont (dcd c) := fun c => ⟨⟨cont_W c, cont_V c⟩, cont_eta c⟩
  have hcf : ∀ y : (Word × Curve) × ℝ≥0, Cont (dcd (R y.1)) := fun _ => hc _
  have hlt : MeasurableSet {y : (Word × Curve) × ℝ≥0 | (y.2 : ℝ≥0∞) < (dcd (R y.1)).life} :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd) (meas_life hXf)
  have hlen : ∀ s : Side, Measurable fun y : (Word × Curve) × ℝ≥0 => (y.1.1.atSide s).length := fun s =>
    measurable_length.comp (measurable_atSide (measurable_fst.comp measurable_fst) s)
  have hent : ∀ (s : Side) (i : ℕ), Measurable fun y : (Word × Curve) × ℝ≥0 => (entry (y.1.1.atSide s) i).1 := fun s i =>
    measurable_fst.comp (measurable_getD (measurable_atSide (measurable_fst.comp measurable_fst) s) i)
  have hr : ∀ (sg : ℝ) {x : (Word × Curve) × ℝ≥0 → ℝ}, Measurable x → Measurable fun y : (Word × Curve) × ℝ≥0 =>
      rightImg (fun r : ℝ => sg * (dcd (R y.1)).W r.toNNReal) (x y) y.2 := fun sg x hx =>
    InteractingSLE.Theorem14.GW2Nv.measurable_rightImg_at (W := fun t (y : (Word × Curve) × ℝ≥0) => sg * (dcd (R y.1)).W t)
      (fun t => (N42_1Fin.meas_W hXf t).const_mul sg) (fun y => ((hcf y).1.1.const_mul sg).comp continuous_id) hx measurable_snd
  have c4 : UMeas {p : Word × Curve | ∀ i, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (dcd (R p)).life → i < p.1.left.length →
      (dcd (R p)).V .left i t = -rightImg (fun r : ℝ => -(dcd (R p)).W r.toNNReal) (-(entry p.1.left i).1) t} := by
    rw [ofPred_forall]
    refine UMeas.iInter fun i => UMeas.forall (S := {y : (Word × Curve) × ℝ≥0 | (y.2 : ℝ≥0∞) < (dcd (R y.1)).life → i < y.1.1.left.length →
      (dcd (R y.1)).V .left i y.2 = -rightImg (fun r : ℝ => -(dcd (R y.1)).W r.toNNReal) (-(entry y.1.1.left i).1) y.2})
      (hlt.imp ((measurableSet_lt measurable_const (hlen .left)).imp (measurableSet_eq_fun (meas_V_at hXf hcf measurable_snd .left i) ?_)))
    have h1 := hr (-1) (hent .left i).neg
    simp only [neg_one_mul] at h1
    exact h1.neg
  have c5 : UMeas {p : Word × Curve | ∀ i, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (dcd (R p)).life → i < p.1.right.length →
      (dcd (R p)).V .right i t = rightImg (fun r : ℝ => (dcd (R p)).W r.toNNReal) (entry p.1.right i).1 t} := by
    rw [ofPred_forall]
    refine UMeas.iInter fun i => UMeas.forall (S := {y : (Word × Curve) × ℝ≥0 | (y.2 : ℝ≥0∞) < (dcd (R y.1)).life → i < y.1.1.right.length →
      (dcd (R y.1)).V .right i y.2 = rightImg (fun r : ℝ => (dcd (R y.1)).W r.toNNReal) (entry y.1.1.right i).1 y.2})
      (hlt.imp ((measurableSet_lt measurable_const (hlen .right)).imp (measurableSet_eq_fun (meas_V_at hXf hcf measurable_snd .right i) ?_)))
    have h1 := hr 1 (hent .right i)
    simp only [one_mul] at h1
    exact h1
  have c6 : MeasurableSet {p : Word × Curve | N2_8Transfer.InjCond (dcd (R p)) ∧ 0 < (dcd (R p)).life} :=
    (measurableSet_setOfPred.2 (N2_8Transfer.measurable_injCond.comp hX)).inter (measurableSet_lt measurable_const (N42_1Fin.meas_life hX))
  exact (c4.inter c5).inter (.of c6)

end IGBlueprint.Lib.N78_Mvc
