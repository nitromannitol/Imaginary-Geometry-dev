import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N30_2PatchReplay
import IGBlueprint.Lib.N4_1FieldLimit
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.S76WeldingData
import MoT.S11M2A
import MoT.S07CG

/-!
# 11.M2, part B: the certificates of part A are Borel in the driver
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (revMap)

namespace MoT.S11M2

variable {α : Type} [MeasurableSpace α] {V : α → ℝ → ℝ}

theorem meas_imp {c : Prop} {q : α → Prop} (h : c → Measurable q) : Measurable fun a => c → q a := by
  by_cases hc : c
  · have e : (fun a => c → q a) = q := funext fun a => propext ⟨fun k => k hc, fun k _ => k⟩
    rw [e]; exact h hc
  · have e : (fun a => c → q a) = fun _ => True := funext fun a => propext ⟨fun _ => trivial, fun _ k => (hc k).elim⟩
    rw [e]; exact measurable_const

theorem meas_UC (hm : ∀ s, Measurable fun a => V a s) (hc : ∀ a, Continuous (V a)) {t : ℝ} (ht : 0 ≤ t) :
    Measurable fun a => UC (V a) t := by
  have hF : ∀ x y : ℝ, 0 < y → Measurable fun a => revMap (V a) t (pt2 x y) := fun x y hy =>
    S07C.meas_rev hm hc (pt2_mem hy) ht
  unfold UC
  refine Measurable.forall fun M => Measurable.forall fun e => Measurable.exists fun d => Measurable.forall fun x =>
    Measurable.forall fun y => Measurable.forall fun x' => Measurable.forall fun y' => meas_imp fun h => ?_
  exact measurableSet_setOfPred.1 (measurableSet_le ((hF x y h.2.2.1).sub (hF x' y' h.2.2.2.1)).norm measurable_const)

theorem meas_Lo (hm : ∀ s, Measurable fun a => V a s) (hc : ∀ a, Continuous (V a)) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) (r : ℚ) :
    Measurable fun a => Lo (V a) t s r := by
  have hF : ∀ x y : ℝ, 0 < y → Measurable fun a => revMap (V a) t (pt2 x y) := fun x y hy =>
    S07C.meas_rev hm hc (pt2_mem hy) ht
  unfold Lo
  refine Measurable.exists fun n => Measurable.forall fun x => Measurable.forall fun y => meas_imp fun h => ?_
  exact measurableSet_setOfPred.1 (measurableSet_le measurable_const (hF (s * x) y h.2.2.1).norm)

/-- **The event at the time `t`.** If the boundary values exist, a point below the left access and a point above the right one (and conversely)
have ordered lengths. -/
def Ev (V : ℝ → ℝ) (t : ℝ) (ν : Measure ℝ) : Prop := UC V t → ∀ p q : ℚ, 0 < p → 0 < q →
  (Lo V t (-1) p → ¬ Lo V t 1 q → ν (Icc (-p) 0) ≤ ν (Icc 0 q)) ∧
  (¬ Lo V t (-1) p → Lo V t 1 q → ν (Icc 0 q) ≤ ν (Icc (-p) 0))

theorem meas_Ev (hm : ∀ s, Measurable fun a => V a s) (hc : ∀ a, Continuous (V a)) {t : ℝ} (ht : 0 ≤ t)
    {ν : α → Measure ℝ} (hν : Measurable ν) : Measurable fun a => Ev (V a) t (ν a) := by
  have hI : ∀ a b : ℝ, Measurable fun x => ν x (Icc a b) := fun a b => (Measure.measurable_coe measurableSet_Icc).comp hν
  unfold Ev
  refine (meas_UC hm hc ht).imp (Measurable.forall fun p => Measurable.forall fun q => meas_imp fun _ => meas_imp fun _ => ?_)
  exact ((meas_Lo hm hc ht _ p).imp ((meas_Lo hm hc ht _ q).not.imp (measurableSet_setOfPred.1 (measurableSet_le (hI _ _) (hI _ _))))).and
    ((meas_Lo hm hc ht _ p).not.imp ((meas_Lo hm hc ht _ q).imp (measurableSet_setOfPred.1 (measurableSet_le (hI _ _) (hI _ _)))))

end MoT.S11M2
