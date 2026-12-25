import MoT.S13C2G

/-!
# 13.C2: the list is a Borel function of the labelled chain
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory IGBlueprint
open MoT.S05M2 (cpt Lead)
open scoped Classical

namespace MoT.S13C2

variable {γ : ℝ} {V : Window} {n : ℕ} {A : (Fin n → Curve) → Side → Curve} {G : Set (Fin n → Curve)}

namespace Sel

variable (S : Sel γ V A G)

theorem meas_dat (m : ℕ) : Measurable fun r => S.dat r m := (meas_getD _).comp (measurable_pi_apply _)

theorem meas_cur (m : ℕ) : Measurable fun r => (S.dat r m).2.2 :=
  measurable_snd.comp (measurable_snd.comp (S.meas_dat m))

theorem meas_D' (hA : ∀ s, Measurable fun c => A c s) (j : ℕ) : MeasurableSet (S.D' j) :=
  (S.measD j).inter (meas_gap hA (S05M2.measurableSet_lead S.e j))

theorem meas_Occ (hA : ∀ s, Measurable fun c => A c s) (m : ℕ) : MeasurableSet {r | S.Occ r m} := by
  have h1 : MeasurableSet {y : ℝ × Dec V n | y.2.2 ∈ S.D' m.unpair.2} :=
    (measurable_snd.comp measurable_snd) (S.meas_D' hA m.unpair.2)
  have h2 : Measurable fun r : RawChain (Dec V n) => r m.unpair.1 := measurable_pi_apply _
  exact h2 (meas_occ h1)

theorem meas_first : Measurable fun q : Code => q.2.2.2 .left 0 :=
  (continuous_eval_const (F := C(unitInterval, ℝ)) (0 : unitInterval)).measurable.comp
    ((measurable_pi_apply Side.left).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))

theorem meas_b (m : ℕ) : Measurable fun r => S.b r m :=
  meas_first.comp ((S.measσ m.unpair.2).comp (S.meas_cur m))

theorem meas_L (hA : ∀ s, Measurable fun c => A c s) (m : ℕ) : Measurable fun r => S.L r m :=
  meas_rank (S.meas_Occ hA) (fun j => measurable_fst.comp (S.meas_dat j)) S.meas_b m

/-- **The fields of the list are Borel functions of the labelled chain.** -/
theorem meas_out (hA : ∀ s, Measurable fun c => A c s) : Measurable S.out :=
  measurable_pi_iff.2 fun m => Measurable.ite (S.meas_Occ hA m) (measurable_some.comp ((S.meas_L hA m).prodMk
    ((S.measΦ m.unpair.2).comp ((measurable_fst.comp (measurable_snd.comp (S.meas_dat m))).prodMk (S.meas_cur m)))))
    measurable_const

end Sel

end MoT.S13C2
