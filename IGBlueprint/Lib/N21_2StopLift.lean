import IGBlueprint.Lib.N21_2AbsoluteLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair LQGMetric

def stopAbsoluteLift (p : Seed) (n : ℕ) (t : ℝ) (x : EntranceSample) : PlaneField :=
  shift (cutAbsoluteLift p n x)
    (normalHeight p (((sequenceCut n x.1).1.inward (-(n:ℝ))).W (t+n).toNNReal))

theorem stopAbsoluteLift_step (p : Seed) (hp : p.good) (n : ℕ) (t : ℝ) (x : EntranceSample)
    (ht : -(n:ℝ) ≤ t)
    (he : ∀ n,(sequenceCut n x.1).1.generated)
    (hT : ∀ n,(x.1 (n+1)).1=(x.1 n).1 ∧
        (x.1 n).2=shift (((sequenceCut n x.1).1.inward (-((n+1:ℕ):ℝ))).rechart p.a p.σ p.b 1 (x.1 (n+1)).2)
          (normalHeight p (((sequenceCut n x.1).1.inward (-((n+1:ℕ):ℝ))).W 1))) :
    stopAbsoluteLift p n t x=stopAbsoluteLift p (n+1) t x := by
  have heq : (sequenceCut (n+1) x.1).1=(sequenceCut n x.1).1 :=
    congrArg decodePlane (hT n).1
  unfold stopAbsoluteLift
  rw [cutAbsoluteLift_step p hp n x he hT,shift_shift_window,heq]
  congr 1
  simp only [normalHeight_plane,Real.coe_toNNReal _ (by linarith : 0≤t+(n:ℝ)),
    NNReal.coe_one,Nat.cast_add,Nat.cast_one]
  rw [Real.coe_toNNReal _ (by linarith : 0≤t+((n:ℝ)+1))]
  have h1 : -((n:ℝ)+1)+1= -(n:ℝ) := by ring
  have h2 : -(n:ℝ)+(t+(n:ℝ))=t := by ring
  have h3 : -((n:ℝ)+1)+(t+((n:ℝ)+1))=t := by ring
  rw [h1,h2,h3]
  ring

theorem stopAbsoluteLift_eq (p : Seed) (hp : p.good) (n m : ℕ) (t : ℝ) (x : EntranceSample)
    (hnm : n ≤ m) (ht : -(n:ℝ) ≤ t)
    (he : ∀ n,(sequenceCut n x.1).1.generated)
    (hT : ∀ n,(x.1 (n+1)).1=(x.1 n).1 ∧
        (x.1 n).2=shift (((sequenceCut n x.1).1.inward (-((n+1:ℕ):ℝ))).rechart p.a p.σ p.b 1 (x.1 (n+1)).2)
          (normalHeight p (((sequenceCut n x.1).1.inward (-((n+1:ℕ):ℝ))).W 1))) :
    stopAbsoluteLift p n t x=stopAbsoluteLift p m t x := by
  induction m,hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [ih,stopAbsoluteLift_step p hp m t x _ he hT]
    have h : (n:ℝ) ≤ m := by exact_mod_cast hm
    linarith

end IGBlueprint.Lib.N21_2
