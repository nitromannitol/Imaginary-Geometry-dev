import IGBlueprint.Lib.N21_2StopLiftRead
import IGBlueprint.Lib.N22_1PosteriorRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N21_1Pair

theorem index_spec (e : PlaneRay) (t : ℝ) : e.U t-fracTurn (e.U t)=(e.index t:ℝ)*fullTurn := by
  obtain ⟨n,hn⟩ := N24_4.integer_angle (e.U t)
  have he : e.U t=fracTurn (e.U t)+(-n:ℤ)*fullTurn := by
    rw [hn,Int.cast_neg,fullTurn]
    ring
  have hi : e.U t=fracTurn (e.U t)+(e.index t:ℝ)*fullTurn := by
    unfold PlaneRay.index
    exact Classical.epsilon_spec (p:=fun i : ℤ=>e.U t=fracTurn (e.U t)+(i:ℝ)*fullTurn) ⟨-n,he⟩
  linarith

/-- The entrance assembly's real field at a cut uses the bank convention
of the driver at that cut. Transport to the fixed time-zero absolute lift
changes it by precisely the integer number of driver turns. -/
theorem selectedStopLift_absolute_transport (p : Seed) (hp : p.good) (t : EntranceSample→ℝ) (x : EntranceSample)
    (he : ∀ n,(sequenceCut n x.1).1.generated)
    (hnorm : (sequenceCut 0 x.1).1.normalized)
    (hT : ∀ n,(x.1 (n+1)).1=(x.1 n).1 ∧
        (x.1 n).2=shift (((sequenceCut n x.1).1.inward (-((n+1:ℕ):ℝ))).rechart p.a p.σ p.b 1 (x.1 (n+1)).2)
          (normalHeight p (((sequenceCut n x.1).1.inward (-((n+1:ℕ):ℝ))).W 1))) :
    selectedStopLift p t x=shift (selectedStopLift p (fun _=>0) x)
      (-( ((sequenceCut 0 x.1).1.index (t x)):ℝ)*p.r) := by
  let n := ⌈-(t x)⌉₊
  have ht : -(n:ℝ) ≤ t x := by linarith [Nat.le_ceil (-(t x))]
  have h0 : -(n:ℝ) ≤ (fun _ : EntranceSample=> (0:ℝ)) x := by dsimp; exact neg_nonpos.mpr (Nat.cast_nonneg n)
  have heq (j : ℕ) : (sequenceCut j x.1).1=(sequenceCut 0 x.1).1 := by
    induction j with
    | zero=>rfl
    | succ j ih=>exact (congrArg decodePlane (hT j).1).trans ih
  rw [selectedStopLift_eq p hp t x n ht he hT,selectedStopLift_eq p hp (fun _=>0) x n h0 he hT]
  unfold stopAbsoluteLift
  rw [shift_shift_window]
  congr 1
  rw [heq n]
  simp only [normalHeight_plane,Real.coe_toNNReal _ (by linarith : 0≤t x+(n:ℝ)),zero_add]
  rw [Real.coe_toNNReal _ (by positivity : 0≤(n:ℝ)),show -(n:ℝ)+(t x+n)=t x by ring,show -(n:ℝ)+(n:ℝ)=0 by ring]
  have hNorm : (sequenceCut 0 x.1).1.U 0=fracTurn ((sequenceCut 0 x.1).1.U 0) := hnorm
  have hZero : (sequenceCut 0 x.1).1.U 0-fracTurn ((sequenceCut 0 x.1).1.U 0)=0 := sub_eq_zero.mpr hNorm
  rw [hZero,index_spec]
  unfold fullTurn
  field_simp
  ring

end IGBlueprint.Lib.N22_1
