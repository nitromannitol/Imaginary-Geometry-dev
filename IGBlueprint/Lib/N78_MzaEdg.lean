import IGBlueprint.Lib.N78_MhdLoc
import IGBlueprint.Lib.N79_1RulWtrTai
import IGBlueprint.Lib.N79_1PosTubEdg

/-!
# Node 78.1, `cx_mass`, `LandStep`: the lift of the landing on the edge of the last chamber

`edge_icc`: the edge of a chamber lies in one turn of the outer edge, which begins (or ends) at the end of the held crossing.
`receive_of`: so a point of the edge of the chamber which reads a disk angle of the receiver, up to full turns, is in the lifted receiver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mza

open IGBlueprint IGBlueprint.Lib N29_1 N29_5Fin
open IGBlueprint.Lib.N79_1RulHld (Arm Side1 closure_pt)
open IGBlueprint.Lib.N79_1Cross (ext)

attribute [-instance] IGBlueprint.curveTopology

variable {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber} {e M Y : ℝ}

theorem side_ext (P : Arm A e M Y) : Side1 (ext A) 1 M Y :=
  ⟨P.proper, fun _ ht => P.re_lt ht, fun _ ht => P.ext_right ht⟩

/-- The edge of a chamber is in one turn at the end of the held crossing. -/
theorem edge_icc (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) {y : ℝ}
    (h : pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I) ∈ closure D.U) :
    (second = true → y ∈ Icc (value A.finish).im ((value A.finish).im + fullTurn)) ∧
      (second = false → y ∈ Icc ((value A.finish).im - fullTurn) (value A.finish).im) := by
  obtain ⟨-, -, ⟨a, P⟩, -⟩ := N78_Mhd.exists_seat hI o
  have ha : (value A.finish).im = a := by
    rw [P.finish]
    show ((I.modulus : ℂ) + (a : ℂ) * Complex.I).im = a
    simp
  have h1 : (I.modulus : ℂ) + (y : ℂ) * Complex.I ∈ closure (I.gap A second) := closure_pt.1 (closure_mono hD.2.2.1 h)
  have hre : ((I.modulus : ℂ) + (y : ℂ) * Complex.I).re = I.modulus := by simp
  have him : ((I.modulus : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  rw [ha]
  refine ⟨fun hs => ?_, fun hs => ?_⟩ <;> subst hs
  · have hG : I.gap A true = Gap (ext A) (ext (AnnularCut.liftShift A 1)) := by
      unfold Gap; rw [N79_1RulHld.down_congr (P.range_shift 1)]; rfl
    have h2 := (N79_1RulWtr.edge_gap (side_ext P) (side_ext (P.shift 1)) hre).2 (hG ▸ h1)
    rw [him] at h2
    simpa using h2
  · have hG : I.gap A false = Gap (ext (AnnularCut.liftShift A (-1))) (ext A) := by
      unfold Gap; rw [N79_1RulHld.up_congr (P.range_shift (-1))]; rfl
    have h2 := (N79_1RulWtr.edge_gap (side_ext (P.shift (-1))) (side_ext P) hre).2 (hG ▸ h1)
    rw [him] at h2
    simpa [sub_eq_add_neg] using h2

/-- Full turns in an open turn. -/
theorem turn_zero {x y : ℝ} {k : ℤ} (hx : x ∈ Icc 0 fullTurn) (hy : y ∈ Ioo 0 fullTurn) (h : x = y + fullTurn * k) : k = 0 := by
  have h0 := N79_1Pos.turn_pos
  have h1 : fullTurn * (k : ℝ) < fullTurn * 1 := by linarith [hx.2, hy.1]
  have h2 : fullTurn * (-1) < fullTurn * (k : ℝ) := by linarith [hx.1, hy.2]
  have h3 : (k : ℝ) < 1 := lt_of_mul_lt_mul_left h1 h0.le
  have h4 : (-1 : ℝ) < k := lt_of_mul_lt_mul_left h2 h0.le
  have h5 : k < 1 := by exact_mod_cast h3
  have h6 : -1 < k := by exact_mod_cast h4
  omega

/-- **The lift of the landing.** -/
theorem receive_of {p : PairParameters} (hI : I.marked) (hM : I.outer.matched p) (o : I.ordered (if second then (A, B) else (B, A)))
    (hA : A.finish ∈ I.receive (!second)) (hD : D ∈ I.disks A second) {y θ : ℝ} {k : ℤ}
    (h : pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I) ∈ closure D.U) (hθ : θ ∈ I.outer.receivers second)
    (hy : I.edgeAngle y = θ + fullTurn * k) : pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I) ∈ I.receive second := by
  obtain ⟨h1, h2⟩ := edge_icc hI o hD h
  have hm := (I.edgeAngle_mono hI).monotone
  have ht : ∀ z : ℝ, I.edgeAngle (z + fullTurn) = I.edgeAngle z + fullTurn := fun z => by
    have := N79_1Pos.edge_turns hI z (-1)
    simpa using this
  have ht' : ∀ z : ℝ, I.edgeAngle (z - fullTurn) = I.edgeAngle z - fullTurn := fun z => by
    have := N79_1Pos.edge_turns hI z 1
    simpa using this
  have him : (value (pt ((I.modulus : ℂ) + (y : ℂ) * Complex.I))).im = y := by
    show ((I.modulus : ℂ) + (y : ℂ) * Complex.I).im = y
    simp
  refine ⟨⟨_, by simp, rfl⟩, ?_⟩
  rw [him]
  have hA2 := hA.2
  set a := (value A.finish).im with ha
  suffices h7 : k - I.outer.offsets second = 0 by
    have h8 : (k : ℝ) = I.outer.offsets second := by exact_mod_cast sub_eq_zero.1 h7
    rw [hy, h8, add_sub_cancel_right]; exact hθ
  cases second
  · have h3 := h2 rfl
    have h4 := hM.1 θ hθ _ hA2
    have h5 := hm h3.1
    have h6 := hm h3.2
    rw [ht'] at h5
    have e : I.edgeAngle a - I.edgeAngle y = (I.edgeAngle a - (θ + fullTurn * I.outer.offsets false)) +
        fullTurn * ((-(k - I.outer.offsets false) : ℤ) : ℝ) := by rw [hy]; push_cast; ring
    have h7 := turn_zero (x := I.edgeAngle a - I.edgeAngle y) ⟨by linarith, by linarith⟩ (by simpa using h4) e
    omega
  · have h3 := h1 rfl
    have h4 := hM.1 _ hA2 θ hθ
    have h5 := hm h3.1
    have h6 := hm h3.2
    rw [ht] at h6
    have e : I.edgeAngle y - I.edgeAngle a = ((θ + fullTurn * I.outer.offsets true) - I.edgeAngle a) +
        fullTurn * ((k - I.outer.offsets true : ℤ) : ℝ) := by rw [hy]; push_cast; ring
    exact turn_zero (x := I.edgeAngle y - I.edgeAngle a) ⟨by linarith, by linarith⟩ (by simpa using h4) e

end IGBlueprint.Lib.N78_Mza
