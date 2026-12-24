import IGBlueprint.Lib.N78_LshFinCut
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N46_1LoopCurves

/-!
# `LiftShift` of 78.1: one path of the pair

`shifted`: two paths in the strip of a cut with the same image, a part of a path `C` which does not come back to the start of the stub, whose
starts differ by `k` turns, differ by `k` turns.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_LshFin

variable {I : AnnularCut} {μ : ℝ → ℝ} {A B C : Curve} {α β : ℝ}

theorem ofFun_run (c : Curve) : Curve.ofFun c.run = c := by
  rw [N1_2.ofFun_eq_ofRaw (q := c.rep) fun u => (N1_2.run_eq_rep c u).symm]
  exact N1_2.ofRaw_rep (N4_3Rep.hasRep c)

theorem part_cont (C : Curve) (α β : ℝ) : ContinuousOn (fun s => C.run (α + (β - α) * s)) (Icc 0 1) :=
  ((N17_2Window.continuous_run C).comp (by fun_prop)).continuousOn

/-- The piece is not a point. -/
theorem ends_ne (H : Banks I.logPoint I.stub.run μ fullTurn I.driver I.force I.modulus) (hI : I.marked) (hA : Good I A)
    (eA : A.map (I.logPoint ∘ value) = C.part α β) : α ≠ β := by
  rintro rfl
  have mv := H.no_const hA.cont hA.inj fun t ht => hA.re_lt ht
  have inn := inner (hA.image_cont hI) (part_cont C α α) mv eA
  have key : ∀ t ∈ Ioo (0:ℝ) 1, I.logPoint (value (A.run t)) = C.run α := fun t ht => by
    obtain ⟨s, -, h⟩ := inn t ht
    rw [h, sub_self, zero_mul, add_zero]
  refine mv (1/4) (1/2) (by norm_num) (by norm_num) (by norm_num) fun r hr => ?_
  exact (key r ⟨by linarith [hr.1], by linarith [hr.2]⟩).trans (key _ ⟨by norm_num, by norm_num⟩).symm

theorem shifted (H : Banks I.logPoint I.stub.run μ fullTurn I.driver I.force I.modulus) (hI : I.marked) (hA : Good I A) (hB : Good I B)
    (eA : A.map (I.logPoint ∘ value) = C.part α β) (eB : B.map (I.logPoint ∘ value) = C.part α β)
    (h0 : ∀ s ∈ Ioo (0:ℝ) 1, C.run (α + (β - α) * s) ≠ I.stub.run 0)
    {k : ℤ} (hst : value (B.run 0) = value (A.run 0) + (k * fullTurn : ℝ) * Complex.I) : B = AnnularCut.liftShift A k := by
  obtain ⟨θ, t1, t2, t3, t4, t5, t6⟩ := H.pair hA.cont hB.cont hA.inj hB.inj (fun t ht => hA.re_lt ht) (fun t ht => hB.re_lt ht)
    (hA.image_cont hI) (hB.image_cont hI) (part_cont C α β) eA eB h0 (fun t ht m => hA.tip_free ht m) (by rw [hA.re_one]; exact hI.2.2.2.1) hst
  have e : EqOn (B.run ∘ θ) (atInfinity (deck k) ∘ A.run) unitInterval := fun t ht => by
    show B.run (θ t) = atInfinity (deck k) (A.run t)
    rw [← hB.pt_value (t3 ht), ← hA.pt_value ht]
    show pt _ = pt (deck k (value (A.run t)))
    rw [t6 t ht]
    unfold deck
    congr 1; push_cast; ring
  show B = Curve.ofFun (atInfinity (deck k) ∘ A.run)
  rw [← N46_1.ofFun_congr e, StrongMarkov.ofFun_comp' (N17_2Window.continuous_run B).continuousOn t3 t2 t1 t4 t5, ofFun_run]

/-- A time inside a part, between two times of the unit interval. -/
theorem inside_unit (ha : α ∈ Icc (0:ℝ) 1) (hb : β ∈ Icc (0:ℝ) 1) (hne : α ≠ β) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    α + (β - α) * s ∈ Ioo (0:ℝ) 1 := by
  have h1 : 0 < 1 - s := by linarith [hs.2]
  have e : α + (β - α) * s = α * (1 - s) + β * s := by ring
  rw [e]
  rcases lt_or_gt_of_ne hne with h | h
  · constructor <;> nlinarith [mul_nonneg ha.1 h1.le, mul_pos (lt_of_le_of_lt ha.1 h) hs.1, mul_lt_mul_of_pos_right (h.trans_le hb.2) h1,
        mul_le_mul_of_nonneg_right hb.2 hs.1.le]
  · constructor <;> nlinarith [mul_nonneg hb.1 hs.1.le, mul_pos (lt_of_le_of_lt hb.1 h) h1, mul_lt_mul_of_pos_right (h.trans_le ha.2) hs.1,
        mul_le_mul_of_nonneg_right ha.2 h1.le]

end IGBlueprint.Lib.N78_LshFin
