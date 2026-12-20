import IGBlueprint.Lib.N4_6SharedTail
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N4_6Lifted

/-! A raw initial interval of an oriented future determines an actual
canonical part of the original curve. The argument uses its common curve
clock and works even when the terminal trace is constant. -/

set_option autoImplicit false
noncomputable section

open Set Topology

namespace IGBlueprint.Lib.N4_6TailPrefix

open IGBlueprint IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.N4_5B
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N1_1

/-- The raw affine prefix of a path is its canonical curve prefix at the
corresponding clock time. -/
theorem raw_cut_eq_part {p : RawCurve} (hL : 0 < Curve.clock p 1) (α : unitInterval) :
    Curve.ofRaw (N6_1C.cut.curry (p,α)) = (Curve.ofRaw p).part 0 (Phi p α) := by
  have h := part_ofRaw hL (α := 0) (β := α) ⟨le_rfl,zero_le_one⟩ α.2 α.2.1
  rw [phr_zero hL] at h
  have hφ : phr p (α : ℝ) = (Phi p α : ℝ) := by unfold phr; rw [projIcc_of_mem zero_le_one α.2]
  rw [hφ] at h
  rw [h]
  symm
  apply N1_2.ofFun_eq_ofRaw
  intro u
  change p (N6_1C.tmul α u) = p (projIcc 0 1 zero_le_one (0+((α : ℝ)-0)*u))
  rw [sub_zero,zero_add]
  have hm : (α : ℝ)*(u : ℝ) ∈ unitInterval := unitInterval.mul_mem α.2 u.2
  rw [projIcc_of_mem zero_le_one hm]
  rfl

/-- Any raw prefix of a curve equal to the original oriented tail is
the part of the original curve from the same opening to an actual later
canonical parameter. -/
theorem raw_cut_of_tail {c : Curve} {p : RawCurve} {u : ℝ} (hu : u ∈ unitInterval)
    (hP : Curve.ofRaw p = c.part u 1) (hL : 0 < Curve.clock p 1)
    (hL' : 0 < Curve.clock (partP c u 1) 1) (α : unitInterval) :
    ∃ b ∈ Icc u 1, Curve.ofRaw (N6_1C.cut.curry (p,α)) = c.part u b ∧ c.run b = p α := by
  let q := partP c u 1
  have hq : Curve.ofRaw q = Curve.ofRaw p := by rw [← part_eq,hP]
  obtain ⟨β,hβ⟩ := Phi_surj q hL' (Phi p α)
  have he : Curve.ofRaw (N6_1C.cut.curry (p,α)) = Curve.ofRaw (N6_1C.cut.curry (q,β)) := by
    rw [raw_cut_eq_part hL,raw_cut_eq_part hL',hq,hβ]
  let b := u + (1-u)*(β : ℝ)
  have hb : b ∈ Icc u 1 := by
    change u ≤ u+(1-u)*(β : ℝ) ∧ u+(1-u)*(β : ℝ) ≤ 1
    constructor <;> nlinarith [hu.1,hu.2,β.2.1,β.2.2]
  have hqcut : Curve.ofRaw (N6_1C.cut.curry (q,β)) = c.part u b := by
    rw [part_eq]
    congr 1
    ext v
    change c.run (u+(1-u)*((β : ℝ)*(v : ℝ))) = c.run (u+(b-u)*(v : ℝ))
    congr 1
    dsimp [b]
    ring
  have heq := he.trans hqcut
  have hfin := congrArg Curve.finish heq
  rw [finish_ofRaw,IGBlueprint.Lib.N1_1J.part_finish] at hfin
  have hβ1 : N6_1C.tmul α 1 = α := Subtype.ext (by simp [N6_1C.tmul])
  change p (N6_1C.tmul α 1) = c.run b at hfin
  rw [hβ1] at hfin
  exact ⟨b,hb,heq,hfin.symm⟩

end IGBlueprint.Lib.N4_6TailPrefix
