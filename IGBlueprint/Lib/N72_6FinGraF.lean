import IGBlueprint.Lib.N72_6FinGraA
import IGBlueprint.Lib.N72_6FinPtA
import IGBlueprint.Lib.N72_3FinRfl
import IGBlueprint.Lib.N72_3FinNulRim
import IGBlueprint.Lib.N72_0FinRot
import IGBlueprint.Lib.N68_3FinRot

/-!
# Node 72.6, `GraphStep`: the banks as a frame of the turned path

The path of the cone starts at `1`, and the cover `coneProjection` is `-coverDisk I`. So the path turned by `π` is read in the half-plane from the point `I`.
`frame_of`: a shape is a frame (`N64_8Fin.Frame`) of the turned path if the turned path has no piece on a simple arc.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Gra
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N57_2Fin (liftC)

/-- The path turned by `π`. -/
def tr (r : Radial) : Radial := ⟨fun t => π + r.W t, fun i t => π + r.V i t, r.life⟩

variable {r : Radial}

theorem tr_gen (hA : AllGen r.W) : AllGen (tr r).W := N68_3Fin.allGen_turn hA π

theorem tr_tip (hA : AllGen r.W) (t : ℝ≥0) : (tr r).tip t = cis π * r.tip t := N61_2Fin.tip_rot hA.cont (hA.gen0 t) π

theorem tr_whole (hw : Whole r) (hA : AllGen r.W) : Whole (tr r) := by
  have hB := tr_gen hA
  have h1 : (tr r).tip = fun t => cis π * r.tip t := funext (tr_tip hA)
  refine ⟨hw.life, ⟨?_, fun t _ => hB.gen0 t⟩, ?_, hB.cont⟩
  · rw [h1]; exact (continuous_const.mul hw.tip_cont).continuousOn
  · rw [h1]; simpa using hw.lim.const_mul (cis π)

theorem tr_lift (hA : AllGen r.W) : liftC (tr r) = liftC r :=
  N72_0Fin.Vis.lift_add (c := π) hA (tr_gen hA) (funext fun _ => add_comm _ _)

theorem tr_start (h0 : r.W 0 = 0) : (tr r).W 0 = 2 * Complex.I.arg := by
  show π + r.W 0 = _; rw [h0, Complex.arg_I]; ring

/-- The lift of the path of the cone. -/
theorem lift_tr {p : ConeProfile} {x : DiskPair} (hw : Whole x.1) (hA : AllGen x.1.W) (h0 : x.1.W 0 = 0) : p.lift x = liftC (tr x.1) := by
  rw [tr_lift hA]
  have e0 : x.1.W 0 = 2 * (1 : ℂ).arg := by rw [h0, Complex.arg_one, mul_zero]
  exact ((N72_3Fin.lift_spec hw hA h0 p x.2).2.2 _ (N72_3Fin.lifts_iff.2 (N57_2Fin.lift_ok hw hA 1 e0).1)).symm

/-- **A shape is a frame of the turned path.** -/
theorem frame_of {p : ConeProfile} {x : DiskPair} {Z : BankPair} (h : shape p x Z) (hw : Whole x.1) (hA : AllGen x.1.W) (h0 : x.1.W 0 = 0)
    (hR : N64_8Fin.Rough (tr x.1)) : N64_8Fin.Frame Complex.I (tr x.1) (p.lift x) Z := by
  obtain ⟨-, -, ⟨h1, h2, h3, -⟩, -, h5, h6, -⟩ := h
  have hin : ∀ {a b : Sph}, coverIn Complex.I a = coverIn Complex.I b → coverDisk Complex.I a = coverDisk Complex.I b := fun {a b} e =>
    N36_2Fin.inj_toHalf I_H e
  refine { hu := I_H, whole := tr_whole hw hA, gen := tr_gen hA, start := tr_start h0, rough := hR, lift := lift_tr hw hA h0, band := h1, fill := h2, inH := h3,
           inj := fun a ha b hb e => h5 ha hb (hin e), off := ?_ }
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
  obtain ⟨C, hC, haC⟩ := mem_iUnion₂.1 ha
  exact (SphereTopology.isComp_subset (h6 C hC) ⟨a, haC, rfl⟩).2 ⟨b, hb, hin e⟩

end IGBlueprint.Lib.N72_6Fin.Gra
