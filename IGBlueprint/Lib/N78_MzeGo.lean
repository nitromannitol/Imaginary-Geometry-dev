import IGBlueprint.Lib.N78_MyuFro
import IGBlueprint.Lib.N78_MyuMea
import IGBlueprint.Lib.N78_MwkLnd

/-!
# Node 78.1, `EdgeStepJ`: the seed line goes on to infinity

`goes_on`: for almost every field with `Joined`, the seed line ends at infinity, or it lands on the wall with gap zero (`N78_MwkLand.landStep`) and the continuation, which is the rest of the
boundary line, leads from its end to infinity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mze
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Myu

attribute [-instance] IGBlueprint.curveTopology

/-- A line which goes on (`Goes`) lands with gap zero. -/
theorem gap_of {q : ℝ} {w : Word} {z : ℂ} {h : HField} {y : Sph} (hW : N62_2Fin.Wlk z (halfRay q 0 (N7_1H.stepsOf q w) z h) (halfPath q 0 (N7_1H.stepsOf q w) z h) y)
    (ht : (N78_Moc.arr q w z h).regularHit → (N62_2Fin.pas (N78_Moc.arr q w z h)).terminalIndex (N78_Moc.arr q w z h).x (N78_Moc.arr q w z h).index)
    (hG : N78_Moc.Goes (N78_Moc.arr q w z h)) : GapLands z (halfRay q 0 (N7_1H.stepsOf q w) z h) (N78_Moc.arr q w z h).x := by
  obtain ⟨g1, g2, g3⟩ := hG
  have h5 := ht g1
  set a := N78_Moc.arr q w z h with ha
  have hx : a.x ≠ 0 := fun h0 => by rw [h0, mul_zero] at g3; exact lt_irrefl _ g3
  have hidx : a.index = if 0 < a.x then 0 else 1 := by
    unfold Arrival.turns at g2
    unfold Arrival.chosen at g3
    by_cases h1 : a.index ≤ 0
    · rw [ite_eq_left h1] at g2 g3
      have h2 : 0 < a.x := by simpa [Side.sign] using g3
      rw [ite_eq_left h2]; omega
    · rw [ite_eq_right h1] at g2 g3
      have h2 : a.x < 0 := by simpa [Side.sign] using g3
      rw [ite_eq_right (not_lt.2 h2.le)]; omega
  refine ⟨hx, ?_, ?_⟩
  · have h6 := hW.clo.2.1
    rwa [show (halfPath q 0 (N7_1H.stepsOf q w) z h).finish = realPt a.x from g1.1.2.2] at h6
  · rw [hidx] at h5
    exact h5

/-- **The seed line goes on to infinity.** -/
theorem goes_on {p : PairParameters} (hp : p.good) (j σ : Bool) {zm zh : ℂ} (hm : zm ∈ H) {Cn : HField → Curve} (hC : Continued' p j σ zm zh Cn) :
    ∀ᵐ h ∂(movingWord p j).field p.q, N78_Myu.Joined (lineAt p j h) (seedCurve p.q (movingWord p j) zm 0 h) →
      GoesOn zm (three p j σ zm zh Cn h) := by
  have hq := hp.1
  have hv := N7_1H.stepsOf_valid p.q (movingWord p j)
  have h1 := N62_2Fin.ae_wlk (θ := 0) hq hv hm
  have h2 := N62_5Fin.ae_term (θ := 0) hq hv hm
  rw [N43_2Fin.law_stepsOf] at h1 h2
  filter_upwards [h1, h2, N78_MwkLand.landStep p hp j zm hm, N78_Mom.ae_chordX hq (N78_Mpk.moving_legal hp j), hC.2.1] with h ⟨y, a1⟩ a2 a3 a4 a5 hJ
  have hs : (lineAt p j h).Simple := a4.1
  have hM := N78_Myu.Joined.merged hs hJ
  have e : halfRay p.q 0 (N7_1H.stepsOf p.q (movingWord p j)) zm h = seedLine p.q (movingWord p j) zm 0 h := (congrFun (line_ray hm) h).symm
  by_cases hf : (seedCurve p.q (movingWord p j) zm 0 h).finish = pole
  · exact Or.inl hf
  refine Or.inr ⟨⟨_, e ▸ gap_of a1 a2 (a3 hM hf)⟩, ?_⟩
  obtain ⟨t, t', h0, h1, h2, h3⟩ := hJ
  have hX1 : (lineAt p j h).run 1 = pole := a4.2.1
  have hr := joined_rest hs hX1 h0 h1 h2 h3 (a5 hM)
  have h4 := (ends_joined h3).2
  constructor
  · show (Cn h).start = (seedCurve p.q (movingWord p j) zm 0 h).run 1
    rw [hr, N47_3Fin.run_part_zero, h4]
  · show (Cn h).finish = pole
    rw [hr, N47_3Fin.run_part_one, hX1]

end IGBlueprint.Lib.N78_Mze
