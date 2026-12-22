import IGBlueprint.RealReadings
import IGBlueprint.S59SideData
import IGBlueprint.Lib.N59_2DeckRead
import IGBlueprint.Lib.N59_2CrosscutActual
import IGBlueprint.Lib.N59_2JoinedCalibration

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! The angle, not just its class modulo a turn, is shared.
At an interior joint, B is the physical boundary history and
Y the remainder lifted back from the chosen opening. -/

def Curve.joinedWord (A B Y : Curve) (u : ℂ) :=
  let P := coverOut u
  let T := Y.map P
  A.liftedStem u ∧ (A.map P).commonIncoming B 1 1 ∧
    B.start ∈ frontier half ∧ B.finish = T.start ∧
    T.Simple ∧ T.finish = pole ∧ T.trace ∩ B.trace = {B.finish} ∧
    pt (-u⁻¹) ∉ T.trace ∧ Y.Simple ∧ Y.trace ⊆ closure half ∧
    Y.start = A.finish ∧ Y.finish = pole ∧ ContinuousOn P Y.trace ∧
    Y.trace ∩ A.trace = {A.finish}

/-- Which of the two real half-intervals is incident on the
component leading onward from the end of a crosscut? -/
def Curve.outGoing (C : Curve) (x : ℝ) (s : Side) :=
  ∃ V ∈ C.faces, pole ∈ closure V ∧
    ∃ ε > 0, ∀ t ∈ Ioo 0 ε, realPt (x+s.sign*t) ∈ closure V

def firstLandingDirection (A : Curve) :=
  ∀ C : Curve, A.Prefix C → Crosscut half C →
    ∀ x : ℝ, C.finish = realPt x →
      (∀ s : Side, C.outGoing x s ↔ x ∈ s.ray) ∧
      ∀ Y : Curve, Y.Simple → Y.start = C.finish → Y.finish = pole →
        Y.trace ⊆ closure half → C.trace ∩ Y.trace = {C.finish} →
          ∃ V ∈ C.faces, pole ∈ closure V ∧ Y.trace ⊆ closure V

/-- 59.2. The seed in the outward frame is -1/u. The comparison
uses only the physical literal readings of the incoming passage.
It therefore also covers a later fresh joint of a genuine word. -/
theorem n59_2 (k φ : ℝ) (u : ℂ) (h : HField) (A : Curve)
    (hk : flowing k) (hu : u ∈ H) (ha : A.liftedStem u) :
    Lift H (localCoord (coverOut u)) coverArgument ∧
    (A.openTrace ⊆ half →
      (∀ n : ℤ, ∀ b, A.coverRead k u h b →
        (A.map (coverShift n)).coverRead k u h (fun s => b s-n*period k)) ∧
      {n : ℤ | (A.map (coverShift n)).calibratedAt k φ u h}.Subsingleton ∧
      (A.calibratedAt k φ u h → firstLandingDirection A)) ∧
    ∀ (n : ℤ) (B Y : Curve), (A.map (coverShift n)).joinedWord B Y u →
      B.trueRead k h (flankHeights k φ) →
        (A.map (coverShift n)).calibratedAt k φ u h := by
  refine ⟨IGBlueprint.Lib.N59_2.cover_out_lift hu, fun hopen => ⟨IGBlueprint.Lib.N59_2.deck_coverRead_shift hu ha hopen k h, ?_, ?_⟩, ?_⟩
  · apply IGBlueprint.Lib.N59_2.calibrated_indices_unique hk
    intro m n b hr
    obtain ⟨hm,ho⟩ := IGBlueprint.Lib.N59_2.coverShift_liftedStem hu ha hopen m
    exact IGBlueprint.Lib.N59_2.deck_coverRead_shift hu hm ho k h n b hr
  · intro _ C hc hC x h1
    obtain ⟨t,ht,he⟩ := hc
    have hA := ha.2.1
    have h0 : C.start=realPt 0 := by
      rw [←he,IGBlueprint.Lib.N1_1J.part_start] at hA
      exact hA
    exact IGBlueprint.Lib.N59_2.crosscut_direction_actual hC h0 h1
  · intro n B Y hj hb
    exact IGBlueprint.Lib.N59_2.joined_word_calibrated hu hj hb

end IGBlueprint
