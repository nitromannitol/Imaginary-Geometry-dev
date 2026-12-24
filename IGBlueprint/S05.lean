import IGBlueprint.Boundary
import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N5_3Complete
import IGBlueprint.Lib.N5_2Complete
import IGBlueprint.Lib.N5_4CorridorLaw
import IGBlueprint.Lib.N4_1ExperimentEquivActual
import IGBlueprint.Lib.N5_3Closed

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 5.1. Missing an interval includes the last point of a killed stage. -/
theorem n5_1 (k : ℝ) (w : Word) (s : Side) (J : Set ℝ) (r : ℝ)
    (hk : ordinary k) (hw : w.ready) (hJ : OpenReading w s J r) (hr : avoid k ≤ r) :
    ∀ᵐ c ∂chordal k w, Disjoint c.realTrace J := by
  exact Lib.N5_1Full.n5_1_full k w s J r hk hw hJ hr

/-- 5.2. The local assertion has only base legality. Translate both directed
curves before using the clock labels of the pocket. Either order of u and v. -/
theorem n5_2 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (k u v θ : ℝ) (hk : flowing k) (huv : u ≠ v) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (A B : Ω → Curve) (hA : BoundaryLine k b u θ P h A) (hB : BoundaryLine k b v θ P h B) :
    ((b.word k u θ).legal → (b.word k v θ).legal →
      ∀ᵐ ω ∂P, NoMeeting (A ω) (B ω) ∨ FirstJoin (A ω) (B ω)) ∧
    (∀ᵐ ω ∂P, ∀ p : Pocket, StrictBase (A ω) p u v (b.word k v θ) →
      JoinsInside ((A ω).map (translate (-u))) ((B ω).map (translate (-u))) p) := by
  exact Lib.N5_2.n5_2_of_launch41 P hP k u v θ hk (fun N A B hN hA hB hAB => by
    have hE := Lib.N4_1.experiment_equiv_actual_record hk.1 hN hA hB hAB
    exact ⟨hE, Lib.N4_1.agreement_common hk.1 hN hA hB hE⟩)
    huv b hb h hh A B hA hB

/-- 5.3. Absorb the higher angle in h, and subtract d for the other level.
Below four d is (θL-θR)χ. At four use the actual additive height difference. -/
theorem n5_3 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (k d : ℝ) (hk : ordinary k) (hd : 0 < d) (wL wR : Word)
    (hL : wL.legal) (hR : wR.legal) (hw : DiffBy k d wL wR)
    (h4 : k = 4 → Raywise wL ∧ Raywise wR)
    (h : Ω → HField) (L R : Ω → Curve) (hl : PathOf k wL P h L)
    (hr : PathOf k wR P (fun ω => shift (h ω) (-d)) R) :
    Conditional P L (fun ω => (R ω, shift (h ω) (-d))) (ReadsSecond k .right wR (d / lam k - 2)) ∧
    Conditional P R (fun ω => (L ω, h ω)) (ReadsSecond k .left wL (d / lam k - 2)) := by
  exact IGBlueprint.Lib.N5_3Fin.n5_3 P hP k d hk hd wL wR hL hR hw h4 h L R hl hr

/-- 5.4. Relative neighborhoods are expressed by their ambient open sets.
The landing may itself kill the stage. -/
theorem n5_4 (k : ℝ) (w : Word) (hk : flowing k) (hw : w.ready)
    (s : Side) (J : Set ℝ) (r : ℝ) (hJ : OpenReading w s J r) (hj : Disjoint J w.marks)
    (hr : r ∈ Ioo (crit k) (avoid k))
    (a : Curve) (ha : Crosscut half a) (h0 : a.start = pt 0) (h1 : a.finish ∈ realPt '' J)
    (T U : Region) (hT : IsOpen T) (ht : a.trace ⊆ T) (hU : U ∈ 𝓝 (pt 0)) :
    Positive (chordal k w) {c | ConfinedLanding c J T U (∀ e, w.cum e 0 = 0)} := by
  exact Lib.N5_4.n5_4_of_launch41 k w hk hw (fun q hq N A B hN hA hB hAB => by
    have hE := Lib.N4_1.experiment_equiv_actual_record hq.1 hN hA hB hAB
    exact ⟨hE, Lib.N4_1.agreement_common hq.1 hN hA hB hE⟩)
    s J r hJ hj hr a ha h0 h1 T U hT ht hU

end IGBlueprint
