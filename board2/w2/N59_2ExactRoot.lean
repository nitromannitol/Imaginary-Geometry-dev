import IGBlueprint.S59Deck
import IGBlueprint.Lib.N59_2DeckRead
import IGBlueprint.Lib.N59_2CrosscutActual
import IGBlueprint.Lib.N59_2JoinedCalibration

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N59_2

theorem before_landing_exact (k φ : ℝ) (u : ℂ) (h : HField) (A : Curve)
    (hk : flowing k) (hu : u ∈ H) (ha : A.liftedStem u) :
    Lift H (localCoord (coverOut u)) coverArgument ∧
    (A.openTrace ⊆ half →
      (∀ n : ℤ, ∀ b, A.coverRead k u h b →
        (A.map (coverShift n)).coverRead k u h (fun s => b s-n*period k)) ∧
      {n : ℤ | (A.map (coverShift n)).calibratedAt k φ u h}.Subsingleton ∧
      (A.calibratedAt k φ u h → firstLandingDirection A)) := by
  refine ⟨cover_out_lift hu, fun hopen => ⟨deck_coverRead_shift hu ha hopen k h, ?_, ?_⟩⟩
  · apply calibrated_indices_unique hk
    intro m n b hr
    obtain ⟨hm,ho⟩ := coverShift_liftedStem hu ha hopen m
    exact deck_coverRead_shift hu hm ho k h n b hr
  · intro _ C hc hC x h1
    obtain ⟨t,ht,he⟩ := hc
    have hA := ha.2.1
    have h0 : C.start=realPt 0 := by
      rw [←he,N1_1J.part_start] at hA
      exact hA
    exact crosscut_direction_actual hC h0 h1

/-- Complete proof of the frozen 59.2 statement; exact root assembly. -/
theorem n59_2_exact (k φ : ℝ) (u : ℂ) (h : HField) (A : Curve)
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
  obtain ⟨hL,hBefore⟩ := before_landing_exact k φ u h A hk hu ha
  exact ⟨hL,hBefore,fun n B Y hj hb => joined_word_calibrated hu hj hb⟩

end IGBlueprint.Lib.N59_2
#print axioms IGBlueprint.Lib.N59_2.n59_2_exact
