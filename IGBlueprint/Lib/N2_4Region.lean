import IGBlueprint.Lib.N2_4Observable
import InteractingSLE.Spec.Sec4.Aux25Hit

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N2_4

open InteractingSLE InteractingSLE.Aux25

abbrev OneMarkState := StateE 0 1 × ℝ

/-- Up to exit, both gaps are positive, their ratio has an upper barrier, and the
distance of the force point from the passive point has a lower barrier. -/
def landingRegion (sk c a d R : ℝ) : Set OneMarkState :=
  {p | c ≤ gapU sk 0 p ∧ gapU sk 0 p ≤ a * gapX sk p ∧
    d ≤ pointDistance 0 p ∧ ‖p‖ ≤ R}

def landingExit (sk c a d R : ℝ) : Set OneMarkState :=
  {p | gapU sk 0 p ≤ c ∨ a * gapX sk p ≤ gapU sk 0 p ∨
    pointDistance 0 p ≤ d ∨ R ≤ ‖p‖}

theorem continuous_pointDistance : Continuous (pointDistance (nL := 0) (0 : Fin 1)) := by
  unfold pointDistance
  fun_prop

theorem isClosed_landingRegion {sk c a d R : ℝ} : IsClosed (landingRegion sk c a d R) := by
  have hU := continuous_gapU (nL := 0) sk (0 : Fin 1)
  have hX := continuous_gapX (nL := 0) (nR := 1) sk
  exact (isClosed_le continuous_const hU).inter
    ((isClosed_le hU (continuous_const.mul hX)).inter
      ((isClosed_le continuous_const continuous_pointDistance).inter
        (isClosed_le continuous_norm continuous_const)))

theorem isClosed_landingExit {sk c a d R : ℝ} : IsClosed (landingExit sk c a d R) := by
  have hU := continuous_gapU (nL := 0) sk (0 : Fin 1)
  have hX := continuous_gapX (nL := 0) (nR := 1) sk
  exact (isClosed_le hU continuous_const).union
    ((isClosed_le (continuous_const.mul hX) hU).union
      ((isClosed_le continuous_pointDistance continuous_const).union
        (isClosed_le continuous_const continuous_norm)))

theorem closure_compl_landingExit_subset {sk c a d R : ℝ} :
    closure (landingExit sk c a d R)ᶜ ⊆ landingRegion sk c a d R := by
  refine closure_minimal (fun p hp => ?_) isClosed_landingRegion
  simp only [landingExit, mem_compl_iff, mem_ofPred_eq, not_or, not_le] at hp
  exact ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩

theorem isCompact_landingRegion {sk c a d R : ℝ} : IsCompact (landingRegion sk c a d R) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_landingRegion
    (Metric.isBounded_closedBall (x := (0 : OneMarkState)) (r := R) |>.subset fun p hp => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hp.2.2.2)

theorem landingRegion_subset {sk c a d R : ℝ} (hc : 0 < c) (ha : a ∈ Ioo 0 1) :
    landingRegion sk c a d R ⊆ scaleRegion sk 0 := by
  intro p hp
  have hu := hc.trans_le hp.1
  have hax := hu.trans_le hp.2.1
  have hx : 0 < gapX sk p := (mul_pos_iff_of_pos_left ha.1).1 hax
  exact ⟨hu, hp.2.1.trans_lt (mul_lt_of_lt_one_left hx ha.2)⟩

theorem ratio_le_of_landingRegion {sk c a d R : ℝ} (hc : 0 < c) (ha : a ∈ Ioo 0 1)
    {p : OneMarkState} (hp : p ∈ landingRegion sk c a d R) : gapRatio sk 0 p ≤ a :=
  (div_le_iff₀ (gapX_pos (landingRegion_subset hc ha hp))).2 hp.2.1

theorem tPsi_eq_on_landingRegion {sk c a d R ρ : ℝ} (hc : 0 < c) (ha : a ∈ Ioo 0 1)
    (hρ : -2 < ρ) {p : OneMarkState} (hp : p ∈ landingRegion sk c a d R) :
    let v := tPsi sk ρ c p
    v.2.1 0 - v.1 = (2 + ρ) / gapU sk 0 p ∧
      v.2.2.2 - v.1 = 2 / gapX sk p + ρ / gapU sk 0 p := by
  have hXc := hp.1.trans (landingRegion_subset hc ha hp).2.le
  constructor
  · show Bessel.regDrift (2 + ρ) c (gapU sk 0 p) - 0 = _
    rw [Bessel.regDrift_of_le hp.1, sub_zero]
  · show Bessel.regDrift 2 c (gapX sk p) + ρ / (2 + ρ) *
      Bessel.regDrift (2 + ρ) c (gapU sk 0 p) - 0 = _
    rw [Bessel.regDrift_of_le hp.1, Bessel.regDrift_of_le hXc, sub_zero]
    field_simp [show 2 + ρ ≠ 0 by linarith]

end IGBlueprint.Lib.N2_4
