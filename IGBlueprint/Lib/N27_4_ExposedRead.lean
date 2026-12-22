import IGBlueprint.Lib.N27_4_OpenSlit
import IGBlueprint.Lib.N27_4_RecordedSlit
import IGBlueprint.Lib.N27_4_SlitPair
import IGBlueprint.Lib.N27_4_TwoReads
import IGBlueprint.Lib.N21_3Char

/-! The joint mean is odd across the exposed bank of each slit (Node 27.4, card 124). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem exposed_read {k c : ℝ} {w : Word} {s : ℝ≥0} (hs : 0 < s)
    {m : ℂ → ℝ} {P : Measure HField} [IsProbabilityMeasure P]
    {S : HField → Stage} {A B U : HField → Window} {M J : HField → HField}
    (ha : SlitData k w s c m P S A M)
    (hu : ∀ h, U h = A h ⊓ B h)
    {Z : Type} [MeasurableSpace Z] {R : HField → Z}
    (p : Z → Window) (hp : Measurable p) (hr : ∀ h, A h = p (R h))
    (hj : SplitMean (Background.proper hWin m) P (readSigma P R) id U J) :
    ∀ᵐ h ∂P, (S h).η s ∈ points (B h) → ExposedRead (S h) s (M h) (J h) := by
  obtain ⟨F, -, hF, hrec⟩ := recorded_slit hs ha.window ha.stage
    (ha.sample.mono fun h hh => ⟨hh.1, hh.2.1⟩)
  have r1 : Recorded P (readSigma P
      (fun h => (A h, (Background.proper hWin m).gauge.pin (M h)))) F :=
    hrec _ _ Prod.fst measurable_fst fun _ => rfl
  have r2 : Recorded P (readSigma P R) F := hrec Z R p hp hr
  have hsub : ∀ h, U h ≤ A h := fun h => by
    rw [hu h]
    exact inf_le_left
  have hq : ∀ q : {q : ℚ // 0 < (q : ℝ)}, ∀ᵐ h ∂P,
      MapsTo (F h) (halfDisk (q.1 : ℝ)) (points (U h)) →
        ∀ u ∈ Ioo (0 : ℝ) (q.1 : ℝ), oddAcross u (hvalue (J h - M h) ∘ F h) := by
    intro q
    refine odd_two_reads _ _ P (Background.proper hWin m) id M J A U F (q.1 : ℝ)
      (N21_3.readSigma_le _ _) (N21_3.readSigma_le _ _)
      (ae_of_all _ fun h => ⟨hsub h, ha.sub h⟩) ha.split hj r1 r2 ?_
    filter_upwards [ha.sample, hF] with h h1 h2
    rw [h1.2.1]
    exact open_slit h1.1 hs h2 q.2
  filter_upwards [ae_all_iff.2 hq, ha.sample, hF, ha.split.2.2.2.1, hj.2.2.2.1]
    with h h1 h2 h3 h4 h5 htip
  obtain ⟨q, hq0, hqm⟩ := slit_in_window h2.1 hs htip
  have hm : MapsTo (F h) (halfDisk (q : ℝ)) (points (U h)) := fun z hz => by
    have e : F h z = (S h).unzip s z := h3 hz.1
    rw [e, hu h]
    refine ⟨?_, (hqm hz).2⟩
    change (S h).unzip s z ∈ points (A h)
    rw [h2.2.1]
    exact (hqm hz).1
  obtain ⟨u, u1, u2, u3⟩ := h1 ⟨q, hq0⟩ hm ((q : ℝ) / 2) ⟨half_pos hq0, half_lt_self hq0⟩
  refine ⟨(q : ℝ) / 2, half_pos hq0, u, u1, fun z hz => ?_, u3⟩
  have hz' : z ∈ halfDisk (q : ℝ) := ⟨hz.1, Metric.ball_subset_ball (half_le_self hq0.le) hz.2⟩
  have e1 : u z = hvalue (J h - M h) (F h z) := u2 hz
  have e2 : hvalue (J h - M h) (F h z) = hvalue (J h) (F h z) - hvalue (M h) (F h z) :=
    difference_value (ha.sub h) (hsub h) h5 h4 (hm hz')
  have e3 : F h z = (S h).unzip s z := h3 hz.1
  rw [e3] at e1 e2
  exact e1.trans e2

end IGBlueprint.Lib.N27_4
