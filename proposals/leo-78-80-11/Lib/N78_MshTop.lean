import IGBlueprint.Lib.N78_MshWrd
import IGBlueprint.Lib.N78_MshLne
import IGBlueprint.Lib.N78_MocMea
import IGBlueprint.Lib.N78_MomTxt
import IGBlueprint.Lib.N78_McoLim
import IGBlueprint.Lib.N78_MspSpc

/-!
# Node 78.1, `ShapeStep`

`shape_ae`: for the word of two weights at the origin the continuation is almost surely a simple curve from the end of the seed line to the pole, in the closed half-plane.
In one fibre of the seed line the continuation is the image of the boundary line of one legal word (`N78_Moc.chord_fib`), which avoids the near bank and the other corner.
`shapeStep : ShapeStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Msh

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N62_7Fin (Slit)

variable {q A B : ℝ} {z : ℂ}

/-- The curve `C` is simple, from the end of `L` to the pole, in the closed half-plane. -/
def Shaped (L C : Curve) : Prop := C.Simple ∧ C.run 0 = L.finish ∧ C.run 1 = pole ∧ C.trace ⊆ closure half

theorem meas_shaped : MeasurableSet {x : Curve × Curve | Shaped x.1 x.2} := by
  have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have h1 : MeasurableSet {x : Curve × Curve | x.2.Simple} := measurable_snd N4_5I.measurableSet_simple
  have h2 : MeasurableSet {x : Curve × Curve | x.2.run 0 = x.1.finish} :=
    measurableSet_eq_fun ((N1_1.measurable_run 0).comp measurable_snd) (N43_3Fin.measurable_finish.comp measurable_fst)
  have h3 : MeasurableSet {x : Curve × Curve | x.2.run 1 = pole} := ((N1_1.measurable_run 1).comp measurable_snd) (measurableSet_singleton _)
  have h4 : MeasurableSet {x : Curve × Curve | x.2.trace ⊆ closure half} := measurable_snd N12_1Fin.measurableSet_sub
  exact h1.inter (h2.inter (h3.inter h4))

/-- The near bank and the far corner, seen from the corner `s`. -/
theorem offsets {L : Curve} {x p : ℝ} {e : Side → ℝ} (S : Slit L z x e p) (s : Side) : 0 < s.opp.sign * (p - e s) ∧ e s.opp - e s ≠ 0 := by
  obtain ⟨m1, m2⟩ := S.mid
  cases s
  · exact ⟨by show 0 < (1 : ℝ) * _; linarith, by show e .right - e .left ≠ 0; linarith [m1, m2] |> fun h => (sub_pos.2 (m1.trans m2)).ne'⟩
  · exact ⟨by show 0 < (-1 : ℝ) * _; linarith, by show e .left - e .right ≠ 0; exact (sub_neg.2 (m1.trans m2)).ne⟩

/-- **The shape of the continuation.** -/
theorem shape_ae (hq : flowing q) (hw : (Word.adjacent A B).legal) (hz : z ∈ H) : ∀ᵐ h ∂(Word.adjacent A B).field q,
    Goes (arr q (Word.adjacent A B) z h) → Shaped (arr q (Word.adjacent A B) z h).stem (contLine q (Word.adjacent A B) z h) := by
  set w := Word.adjacent A B with hwd
  have hj : ∀ᵐ h ∂w.field q, (arr q w z h).regularHit → (arr q w z h).jumpLaw := by
    have h := N62_1Fin.jumps (θ := 0) hq (N7_1H.stepsOf_valid q w) hz
    rwa [N43_2Fin.law_stepsOf w] at h
  have hstem : AEMeasurable (fun h => (arr q w z h).stem) (w.field q) :=
    (N62_5Fin.meas_crv (θ := 0) hq (N7_1H.stepsOf_valid q w) hz).aemeasurable.congr (N78_Moc.ae_stem hq hz)
  have hN : NullMeasurableSet {h | Goes (arr q w z h) → Shaped (arr q w z h).stem (contLine q w z h)} (w.field q) := by
    have h1 := (hstem.prodMk (aem_contLine hq hw hz)).nullMeasurableSet_preimage meas_shaped
    refine (congrArg (fun S => NullMeasurableSet S (w.field q)) (Set.ext fun h => ?_)).mp ((null_goes hq hz).compl.union h1)
    exact imp_iff_not_or.symm
  refine N43_5Fin.ae_of_fib (d := cod q w z) hN ?_
  filter_upwards [fibres (w := w) hq hz, hj] with h₀ F hj₀
  by_cases hG : Goes (arr q w z h₀)
  · obtain ⟨S, hc, hl, hs⟩ := F.goes hG
    obtain ⟨r1, r2⟩ := shape_word hq hw S (hj₀ hG.1) hG
    obtain ⟨o1, o2⟩ := offsets S (arr q w z h₀).chosen
    have h1 := ae_whole hq r1 o1 o2 r2
    rw [← hl] at h1
    have hY := (Uy_conf S (cor q w z h₀)).meas_pull hc
    filter_upwards [chord_fib hq hw F hG, F.same, hs, ae_of_ae_map hY.aemeasurable h1] with h a b c d hGh
    rw [← a.1] at d
    have h2 := image_whole S (arr q w z h₀).chosen d.1 d.2
    rw [contLine_eq hGh, b.2.1, c.1, Fy_map S _ d.1.2.2.2]
    exact h2
  · filter_upwards [F.same] with h a h' using absurd (a.2.2.1 h') hG

/-- The stem of the arrival is the seed line (as `N78_Mom.ae_stem`, whose file cannot be imported here). -/
theorem stem_seed {w : Word} (hq : flowing q) (hz : z ∈ H) : ∀ᵐ h ∂w.field q, (arr q w z h).stem = E3.seedCurve q w z 0 h := by
  obtain ⟨hv, -, -⟩ := n43_2 q 0 (N7_1H.stepsOf q w) z hq (N7_1H.stepsOf_valid _ _) hz
  have hs : E3.SeedLine q w z 0 (halfRay q 0 (N7_1H.stepsOf q w) z) := by
    refine ⟨hv.1, ?_⟩
    have hm : (N7_1H.stepsOf q w).mean = w.mean q := by
      show Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension (w.heights q) (N7_1H.marksF w : Set ℝ)) = _
      rw [N7_1H.coe_marksF]
      rfl
    have h1 := Eq.mp (ite_eq_right (c := (Background.proper hWin (N7_1H.stepsOf q w).mean).U = ⊤) N25_6Fin.hWin_ne_top) hv.2.2.2
    rw [N43_2Fin.law_stepsOf w, hm] at h1
    exact h1
  filter_upwards [N78_Mco.seedLine_unique hq hz hs (N78_Msp.seedLine_all hq w hz 0)] with h h1
  show Ray.limitPath hWin z (halfRay q 0 (N7_1H.stepsOf q w) z h) = _
  rw [h1]; rfl

/-- **`ShapeStep`.** -/
theorem shapeStep : N78_Mom.ShapeStep := by
  intro p hp j z hz
  have hl := moving_legal hp j
  filter_upwards [stem_seed (w := movingWord p j) hp.1 hz, (by
    cases j
    · exact shape_ae hp.1 hl hz
    · exact shape_ae hp.1 hl hz : ∀ᵐ h ∂(movingWord p j).field p.q,
      Goes (arr p.q (movingWord p j) z h) → Shaped (arr p.q (movingWord p j) z h).stem (contLine p.q (movingWord p j) z h))] with h a b hG
  rw [← a]; exact b hG

end IGBlueprint.Lib.N78_Msh
