import IGBlueprint.Lib.N78_MccFib
import IGBlueprint.Lib.N78_MshTop

/-!
# Node 78.1: `CatchContStep`

The lines from all rational points near the end of the seed line, on the side away from the origin, run into the continuation near by. Fubini over the seed line, as in
`N78_Msh.shape_ae`; in one fibre the statement is `catch_det`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mcc

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N72_4Fin
open IGBlueprint.Lib.N42_1Fin (fib)
open IGBlueprint.Lib.N62_2Fin (Hyd)
open IGBlueprint.Lib.N65_1Fin (MarkSet)
open IGBlueprint.Lib.N59_2Fin (hf)

attribute [-instance] curveTopology

variable {q A B : ℝ} {z : ℂ}

/-- The samples of the lines from the rational points. -/
def Lines (q : ℝ) (w : Word) (U : TestFamily) (h : HField) : Prop := ∀ y : ℚ, ((N7_1H.stepsOf q w).word q y 0).ready → ∃ W β,
  (W, (β, moveField hWin (((y : ℚ) : ℝ):ℂ) 0 h)) ∈ U ∧ (N7_1H.stepsOf q w).line q y 0 h = β.map (translate (((y : ℚ) : ℝ) : ℂ))

theorem ae_lines (hq : flowing q) {U : TestFamily} (hU : MarkSet q U) (w : Word) : ∀ᵐ h ∂w.field q, Lines q w U h := by
  refine ae_all_iff.2 fun y => ?_
  by_cases hr : ((N7_1H.stepsOf q w).word q y 0).ready
  · have h1 := N79_1Clo.moved_law hq (N7_1H.stepsOf_valid q w) (x := y) (θ := 0) hr
    have hp := N14_1.pathOf_graphPath hq.1 hr.1 h1
    have h2 := hU.car.2.2 _ hr
    rw [← hp.2] at h2
    have h3 := ae_of_ae_map hp.1 h2
    rw [N43_2Fin.law_stepsOf w] at h3
    filter_upwards [h3] with h a _
    refine ⟨(N7_1H.stepsOf q w).word q y 0, graphPath q ((N7_1H.stepsOf q w).word q y 0) (pullAdd hWin (fun z => z + (((y : ℚ) : ℝ) : ℂ)) (fun _ => 0 * chi q) h), ?_, rfl⟩
    have e : moveField hWin (((y : ℚ) : ℝ):ℂ) 0 h = pullAdd hWin (fun z => z + (((y : ℚ) : ℝ) : ℂ)) (fun _ => 0 * chi q) h := by
      unfold moveField; rw [zero_mul]
    rw [e]; exact a
  · exact .of_forall fun h h' => absurd h' hr

/-- **One fibre.** -/
theorem catch_fib (hq : flowing q) (hw : (Word.adjacent A B).legal) {U : TestFamily} (hU : MarkSet q U) {h₀ : HField} (F : Fibre q (Word.adjacent A B) z h₀)
    (hG : Goes (arr q (Word.adjacent A B) z h₀)) (hj : (arr q (Word.adjacent A B) z h₀).jumpLaw) {γ : Ray}
    (hy : Hyd z γ (arr q (Word.adjacent A B) z h₀).stem (arr q (Word.adjacent A B) z h₀).x (arr q (Word.adjacent A B) z h₀).corners.1
      (arr q (Word.adjacent A B) z h₀).corners.2)
    (hl : ∀ᵐ h ∂fib ((Word.adjacent A B).field q) (cod q (Word.adjacent A B) z) h₀, Lines q (Word.adjacent A B) U h) :
    ∀ᵐ h ∂fib ((Word.adjacent A B).field q) (cod q (Word.adjacent A B) z) h₀, Goes (arr q (Word.adjacent A B) z h) →
      Ct q (Word.adjacent A B) h (arr q (Word.adjacent A B) z h).x (contLine q (Word.adjacent A B) z h) := by
  obtain ⟨S, hc, hlaw, hs⟩ := F.goes hG
  obtain ⟨f₀, hF, hF', hf₀, hcum⟩ := free_word hq hw S hj hG
  obtain ⟨r1, r2⟩ := N78_Msh.shape_word hq hw S hj hG
  set w := Word.adjacent A B with hwd
  set a := arr q w z h₀ with ha
  obtain ⟨o1, o2⟩ := N78_Msh.offsets S a.chosen
  have hY := (Uy_conf S (cor q w z h₀)).meas_pull hc
  have h1 := N78_Msh.ae_whole hq r1 o1 o2 r2
  rw [← hlaw] at h1
  have hp : HasLawOn (fib (w.field q) (cod q w z) h₀) (fun h => (graphPath q (contWord q w z h₀) (pullAdd hWin (Uy a.stem (cor q w z h₀)) (my q a.stem (cor q w z h₀)) h),
      pullAdd hWin (Uy a.stem (cor q w z h₀)) (my q a.stem (cor q w z h₀)) h)) (paired q (contWord q w z h₀)) :=
    N14_1.pathOf_graphPath hq.1 (N5_2.ready_of_legal r1).1 ⟨hY.aemeasurable, hlaw⟩
  -- the lines of the slit
  have h2 : ∀ᵐ p ∂paired q (contWord q w z h₀), ∀ y : ℚ, ∀ t : ℝ, 0 < a.chosen.sign * t → (hf a.stem ((t + a.port a.chosen : ℝ) : ℂ)).re = y →
      ∃ W' β', (W', (β', moveField hWin (t:ℂ) 0 p.2)) ∈ U ∧ Near p.1 t (β'.map (translate t)) := by
    refine ae_all_iff.2 fun y => ?_
    by_cases hv : ∃ t : ℝ, 0 < a.chosen.sign * t ∧ (hf a.stem ((t + a.port a.chosen : ℝ) : ℂ)).re = y
    · obtain ⟨t, t1, t2⟩ := hv
      filter_upwards [ae_near hq hU r1 hF' hf₀ t1] with p ⟨β, b1, b2⟩ t' t1' t2'
      have hni : ∀ s : ℝ, 0 < a.chosen.sign * s → s + a.port a.chosen ∉ Icc (a.port .left) (a.port .right) := fun s hs hm => by
        rcases (side_out S a.chosen hs).2 with h | h
        · exact absurd hm.1 (not_le.2 h)
        · exact absurd hm.2 (not_le.2 h)
      have e : t' = t := add_right_cancel (S.re_inj (hni t' t1') (hni t t1) (t2'.trans t2.symm))
      subst e
      exact ⟨_, β, b1, b2⟩
    · exact .of_forall fun p t t1 t2 => absurd ⟨t, t1, t2⟩ hv
  have h3 := ae_small hq r1 hcum
  rw [← hp.2] at h2 h3
  have hready : ∀ y : ℚ, 0 < a.chosen.sign * (y : ℝ) → ((N7_1H.stepsOf q w).word q y 0).ready := fun y hy =>
    N65_1Fin.ArmS.lw_ready hq.1 (hF.flat hy) hf₀
  filter_upwards [chord_fib hq hw F hG, F.same, hs, ae_of_ae_map hY.aemeasurable h1, ae_of_ae_map hp.1 h2, ae_of_ae_map hp.1 h3, hl]
    with h a' b c d e f g hGh
  have k := catch_det (σ := a.chosen) (w := w) hU S hy hG.2.2 d.1.2.2.2 d.1.2.1 o1 d.2.1 f e fun y hy => ⟨hready y hy, g y (hready y hy)⟩
  have ex : (arr q w z h).x = a.x := by
    show (value (arr q w z h).stem.finish).re = (value a.stem.finish).re
    rw [b.2.1]
  rw [ex, contLine_eq hGh, b.2.1, c.1, Fy_map S _ (a'.1 ▸ d.1.2.2.2), a'.1]
  exact k

/-- **All lines near the end of the seed line run into the continuation**, for the word of two weights. -/
theorem catch_ae (hq : flowing q) (hw : (Word.adjacent A B).legal) (hz : z ∈ H) : ∀ᵐ h ∂(Word.adjacent A B).field q,
    Goes (arr q (Word.adjacent A B) z h) → Ct q (Word.adjacent A B) h (arr q (Word.adjacent A B) z h).x (contLine q (Word.adjacent A B) z h) := by
  set w := Word.adjacent A B with hwd
  have hb := N7_1H.stepsOf_valid q w
  obtain ⟨U, hU⟩ := N65_1Fin.exists_markSet hq
  have hj : ∀ᵐ h ∂w.field q, (arr q w z h).regularHit → (arr q w z h).jumpLaw := by
    have h := N62_1Fin.jumps (θ := 0) hq hb hz
    rwa [N43_2Fin.law_stepsOf w] at h
  have hy : ∀ᵐ h ∂w.field q, (arr q w z h).regularHit →
      Hyd z (arr q w z h).ray (arr q w z h).stem (arr q w z h).x (arr q w z h).corners.1 (arr q w z h).corners.2 := by
    obtain ⟨M, -, -, h⟩ := N62_5Fin.ae_core (θ := 0) hq hb hz
    rw [N43_2Fin.law_stepsOf w] at h
    exact h.mono fun h a b => (a b).hyd
  have hstem : AEMeasurable (fun h => (arr q w z h).stem) (w.field q) :=
    (N62_5Fin.meas_crv (θ := 0) hq hb hz).aemeasurable.congr (N78_Moc.ae_stem hq hz)
  have hx : AEMeasurable (fun h => (arr q w z h).x) (w.field q) :=
    N43_3Fin.measurable_re.comp_aemeasurable (N43_3Fin.measurable_finish.comp_aemeasurable hstem)
  have hN : NullMeasurableSet {h | Goes (arr q w z h) → Ct q w h (arr q w z h).x (contLine q w z h)} (w.field q) := by
    refine (congrArg (fun S => NullMeasurableSet S (w.field q)) (Set.ext fun h => ?_)).mp ((null_goes hq hz).compl.union (null_ct hq (aem_contLine hq hw hz) hx))
    exact imp_iff_not_or.symm
  refine N43_5Fin.ae_of_fib (d := cod q w z) hN ?_
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  filter_upwards [fibres (w := w) hq hz, hj, hy, CondKernelAe.ae_ae_condExpKernel (m := observed (cod q w z)) (ae_lines hq hU w)] with h₀ F a b c
  by_cases hG : Goes (arr q w z h₀)
  · exact catch_fib hq hw hU F hG (a hG.1) (b hG.1) c
  · filter_upwards [F.same] with h a h' using absurd (a.2.2.1 h') hG

/-- **`CatchContStep`.** -/
theorem catchContStep : N78_Mld.CatchContStep := by
  intro p hp j z hz
  have hl := N78_Moc.moving_legal hp j
  cases j
  · exact catch_ae hp.1 hl hz
  · exact catch_ae hp.1 hl hz

end IGBlueprint.Lib.N78_Mcc
