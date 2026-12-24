import IGBlueprint.Lib.N78_MrlMea

/-!
# Node 78.1, `RealStep`

`real_fib`: in a fibre of the seed line the continuation runs along boundary lines at its contacts with the real line. There the continuation is the image of the boundary
line of one word, and `N79_1FedCon.contactStep` applies in countably many rational windows. `realStep : RealStep` follows by Fubini.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mrl

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N42_1Fin (fib)
open IGBlueprint.Lib.N62_2Fin (Hyd)

attribute [-instance] curveTopology

variable {q A B : ℝ} {z : ℂ}

/-- **The contacts in one fibre.** -/
theorem real_fib (hq : flowing q) (hw : (Word.adjacent A B).legal) {h₀ : HField} (F : Fibre q (Word.adjacent A B) z h₀)
    (hG : Goes (arr q (Word.adjacent A B) z h₀)) (hj : (arr q (Word.adjacent A B) z h₀).jumpLaw) {γ : Ray}
    (hy : Hyd z γ (arr q (Word.adjacent A B) z h₀).stem (arr q (Word.adjacent A B) z h₀).x (arr q (Word.adjacent A B) z h₀).corners.1
      (arr q (Word.adjacent A B) z h₀).corners.2)
    (hr : ∀ᵐ h ∂fib ((Word.adjacent A B).field q) (cod q (Word.adjacent A B) z) h₀, Reading q (N7_1H.stepsOf q (Word.adjacent A B)) h) :
    ∀ᵐ h ∂fib ((Word.adjacent A B).field q) (cod q (Word.adjacent A B) z) h₀,
      Goes (arr q (Word.adjacent A B) z h) → Rl q (Word.adjacent A B) h (contLine q (Word.adjacent A B) z h) := by
  set w := Word.adjacent A B with hwd
  obtain ⟨S, hc, hl, hs⟩ := F.goes hG
  obtain ⟨r1, r2⟩ := N78_Msh.shape_word hq hw S hj hG
  obtain ⟨o1, o2⟩ := N78_Msh.offsets S (arr q w z h₀).chosen
  have hb := N7_1H.stepsOf_valid q w
  have hY := (Uy_conf S (cor q w z h₀)).meas_pull hc
  have h1 := N78_Msh.ae_whole hq r1 o1 o2 r2
  have h2 : ∀ᵐ g ∂(contWord q w z h₀).field q, ∀ m ∈ (N7_1H.stepsOf q w).changes, (arr q w z h₀).oldVertex m - cor q w z h₀ ≠ 0 →
      realPt ((arr q w z h₀).oldVertex m - cor q w z h₀) ∈ (graphPath q (contWord q w z h₀) g).trace →
        (graphPath q (contWord q w z h₀) g).finish = realPt ((arr q w z h₀).oldVertex m - cor q w z h₀) := by
    refine (ae_ball_iff (Finset.countable_toSet _)).2 fun m _ => ?_
    by_cases h0 : (arr q w z h₀).oldVertex m - cor q w z h₀ = 0
    · exact .of_forall fun g h => absurd h0 h
    · exact (ae_off hq r1 h0).mono fun g h _ => h
  have h3 : ∀ᵐ h ∂fib (w.field q) (cod q w z) h₀, ∀ x₀ δ c ε : ℚ, (∃ (Υ Φ : ℂ → ℂ) (a : ℂ → ℝ) (v : ℝ),
      Win (arr q w z h₀).stem (cor q w z h₀) Υ Φ a x₀ δ c ε ∧
      (∀ x : ℝ, |x - x₀| < δ → x ≠ 0 ∧ x ∉ (contWord q w z h₀).marks ∧ (contWord q w z h₀).heights q x = v) ∧ Flat (N7_1H.stepsOf q w) c ε v) →
        Runner q (N7_1H.stepsOf q w) (arr q w z h₀).stem (cor q w z h₀) x₀ δ c ε (graphPath q (contWord q w z h₀)
          (pullAdd hWin (Uy (arr q w z h₀).stem (cor q w z h₀)) (my q (arr q w z h₀).stem (cor q w z h₀)) h)) h := by
    refine ae_all_iff.2 fun x₀ => ae_all_iff.2 fun δ => ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ?_
    by_cases hv : ∃ (Υ Φ : ℂ → ℂ) (a : ℂ → ℝ) (v : ℝ), Win (arr q w z h₀).stem (cor q w z h₀) Υ Φ a x₀ δ c ε ∧
      (∀ x : ℝ, |x - x₀| < δ → x ≠ 0 ∧ x ∉ (contWord q w z h₀).marks ∧ (contWord q w z h₀).heights q x = v) ∧ Flat (N7_1H.stepsOf q w) c ε v
    · obtain ⟨Υ, Φ, a, v, k1, k2, k3⟩ := hv
      exact (ae_runner hq hb r1 ⟨hY.aemeasurable, hl⟩ hr k1 k2 k3).mono fun h hh _ => hh
    · exact .of_forall fun h h' => absurd h' hv
  rw [← hl] at h1 h2
  filter_upwards [chord_fib hq hw F hG, F.same, hs, ae_of_ae_map hY.aemeasurable h1, ae_of_ae_map hY.aemeasurable h2, h3] with h a b c d e f hGh
  have k := contact_one hq S hy d.1 d.2 e f
  rw [contLine_eq hGh, b.2.1, c.1, Fy_map S _ (a.1 ▸ d.1.2.2.2), a.1]
  exact k

/-- **The contacts of the continuation with the real line.** -/
theorem real_ae (hq : flowing q) (hw : (Word.adjacent A B).legal) (hz : z ∈ H) : ∀ᵐ h ∂(Word.adjacent A B).field q,
    Goes (arr q (Word.adjacent A B) z h) → Rl q (Word.adjacent A B) h (contLine q (Word.adjacent A B) z h) := by
  set w := Word.adjacent A B with hwd
  have hb := N7_1H.stepsOf_valid q w
  have hj : ∀ᵐ h ∂w.field q, (arr q w z h).regularHit → (arr q w z h).jumpLaw := by
    have h := N62_1Fin.jumps (θ := 0) hq hb hz
    rwa [N43_2Fin.law_stepsOf w] at h
  have hy : ∀ᵐ h ∂w.field q, (arr q w z h).regularHit →
      Hyd z (arr q w z h).ray (arr q w z h).stem (arr q w z h).x (arr q w z h).corners.1 (arr q w z h).corners.2 := by
    obtain ⟨M, -, -, h⟩ := N62_5Fin.ae_core (θ := 0) hq hb hz
    rw [N43_2Fin.law_stepsOf w] at h
    exact h.mono fun h a b => (a b).hyd
  have hr := ae_reads hq hb
  rw [N43_2Fin.law_stepsOf w] at hr
  have hN : NullMeasurableSet {h | Goes (arr q w z h) → Rl q w h (contLine q w z h)} (w.field q) := by
    refine (congrArg (fun S => NullMeasurableSet S (w.field q)) (Set.ext fun h => ?_)).mp ((null_goes hq hz).compl.union (null_real hq (aem_contLine hq hw hz)))
    exact imp_iff_not_or.symm
  refine N43_5Fin.ae_of_fib (d := cod q w z) hN ?_
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  filter_upwards [fibres (w := w) hq hz, hj, hy, CondKernelAe.ae_ae_condExpKernel (m := observed (cod q w z)) hr] with h₀ F a b c
  by_cases hG : Goes (arr q w z h₀)
  · exact real_fib hq hw F hG (a hG.1) (b hG.1) c
  · filter_upwards [F.same] with h a h' using absurd (a.2.2.1 h') hG

/-- **`RealStep`.** -/
theorem realStep : N78_Mom.RealStep := by
  intro p hp j z hz
  have hl := N78_Moc.moving_legal hp j
  cases j
  · exact real_ae hp.1 hl hz
  · exact real_ae hp.1 hl hz

end IGBlueprint.Lib.N78_Mrl
