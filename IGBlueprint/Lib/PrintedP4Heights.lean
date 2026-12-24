import IGBlueprint.Lib.PrintedP4Same
import IGBlueprint.Lib.PrintedP4LineBanked
import IGBlueprint.Lib.PrintedP4Still
import IGBlueprint.Lib.PrintedP4Ray
import IGBlueprint.Lib.N62_8FinPr
import IGBlueprint.Lib.N62_8FinBkLine
import IGBlueprint.Lib.N62_6FinBal
import IGBlueprint.Lib.N43_1Fin

/-!
# An interior ray and a boundary line measure the same height on a shared stretch

From the equal heights of two passages, the heights of the boundary line, and the heights of the
ray on a shared stretch.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

/-- Where an interior ray and a boundary line of the same field trace one arc of the half-plane,
they have the same height on it. -/
theorem cover_heights {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ φ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (X : Ω → Curve) (hX : BoundaryLine k b x φ P h X) :
    ∀ᵐ ω ∂P,
      let A := Passage.ray hWin z (γ ω) k θ
      let B := boundaryPassage k φ (X ω)
      ∀ s u t v : ℝ, s < u → t < v → Icc s u ⊆ A.I → Icc t v ⊆ B.I →
        (∀ r ∈ Icc t v, B.pos r ∈ H) → A.piece s u = B.piece t v → A.agreesOn B k s u t v := by
  have hprob : IsProbabilityMeasure b.law :=
    ⟨by rw [← hlaw.2, Measure.map_apply_of_aemeasurable hlaw.1 MeasurableSet.univ, preimage_univ, measure_univ]⟩
  -- the line of the theorem is the line of the law
  have hline : ∀ᵐ ω ∂P, X ω = b.line k x φ (h ω) := by
    obtain ⟨-, η, ζ, hF, hX'⟩ := hX
    filter_upwards [hX', IGBlueprint.Lib.N62_6Fin.line_eq_of hk.1 (d := b) hF] with ω h1 h2
    rw [h1, h2]
  -- what is known of the line
  have hB : ∀ᵐ g ∂b.law, ∀ r ∈ Ioo (0 : ℝ) 1, (boundaryPassage k φ (b.line k x φ g)).pos r ∈ H →
      Banked k g (boundaryPassage k φ (b.line k x φ g)) r ∧
        ∃ (Y : Stage) (τ : ℝ → ℝ≥0), IGBlueprint.Lib.N27_4Fin.Rides (boundaryPassage k φ (b.line k x φ g))
          (fun t => Y.η t + x) Y.life τ := by
    by_cases hw : (b.word k x φ).ready
    · filter_upwards [line_banked_everywhere k hk b hb x φ hw, ae_line_stage hk hb (x := x) (θ := φ) hw] with g h1 h2
      obtain ⟨Y, τ, -, -, hR⟩ := h2
      exact fun r hr hH => ⟨h1 r hr hH, Y, τ, hR⟩
    · filter_upwards [line_threshold_still k hk b hb x φ hw] with g h1
      exact fun r hr hH => absurd hH (h1 r hr)
  have hB' := ae_of_ae_map hlaw.1 (by rw [hlaw.2]; exact hB)
  have hF := ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1 (good hk) hk.2
    (b := Background.proper hWin b.mean) (p := .flow k 0 0) (IGBlueprint.Lib.N43_1Fin.half_fits hb) hγ
  filter_upwards [hline, hB', hF, ray_height_of_banked_stretch P k θ z hk b hb h hlaw γ hγ]
    with ω h1 h2 h3 h4
  intro A B s u t v hsu htv hAI hBI hBH hpiece
  have hBe : boundaryPassage k φ (b.line k x φ (h ω)) = B := by rw [← h1]
  rw [hBe] at h2
  have htI : t ∈ Icc t v := left_mem_Icc.2 htv.le
  obtain ⟨-, Y, τ, hR⟩ := h2 t (hBI htI) (hBH t htI)
  have hI01 : Icc t v ⊆ Ioo (0 : ℝ) 1 := hR.I ▸ hBI
  have hIco : Icc t v ⊆ Ico (0 : ℝ) 1 := hI01.trans Ioo_subset_Ico_self
  have hBc : ContinuousOn B.pos (Icc t v) := hR.posCont.mono hIco
  have hBi : InjOn B.pos (Icc t v) := hR.posInj.mono hIco
  have hBa : ∀ q ∈ Icc t v, B.localArc q := fun q hq => hR.localArc (hI01 hq)
  have hA : IsPath A := h3.isPath
  have hAa : ∀ q ∈ Icc s u, A.localArc q := fun q hq => hA.arc q (hAI hq)
  have hAc : ContinuousOn A.pos (Icc s u) := hA.cont.mono hAI
  -- the arc of the ray is simple, since the arc of the line is
  have hAi : InjOn A.pos (Icc s u) := by
    obtain ⟨ψ, hψ⟩ := IGBlueprint.Lib.N27_3.corr_of_piece_eq htv hsu hBc hBi hAc hAa hpiece.symm
    intro x1 hx1 x2 hx2 he
    obtain ⟨y1, hy1, rfl⟩ := hψ.onto hx1
    obtain ⟨y2, hy2, rfl⟩ := hψ.onto hx2
    rw [← hψ.pos _ hy1, ← hψ.pos _ hy2] at he
    rw [hBi hy1 hy2 he]
  obtain ⟨σ, hσ⟩ := IGBlueprint.Lib.N28_2.corr_of_piece_inj hsu htv hAc hAi hBc hBi hpiece
  have hσm : MapsTo σ (Icc s u) (Icc t v) := hσ.maps hsu.le
  have hAH : ∀ r ∈ Icc s u, A.pos r ∈ H := fun r hr => by
    rw [hσ.pos r hr]; exact hBH _ (hσm hr)
  have hbank : ∀ r ∈ Icc t v, Banked k (h ω) B r := fun r hr => (h2 r (hI01 hr) (hBH r hr)).1
  obtain ⟨d, hd, heq⟩ := h4 B s u t v σ hsu hAa hBa hσ hAH hbank
  refine ⟨hpiece, fun x0 hx0 y0 _ _ => ?_⟩
  have c1 : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.1 := by fun_prop
  have c2 : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.1 := by fun_prop
  have n1 : ∀ᶠ z in 𝓝 ((x0, y0), (x0, y0)), z.1.1 ∈ ball x0 (d / 2) :=
    c1.continuousAt.preimage_mem_nhds (ball_mem_nhds x0 (half_pos hd))
  have n2 : ∀ᶠ z in 𝓝 ((x0, y0), (x0, y0)), z.2.1 ∈ ball x0 (d / 2) :=
    c2.continuousAt.preimage_mem_nhds (ball_mem_nhds x0 (half_pos hd))
  have hn := n1.and n2
  filter_upwards [hn] with w hw
  intro p q hp1 hp2 hq1 hq2 hpq _ he1 he2
  have e1 : p.2 = σ p.1 := hBi hp2 (hσm hp1) (by rw [← he1, hσ.pos _ hp1])
  have e2 : q.2 = σ q.1 := hBi hq2 (hσm hq1) (by rw [← he2, hσ.pos _ hq1])
  rw [e1, e2]
  refine heq _ hp1 _ hq1 hpq ?_
  have a1 : p.1 ∈ ball x0 (d / 2) := hw.1
  have a2 : q.1 ∈ ball x0 (d / 2) := hw.2
  rw [mem_ball, Real.dist_eq, abs_lt] at a1 a2
  linarith [a1.1, a2.2]

end IGBlueprint.PrintedIV
