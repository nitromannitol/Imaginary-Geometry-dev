import IGBlueprint.Lib.N1_1Positive
import IGBlueprint.Lib.N1_1Dummy
import IGBlueprint.Lib.N1_1Drift

/-! The adjacent realization fixes the weight and supplies the zero start. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N1_1
open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

theorem deterministic_of_zero_noise {μ : Measure Curve} {E : Set Curve} {x ρ : ℝ}
    (hx : 0 ≤ x) (hρ : -2 < ρ) (hg : ∀ᵐ c ∂μ, c ∈ E ∧ GoodD c)
    (hd : GapData μ E x 0 ρ) : Deterministic μ := by
  obtain ⟨Ω,mΩ,P,hP,F,Y,B,hY,hmap,_,_,_,_,_,_,_,hgap⟩ := hd
  have hg' : ∀ᵐ ω ∂P, Y ω ∈ E ∧ GoodD (Y ω) :=
    ae_of_ae_map hY.aemeasurable (hmap.symm ▸ hg)
  have ha := hg'.and hgap
  have : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω₀,h₀⟩ := ha.exists
  refine ⟨Y ω₀, ?_⟩
  have he : Y =ᵐ[P] fun _ => Y ω₀ := by
    filter_upwards [ha] with ω h
    have hw := fun (u : Ω) (hu : Y u ∈ E ∧ GoodD (Y u))
        (heq : ∀ t : ℝ≥0, VE E x (Y u) t - WE E (Y u) t =
          x - 0 * B t u + ∫ s in (0 : ℝ)..t,
            (ρ + 2) / (VE E x (Y u) s.toNNReal - WE E (Y u) s.toNNReal)) =>
      WE_eq_of_sq hu.1 hu.2.1 hu.2.2.1 hu.2.2.2 hx (b := ρ + 2) (by
        have hs := gap_sq_of_path hρ (oneRightPath_stageE hu.1 hu.2.1 hu.2.2.1 hu.2.2.2
          hx (b := fun t => B t u) heq)
        rw [driveE_right] at hs
        exact hs)
    have hwe := (hw ω h.1 h.2).trans (hw ω₀ h₀.1 h₀.2).symm
    have hv : VE E 0 (Y ω) = VE E 0 (Y ω₀) := by
      funext t
      simp only [VE,hwe]
    have hs : stageE E 0 (Y ω) = stageE E 0 (Y ω₀) := by
      simp only [stageE,driveE,hv,hwe]
    rw [← path_stageE h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 0,hs,
      path_stageE h₀.1.1 h₀.1.2.1 h₀.1.2.2.1 h₀.1.2.2.2 0]
  rw [← hmap, Measure.map_congr he, Measure.map_const, measure_univ, one_smul]

/-- With nonnegative log drift it suffices to identify the adjacent gap.
The sign of the force weight and even the deterministic alternative follow. -/
theorem reduce_to_adjacent {G : ℝ → Measure Curve}
    (hdil : ∀ x, 0 ≤ x → ∀ a : ℝ, 0 < a → inChart (dilation a) (G x) = G (a * x))
    (hR : ∀ x, 0 ≤ x → RestartU (G x) (MarkQ G x)) :
    ∃ m σ : ℝ, 0 ≤ σ ∧ (0 ≤ m → ∀ E : Set Curve, MeasurableSet E →
      (∀ c ∈ E, GoodD c) → (∀ᵐ c ∂G 0, c ∈ E) →
      GapData (G 0) E 0 σ (m + σ ^ 2 / 2 - 2) →
      OneBody .right G (σ ^ 2) (m + σ ^ 2 / 2 - 2)) := by
  obtain ⟨m,σ,hσ,hpos⟩ := common_parameters hdil hR
  refine ⟨m,σ,hσ,fun hm E hE hgood hae hgap => ?_⟩
  have hρ := weight_of_adjacent_gap (hae.mono fun c h => ⟨h,hgood c h⟩) hgap
  apply oneBody_right_of_gap hσ hρ
  intro x hx
  suffices ∃ A : Set Curve, MeasurableSet A ∧ (∀ c ∈ A, GoodD c) ∧
      (∀ᵐ c ∂G x, c ∈ A) ∧ GapData (G x) A x σ (m + σ ^ 2 / 2 - 2) by
    obtain ⟨A,hA,hg,ha,hd⟩ := this
    refine ⟨A,hA,fun c h => (hg c h).2.1,ha.mono fun c h =>
      ⟨h,(hg c h).1,(hg c h).2.2⟩,hd,fun hz => ?_⟩
    subst σ
    exact deterministic_of_zero_noise hx hρ (ha.mono fun c h => ⟨h,hg c h⟩) hd
  rcases hx.eq_or_lt with rfl|hp
  · exact ⟨E,hE,hgood,hae,hgap⟩
  obtain ⟨A,hA,hg,ha,hdet,hstoch⟩ := hpos x hp
  refine ⟨A,hA,hg,ha,?_⟩
  rcases hσ.eq_or_lt with rfl|hs
  · obtain ⟨hd,hsq⟩ := hdet rfl hm
    norm_num at hρ ⊢
    exact dummy_gap (by linarith) hp.le (ha.mono fun c h => ⟨h,hg c h⟩) hd hsq
  · exact hstoch hs hm

end IGBlueprint.Lib.N1_1
