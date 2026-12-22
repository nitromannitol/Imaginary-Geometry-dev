import IGBlueprint.Lib.N13_1FinLvl
import IGBlueprint.Lib.N8_1FinMart

/-!
# Node 13.1: integrals along the two stops

`restart_int`: the integral form of the restart at the first visit of a closed set. `rev_int`: the integral form of
the reversal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N7_2Fin (Shp Vals turnV resB)
open IGBlueprint.Lib.N17_2Chart (mem_half aff aff_pt pole_mem pt_zero_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {S : Shp} {σ : Vals S}

/-- A middle curve is its first part followed by the rest. -/
theorem join_through {K : Set Sph} (hK : Met K) {c : Curve} (hc : Middle c) :
    (c.through K).join (c.after (c.through K)) = c := by
  obtain ⟨t0, t1, -, -, -⟩ := first_stub hK hc
  have h1 : c.after (c.through K) = c.part (c.firstTime K) 1 := N10_7Fin.after_part hc.2.1 ⟨t0.le, t1.le⟩
  rw [h1]
  exact (N14_1.join_prefix_tail hc.2.1 t0 t1 le_rfl).trans (N1_1.part_zero_one c)

/-- **The restart, in integral form.** -/
theorem restart_int (hk : ordinary k) (hσ : ∀ s j, avoid k ≤ σ s j) {K : Set Sph} (hK : Met K) :
    ∃ κ : Curve → Measure Curve, ∀ f : Curve → ℝ≥0∞, AEMeasurable f (chordal k (S.word σ)) →
      (∀ᵐ X ∂chordal k (S.word σ), ∀ h r (hs : Slit (X.through K) h r),
        AEMeasurable (fun C => f (zz (X.through K) h C)) (chordal k (cutD σ hs)) ∧
        ∫⁻ T, f ((X.through K).join T) ∂κ (X.through K) =
          ∫⁻ C, f (zz (X.through K) h C) ∂chordal k (cutD σ hs)) ∧
      AEMeasurable (fun X => ∫⁻ T, f ((X.through K).join T) ∂κ (X.through K)) (chordal k (S.word σ)) ∧
      ∫⁻ X, ∫⁻ T, f ((X.through K).join T) ∂κ (X.through K) ∂chordal k (S.word σ) =
        ∫⁻ X, f X ∂chordal k (S.word σ) := by
  obtain ⟨κ, hκ, hr⟩ := restart_cut hk hσ hK
  have hm := ae_mid hk hσ
  have hP : IsProbabilityMeasure (chordal k (S.word σ)) := StageLaw.isProbabilityMeasure_chordal hk.1 (S.ordered _)
  refine ⟨κ, fun f hf => ?_⟩
  have e1 : ∀ᵐ X ∂chordal k (S.word σ), f ((X.through K).join (X.after (X.through K))) = f X :=
    hm.mono fun X hX => by rw [join_through hK hX]
  obtain ⟨g1, g2, g3⟩ := N8_1Fin.given_lint hκ (Λ := fun z => f (z.1.join z.2)) (hf.congr (e1.mono fun X h => h.symm))
  refine ⟨?_, g2, g3.trans (lintegral_congr_ae e1)⟩
  filter_upwards [g1, hr] with X h1 h2 h r hs
  have h3 := h2 h r hs
  have hc : ContinuousOn h (closure half) := hs.chart.1.2
  have m1 : AEMeasurable (fun c : Curve => c.map h) (chordal k (cutD σ hs)) :=
    N14_1.aemeasurable_map_chordal hk.1 (tl_ordered _ _) hc
  rw [h3] at h1 ⊢
  exact ⟨h1.comp_aemeasurable m1, lintegral_map' h1 m1⟩

/-- The exchange of the ends, as an equivalence. -/
def endsEquiv : Curve ≃ᵐ Curve where
  toFun := changeEnds
  invFun := changeEnds
  left_inv := N6_5Fin.changeEnds_invol
  right_inv := N6_5Fin.changeEnds_invol
  measurable_toFun := N17_2Rev.measurable_changeEnds
  measurable_invFun := N17_2Rev.measurable_changeEnds

/-- The weight of the reversal. -/
def rw' (k : ℝ) (S : Shp) (σ : Vals S) (Y : Curve) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-resB k Y S σ))

/-- **The reversal, in integral form.** -/
theorem rev_int (hk : ordinary k) (hσ : ∀ s j, avoid k ≤ σ s j) : ∃ b : ℝ≥0, 0 < b ∧
    ∀ f : Curve → ℝ≥0∞, AEMeasurable f (chordal k (S.word σ)) →
      AEMeasurable (fun Z => rw' k S σ (changeEnds Z) * f (changeEnds Z)) (chordal k (S.turn.word (turnV σ))) ∧
      ∫⁻ Y, f Y ∂chordal k (S.word σ) =
        b * ∫⁻ Z, rw' k S σ (changeEnds Z) * f (changeEnds Z) ∂chordal k (S.turn.word (turnV σ)) := by
  obtain ⟨b, hb, hm, hl⟩ := turn_law hk hσ
  refine ⟨b, hb, fun f hf => ?_⟩
  set L := chordal k (S.word σ)
  set L₂ := chordal k (S.turn.word (turnV σ))
  have hq : AEMeasurable (fun Z => rw' k S σ (changeEnds Z)) L₂ := hm.neg.exp.ennreal_ofReal
  have h1 : AEMeasurable (fun Z => f (changeEnds Z)) (L.map changeEnds) := by
    have hE := N17_2Rev.measurable_changeEnds
    refine AEMeasurable.comp_measurable (g := f) ?_ hE
    rw [Measure.map_map hE hE, show changeEnds ∘ changeEnds = id from funext N6_5Fin.changeEnds_invol, Measure.map_id]
    exact hf
  have hac : L₂ ≪ L.map changeEnds := by
    rw [hl]
    refine (withDensity_absolutelyContinuous' hq (.of_forall fun Z => ?_)).trans ?_
    · exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    · refine Measure.AbsolutelyContinuous.mk fun A _ hA => ?_
      rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hA
      exact (mul_eq_zero.1 hA).resolve_left (by exact_mod_cast hb.ne')
  have h3 := h1.mono_ac hac
  refine ⟨hq.mul h3, ?_⟩
  have h4 : ∫⁻ Y, f Y ∂L = ∫⁻ Z, f (changeEnds Z) ∂L.map changeEnds := by
    have := lintegral_map_equiv (μ := L) (fun Z => f (changeEnds Z)) endsEquiv
    refine Eq.trans ?_ this.symm
    refine lintegral_congr fun c => ?_
    show f c = f (changeEnds (changeEnds c))
    rw [N6_5Fin.changeEnds_invol]
  rw [h4, hl, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  congr 1
  exact lintegral_withDensity_eq_lintegral_mul₀ hq h3

end IGBlueprint.Lib.N13_1Fin
