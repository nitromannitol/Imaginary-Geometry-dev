import IGBlueprint.Lib.N26_3_Types

/-! 26.3: two conditionally independent copies with the same record agree on a predictable character. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem paired_agree {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → X} {H : Ω → Y} (hz : AEMeasurable Z P) (hh : AEMeasurable H P)
    {f : Y → ℂ} (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ 1)
    (ha : Predict P Z (f ∘ H)) :
    ∀ᵐ p ∂N30_2PairLaw.pairedLaw P Z H, f p.2.1 = f p.2.2 := by
  have hm1 : Measurable (fun p : X × (Y × Y) => f p.2.1) :=
    hf.comp (measurable_fst.comp measurable_snd)
  have hm2 : Measurable (fun p : X × (Y × Y) => f p.2.2) :=
    hf.comp (measurable_snd.comp measurable_snd)
  have hDm : Measurable (fun p : X × (Y × Y) => ‖f p.2.1 - f p.2.2‖) := (hm1.sub hm2).norm
  have hDi : Integrable (fun p : X × (Y × Y) => ‖f p.2.1 - f p.2.2‖)
      (N30_2PairLaw.pairedLaw P Z H) :=
    Integrable.of_bound hDm.aestronglyMeasurable 2 (ae_of_all _ fun p => by
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (by linarith [hb p.2.1, hb p.2.2]))
  have h0 : ∫ p, ‖f p.2.1 - f p.2.2‖ ∂N30_2PairLaw.pairedLaw P Z H = 0 := by
    by_contra hne
    have hpos : 0 < ∫ p, ‖f p.2.1 - f p.2.2‖ ∂N30_2PairLaw.pairedLaw P Z H :=
      lt_of_le_of_ne (integral_nonneg fun _ => norm_nonneg _) (Ne.symm hne)
    obtain ⟨g, hg, hgb, he⟩ :=
      ha ((∫ p, ‖f p.2.1 - f p.2.2‖ ∂N30_2PairLaw.pairedLaw P Z H) / 3) (by linarith)
    let R : X × Y → ℝ := fun w => ‖f w.2 - g w.1‖
    have hRm : Measurable R := ((hf.comp measurable_snd).sub (hg.comp measurable_fst)).norm
    have hRb : ∀ w, ‖R w‖ ≤ 2 := fun w => by
      change ‖‖f w.2 - g w.1‖‖ ≤ 2
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (by linarith [hb w.2, hgb w.1])
    have hi : ∀ q : X × (Y × Y) → X × Y, Measurable q →
        (N30_2PairLaw.pairedLaw P Z H).map q = P.map (fun ω => (Z ω, H ω)) →
        Integrable (fun p => R (q p)) (N30_2PairLaw.pairedLaw P Z H) ∧
          ∫ p, R (q p) ∂N30_2PairLaw.pairedLaw P Z H = ∫ ω, ‖(f ∘ H) ω - g (Z ω)‖ ∂P := by
      intro q hq hlaw
      refine ⟨Integrable.of_bound (hRm.comp hq).aestronglyMeasurable 2
        (ae_of_all _ fun p => hRb _), ?_⟩
      rw [← integral_map hq.aemeasurable hRm.aestronglyMeasurable, hlaw,
        integral_map (hz.prodMk hh) hRm.aestronglyMeasurable]
      rfl
    have hπ1 : Measurable (fun p : X × (Y × Y) => (p.1, p.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hπ2 : Measurable (fun p : X × (Y × Y) => (p.1, p.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    obtain ⟨i1, e1⟩ := hi _ hπ1 (N30_2PairLaw.pairedLaw_fst hz hh)
    obtain ⟨i2, e2⟩ := hi _ hπ2 (N30_2PairLaw.pairedLaw_snd hz hh)
    have hle : ∫ p, ‖f p.2.1 - f p.2.2‖ ∂N30_2PairLaw.pairedLaw P Z H ≤
        ∫ p, (R (p.1, p.2.1) + R (p.1, p.2.2)) ∂N30_2PairLaw.pairedLaw P Z H :=
      integral_mono hDi (i1.add i2) fun p => by
        refine (norm_sub_le_norm_sub_add_norm_sub (f p.2.1) (g p.1) (f p.2.2)).trans ?_
        rw [norm_sub_rev (g p.1)]
    rw [integral_add i1 i2, e1, e2] at hle
    linarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hDi).1 h0] with p hp
  exact sub_eq_zero.1 (norm_eq_zero.1 hp)

end IGBlueprint.Lib.N26_3
