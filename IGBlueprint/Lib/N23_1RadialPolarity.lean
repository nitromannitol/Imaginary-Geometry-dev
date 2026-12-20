import IGBlueprint.Lib.N23_1FirstCircleHit
import IGBlueprint.Lib.RadTransfer

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib OneRad OneLaw ChartRad ChartInst RadTransfer RadSew WinDet
open QuantumZipper.RS (CPath)

/-- Every prescribed nonseed original point of the circle is polar
for the actual radial one-force law, even at boundary-touching weights. -/
theorem ae_radial_circle_polar {q ρ μ w x : ℝ} (hq : flowing q) (hρ : -2 < ρ)
    (hx : x ∈ Icc 0 (2*π)) {y : ℂ} (hy : y ∈ circle) (hy0 : y ≠ cis w) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, y ∉ range r.tip := by
  change ∀ᵐ r ∂radial q μ (CircleWord.one w (w+x) ρ), y ∉ range r.tip
  obtain ⟨P,hP,hB,hP0⟩ := RadTransfer.exists_wiener
  letI := hP
  let X := radProc q ρ μ w x canonBM0
  have hXm : Measurable X := measurable_radProc measurable_canonBM0 continuous_canonBM0 hρ
  have hmap : P.map X = radial q μ (CircleWord.one w (w+x) ρ) :=
    (OneUnique.radial_eq_map hρ hx hB measurable_canonBM0 continuous_canonBM0 canonBM0_zero).symm
  have hg : ∀ᵐ f ∂P, (X f).life = ⊤ ∧ (X f).valid :=
    ae_of_ae_map hXm.aemeasurable (by rw [hmap]; exact ae_valid_radial hq.1 hρ hx)
  have hw0 : ∀ᵐ f ∂P, (X f).W 0 = w := by
    filter_upwards [ae_goodE (q := q) (μ := μ) hB measurable_canonBM0 continuous_canonBM0 hρ hx] with f hf
    change (radProc q ρ μ w x canonBM0 f).W 0 = w
    rw [radW_eq hq.1 hρ continuous_canonBM0 hf 0,canonBM0_zero]
    simp [cotInt]
  have hWindow (s pole : ℚ) (k : ℤ) (n : ℕ) : ∀ᵐ f ∂P,
      0 ≤ s → let s' := (s : ℝ).toNNReal
        let r := X f
        let Z := cutAccess s' y r.W
        AvoidsMod pole (r.V 0 s') → Z ∈ circle → Z ≠ cis pole → Z ≠ cis (r.W s') →
        ∀ T : ℝ, 0 < T → T < 1 →
        (∀ a ∈ Icc 0 T, Yp (1/((n : ℝ)+1)/4) ((pole : ℝ)-wOf r.W s' 0-2*π*k)
          (wOf r.W s') a ∈ Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1))) →
        ∀ u : ℝ≥0, (u : ℝ) ≤ T → diskGenerated (shiftW r.W s') u ∧ radialTip (shiftW r.W s') u ≠ Z := by
    by_cases hs : 0 ≤ s
    · exact (ae_cut_window_avoids (μ := μ) (w := w) hq hρ hx hB measurable_canonBM0 continuous_canonBM0
        (s : ℝ).toNNReal (pole : ℝ) k n y).mono fun f h _ => h
    · exact ae_of_all _ fun _ h => (hs h).elim
  have hAll := ae_all_iff.2 fun s : ℚ => ae_all_iff.2 fun pole : ℚ =>
    ae_all_iff.2 fun k : ℤ => ae_all_iff.2 fun n : ℕ => hWindow s pole k n
  apply RadTransfer.ae_radial_of_ae (μ := μ) (w := w) hq.1 hρ hx hB hP0
  filter_upwards [hg,hw0,hAll] with f hf hf0 hAll
  have hc : Continuous (X f).W := (continuous_radProc continuous_canonBM0 hρ f).1
  have hgen : ∀ t, diskGenerated (X f).W t := fun t => hf.2.2 t (by rw [hf.1]; exact ENNReal.coe_lt_top)
  have htip : Continuous (X f).tip := continuousOn_univ.1 (hf.2.1.mono fun t _ => show (t : ℝ≥0∞) < (X f).life by rw [hf.1]; exact ENNReal.coe_lt_top)
  rintro ⟨t,ht⟩
  exact no_first_circle_hit (V := (X f).V 0) hc htip hgen hy (by rwa [hf0]) (fun s pole hs k n => hAll s pole k n hs) t ht

end IGBlueprint.Lib.N23_1
