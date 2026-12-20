import IGBlueprint.Lib.N21_1PairChartThreshold
import InteractingSLE.Spec.Supplement.BR6ProofSeed
import InteractingSLE.Frozen.Spec.IsIntegratedSLEEvolution_ae_exists_isGeneratingTrace

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.RadialChordalLaw.WordPath

open IGBlueprint.Lib.ChartPath IGBlueprint.Lib.WinDet

variable {q ρ' c ε y0 A0 T : ℝ} {w F τ : ℝ → ℝ} {b : ℝ≥0 → ℝ} {nL nR : ℕ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {gL : Fin nL → ℝ → ℝ} {gR : Fin nR → ℝ → ℝ}

variable (h : WordPath q ρ' c ε y0 A0 w F T τ b ρL ρR gL gR)
include h

/-- The chart path equations require only the actual continuation
threshold test at each earlier cut. -/
theorem isSLEPathUpTo_of_live (hLive : ∀ t : ℝ≥0, (t:ℝ≥0∞) < ENNReal.ofReal (up A0 ε y0 w T) →
    ¬ ForceWord.ThresholdCondition ρL ρR (Wh A0 ε y0 w (τ t))
      (fun i => Vh A0 ε y0 w (gL i) (τ t)) (fun i => Vh A0 ε y0 w (gR i) (τ t))) :
    Sec2.IsSLEPathUpTo q (fun i => Vh A0 ε y0 w (gL i) 0) (fun i => Vh A0 ε y0 w (gR i) 0) ρL ρR
      (fun t => Wh A0 ε y0 w (τ t)) (fun i t => Vh A0 ε y0 w (gL i) (τ t))
      (fun i t => Vh A0 ε y0 w (gR i) (τ t)) b (ENNReal.ofReal (up A0 ε y0 w T)) where
  w_zero := by simp [h.tau_zero, Wh_zero]
  vL_zero := fun i => by simp [h.tau_zero]
  vR_zero := fun i => by simp [h.tau_zero]
  continuousOn_w := h.continuousOn_clock h.continuousOn_Wh
  continuousOn_vL := fun i => h.continuousOn_clock (h.cpL i).continuousOn_Vh
  continuousOn_vR := fun i => h.continuousOn_clock (h.cpR i).continuousOn_Vh
  antitone_vL := fun ht i j hij => by
    have hm := h.tau_mem ht
    exact Vh_le_Vh h.hA0
      (mul_pos_of_neg_of_neg (sin_bb_neg h.hw h.hε h.hεπ h.hT (h.gapL j) h.inside (h.sideL j) hm)
        (sin_bb_neg h.hw h.hε h.hεπ h.hT (h.gapL i) h.inside (h.sideL i) hm))
      (h.ordL _ hm hij) (gap_sub_le h (h.gapL j) (h.gapL i) _)
  vL_le_w := fun ht i => (h.cpL i).Vh_le_Wh (h.sideL i) (h.tau_mem ht)
  w_le_vR := fun ht i => (h.cpR i).Wh_le_Vh (h.sideR i) (h.tau_mem ht)
  monotone_vR := fun ht i j hij => by
    have hm := h.tau_mem ht
    exact Vh_le_Vh h.hA0
      (mul_pos (sin_bb_pos h.hw h.hε h.hεπ h.hT (h.gapR i) h.inside (h.sideR i) hm)
        (sin_bb_pos h.hw h.hε h.hεπ h.hT (h.gapR j) h.inside (h.sideR j) hm))
      (h.ordR _ hm hij) (gap_sub_le h (h.gapR i) (h.gapR j) _)
  integrable_gapL := fun {t} ht i => intervalIntegrable_toNNReal
    (F := fun r => (Wh A0 ε y0 w (τ r) - Vh A0 ε y0 w (gL i) (τ r))⁻¹) t.coe_nonneg
    ((h.cpL i).integrable_gap (h.mem_of_lt ht))
  integrable_gapR := fun {t} ht i => intervalIntegrable_toNNReal
    (F := fun r => (Wh A0 ε y0 w (τ r) - Vh A0 ε y0 w (gR i) (τ r))⁻¹) t.coe_nonneg
    ((h.cpR i).integrable_gap (h.mem_of_lt ht))
  w_eq := fun {t} ht => by
    have e1 : ∀ i, ∫ s in (0 : ℝ)..t,
        ρL i / (Wh A0 ε y0 w (τ (s.toNNReal : ℝ)) - Vh A0 ε y0 w (gL i) (τ (s.toNNReal : ℝ))) =
        ∫ s in (0 : ℝ)..t, ρL i / (Wh A0 ε y0 w (τ s) - Vh A0 ε y0 w (gL i) (τ s)) := fun i =>
      integral_toNNReal (F := fun r => ρL i / (Wh A0 ε y0 w (τ r) - Vh A0 ε y0 w (gL i) (τ r)))
        t.coe_nonneg
    have e2 : ∀ i, ∫ s in (0 : ℝ)..t,
        ρR i / (Wh A0 ε y0 w (τ (s.toNNReal : ℝ)) - Vh A0 ε y0 w (gR i) (τ (s.toNNReal : ℝ))) =
        ∫ s in (0 : ℝ)..t, ρR i / (Wh A0 ε y0 w (τ s) - Vh A0 ε y0 w (gR i) (τ s)) := fun i =>
      integral_toNNReal (F := fun r => ρR i / (Wh A0 ε y0 w (τ r) - Vh A0 ε y0 w (gR i) (τ r)))
        t.coe_nonneg
    beta_reduce
    simp only [e1, e2]
    exact h.w_eq' (h.mem_of_lt ht)
  vL_eq := fun {t} ht i => by
    rw [integral_toNNReal (F := fun r => 2 / (Vh A0 ε y0 w (gL i) (τ r) - Wh A0 ε y0 w (τ r)))
      t.coe_nonneg]
    exact (h.cpL i).V_eq (h.mem_of_lt ht)
  vR_eq := fun {t} ht i => by
    rw [integral_toNNReal (F := fun r => 2 / (Vh A0 ε y0 w (gR i) (τ r) - Wh A0 ε y0 w (τ r)))
      t.coe_nonneg]
    exact (h.cpR i).V_eq (h.mem_of_lt ht)
  volume_collisionL := fun i =>
    measure_mono_null (h.cpL i).collision_sub (h.cpL i).volume_collision
  volume_collisionR := fun i =>
    measure_mono_null (h.cpR i).collision_sub (h.cpR i).volume_collision
  not_threshold := fun ht => hLive _ ht


end IGBlueprint.Lib.RadialChordalLaw.WordPath

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly2 InteractingSLE.Sec7

/-- The actual chordal trace theorem applies to a local integrated path
that admits one positive stopping observation with a good live word,
including a double initial contact. -/
theorem local_chordal_trace_of_good_stop {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q : ℝ} (hq : 0 < q) {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    (hOrd : IsOrderedForceWord xL xR)
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : Sec2.IsSLEEvolutionUpTo q xL xR ρL ρR P F W VL VR B ζ)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime (usualAugmentation F P) (fun ω => (T ω : WithTop ℝ≥0)))
    (hT0 : ∀ ω,0 < T ω) (hTζ : ∀ᵐ ω ∂P, (T ω:ℝ≥0∞)<ζ ω)
    (hGood : ∀ᵐ ω ∂P, GoodWord ρL ρR (contWord W VL VR T ω)) :
    ∀ᵐ ω ∂P,∃ η : ℝ≥0 → ℂ, IsGeneratingTrace (W · ω) (ζ ω) η := by
  obtain ⟨G,W',VL',VR',B',ζ',hE',hAgree⟩ :=
    InteractingSLE.Sec7.SeedStop.exists_isIntegratedSLEEvolution_of_stop hq hE hT hT0 hTζ hGood
  filter_upwards [hE'.ae_exists_isGeneratingTrace hq hOrd,hAgree] with ω ht ha
  obtain ⟨η,hη,-⟩ := ht.2
  have hη' : IsGeneratingTrace (W' · ω) (ζ ω) η :=
    ⟨hη.1,hη.2.1.mono (fun _ ht => ht.trans ha.1),fun t ht => hη.2.2 t (ht.trans_le ha.1)⟩
  exact ⟨η,InteractingSLE.Sec7.IsGeneratingTrace.congr_lt hη' (fun t ht => (ha.2 t ht).1)⟩

end IGBlueprint.Lib.N21_1Pair
