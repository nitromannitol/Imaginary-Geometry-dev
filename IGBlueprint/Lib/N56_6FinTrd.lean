import IGBlueprint.Lib.N56_6FinBmd
import IGBlueprint.Lib.N28_4FinDimB

/-!
# Node 56.6: the lower dimension bound for local evolutions with separated force points

By the localized Girsanov comparison at time zero the driver agrees on a short interval with a path whose law is absolutely continuous
with respect to Brownian motion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric InteractingSLE
open scoped ENNReal NNReal Real

namespace IGBlueprint.Lib.N56_6Fin

open IGBlueprint IGBlueprint.Lib

/-- A set of dimension more than one keeps the bound off the real line. -/
theorem dim_off_line {A : Set ℂ} {d : ℝ} (hd : 1 < d) (hA : ∀ z ∈ A, 0 ≤ z.im) (h : ENNReal.ofReal d ≤ dimH A) :
    ENNReal.ofReal d ≤ dimH (A ∩ IGBlueprint.H) := by
  have hs : A ⊆ (A ∩ IGBlueprint.H) ∪ {z : ℂ | z.im = 0} := fun z hz => by
    rcases (hA z hz).eq_or_lt with h | h
    · exact Or.inr h.symm
    · exact Or.inl ⟨hz, h⟩
  have h1 := h.trans (dimH_mono hs)
  rw [dimH_union] at h1
  rcases le_max_iff.1 h1 with h2 | h2
  · exact h2
  · have h3 := h2.trans ExtBeffara.dimH_real_line_le
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h3
    linarith

theorem ae_small_dim_H {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) (μ : Measure QuantumZipper.RS.CPath) [IsProbabilityMeasure μ]
    (hμ : IsBrownianReal QuantumZipper.RS.canonBM μ) :
    ∀ᵐ f ∂μ, ∀ t : ℝ, 0 < t → ENNReal.ofReal (1 + κ / 8) ≤ dimH (QuantumZipper.sleTrace κ QuantumZipper.RS.canonBM f '' Icc 0 t ∩ IGBlueprint.H) := by
  filter_upwards [ae_small_dim hκ hκ8 μ hμ, ae_tendsto_fwdMapInv_of_ne_eight hμ hκ hκ8.ne, hμ.cont, hμ.eval_zero_ae_eq_zero] with f h1 h2 hc h0 t ht
  refine dim_off_line (by linarith) ?_ (h1 t ht)
  rintro _ ⟨s, hs, rfl⟩
  exact ExtBeffara.mem_Hbar_of_tendsto (continuous_const.mul (hc.comp continuous_real_toNNReal)) (by simp [h0]) hs.1 (h2 s hs.1)

/-- **The lower bound for a local chordal evolution with separated force points.** -/
theorem ae_local_dim_ge {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {k : ℝ} {nL nR : ℕ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
    {W B : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞} (hk : flowing k)
    (hL : ∀ i, xL i ≠ 0) (hR : ∀ i, xR i ≠ 0)
    (hE : Sec2.IsSLEEvolutionUpTo k xL xR ρL ρR P 𝓕 W VL VR B τ)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (T ω : WithTop ℝ≥0))
    (hT0 : ∀ ω, 0 < T ω) (hTτ : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < τ ω)
    (hgood : ∀ᵐ ω ∂P, Sec2.Assembly2.GoodWord ρL ρR (Sec2.Assembly2.contWord W VL VR T ω)) :
    ∀ᵐ ω ∂P, ∀ η : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => W t ω) (τ ω) η →
      ∀ t : ℝ≥0, 0 < t → ENNReal.ofReal (1 + k / 8) ≤ dimH (η '' Icc 0 t ∩ IGBlueprint.H) := by
  have hk8 : k < 8 := by linarith [hk.2]
  obtain ⟨B', gW, gL, gR, ζ, hG, hEq⟩ := Sec5.Aux22Strip.exists_integrated_of_stop hk.1 hE hT hT0 hTτ hgood
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose X hXm μ hμprob hμBM hac hXeq using fun n : ℕ => InteractingSLE.Dimension.exists_brownian_localization hk.1 hG 0 1 (hδ n)
  have hdim : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (1 + k / 8) ≤ dimH (QuantumZipper.sleTrace k QuantumZipper.RS.canonBM (X n ω) '' Icc 0 t ∩ IGBlueprint.H) := fun n => by
    have := hμprob n
    exact ae_of_ae_map (hXm n).aemeasurable ((hac n).ae_le (ae_small_dim_H hk.1 hk8 (μ n) (hμBM n)))
  filter_upwards [hEq, ae_all_iff.2 hdim, ae_all_iff.2 hXeq, hG.2.2.2.2, hTτ] with ω he hd hx hp hτ η hη t ht
  have hw : ContinuousOn (fun t => gW t ω) {t | (t : ℝ≥0∞) < ζ ω} := hp.2.2.2.1
  have hτ0 : (0 : ℝ≥0∞) < τ ω := lt_of_le_of_lt zero_le hτ
  have hζ0 : ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω := by rw [ENNReal.coe_zero]; exact hτ0.trans_le he.2.1
  obtain ⟨ε, hε, hεgap⟩ := InteractingSLE.Dimension.exists_gap_half_lt hw hp.2.2.2.2.1 hp.2.2.2.2.2.1 hζ0
  have hgL : ∀ i, gW 0 ω ≠ gL i 0 ω := fun i h => hL i (by have := hp.2.1 i; have h0 := hp.1; simp only at this h0; rw [← this, ← h, h0])
  have hgR : ∀ i, gW 0 ω ≠ gR i 0 ω := fun i h => hR i (by have := hp.2.2.1 i; have h0 := hp.1; simp only at this h0; rw [← this, ← h, h0])
  have hevn : ∀ᶠ n : ℕ in atTop, (∀ i, 1 / ((n : ℝ) + 1) < |gW 0 ω - gL i 0 ω| / 2) ∧
      ∀ i, 1 / ((n : ℝ) + 1) < |gW 0 ω - gR i 0 ω| / 2 := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine (Filter.eventually_all.2 fun i => h0.eventually (gt_mem_nhds ?_)).and
      (Filter.eventually_all.2 fun i => h0.eventually (gt_mem_nhds ?_))
    · exact half_pos (abs_pos.2 (sub_ne_zero.2 (hgL i)))
    · exact half_pos (abs_pos.2 (sub_ne_zero.2 (hgR i)))
  obtain ⟨n, hnL, hnR⟩ := hevn.exists
  obtain ⟨T₀, hT₀, hT₀'⟩ : ∃ T₀ : ℝ≥0, 0 < T₀ ∧ T₀ ≤ 1 ∧ T₀ < ε.toNNReal ∧ T₀ ≤ T ω := by
    have h1 : (0 : ℝ≥0) < min 1 (min (ε.toNNReal) (T ω)) := lt_min one_pos (lt_min (Real.toNNReal_pos.2 hε) (hT0 ω))
    refine ⟨min 1 (min (ε.toNNReal) (T ω)) / 2, half_pos h1, ?_, ?_, ?_⟩
    · exact (half_lt_self h1).le.trans (min_le_left _ _)
    · exact (half_lt_self h1).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · exact (half_lt_self h1).le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨h1, h2, h3⟩ := hT₀'
  have hTlt : (T₀ : ℝ≥0∞) < τ ω := (ENNReal.coe_le_coe.2 h3).trans_lt hτ
  have hdr : ∀ s : ℝ≥0, s ≤ T₀ → W s ω = √k * (X n ω).1 s := fun s hs => by
    have hsτ : (s : ℝ≥0∞) < τ ω := (ENNReal.coe_le_coe.2 hs).trans_lt hTlt
    have h4 := hx n s (hs.trans h1) (by rw [zero_add]; exact hsτ.trans_le he.2.1) (fun r _ hr => by
      rw [zero_add] at hr
      have hrd : dist r 0 < ε := by
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg r.coe_nonneg]
        exact Real.lt_toNNReal_iff_coe_lt.1 ((hr.trans hs).trans_lt h2)
      obtain ⟨h5, h6⟩ := hεgap r hrd
      constructor
      · intro i
        rcases h5 i with h | h
        · exact (hnL i).le.trans h.le
        · exact absurd h (hgL i)
      · intro i
        rcases h6 i with h | h
        · exact (hnR i).le.trans h.le
        · exact absurd h (hgR i))
    have h0 : gW 0 ω = 0 := hp.1
    rw [zero_add, h0, sub_zero] at h4
    rw [(he.2.2 s hsτ).1, h4]
  have hη' : IsGeneratingTrace (fun s => √k * (X n ω).1 s) T₀ η :=
    Sec7.IsGeneratingTrace.congr_lt (hη.mono_horizon hTlt.le) fun s hs => (hdr s (ENNReal.coe_le_coe.1 hs.le)).symm
  have hc : ContinuousOn (fun s => √k * (X n ω).1 s) {s : ℝ≥0 | (s : ℝ≥0∞) < T₀} := (continuous_const.mul (X n ω).2).continuousOn
  have h0 : √k * (X n ω).1 0 = 0 := by
    rw [← hdr 0 zero_le, (he.2.2 0 (by rw [ENNReal.coe_zero]; exact hτ0)).1]; exact hp.1
  have htr : ∀ s : ℝ≥0, s < T₀ → QuantumZipper.sleTrace k QuantumZipper.RS.canonBM (X n ω) s = η s := fun s hs =>
    hη'.trace_eq hc h0 (ENNReal.coe_lt_coe.2 hs)
  have hm : 0 < min t (T₀ / 2) := lt_min ht (half_pos hT₀)
  refine (hd n (min t (T₀ / 2) : ℝ≥0) (NNReal.coe_pos.2 hm)).trans (dimH_mono (inter_subset_inter_left _ ?_))
  rintro _ ⟨s, hs, rfl⟩
  have hs' : s.toNNReal ≤ min t (T₀ / 2) := Real.toNNReal_le_iff_le_coe.2 hs.2
  have e : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal _ hs.1
  refine ⟨s.toNNReal, ⟨zero_le, hs'.trans (min_le_left _ _)⟩, ?_⟩
  rw [← htr s.toNNReal ((hs'.trans (min_le_right _ _)).trans_lt (half_lt_self hT₀)), e]

end IGBlueprint.Lib.N56_6Fin
