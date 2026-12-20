import IGBlueprint.Lib.N4_1AmbientPointLimit
import IGBlueprint.Lib.N4_1AmbientLossIntegral
import IGBlueprint.Lib.N4_1AmbientMean

/-! The finite variation part of the corrected innovation has the
same stopped limit and is frozen when the point is lost. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem ambient_drift_tendsto_loss {v : Ω → ℝ → ℝ}
    {τ : ℕ → Ω → ℝ≥0∞} {σ : Ω → ℝ≥0∞}
    (hmono : Monotone τ) (hle : ∀ n, τ n ≤ σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω)))
    (hint : ∀ᵐ ω ∂P, IntegrableOn (v ω) (Ioi 0))
    (hm : ∀ n, AEStronglyMeasurable (fun ω => ∫ u in below (τ n) ω ∩ Ioi 0,v ω u) P) :
    TendstoInMeasure P (fun n ω => ∫ u in below (τ n) ω ∩ Ioi 0,v ω u)
      atTop (fun ω => ∫ u in below σ ω ∩ Ioi 0,v ω u) := by
  apply tendstoInMeasure_of_tendsto_ae hm
  filter_upwards [hlim,hint] with ω hω hi
  let S (n : ℕ) := below (τ n) ω ∩ Ioi 0
  have hS : (⋃ n,S n) = below σ ω ∩ Ioi 0 := by
    ext u
    simp only [S,mem_iUnion,below,mem_setOf_eq,mem_Ioi,mem_inter_iff]
    constructor
    · rintro ⟨n,h1,h2⟩
      exact ⟨h1.trans_le (hle n ω),h2⟩
    · rintro ⟨h1,h2⟩
      obtain ⟨n,hn⟩ := (hω.eventually (lt_mem_nhds h1)).exists
      exact ⟨n,hn,h2⟩
  have hmS : Monotone S := fun n m hnm u hu => ⟨hu.1.trans_le (hmono hnm ω),hu.2⟩
  have hI : IntegrableOn (v ω) (⋃ n,S n) := by rw [hS]; exact hi.mono_set inter_subset_right
  have h := tendsto_setIntegral_of_monotone (fun n => (measurableSet_below (τ n) ω).inter measurableSet_Ioi)
    hmS hI
  rwa [hS] at h

theorem ambient_drift_frozen_at_loss {v : Ω → ℝ → ℝ} {τ σ : Ω → ℝ≥0∞}
    (hle : τ ≤ σ)
    (hz : ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (below σ ω ∩ Ioi 0)),
      u ∉ below τ ω → v ω u = 0) :
    (fun ω => ∫ u in below τ ω ∩ Ioi 0,v ω u) =ᵐ[P]
      fun ω => ∫ u in below σ ω ∩ Ioi 0,v ω u := by
  filter_upwards [hz] with ω hω
  have he : (v ω) =ᵐ[volume.restrict (below σ ω ∩ Ioi 0)] (below τ ω).indicator (v ω) := by
    filter_upwards [hω] with u hu
    by_cases h : u ∈ below τ ω
    · exact (indicator_of_mem h _).symm
    · rw [indicator_of_notMem h,hu h]
  rw [integral_congr_ae he,setIntegral_indicator (measurableSet_below τ ω)]
  have hsub : below τ ω ⊆ below σ ω := fun u hu => hu.trans_le (hle ω)
  have hset : (below σ ω ∩ Ioi 0) ∩ below τ ω = below τ ω ∩ Ioi 0 := by
    ext u
    simp only [mem_inter_iff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hsub h.1,h.2⟩,h.1⟩⟩
  rw [hset]

/-- Actual protected point-mean differences identify the terminal
corrected stochastic and drift limit, including loss. -/
theorem ambient_mean_at_loss {I V : ℕ → Ω → ℝ} {J D : Ω → ℝ} {m : ℝ}
    (hIm : ∀ n, AEStronglyMeasurable (I n) P) (hVm : ∀ n, AEStronglyMeasurable (V n) P)
    (hI : TendstoInMeasure P I atTop J) (hV : TendstoInMeasure P V atTop D)
    {A : Set Ω} {d : Ω → ℝ}
    (hactive : ∀ᵐ ω ∂P, ω ∈ A → Tendsto (fun n => m+I n ω-V n ω) atTop (𝓝 (d ω)))
    (hlost : ∀ᵐ ω ∂P, ω ∉ A → Tendsto (fun n => m+I n ω-V n ω) atTop (𝓝 0)) :
    (fun ω => m+J ω-D ω) =ᵐ[P] A.indicator d := by
  have h := N21_1Pair.restart_tendstoInMeasure_sub hVm hIm hV hI
  have hc : TendstoInMeasure P (fun _ : ℕ => fun _ : Ω => m) atTop (fun _ => m) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => tendsto_const_nhds)
  have h0 := N21_1Pair.restart_tendstoInMeasure_sub
    (fun _ => aestronglyMeasurable_const (b := m)) (fun n => (hVm n).sub (hIm n)) hc h
  have h' : TendstoInMeasure P (fun n ω => m+I n ω-V n ω) atTop (fun ω => m+J ω-D ω) := by
    refine (h0.congr_left (fun n => ae_of_all _ fun ω => ?_)).congr_right (ae_of_all _ fun ω => ?_)
    · change m-(V n ω-I n ω) = _
      ring
    · change m-(D ω-J ω) = _
      ring
  exact ambient_point_difference_limit (fun n => (aestronglyMeasurable_const.add (hIm n)).sub (hVm n))
    h' hactive hlost

end IGBlueprint.Lib.N4_1
