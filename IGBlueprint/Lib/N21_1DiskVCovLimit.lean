import IGBlueprint.Lib.N21_1DiskCovLinear
import IGBlueprint.Lib.N21_1DiskExp

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito

variable {Ω : Type} [MeasurableSpace Ω] {X : Ω → Radial} {N : ℕ} {ω : Ω}

/-- The covariance integral can be clipped at the actual lifetime. -/
theorem diskVCov_clip (τ : Ω → ℝ≥0∞) (φ ψ : DiskTest) :
    diskVCov N X τ φ ψ ω=diskVCov N X (fun ω => min (τ ω) (X ω).life) φ ψ ω := by
  unfold diskVCov
  congr 1
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero ((measurableSet_below τ ω).inter measurableSet_Ioi).nullMeasurableSet
    (fun u h => ⟨by
      change ENNReal.ofReal u < τ ω
      exact (show ENNReal.ofReal u < min (τ ω) (X ω).life from h.1).trans_le (min_le_left _ _),h.2⟩) ?_
  exact ae_of_all _ fun u hu => by
    have h : ¬ENNReal.ofReal u<(X ω).life := fun h => hu.2 ⟨by change ENNReal.ofReal u < min (τ ω) (X ω).life; exact lt_min hu.1.1 h,hu.1.2⟩
    simp [diskIntegrand,h]

/-- At any time, including the lifetime or infinity, the remaining
covariance is a limit of honest subdomain covariances. This obtains
all signed finite-dimensional positivity and linearity by passage to
the limit, even when the terminal residual has no prescribed chart. -/
theorem diskVCov_exists_approx (hc : Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hInt : ∀ φ : DiskTest, MemLp (diskIntegrand N X φ ω) 2 (volume.restrict (Ioi 0)))
    (τ : Ω → ℝ≥0∞) : ∃ O : ℕ → Set ℂ, (∀ n,IsOpen (O n) ∧ O n⊆D) ∧
      ∀ φ ψ : DiskTest,Tendsto (fun n => greenCov (O n) φ ψ) atTop (𝓝 (diskVCov N X τ φ ψ ω)) := by
  by_cases hg : radialValidityEvent N (X ω)
  · let L := min (τ ω) (X ω).life
    by_cases hL : L=0
    · refine ⟨fun _ => D,fun _ => ⟨RadGen.isOpen_D,subset_rfl⟩,fun φ ψ => ?_⟩
      rw [diskVCov_clip (N := N) τ φ ψ]
      have he : below (fun ω => min (τ ω) (X ω).life) ω=∅ := by
        ext u
        change ENNReal.ofReal u<L ↔ u∈(∅:Set ℝ)
        rw [hL]
        simp
      simp [diskVCov,he]
    · obtain ⟨T,hTmono,hTlt,hTlim⟩ := exists_seq_strictMono_tendsto' (show (0:ℝ≥0∞)<L from bot_lt_iff_ne_bot.2 hL)
      have hTL (n : ℕ) : T n<(X ω).life := (hTlt n).2.trans_le (min_le_right _ _)
      let O (n : ℕ) := (X ω).residual (T n).toNNReal
      have hv := radialValidityEvent_valid hc hg
      refine ⟨O,fun n => ⟨(radial_residual_open hv (by rw [ENNReal.coe_toNNReal (ne_top_of_lt (hTL n))];exact hTL n)).1,sdiff_subset⟩,fun φ ψ => ?_⟩
      have hUnion : (⋃ n,below (fun _ : Ω => T n) ω ∩ Ioi 0)=below (fun ω => min (τ ω) (X ω).life) ω ∩ Ioi 0 := by
        ext u
        simp only [mem_iUnion,mem_inter_iff,below,mem_ofPred_eq,mem_Ioi]
        constructor
        · rintro ⟨n,hn,hu⟩
          exact ⟨hn.trans (hTlt n).2,hu⟩
        · rintro ⟨hu,hu0⟩
          obtain ⟨n,hn⟩ := ((tendsto_const_nhds (x := ENNReal.ofReal u)).eventually_lt hTlim hu).exists
          exact ⟨n,hn,hu0⟩
      have hlim := tendsto_setIntegral_of_monotone (μ := volume)
        (f := fun u => diskIntegrand N X φ ω u*diskIntegrand N X ψ ω u)
        (s := fun n => below (fun _ : Ω => T n) ω ∩ Ioi 0)
        (fun n => (measurableSet_below (fun _ : Ω => T n) ω).inter measurableSet_Ioi)
        (fun n m hnm u hu => ⟨by change ENNReal.ofReal u < T m; exact (show ENNReal.ofReal u < T n from hu.1).trans_le (hTmono.monotone hnm),hu.2⟩)
        (IntegrableOn.mono_set ((hInt φ).integrable_mul (hInt ψ)) (by rw [hUnion]; exact inter_subset_right))
      rw [hUnion] at hlim
      have hh := (tendsto_const_nhds (x := greenCov D φ ψ)).sub hlim
      change Tendsto (fun n => diskVCov N X (fun _ => T n) φ ψ ω) atTop
        (𝓝 (diskVCov N X (fun ω => min (τ ω) (X ω).life) φ ψ ω)) at hh
      rw [← diskVCov_clip (N := N) τ φ ψ] at hh
      exact hh.congr fun n => diskVCov_eq_greenCov hc hg (fun _ => T n) (hTL n) φ ψ
  · refine ⟨fun _ => D,fun _ => ⟨RadGen.isOpen_D,subset_rfl⟩,fun φ ψ => ?_⟩
    simp [diskVCov,diskIntegrand,hg]

/-- The covariance at an arbitrary time inherits signed bilinearity and
positive semidefiniteness from the open-subdomain covariances. -/
theorem diskVCov_add_left (hc : Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hInt : ∀ φ : DiskTest, MemLp (diskIntegrand N X φ ω) 2 (volume.restrict (Ioi 0)))
    (τ : Ω → ℝ≥0∞) (φ ψ ξ : DiskTest) :
    diskVCov N X τ (φ+ψ) ξ ω=diskVCov N X τ φ ξ ω+diskVCov N X τ ψ ξ ω := by
  obtain ⟨O,hO,hlim⟩ := diskVCov_exists_approx hc hInt τ
  exact tendsto_nhds_unique (hlim (φ+ψ) ξ) (((hlim φ ξ).add (hlim ψ ξ)).congr fun n =>
    (disk_greenCov_add_left (hO n).1 (hO n).2 φ ψ ξ).symm)

theorem diskVCov_smul_left (hc : Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hInt : ∀ φ : DiskTest, MemLp (diskIntegrand N X φ ω) 2 (volume.restrict (Ioi 0)))
    (τ : Ω → ℝ≥0∞) (c : ℝ) (φ ψ : DiskTest) :
    diskVCov N X τ (c • φ) ψ ω=c*diskVCov N X τ φ ψ ω := by
  obtain ⟨O,hO,hlim⟩ := diskVCov_exists_approx hc hInt τ
  exact tendsto_nhds_unique (hlim (c • φ) ψ) (((hlim φ ψ).const_mul c).congr fun n =>
    (disk_greenCov_smul_left (hO n).1 (hO n).2 c φ ψ).symm)

omit [MeasurableSpace Ω] in
theorem diskVCov_comm (τ : Ω → ℝ≥0∞) (φ ψ : DiskTest) :
    diskVCov N X τ φ ψ ω=diskVCov N X τ ψ φ ω := by
  unfold diskVCov
  rw [disk_greenCov_comm RadGen.isOpen_D subset_rfl φ ψ]
  simp_rw [mul_comm (diskIntegrand N X φ ω _)]

theorem diskVCov_self_nonneg (hc : Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hInt : ∀ φ : DiskTest, MemLp (diskIntegrand N X φ ω) 2 (volume.restrict (Ioi 0)))
    (τ : Ω → ℝ≥0∞) (φ : DiskTest) : 0≤diskVCov N X τ φ φ ω := by
  obtain ⟨O,hO,hlim⟩ := diskVCov_exists_approx hc hInt τ
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim φ φ) fun n => disk_greenCov_self_nonneg (hO n).1 (hO n).2 φ

end IGBlueprint.Lib.N21_1Pair
