import IGBlueprint.Lib.N4_1AmbientBoundedIntegrand
import IGBlueprint.Lib.N4_1AmbientTestedDifference
import Mathlib.MeasureTheory.Measure.Prod

/-! Bounded truncation of a jointly observed discrepancy provides a
square-integrable coefficient on the full sample space. The actual
untruncated coefficient agrees with it on a measurable exhaustion of
sample records, simultaneously for almost all spatial and time points. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Avg

variable {Ω Z : Type} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]

def ambientClip (L x : ℝ) : ℝ := max (-L) (min L x)

theorem ambientClip_eq {L x : ℝ} (h : |x|≤L) : ambientClip L x=x := by
  rw [abs_le] at h
  unfold ambientClip
  rw [min_eq_right h.2,max_eq_right h.1]

theorem ambientClip_bound {L : ℝ} (hL : 0≤L) (x : ℝ) : |ambientClip L x|≤L := by
  unfold ambientClip
  exact abs_le.2 ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem ambientClip_zero {L : ℝ} (hL : 0≤L) : ambientClip L 0=0 := ambientClip_eq (by simpa using hL)

theorem ambientClip_continuous (L : ℝ) : Continuous (ambientClip L) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem ambient_clipped_integrand {F : Filtration ℝ≥0 mΩ} {g : Ω → ℝ → ℝ}
    {T : ℝ≥0} {L : ℝ} (hL : 0≤L) (hz : ∀ ω u, (T:ℝ)<u → g ω u=0)
    (hm : ∀ t : ℝ≥0, @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _
      (fun p => g p.2 (min p.1 (t:ℝ)))) :
    IsIntegrand F (fun ω u => ambientClip L (g ω u)) (L^2*(T:ℝ)) :=
  isIntegrand_of_bounded_slab hL (fun ω u => ambientClip_bound hL _) (fun ω u hu => by rw [hz ω u hu,ambientClip_zero hL])
    (fun t => (ambientClip_continuous L).measurable.comp (hm t))

theorem ambient_predSum_congr_ae_time {X : ℝ≥0 → Ω → ℝ} {g h : Ω → ℝ → ℝ} (ω : Ω)
    (he : g ω =ᵐ[volume.restrict (Ioi 0)] h ω) (n : ℕ) : predSum X g n ω=predSum X h n ω := by
  unfold predSum elemSum coef
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1
  unfold avgB
  congr 1
  have hle := grid_mono n (Nat.sub_le i 1)
  rw [intervalIntegral.integral_of_le hle,intervalIntegral.integral_of_le hle]
  apply integral_congr_ae
  exact ae_restrict_of_ae_restrict_of_subset (show Ioc (grid n (i-1)) (grid n i)⊆Ioi 0 from fun x hx => (grid_nonneg n _).trans_lt hx.1) he

variable {Q : Measure Z} [IsFiniteMeasure Q]

def ambientCoeffEvent (Q : Measure Z) (g : Ω × Z → ℝ → ℝ) (L : ℝ) : Set Ω :=
  {ω | ∀ᵐ p ∂Q.prod (volume.restrict (Ioi 0)), |g (ω,p.1) p.2|≤L}

theorem ambientCoeffEvent_measurable {g : Ω × Z → ℝ → ℝ}
    (hg : Measurable (fun p : Ω × (Z × ℝ) => g (p.1,p.2.1) p.2.2)) (L : ℝ) :
    MeasurableSet (ambientCoeffEvent Q g L) := by
  let S := {p : Ω × (Z × ℝ) | L < |g (p.1,p.2.1) p.2.2|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hg.abs
  have hm := measurable_measure_prodMk_left (ν:=Q.prod (volume.restrict (Ioi 0))) hS
  have he : ambientCoeffEvent Q g L = {ω | Q.prod (volume.restrict (Ioi 0)) (Prod.mk ω ⁻¹' S)=0} := by
    ext ω
    simp only [ambientCoeffEvent,mem_setOf_eq,ae_iff,not_le,S,mem_preimage]
    rfl
  rw [he]
  exact measurableSet_eq_fun hm measurable_const

theorem ambientCoeffEvent_cover {g : Ω × Z → ℝ → ℝ} (h : ∀ ω, ∃ C : ℝ, ∀ z u, |g (ω,z) u|≤C) :
    ∀ ω, ∃ n : ℕ, ω∈ambientCoeffEvent Q g n := by
  intro ω
  obtain ⟨C,hC⟩ := h ω
  obtain ⟨n,hn⟩ := exists_nat_gt C
  exact ⟨n,ae_of_all _ fun p => (hC p.1 p.2).trans hn.le⟩

theorem ambientCoeffEvent_ae_clip {P : Measure Ω} [IsFiniteMeasure P]
    {g : Ω × Z → ℝ → ℝ} (hg : Measurable (fun p : Ω × (Z × ℝ) => g (p.1,p.2.1) p.2.2)) (L : ℝ) :
    ∀ᵐ z ∂Q, ∀ᵐ ω ∂P.restrict (ambientCoeffEvent Q g L),
      (fun u => ambientClip L (g (ω,z) u)) =ᵐ[volume.restrict (Ioi 0)] (g (ω,z)) := by
  let ν := P.restrict (ambientCoeffEvent Q g L)
  let S := {p : (Ω × Z) × ℝ | L < |g p.1 p.2|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (hg.comp (by fun_prop : Measurable (fun p : (Ω × Z) × ℝ => (p.1.1,p.1.2,p.2)))).abs
  have hM := measurable_measure_prodMk_left (ν:=volume.restrict (Ioi 0)) hS
  have hBad : MeasurableSet {p : Ω × Z | ∀ᵐ u ∂volume.restrict (Ioi 0), |g p u|≤L} := by
    convert measurableSet_eq_fun hM (measurable_const (a:=(0:ℝ≥0∞))) using 1
    ext p
    simp only [mem_setOf_eq,ae_iff,not_le,S,mem_preimage]
    rfl
  have hω : ∀ᵐ ω ∂ν, ∀ᵐ z ∂Q, ∀ᵐ u ∂volume.restrict (Ioi 0), |g (ω,z) u|≤L := by
    filter_upwards [ae_restrict_mem (ambientCoeffEvent_measurable hg L)] with ω hω
    exact Measure.ae_ae_of_ae_prod hω
  have hprod := (Measure.ae_prod_iff_ae_ae hBad).2 hω
  have hswap := (Measure.measurePreserving_swap (μ:=Q) (ν:=ν)).quasiMeasurePreserving
  filter_upwards [Measure.ae_ae_of_ae_prod (hswap.ae hprod)] with z hz
  filter_upwards [hz] with ω hω
  exact hω.mono fun u hu => ambientClip_eq hu

end IGBlueprint.Lib.N4_1
