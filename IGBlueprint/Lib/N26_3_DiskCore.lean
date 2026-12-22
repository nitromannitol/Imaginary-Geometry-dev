import IGBlueprint.Lib.N26_3_Types
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Module.Connected

/-! 26.3: a compact part of a uniformized domain lies in the open image of a smaller disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem disk_core {U : Window} {f : SphereMap} (hf : IsUniformization f disc (onSphere U))
    {K : Set Sph} (hc : IsCompact K) (hs : K ⊆ onSphere U) :
    ∃ r ∈ Ioo (0 : ℝ) 1, K ⊆ (f ∘ pt) '' Metric.ball 0 r ∧
      IsOpen ((f ∘ pt) '' Metric.ball 0 r) := by
  have hdisc : ∀ r : ℝ, r < 1 → ∀ z ∈ Metric.ball (0 : ℂ) r, pt z ∈ disc := fun r hr z hz =>
    ⟨z, Metric.ball_subset_ball hr.le hz, rfl⟩
  have hne : ∀ r : ℝ, r < 1 → ∀ z ∈ Metric.ball (0 : ℂ) r, f (pt z) ≠ pole := by
    intro r hr z hz h
    obtain ⟨w, _, hw⟩ := hf.2.2.1.mapsTo (hdisc r hr z hz)
    rw [h] at hw
    exact OnePoint.coe_ne_infty w hw
  have hval : ∀ q : Sph, q ≠ pole → pt (value q) = q := fun q hq => by
    induction q using OnePoint.rec with
    | infty => exact absurd rfl hq
    | coe z => rfl
  have hpt : ∀ r : ℝ, r < 1 → ∀ z ∈ Metric.ball (0 : ℂ) r, pt (localCoord f z) = f (pt z) :=
    fun r hr z hz => hval _ (hne r hr z hz)
  have hopen : ∀ r : Ioo (0 : ℝ) 1, IsOpen ((f ∘ pt) '' Metric.ball 0 (r : ℝ)) := by
    intro r
    have hr0 : (0 : ℝ) < r := r.2.1
    have hr1 : (r : ℝ) < 1 := r.2.2
    have han : AnalyticOnNhd ℂ (localCoord f) (Metric.ball 0 (r : ℝ)) :=
      DifferentiableOn.analyticOnNhd (fun z hz =>
        (hf.2.2.2.2 z (hdisc r hr1 z hz) (hne r hr1 z hz)).differentiableWithinAt)
        Metric.isOpen_ball
    have heq : (f ∘ pt) '' Metric.ball 0 (r : ℝ) =
        pt '' (localCoord f '' Metric.ball 0 (r : ℝ)) := by
      rw [image_image]
      exact image_congr fun z hz => (hpt r hr1 z hz).symm
    rcases han.is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨w, hw⟩ | ho
    · exfalso
      have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (r : ℝ) := Metric.mem_ball_self hr0
      have h2 : ((((r : ℝ) / 2 : ℝ)) : ℂ) ∈ Metric.ball (0 : ℂ) (r : ℝ) := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr0)]
        linarith
      have he : f (pt 0) = f (pt (((r : ℝ) / 2 : ℝ) : ℂ)) := by
        rw [← hpt r hr1 _ h0, ← hpt r hr1 _ h2, hw _ h0, hw _ h2]
      have h3 := hf.2.2.1.injOn (hdisc r hr1 _ h0) (hdisc r hr1 _ h2) he
      have hz : (0 : ℂ) = (((r : ℝ) / 2 : ℝ) : ℂ) := OnePoint.coe_injective h3
      have h4 : (r : ℝ) / 2 = 0 := by exact_mod_cast hz.symm
      linarith
    · rw [heq]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (ho _ Subset.rfl Metric.isOpen_ball)
  have hcover : K ⊆ ⋃ r : Ioo (0 : ℝ) 1, (f ∘ pt) '' Metric.ball 0 (r : ℝ) := by
    intro p hp
    obtain ⟨q, ⟨z, hz, rfl⟩, rfl⟩ := hf.2.2.1.surjOn (hs hp)
    have hz1 : ‖z‖ < 1 := by simpa [D, mem_ball_zero_iff] using hz
    refine mem_iUnion.2 ⟨⟨(‖z‖ + 1) / 2, by constructor <;> linarith [norm_nonneg z]⟩, z, ?_, rfl⟩
    rw [mem_ball_zero_iff]
    change ‖z‖ < (‖z‖ + 1) / 2
    linarith
  haveI : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have hdir : Directed (· ⊆ ·) (fun r : Ioo (0 : ℝ) 1 => (f ∘ pt) '' Metric.ball 0 (r : ℝ)) :=
    fun a b => ⟨max a b,
      image_mono (Metric.ball_subset_ball (Subtype.coe_le_coe.2 (le_max_left a b))),
      image_mono (Metric.ball_subset_ball (Subtype.coe_le_coe.2 (le_max_right a b)))⟩
  obtain ⟨r, hr⟩ := hc.elim_directed_cover _ hopen hcover hdir
  exact ⟨r, r.2, hr, hopen r⟩

end IGBlueprint.Lib.N26_3
