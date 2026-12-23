import IGBlueprint.Lib.N64_7FinCtx
import IGBlueprint.Lib.N64_7FinBdy

/-!
# Node 64.7: the path on the edge of a disk (deterministic)

`arc_rough`: a path which stays on the boundary of a Jordan domain while it is near one of its points on it runs on a simple arc there; so it is not `Rough`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N64_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (wp lc wp_inj wp_wc wc_wp wp_ne wp_cont)
open IGBlueprint.Lib.N59_2Fin (wc)

/-- **The path does not run on the boundary of a Jordan domain.** -/
theorem arc_rough {r : Radial} (hA : N23_1Fin.AllGen r.W) (hR : N64_8Fin.Rough r) {u : ℂ} (hu : u ∈ H) (h0 : r.W 0 = 2 * u.arg)
    {f : SphereMap} {U : Region} {x y : Sph} (hf : StripChart f U x y) {τ₀ : ℝ} {O : Set Sph} (hO : IsOpen O) (hp : f (realPt τ₀) ∈ O)
    {v₀ : ℝ≥0} (hv : f (realPt τ₀) = wp (lc r v₀)) (h : ∀ s, wp (lc r s) ∈ O → wp (lc r s) ∈ frontier U) : False := by
  have hne : f (realPt τ₀) ≠ pt 0 := hv ▸ wp_ne _
  have hcl : ∀ t, realPt t ∈ closure half := fun t => frontier_subset_closure (N47_2Fin.realPt_front t)
  have hrc : Continuous fun t : ℝ => f (realPt t) := by
    rw [← continuousOn_univ]
    exact hf.1.1.2.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn fun t _ => hcl t
  have hN : {z : Sph | z ≠ pt 0 ∧ ‖wc z - wc (f (realPt τ₀))‖ < 1} ∈ 𝓝 (f (realPt τ₀)) := by
    have h1 : ContinuousAt (fun z => ‖wc z - wc (f (realPt τ₀))‖) (f (realPt τ₀)) :=
      ((N59_2Fin.continuousAt_wc hne).sub continuousAt_const).norm
    have h2 : ∀ᶠ z in 𝓝 (f (realPt τ₀)), ‖wc z - wc (f (realPt τ₀))‖ < 1 := h1.eventually (Iio_mem_nhds (by simp))
    filter_upwards [isOpen_compl_singleton.mem_nhds hne, h2] with z h2 h3 using ⟨h2, h3⟩
  obtain ⟨η₁, hη₁, hη⟩ := Metric.mem_nhds_iff.1 (hrc.continuousAt.preimage_mem_nhds hN)
  set η := η₁ / 2 with hηd
  have hη0 : 0 < η := by linarith
  have hin : ∀ t ∈ Icc (τ₀ - η) (τ₀ + η), f (realPt t) ≠ pt 0 ∧ ‖wc (f (realPt t)) - wc (f (realPt τ₀))‖ < 1 := fun t ht =>
    hη (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  -- the simple arc
  set g : ℝ → Sph := fun s => coverDisk u (f (realPt (τ₀ - η + 2 * η * s))) with hg
  have hpar : ∀ s ∈ Icc (0:ℝ) 1, τ₀ - η + 2 * η * s ∈ Icc (τ₀ - η) (τ₀ + η) := fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hgc : ContinuousOn g (Icc 0 1) := fun s hs =>
    (ContinuousAt.comp (f := fun s : ℝ => f (realPt (τ₀ - η + 2 * η * s))) (N57_2Fin.cov_cont u (hin _ (hpar s hs)).1)
      (hrc.comp (by fun_prop : Continuous fun s : ℝ => τ₀ - η + 2 * η * s)).continuousAt).continuousWithinAt
  have hgi : InjOn g (Icc 0 1) := fun s hs t ht e => by
    obtain ⟨a1, a2⟩ := hin _ (hpar s hs)
    obtain ⟨b1, b2⟩ := hin _ (hpar t ht)
    obtain ⟨n, hn⟩ := N65_2Fin.fibre_in hu a1 b1 (congrArg (diskToHalf u) e)
    have h3 : ‖(2 * π * n : ℂ)‖ < 2 := by
      have e3 : (2 * π * n : ℂ) = (wc (f (realPt (τ₀ - η + 2 * η * s))) - wc (f (realPt τ₀))) - (wc (f (realPt (τ₀ - η + 2 * η * t))) - wc (f (realPt τ₀))) := by
        rw [hn]; ring
      rw [e3]; exact (norm_sub_le _ _).trans_lt (by linarith)
    have h4 : n = 0 := by
      by_contra h5
      have h6 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs h5
      have h7 : ‖(2 * π * n : ℂ)‖ = 2 * π * |(n:ℝ)| := by
        rw [show (2 * π * n : ℂ) = ((2 * π * n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
      rw [h7] at h3
      nlinarith [Real.pi_gt_three]
    have h5 : f (realPt (τ₀ - η + 2 * η * s)) = f (realPt (τ₀ - η + 2 * η * t)) := by
      rw [← wp_wc a1, ← wp_wc b1, hn, h4, Int.cast_zero, mul_zero, add_zero]
    have h6 : ((τ₀ - η + 2 * η * s : ℝ) : ℂ) = ((τ₀ - η + 2 * η * t : ℝ) : ℂ) := OnePoint.coe_injective (hf.2 (hcl _) (hcl _) h5)
    have h7 := Complex.ofReal_injective h6
    have h8 : 2 * η * (s - t) = 0 := by linarith
    rcases mul_eq_zero.1 h8 with h9 | h9 <;> linarith
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hgc
  -- the rest of the boundary
  set A := f '' (frontier half ∩ (pt '' ball (τ₀ : ℂ) η)ᶜ) with hAd
  have hAc : IsClosed A := by
    refine (IsCompact.image_of_continuousOn ?_ (hf.1.1.2.mono fun z hz => frontier_subset_closure hz.1)).isClosed
    exact (isClosed_frontier.inter (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl).isCompact
  have hpA : f (realPt τ₀) ∉ A := by
    rintro ⟨k, ⟨hk1, hk2⟩, e⟩
    have := hf.2 (frontier_subset_closure hk1) (hcl _) e
    subst this
    exact hk2 ⟨_, mem_ball_self hη0, rfl⟩
  have hO' : (fun s : ℝ≥0 => wp (lc r s)) ⁻¹' (O ∩ Aᶜ) ∈ 𝓝 v₀ :=
    (wp_cont.comp (N57_2Fin.lc_cont hA)).continuousAt.preimage_mem_nhds ((hO.inter hAc.isOpen_compl).mem_nhds (by
      show wp (lc r v₀) ∈ _; rw [← hv]; exact ⟨hp, hpA⟩))
  obtain ⟨q, hq, hq'⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (nhdsWithin_le_nhds (s := Ici v₀) hO')
  refine hR v₀ q hq _ (hφ.simple hgi) ?_
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨h1, h2⟩ := hq' hs
  have h3 := h s h1
  rw [(N38_1Fin.frontier_strip hf).1] at h3
  obtain ⟨k, hk, hk'⟩ := h3
  have h4 : k ∈ pt '' ball (τ₀ : ℂ) η := by
    by_contra h5
    exact h2 (show wp (lc r s) ∈ A from hk' ▸ ⟨k, ⟨hk, h5⟩, rfl⟩)
  rcases N17_2Far.frontier_half_cases hk with h5 | ⟨τ, rfl⟩
  · obtain ⟨z, -, hz⟩ := h4
    exact absurd (hz.trans h5) (OnePoint.coe_ne_infty z)
  · obtain ⟨z, hz, hz'⟩ := h4
    have h6 : z = (τ : ℂ) := OnePoint.coe_injective hz'
    subst h6
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz
    rw [hφ.trace]
    refine ⟨(τ - τ₀ + η) / (2 * η), ⟨by apply div_nonneg <;> linarith, by rw [div_le_one (by linarith)]; linarith⟩, ?_⟩
    have h7 : τ₀ - η + 2 * η * ((τ - τ₀ + η) / (2 * η)) = τ := by field_simp; ring
    show coverDisk u (f (realPt (τ₀ - η + 2 * η * ((τ - τ₀ + η) / (2 * η))))) = pt (r.tip s)
    rw [h7, show f (realPt τ) = wp (lc r s) from hk', N57_2Fin.cover_wp, N57_2Fin.lc_exp hA u h0]

end IGBlueprint.Lib.N64_7Fin
