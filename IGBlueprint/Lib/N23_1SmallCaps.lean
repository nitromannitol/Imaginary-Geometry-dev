import IGBlueprint.Lib.N29_1S
import IGBlueprint.Lib.N20_2ColD

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib

/-- A radial inverse tip on a sufficiently short driver window cannot
leave the cap about its initial tip. The proof tests interior inverse
approximants and uses the already verified radial velocity estimate
while a trajectory is separated from the driver. -/
theorem radialTip_small_cap {W : Angle} {t : ℝ≥0} (hg : diskGenerated W t)
    {δ : ℝ} (hδ : 0 < δ) (ht : (t : ℝ) < δ^2/64)
    (hw : ∀ u ∈ Icc (0 : ℝ) t, dist (cis (W u.toNNReal)) (cis (W 0)) ≤ δ/4) :
    dist (radialTip W t) (cis (W 0)) < δ := by
  let c := cis (W 0)
  let ζ := cis (W t)
  have hζ : ‖ζ‖ = 1 := norm_cis _
  have hζc : dist ζ c ≤ δ/4 := by
    have h := hw t ⟨t.coe_nonneg,le_rfl⟩
    rwa [Real.toNNReal_coe] at h
  by_contra! hn
  have htend := N20_2.tendsto_radialInv hg hζ
  have htip : δ*3/4 < dist (radialInv W t ζ) c := by
    change δ ≤ dist (radialInv W t ζ) c at hn
    linarith
  have h1 : ∀ᶠ n : ℕ in atTop, δ*3/4 < dist (radialInv W t (N20_2.rseq ζ n)) c :=
    htend.eventually ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds htip)
  have h2 : ∀ᶠ n : ℕ in atTop, dist (N20_2.rseq ζ n) ζ < δ/4 :=
    (N20_2.tendsto_rseq ζ).eventually (ball_mem_nhds ζ (by positivity : 0 < δ/4))
  obtain ⟨n,hy0,hyend⟩ := (h1.and h2).exists
  let v := N20_2.rseq ζ n
  have hv : v ∈ D := N20_2.rseq_mem hζ n
  have hF := N20_2.radialInv_mem hg hv
  obtain ⟨y,hy⟩ := hF
  have hyt : y t = v := by
    rw [← radialMap_eq hy]
    exact N20_2.radialMap_radialInv hg hv
  have hstart : δ*3/4 < dist (y 0) c := by rw [hy.1]; exact hy0
  have hfinish : dist (y t) c < δ/2 := by
    rw [hyt]
    exact (dist_triangle v ζ c).trans_lt (by linarith)
  let f : ℝ → ℝ := fun u => dist (y u) c
  have hyc : ContinuousOn y (Icc (0 : ℝ) t) := fun u hu => (hy.2.2 u hu).continuousWithinAt
  have hfc : ContinuousOn f (Icc (0 : ℝ) t) := continuous_dist.comp_continuousOn (hyc.prodMk continuousOn_const)
  have hstart' : δ/2 < f 0 := by dsimp [f]; linarith
  have hfinish' : f t < δ/2 := hfinish
  let K := Icc (0 : ℝ) t ∩ f ⁻¹' {δ/2}
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hKn : K.Nonempty := by
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc' t.coe_nonneg hfc ⟨hfinish'.le,hstart'.le⟩
    exact ⟨u,hu,he⟩
  obtain ⟨b,hb,hbmin⟩ := hK.exists_isMinOn hKn continuous_id.continuousOn
  have hbe : f b = δ/2 := hb.2
  have hfar (u : ℝ) (hu : u ∈ Icc 0 b) : δ/2 ≤ f u := by
    by_contra! h
    have hsub : Icc (0 : ℝ) u ⊆ Icc 0 t := Icc_subset_Icc_right (hu.2.trans hb.1.2)
    obtain ⟨v',hv',he⟩ := intermediate_value_Icc' hu.1 (hfc.mono hsub) ⟨h.le,hstart'.le⟩
    have hvK : v' ∈ K := ⟨hsub hv',he⟩
    have hbv := hbmin hvK
    have hve : v' = u := le_antisymm hv'.2 (hu.2.trans hbv)
    rw [hve] at he
    linarith
  have hyb : SolOn W 0 b y := fun u hu =>
    ⟨hy.2.1 (Icc_subset_Icc_right hb.1.2 hu),
      (hy.2.2 u (Icc_subset_Icc_right hb.1.2 hu)).mono (Icc_subset_Icc_right hb.1.2)⟩
  have hfarsep (u : ℝ) (hu : u ∈ Icc 0 b) : δ/4 ≤ ‖cis (W u.toNNReal)-y u‖ := by
    have h := dist_triangle (y u) (cis (W u.toNNReal)) c
    have hdriver := hw u (Icc_subset_Icc_right hb.1.2 hu)
    have hf := hfar u hu
    change δ/2 ≤ dist (y u) c at hf
    rw [show dist (y u) (cis (W u.toNNReal)) = ‖cis (W u.toNNReal)-y u‖ by rw [dist_comm,dist_eq_norm]] at h
    linarith
  have hmove := N29_1.solOn_far hb.1.1 hyb (show 0 < δ/4 by positivity) hfarsep
  have hminmove : δ/4 < ‖y b-y 0‖ := by
    have h := dist_triangle (y 0) (y b) c
    change dist (y b) c = δ/2 at hbe
    rw [hbe,show dist (y 0) (y b) = ‖y b-y 0‖ by rw [dist_comm,dist_eq_norm]] at h
    linarith
  have hbtime : b < δ^2/64 := hb.1.2.trans_lt ht
  have hbound : 2/(δ/4)*b < δ/4 := by
    have he : 2/(δ/4)*b = 8*b/δ := by ring
    rw [he,div_lt_iff₀ hδ]
    nlinarith
  linarith [hmove,hbound,hminmove]

end IGBlueprint.Lib.N23_1
