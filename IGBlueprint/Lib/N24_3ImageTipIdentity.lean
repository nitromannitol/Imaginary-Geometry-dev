import IGBlueprint.Lib.N24_3ImageRelativeInverse

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- The absolute inward driver phase is the reciprocal tip angle
of the actual plane ray at the corresponding cut. -/
theorem inward_cis_at_cut (e : PlaneRay) (s : ℝ) (u : ℝ≥0) :
    cis ((e.inward s).W u)=cis (-e.U (s+u)) := by
  have h := N21_3.cis_neg_inward e s u
  have h' := congrArg Inv.inv h
  simpa [SW.cis_neg] using h'

/-- The mapped radial tip is the physical image of the source radial
tip in the initial reciprocal chart, at the exact mapped capacity. -/
theorem image_tip_at_mapped_cut {e y : PlaneRay} {E E' : ℝ}
    (he : e.geometricTo E) (hη : ContinuousOn y.η (Iic E'))
    (hη₀ : Tendsto y.η atBot (𝓝 0))
    (hrec : ∀ u≤E',reciprocalDisk (y.trace u) u (y.inv u))
    (hUy : Continuous y.U) (σ : ℝ≃oℝ) (hσE : σ E=E')
    (H : Sph≃ₜSph) (hdom : ∀ u≤E,H '' e.domain u=y.domain (σ u))
    {A B : ℝ→ℂ→ℂ}
    (hAD : ∀ u≤E,BijOn (A u) D D) (hBD : ∀ u≤E,BijOn (B u) D D)
    (hAc : ∀ u≤E,ContinuousOn (A u) (closure D))
    (hBc : ∀ u≤E,ContinuousOn (B u) (closure D))
    (hAB : ∀ u≤E,InvOn (A u) (B u) (closure D) (closure D))
    (hEq : ∀ u≤E,∀ z∈D,y.inv (σ u) (pt (A u z))=H (e.inv u (pt z)))
    (hTip : ∀ u≤E,A u (cis ((e.inward u).W 0))=cis (-y.U (σ u)))
    {s t : ℝ} (hst : s≤ t) (ht : t≤E) :
    radialTip (y.inward (σ s)).W (σ t-σ s).toNNReal =
      A s (radialTip (e.inward s).W (t-s).toNNReal) := by
  have hs := hst.trans ht
  have hWc : Continuous (y.inward (σ s)).W := by
    change Continuous (fun u : ℝ≥0=> -fracTurn (y.U (σ s))-(y.U (σ s+(u:ℝ))-y.U (σ s)))
    exact continuous_const.sub ((hUy.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  rcases hst.eq_or_lt with heq|hlt
  · subst t
    rw [sub_self,Real.toNNReal_zero,sub_self,Real.toNNReal_zero,
      N20_2.radialTip_time_zero (diskGenerated_at_zero hWc),
      N20_2.radialTip_time_zero (((he.2.2.2 s hs).2.2.2 0 (by simpa using hs)).1),
      hTip s hs,inward_cis_at_cut]
    simp
  · have hT : ((σ t-σ s).toNNReal:ℝ)=σ t-σ s := Real.coe_toNNReal _
      (sub_nonneg.2 (σ.monotone hst))
    have hS : ((t-s).toNNReal:ℝ)=t-s := Real.coe_toNNReal _ (sub_nonneg.2 hst)
    obtain ⟨-,hinv,-⟩ := image_relative_inverse he hη hη₀ hrec hUy σ hσE H hdom
      hAD hBD hAc hBc hAB hEq hTip hlt ht
    have hphase : A t (cis ((e.inward s).W (t-s).toNNReal))=
        cis ((y.inward (σ s)).W (σ t-σ s).toNNReal) := by
      rw [inward_cis_at_cut,inward_cis_at_cut,hS,hT,
        show s+(t-s)=t by ring,show σ s+(σ t-σ s)=σ t by ring,
        ←hTip t ht,inward_cis_at_cut]
      simp
    have hb : B t (cis ((y.inward (σ s)).W (σ t-σ s).toNNReal))=
        cis ((e.inward s).W (t-s).toNNReal) := by
      rw [←hphase,(hAB t ht).2 (N20_2.mem_closure_D (norm_cis _))]
    unfold radialTip
    rw [hinv (N20_2.mem_closure_D (norm_cis _))]
    dsimp only
    rw [hb]

end IGBlueprint.Lib.N24_3
