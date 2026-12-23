import IGBlueprint.Lib.ExtMillerWuMt
import IGBlueprint.Lib.ExtMillerWuUc
import IGBlueprint.Lib.ExtMillerWuBi
import IGBlueprint.Lib.N5_3FinGap

/-!
# Miller–Wu, intersection dimension: right pockets at the points on the right of the tip
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open QuantumZipper QuantumZipper.RS InteractingSLE InteractingSLE.Dimension
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3Fin

variable {c : Curve} {η : ℝ → ℂ} {W : ℝ → ℝ} {τ : ℝ}

/-- **The right pocket at a point on the right of the tip**, and its boundary chart. -/
theorem exists_right_chart (hg : Good c) (htr : c.finiteTrace = η '' Ici 0) (S : Smp W η) (hτ : 0 ≤ τ) {x : ℝ} (hx : 0 < x)
    (hF : 0 < (Fb W τ x).im) : ∃ i : Disks .right c, ∃ δ > 0, ∃ (g : ℝ → ℝ) (c₁ C₁ : ℝ), 0 < c₁ ∧ 0 < C₁ ∧ BiL c₁ C₁ g ∧
      ∀ t ∈ Icc (x - δ) (x + δ), g t < 0 ∧ localCoord (representative i).chart (g t) = Fb W τ t ∧ 0 < (Fb W τ t).im := by
  obtain ⟨δ, hδ, hd1, -, hd3⟩ := S.half_disc hτ hx.ne' hF
  set V := QuantumZipper.H ∩ ball (x : ℂ) δ with hV
  have hVp : IsPreconnected V := by rw [hV, inter_comm]; exact HalfPlaneSep.isPreconnected_ball_inter_H (x : ℂ) δ
  obtain ⟨z₁, hz₁⟩ : V.Nonempty := by
    refine ⟨⟨x, δ / 2⟩, show (0:ℝ) < δ / 2 by positivity, ?_⟩
    rw [mem_ball, Complex.dist_eq_re_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, sub_self, sub_zero]
    rw [Real.sqrt_lt' hδ]; nlinarith
  have hdi := QuantumZipper.RS.differentiableOn_fwdMapInv S.c S.z hτ
  set A := fwdMapInv W τ '' V with hA
  have hAp : IsPreconnected A := hVp.image _ (hdi.continuousOn.mono inter_subset_left)
  have hAs : A ⊆ QuantumZipper.H \ η '' Ici 0 := by rintro _ ⟨z, hz, rfl⟩; exact hd1 z hz
  have hz1 := hd1 z₁ hz₁
  obtain ⟨p, hp, hzp⟩ := exists_pocket_at hg (z := pt (fwdMapInv W τ z₁))
    ⟨⟨_, hz1.1, rfl⟩, fun h => hz1.2 (htr ▸ h)⟩
  have hzp' : fwdMapInv W τ z₁ ∈ points p.dom := by
    obtain ⟨u, hu, he⟩ := hzp
    rwa [← OnePoint.coe_injective he]
  have K := pk_of_pocket hg hp htr
  have hAD := K.sub_of_meet hAp hAs (mem_image_of_mem _ hz₁) hzp'
  have hfree : ∀ z ∈ points p.dom, z ∉ fwdHull W τ := by
    intro z hz hzK
    have hcl := (S.cl hτ).closure_eq
    have hsub : points p.dom ⊆ QuantumZipper.H \ closure (η '' Icc 0 τ) := by
      rw [hcl]
      exact fun v hv => ⟨(K.sub hv).1, fun h => (K.sub hv).2 (image_mono Icc_subset_Ici_self h)⟩
    rw [S.tr.2.2 τ hτ] at hzK
    have hb := hzK.2.resolve_left fun h => (hsub hz).2 h
    have hDc : IsPreconnected (points p.dom) := by
      obtain ⟨z₀, -, h⟩ := K.comp; rw [h]; exact isPreconnected_connectedComponentIn
    have h1 : fwdMapInv W τ z₁ ∉ fwdHull W τ := (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull S.c S.z hτ hz₁.1).2
    refine h1 ?_
    rw [S.tr.2.2 τ hτ]
    refine ⟨hz1.1, Or.inr ?_⟩
    rwa [← connectedComponentIn_eq (hDc.subset_connectedComponentIn hz hsub hzp')]
  have hxD : ∀ z ∈ QuantumZipper.H ∩ ball (x : ℂ) δ, fwdMapInv W τ z ∈ points p.dom := fun z hz => hAD (mem_image_of_mem _ hz)
  have hs := right_of_disc hg hp htr S hτ hfree hx hF hδ hxD
  obtain ⟨hq, hqs, hd⟩ := rep_info (diskOf hp hs)
  have K' := pk_of_pocket hg hq htr
  rw [show points (representative (diskOf hp hs)).dom = points p.dom from congrArg points hd] at K'
  obtain ⟨G, hG, hFG⟩ := K'.chart S hτ hδ hxD hd3
  obtain ⟨g, c₁, C₁, hc, hC, hb, hgG⟩ := exists_bil_of_reflect hG
  refine ⟨diskOf hp hs, δ / 2, by positivity, g, c₁, C₁, hc, hC, hb, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hgG t ht
  have h3 := hFG t h1
  rw [h2] at h3
  have h4 := hd3 t h1
  refine ⟨?_, h3, h4⟩
  by_contra hn
  have := nonneg_real hg hq hqs (not_lt.1 hn)
  rw [h3] at this
  exact h4.ne' this

end IGBlueprint.Lib.ExtMillerWu
