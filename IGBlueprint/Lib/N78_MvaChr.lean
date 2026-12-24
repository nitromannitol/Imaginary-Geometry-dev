import IGBlueprint.Lib.N78_MvaLft
import IGBlueprint.Lib.N78_McoCon

/-!
# Node 78.1: the chart of the larger domain at a bank

`exists_twin`: `φ`, `a` is a chart of a component off `T`, and `S ⊆ T` is attached to the outside. Along an interval which `φ` sends into `S` or into the
wall, a chart `ψ`, `b` of the component off `S` sees the same points, by a strictly increasing real map, and the arguments agree in the limit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N78_Mva

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mco
open InteractingSLE.Sec5.Aux61TwoS (IsPosReflect)

/-- The two charts, joined by `μ` on the half plane and by `m` on the real line. -/
structure Twin (S : Set ℂ) (φ : ℂ → ℂ) (a : ℂ → ℝ) (s₁ t₁ : ℝ) (ψ : ℂ → ℂ) (b : ℂ → ℝ) (m : ℝ → ℝ) (μ : ℂ → ℂ) : Prop where
  chart : IsChart S ψ b
  mono : StrictMonoOn m (Icc s₁ t₁)
  cont : ContinuousOn m (Icc s₁ t₁)
  bank : ContinuousOn ψ (H ∪ bar (m s₁) (m t₁))
  same : ∀ x ∈ Ioo s₁ t₁, ψ ((m x : ℝ) : ℂ) = φ (x : ℂ)
  comp : ∀ u ∈ H, ψ (μ u) = φ u
  lim : ∀ x ∈ Ioo s₁ t₁, Tendsto μ (𝓝[H] (x : ℂ)) (𝓝[H] ((m x : ℝ) : ℂ))
  arg : ∀ x ∈ Ioo s₁ t₁, Tendsto (fun u => a u - b (μ u)) (𝓝[H] (x : ℂ)) (𝓝 0)
  back : ∃ Θ : ℂ → ℂ, ∀ x ∈ Ioo s₁ t₁, Tendsto Θ (𝓝[H] ((m x : ℝ) : ℂ)) (𝓝[H] (x : ℂ)) ∧ ∀ᶠ y in 𝓝[H] ((m x : ℝ) : ℂ), μ (Θ y) = y

/-- The inverse of `μ` at a point with a positive real reflection. -/
theorem back_of {μ G : ℂ → ℂ} {x r : ℝ} (hi : InjOn μ H) (h : IsPosReflect μ G x r) :
    Tendsto (invFunOn μ H) (𝓝[H] (G x)) (𝓝[H] (x : ℂ)) ∧ ∀ᶠ y in 𝓝[H] (G x), μ (invFunOn μ H y) = y := by
  refine ⟨h.tendsto_leftInv fun w hw => hi.leftInvOn_invFunOn hw.1, ?_⟩
  obtain ⟨δ, hδ, h1⟩ := InteractingSLE.Sec5.Aux61Cpt.IsPosReflect.exists_local_preimage h
  filter_upwards [inter_mem_nhdsWithin H (ball_mem_nhds (G x) hδ)] with y hy
  obtain ⟨u, hu, e, h2, -⟩ := h1 y hy.2
  have huH : u ∈ H := h2 hy.1
  exact invFunOn_eq ⟨u, huH, by rw [← h.eqOn ⟨huH, hu⟩, e]⟩

theorem exists_twin {S T : Set ℂ} (hS : IsOpen (H \ S)) (hA : Attached S) (hST : S ⊆ T) {φ : ℂ → ℂ} {a : ℂ → ℝ} (hc : IsChart T φ a) {s t : ℝ}
    (hcont : ContinuousOn φ (H ∪ bar s t)) (hb : ∀ x ∈ Ioo s t, φ (x : ℂ) ∈ S ∨ (φ (x : ℂ)).im = 0) {s₁ t₁ : ℝ} (h1 : s < s₁) (h2 : s₁ < t₁)
    (h3 : t₁ < t) : ∃ ψ b m μ, Twin S φ a s₁ t₁ ψ b m μ := by
  obtain ⟨z₀, hz₀, hd, hi, him, ha⟩ := hc
  have ho := QuantumZipper.isOpen_H
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hφT : MapsTo φ H (H \ T) := fun u hu => connectedComponentIn_subset _ _ (him ▸ mem_image_of_mem φ hu)
  have hφS : MapsTo φ H (H \ S) := fun u hu => ⟨(hφT hu).1, fun h => (hφT hu).2 (hST h)⟩
  -- the component of the larger domain
  set z₁ := φ Complex.I with hz₁
  have hz₁S : z₁ ∈ H \ S := hφS hI
  set D := connectedComponentIn (H \ S) z₁ with hDd
  have hD : IsOpen D := hS.connectedComponentIn
  have hDS : D ⊆ H \ S := connectedComponentIn_subset _ _
  have hφD : MapsTo φ H D := by
    have hpc : IsPreconnected (φ '' H) := (convex_halfSpace_im_gt 0).isPreconnected.image _ hd.continuousOn
    exact mapsTo_iff_image_subset.2 (hpc.subset_connectedComponentIn (mem_image_of_mem φ hI) (image_subset_iff.2 hφS))
  have hsc := N78_Msg.simply_comp hS sdiff_subset hA hz₁S
  obtain ⟨F, hF, -⟩ := InteractingSLE.exists_isConformalBijection_ball hD (isConnected_connectedComponentIn_iff.2 hz₁S) hsc
    (InteractingSLE.RLC.RetZone.ne_univ_of_subset_H (hDS.trans sdiff_subset)) (mem_connectedComponentIn hz₁S)
  have hφlim : ∀ x ∈ Ioo s t, Tendsto φ (𝓝[H] (x : ℂ)) (𝓝 (φ x)) := fun x hx =>
    (hcont x (.inr ⟨x, hx, rfl⟩)).mono_left (nhdsWithin_mono _ subset_union_left)
  have hout : ∀ x ∈ Ioo s t, φ (x : ℂ) ∉ D := fun x hx h => by
    rcases hb x hx with h' | h'
    · exact (hDS h).2 h'
    · have h4 : 0 < (φ (x : ℂ)).im := (hDS h).1
      exact h4.ne' h'
  obtain ⟨s₀, hs1, hs2⟩ := exists_between h1
  obtain ⟨M, hM, hMim⟩ := ref_map hF hD hd hi hφD (fun x hx => ⟨_, hout x hx, hφlim x hx⟩) hs1 (hs2.trans (h2.trans h3))
  -- the map of the half plane
  set μ : ℂ → ℂ := fun u => M (φ u) with hμ
  have hμd : DifferentiableOn ℂ μ H := hM.1.comp hd hφD
  have hμm : MapsTo μ H H := fun u hu => hM.2.mapsTo (hφD hu)
  have hμi : InjOn μ H := hM.2.injOn.comp hi hφD
  obtain ⟨m, hm1, hm2, hm3⟩ := real_map hμd hμm hμi hMim
  have hsub : Icc s₁ t₁ ⊆ Ioo s₀ t := fun x hx => ⟨hs2.trans_le hx.1, hx.2.trans_lt h3⟩
  have hinv := InteractingSLE.isConformalBijection_invFunOn hD hM
  set Ψ := invFunOn M D with hΨ
  have hcomp : ∀ u ∈ H, Ψ (μ u) = φ u := fun u hu => hM.2.injOn.leftInvOn_invFunOn (hφD hu)
  have hback : ∀ x ∈ Ioo s₀ t, Tendsto (invFunOn μ H) (𝓝[H] ((m x : ℝ) : ℂ)) (𝓝[H] (x : ℂ)) ∧
      ∀ᶠ y in 𝓝[H] ((m x : ℝ) : ℂ), μ (invFunOn μ H y) = y := fun x hx => by
    obtain ⟨-, G, r, hG, e⟩ := hm3 x hx
    rw [← e]; exact back_of hμi hG
  have hΨlim : ∀ x ∈ Ioo s₀ t, Tendsto Ψ (𝓝[H] ((m x : ℝ) : ℂ)) (𝓝 (φ x)) := fun x hx => by
    obtain ⟨h4, h5⟩ := hback x hx
    refine ((hφlim x ⟨hs1.trans hx.1, hx.2⟩).comp h4).congr' ?_
    filter_upwards [h5, h4.eventually self_mem_nhdsWithin] with y h6 h7
    rw [comp_apply, ← hcomp _ h7, h6]
  -- the second chart
  set ψ := extendFrom H Ψ with hψ
  have hcl : ∀ z : ℂ, z ∈ H → z ∈ closure H := fun z hz => subset_closure hz
  have hclr : ∀ x : ℝ, (x : ℂ) ∈ closure H := fun x => mem_closure_iff_nhdsWithin_neBot.2 (bot_real' x)
  have hψH : EqOn ψ Ψ H := fun z hz => extendFrom_eq (hcl z hz) (hinv.1.continuousOn z hz)
  have hψr : ∀ x ∈ Ioo s₀ t, ψ ((m x : ℝ) : ℂ) = φ x := fun x hx => extendFrom_eq (hclr _) (hΨlim x hx)
  have hψd : DifferentiableOn ℂ ψ H := hinv.1.congr hψH
  have hψi : InjOn ψ H := (hψH.injOn_iff).2 hinv.2.injOn
  have hψc : ∀ u ∈ H, ψ (μ u) = φ u := fun u hu => (hψH (hμm hu)).trans (hcomp u hu)
  obtain ⟨b, hb1, hb2⟩ := lift_norm ha hψd hψi hμd hμm hψc (hs2.trans (h2.trans h3)) fun x hx => by
    obtain ⟨-, G, r, hG, -⟩ := hm3 x hx
    exact ⟨G, r, hG⟩
  have hsub' : Ioo s₁ t₁ ⊆ Ioo s₀ t := Ioo_subset_Icc_self.trans hsub
  refine ⟨ψ, b, m, μ, ⟨z₁, hz₁S, hψd, hψi, (hψH.image_eq).trans hinv.2.image_eq, hb1⟩, hm1.mono hsub, hm2.mono hsub, ?_, fun x hx => hψr x (hsub' hx),
    hψc, fun x hx => (hm3 x (hsub' hx)).1, fun x hx => hb2 x (hsub' hx), _, fun x hx => hback x (hsub' hx)⟩
  refine continuousOn_extendFrom (union_subset (fun z hz => hcl z hz) ?_) ?_
  · rintro _ ⟨y, -, rfl⟩; exact hclr y
  · rintro z (hz | ⟨y, hy, rfl⟩)
    · exact ⟨_, hinv.1.continuousOn z hz⟩
    · obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo h2.le (hm2.mono hsub) hy
      exact ⟨_, hΨlim x (hsub' hx)⟩

/-- **From the twin charts to `Moved`**: what is left is that the two functions agree in the limit at the bank. -/
theorem Twin.moved {q : ℝ} {S : Set ℂ} {g g' : ℂ → ℝ} {φ ψ μ : ℂ → ℂ} {a b : ℂ → ℝ} {s₁ t₁ : ℝ} {m : ℝ → ℝ} (h : Twin S φ a s₁ t₁ ψ b m μ)
    (hg : ∀ x ∈ Ioo s₁ t₁, Tendsto (fun u => g' (φ u) - g (φ u)) (𝓝[H] (x : ℂ)) (𝓝 0)) : Moved q S g g' φ a s₁ t₁ ψ b m := by
  refine ⟨h.chart, h.mono, h.cont, h.bank, h.same, fun x hx v hv => ?_, fun x hx v hv => ?_⟩
  · obtain ⟨Θ, hΘ⟩ := h.back
    obtain ⟨h1, h2⟩ := hΘ x hx
    have h3 := (hv.comp h1).sub ((h.arg x hx).comp h1)
    rw [sub_zero] at h3
    refine h3.congr' (h2.mono fun y hy => ?_)
    simp only [comp_apply, hy, sub_sub_cancel]
  · have h1 := ((hg x hx).add (hv.comp (h.lim x hx))).sub ((h.arg x hx).const_mul (chi q))
    rw [zero_add, mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [comp_apply, h.comp u hu]
    ring

end IGBlueprint.Lib.N78_Mva
