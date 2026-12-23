import IGBlueprint.Lib.N78_MvaLft

/-!
# Node 78.1, `CornerStep`: arguments of derivatives

`lift_comp`, `lift_div`: the argument of the derivative of a composition. `wall_lift`: it is a multiple of `2 π` along an interval which stays real, and the
map is increasing there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mvq

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mva

variable {f F h : ℂ → ℂ} {A B C : ℂ → ℝ} {s t : ℝ}

theorem deriv_split (hh : DifferentiableOn ℂ h H) (hm : MapsTo h H H) (hF : DifferentiableOn ℂ F H) (he : ∀ u ∈ H, f u = F (h u)) {u : ℂ} (hu : u ∈ H) :
    deriv f u = deriv F (h u) * deriv h u := by
  have ho := QuantumZipper.isOpen_H
  have h2 : f =ᶠ[𝓝 u] F ∘ h := mem_of_superset (ho.mem_nhds hu) fun v hv => he v hv
  rw [h2.deriv_eq]
  exact ((hF.differentiableAt (ho.mem_nhds (hm hu))).hasDerivAt.comp u (hh.differentiableAt (ho.mem_nhds hu)).hasDerivAt).deriv

theorem lift_comp (hh : DifferentiableOn ℂ h H) (hm : MapsTo h H H) (hF : DifferentiableOn ℂ F H) (he : ∀ u ∈ H, f u = F (h u)) (hB : Lift H F B)
    (hC : Lift H h C) : Lift H f fun u => B (h u) + C u := by
  refine ⟨(hB.1.comp hh.continuousOn hm).add hC.1, fun u hu => ?_⟩
  have h1 := hB.2 _ (hm hu)
  have h2 := hC.2 u hu
  rw [deriv_split hh hm hF he hu]
  refine ⟨mul_ne_zero h1.1 h2.1, ?_⟩
  rw [norm_mul]
  conv_lhs => rw [h1.2, h2.2]
  rw [show cis (B (h u) + C u) = cis (B (h u)) * cis (C u) by unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring]
  push_cast; ring

theorem lift_div (hh : DifferentiableOn ℂ h H) (hm : MapsTo h H H) (hF : DifferentiableOn ℂ F H) (he : ∀ u ∈ H, f u = F (h u)) (hA : Lift H f A)
    (hB : Lift H F B) : Lift H h fun u => A u - B (h u) := by
  refine ⟨hA.1.sub (hB.1.comp hh.continuousOn hm), fun u hu => argOf_mul (hB.2 _ (hm hu)) ?_⟩
  rw [← deriv_split hh hm hF he hu]; exact hA.2 u hu

/-- The boundary values along an interval on which the imaginary part tends to zero. -/
theorem wall_lift (hh : DifferentiableOn ℂ h H) (hm : MapsTo h H H) (hi : InjOn h H) (hC : Lift H h C) (hst : s < t)
    (him : ∀ x ∈ Ioo s t, Tendsto (fun u => (h u).im) (𝓝[H] (x : ℂ)) (𝓝 0)) :
    ∃ (n : ℤ) (m : ℝ → ℝ), StrictMonoOn m (Ioo s t) ∧ ContinuousOn m (Ioo s t) ∧ (∀ x ∈ Ioo s t, Tendsto h (𝓝[H] (x : ℂ)) (𝓝[H] ((m x : ℝ) : ℂ))) ∧
      (∀ x ∈ Ioo s t, Tendsto C (𝓝[H] (x : ℂ)) (𝓝 (2 * π * n))) ∧
      ∃ Θ : ℂ → ℂ, ∀ x ∈ Ioo s t, Tendsto Θ (𝓝[H] ((m x : ℝ) : ℂ)) (𝓝[H] (x : ℂ)) ∧ ∀ᶠ y in 𝓝[H] ((m x : ℝ) : ℂ), h (Θ y) = y := by
  obtain ⟨m, h1, h2, h3⟩ := real_map hh hm hi him
  obtain ⟨n, hn⟩ := arg_const hC hst fun x hx => by
    obtain ⟨-, G, r, h4, -⟩ := h3 x hx
    exact ⟨G, r, h4⟩
  refine ⟨n, m, h1, h2, fun x hx => (h3 x hx).1, hn, Function.invFunOn h H, fun x hx => ?_⟩
  obtain ⟨-, G, r, h4, h5⟩ := h3 x hx
  refine ⟨h5 ▸ h4.tendsto_leftInv fun w hw => hi.leftInvOn_invFunOn hw.1, ?_⟩
  obtain ⟨δ, hδ, h6⟩ := InteractingSLE.Sec5.Aux61Cpt.IsPosReflect.exists_local_preimage h4
  rw [← h5]
  filter_upwards [inter_mem_nhdsWithin H (ball_mem_nhds (G x) hδ)] with y hy
  obtain ⟨u, hu, e, h7, -⟩ := h6 y hy.2
  have huH : u ∈ H := h7 hy.1
  exact Function.invFunOn_eq ⟨u, huH, by rw [← h4.eqOn ⟨huH, hu⟩, e]⟩

/-- A map with limits along an interval, extended to it. -/
theorem extend (hh : ContinuousOn h H) {T : ℝ → ℂ} (hl : ∀ x ∈ Ioo s t, Tendsto h (𝓝[H] (x : ℂ)) (𝓝 (T x))) :
    ∃ h' : ℂ → ℂ, EqOn h' h H ∧ (∀ x ∈ Ioo s t, h' x = T x) ∧ ContinuousOn h' (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t) := by
  have hcl : ∀ x : ℝ, (x : ℂ) ∈ closure H := fun x => mem_closure_iff_nhdsWithin_neBot.2 (bot_real' x)
  refine ⟨extendFrom H h, fun z hz => extendFrom_eq (subset_closure hz) (hh z hz), fun x hx => extendFrom_eq (hcl x) (hl x hx), ?_⟩
  refine continuousOn_extendFrom (union_subset subset_closure ?_) ?_
  · rintro _ ⟨x, -, rfl⟩; exact hcl x
  · rintro z (hz | ⟨x, hx, rfl⟩)
    · exact ⟨_, hh z hz⟩
    · exact ⟨_, hl x hx⟩

end IGBlueprint.Lib.N78_Mvq
