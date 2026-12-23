import IGBlueprint.Lib.N27_1_FaceHomeo
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N8_2ArcFarChart
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N27_4FinRecover

/-!
# `SideDoor` of node 79.1: a conformal half disc on the upper side of a plane homeomorphism

`exists_chart`: for a plane homeomorphism `G` with `G z₀ = 0` there is a chart of a small half disc about `0` with `0 ↦ z₀`, conformal into `{0 < im G}`,
with the flat side in `{im G = 0}`. It is a restriction of the chart of the Jordan domain `G⁻¹(half disc)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1FedSdr

open IGBlueprint IGBlueprint.Lib LQGMetric
open InteractingSLE.WangWu (jordanIn)
open N30_1Arc

/-- The half disc with its flat side. -/
def lowDisc (r : ℝ) : Set ℂ := {ζ | 0 ≤ ζ.im ∧ ‖ζ‖ < r}

theorem im_zero_of_Γ₀ {z : ℂ} (hz : z ∈ Γ₀) (h1 : ‖z‖ < 1) : z.im = 0 := by
  rcases hz with ⟨τ, -, rfl⟩ | ⟨τ, hτ, rfl⟩
  · simp [u₀]
  · have h2 : |2 * τ - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
    have h3 := mem_sphere_zero_iff_norm.1 (up_mem h2)
    exact absurd h3 h1.ne

theorem real_mem_Γ₀ {z : ℂ} (hz : z.im = 0) (h1 : ‖z‖ < 1) : z ∈ Γ₀ := by
  have h2 := abs_le.1 ((Complex.abs_re_le_norm z).trans h1.le)
  exact Or.inl ⟨(z.re + 1) / 2, ⟨by linarith [h2.1], by linarith [h2.2]⟩, Complex.ext (by simp [u₀]; ring) (by simp [u₀, hz])⟩

/-- The chart of the image of the half disc under a plane homeomorphism. -/
theorem exists_big (h : ℂ ≃ₜ ℂ) : ∃ f : SphereMap, StripChart f (pt '' (h '' (H ∩ D))) (pt (h 0)) (pt (h Complex.I)) ∧
    f '' closure half = pt '' (h '' (H ∩ D) ∪ h '' Γ₀) ∧ f '' (closure half \ half) = pt '' (h '' Γ₀) := by
  obtain ⟨hJ, hin⟩ := N27_1.FaceHomeo h
  obtain ⟨z₁, hz₁⟩ := (InteractingSLE.WangWu.JordanSides hJ).2.2.2.1
  have hcc := InteractingSLE.Foundations.ThetaCurve.connectedComponentIn_eq_jordanIn hJ hz₁
  have m0 : (0 : ℂ) ∈ Γ₀ := real_mem_Γ₀ rfl (by simp)
  have m1 : Complex.I ∈ Γ₀ := Or.inr ⟨1 / 2, by norm_num, by apply Complex.ext <;> simp [v₀, up]⟩
  have := N4_5.exists_stripChart hJ hz₁.1 (hcc ▸ InteractingSLE.WangWu.isBounded_jordanIn hJ) (mem_image_of_mem h m0) (mem_image_of_mem h m1)
    (h.injective.ne Complex.I_ne_zero.symm)
  rwa [hcc, hin] at this

/-- **A conformal half disc on one side of a straightened curve.** -/
theorem exists_chart (G : ℂ ≃ₜ ℂ) {z₀ : ℂ} (h0 : G z₀ = 0) {N : Set ℂ} (hN : N ∈ 𝓝 z₀) : ∃ (ε : ℚ) (Θ : ℂ → ℂ), 0 < ε ∧
    ContinuousOn Θ (lowDisc (2 * ε)) ∧ InjOn Θ (lowDisc (2 * ε)) ∧ DifferentiableOn ℂ Θ {ζ | 0 < ζ.im ∧ ‖ζ‖ < 2 * ε} ∧ Θ 0 = z₀ ∧
    (∀ ζ ∈ lowDisc (2 * ε), Θ ζ ∈ N ∧ (0 < ζ.im → 0 < (G (Θ ζ)).im) ∧ (ζ.im = 0 → (G (Θ ζ)).im = 0)) ∧
    Θ '' lowDisc ε ∈ 𝓝[{z | 0 ≤ (G z).im}] z₀ := by
  obtain ⟨f, ⟨⟨⟨⟨-, -, hbij, -, hdiff⟩, hcont⟩, hf0, -⟩, hinj⟩, himg, hfr⟩ := exists_big G.symm
  have hz : G.symm 0 = z₀ := by rw [← h0, G.symm_apply_apply]
  rw [hz] at hf0
  have hcl : ∀ {ζ : ℂ}, 0 ≤ ζ.im → pt ζ ∈ closure half := fun h => N4_5.pt_mem_closure_half h
  let Θ : ℂ → ℂ := localCoord f
  have hpt : ∀ {ζ : ℂ}, 0 ≤ ζ.im → pt (Θ ζ) = f (pt ζ) := fun {ζ} h => by
    have h1 : f (pt ζ) ∈ pt '' _ := himg ▸ mem_image_of_mem f (hcl h)
    obtain ⟨w, -, hw⟩ := h1
    show pt (value (f (pt ζ))) = _
    rw [← hw]; rfl
  have hΘ0 : Θ 0 = z₀ := by show value (f (pt 0)) = z₀; rw [hf0]; rfl
  have hc : ContinuousOn Θ {ζ | 0 ≤ ζ.im} := by
    intro ζ hζ
    have h1 : ContinuousWithinAt (f ∘ pt) {ζ : ℂ | 0 ≤ ζ.im} ζ :=
      (hcont (pt ζ) (hcl hζ)).comp N1_2.continuous_pt.continuousWithinAt fun w hw => hcl hw
    have h2 : ContinuousAt value (f (pt ζ)) := by rw [← hpt hζ]; exact N8_2Arc.continuousAt_value _
    exact ContinuousAt.comp_continuousWithinAt (f := f ∘ pt) (g := value) h2 h1
  -- a small half disc
  have hG1 : ∀ᶠ z in 𝓝 z₀, ‖G z‖ < 1 := G.continuous.norm.continuousAt.eventually (gt_mem_nhds (show ‖G z₀‖ < 1 by rw [h0, norm_zero]; exact one_pos))
  have hsm : Θ ⁻¹' (N ∩ {z | ‖G z‖ < 1}) ∈ 𝓝[{ζ : ℂ | 0 ≤ ζ.im}] 0 :=
    (hc 0 (show (0 : ℝ) ≤ (0 : ℂ).im from le_rfl)).preimage_mem_nhdsWithin (by rw [hΘ0]; exact inter_mem hN hG1)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hsm
  obtain ⟨ε, hε, hεr⟩ := exists_rat_btwn (show (0 : ℝ) < r / 2 by linarith)
  have hlow : ∀ ζ ∈ lowDisc (2 * ε), Θ ζ ∈ N ∧ ‖G (Θ ζ)‖ < 1 := fun ζ hζ =>
    hsub ⟨by rw [mem_ball_zero_iff]; linarith [hζ.2], hζ.1⟩
  have hiΘ : InjOn Θ {ζ | 0 ≤ ζ.im} := fun a ha b hb hab => by
    have := hinj (hcl ha) (hcl hb) (by rw [← hpt ha, ← hpt hb, hab])
    exact OnePoint.coe_injective this
  refine ⟨ε, Θ, by exact_mod_cast hε, hc.mono fun ζ h => h.1, hiΘ.mono fun ζ h => h.1, fun ζ hζ => ?_, hΘ0, fun ζ hζ => ⟨(hlow ζ hζ).1, fun hi => ?_, fun hi => ?_⟩, ?_⟩
  · refine (hdiff ζ ⟨ζ, hζ.1, rfl⟩ ?_).differentiableWithinAt
    rw [← hpt hζ.1.le]; exact OnePoint.coe_ne_infty _
  · have h1 := hbij.1 (show pt ζ ∈ half from ⟨ζ, hi, rfl⟩)
    rw [← hpt hζ.1] at h1
    obtain ⟨w, ⟨v, hv, rfl⟩, hw⟩ := h1
    rw [← OnePoint.coe_injective hw, G.apply_symm_apply]
    exact hv.1
  · have hnot : pt ζ ∉ half := by
      rintro ⟨w, hw, he⟩
      have : 0 < ζ.im := by rw [← OnePoint.coe_injective he]; exact hw
      linarith
    have h1 : f (pt ζ) ∈ pt '' (G.symm '' Γ₀) := hfr ▸ mem_image_of_mem f ⟨hcl hζ.1, hnot⟩
    rw [← hpt hζ.1] at h1
    obtain ⟨w, ⟨v, hv, rfl⟩, hw⟩ := h1
    have h2 := (hlow ζ hζ).2
    rw [← OnePoint.coe_injective hw, G.apply_symm_apply] at h2 ⊢
    exact im_zero_of_Γ₀ hv h2
  · -- the rest of the closed half-plane has a compact image off `z₀`
    set K : Set Sph := closure half \ pt '' ball (0 : ℂ) ε with hK
    have hKc : IsCompact K := (isClosed_closure.sdiff (N6_3Nest.isOpen_pt_image isOpen_ball)).isCompact
    have hfK : IsClosed (f '' K) := (hKc.image_of_continuousOn (hcont.mono fun _ h => h.1)).isClosed
    have h1 : pt z₀ ∉ f '' K := by
      rintro ⟨p, hp, he⟩
      have := hinj hp.1 (hcl (show (0 : ℝ) ≤ (0 : ℂ).im from le_rfl)) (he.trans hf0.symm)
      exact hp.2 ⟨0, mem_ball_self hε, this.symm⟩
    have h2 : ∀ᶠ z in 𝓝 z₀, pt z ∉ f '' K := N1_2.continuous_pt.continuousAt.eventually (hfK.isOpen_compl.mem_nhds h1)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2, mem_nhdsWithin_of_mem_nhds hG1, self_mem_nhdsWithin] with z h3 h4 h5
    have h6 : pt z ∈ f '' closure half := by
      rw [himg]
      refine ⟨z, ?_, rfl⟩
      rcases (show 0 ≤ (G z).im from h5).eq_or_lt with h7 | h7
      · exact Or.inr ⟨G z, real_mem_Γ₀ h7.symm h4, G.symm_apply_apply z⟩
      · exact Or.inl ⟨G z, ⟨h7, by rw [D, mem_ball_zero_iff]; exact h4⟩, G.symm_apply_apply z⟩
    obtain ⟨p, hp, he⟩ := h6
    obtain ⟨ζ, hζ, rfl⟩ : p ∈ pt '' ball (0 : ℂ) ε := by
      by_contra hc'
      exact h3 ⟨p, ⟨hp, hc'⟩, he⟩
    have hi := N27_4Fin.closure_half_im' hp
    exact ⟨ζ, ⟨hi, mem_ball_zero_iff.1 hζ⟩, OnePoint.coe_injective ((hpt hi).trans he)⟩

end IGBlueprint.Lib.N79_1FedSdr
