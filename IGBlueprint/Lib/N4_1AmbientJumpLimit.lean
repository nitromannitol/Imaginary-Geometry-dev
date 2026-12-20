import IGBlueprint.Lib.N4_1JumpBranch
import IGBlueprint.Lib.N4_1RemoteJump
import IGBlueprint.Lib.N4_1SegmentFamily

/-! The shared jump differences tend to zero through collisions as
soon as the corresponding divided difference reaches its positive
real limit. This only requires continuity on the actual reflected
chart rectangle. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real
namespace IGBlueprint.Lib.N4_1

theorem ambient_dslope_continuousOn {J : Set ℝ} {O : Set ℂ} (hO : IsOpen O) (hOc : Convex ℝ O)
    {f : ℝ → ℂ → ℂ} (hf : ∀ t∈J, DifferentiableOn ℂ (f t) O)
    (h₁ : ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (J ×ˢ O)) :
    ContinuousOn (fun p : ℝ × (ℂ × ℂ) => dslope (f p.1) p.2.1 p.2.2) (J ×ˢ (O ×ˢ O)) := by
  apply continuousOn_iff_continuous_domRestrict.2
  let X := ↥(J ×ˢ (O ×ˢ O))
  let g (p : X × ℂ) : ℝ × ℂ := (p.1.val.1,p.2)
  have hg : Continuous g := by dsimp [g,X]; fun_prop
  have hgO : MapsTo g (univ ×ˢ O) (J ×ˢ O) := fun p hp => ⟨p.1.property.1,hp.2⟩
  exact continuous_dslope_family (X:=X) (f:=fun x => f x.val.1) (w:=fun x => x.val.2.1) (v:=fun x => x.val.2.2)
    hO hOc (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    (fun x => x.property.2.1) (fun x => x.property.2.2) (fun x => hf _ x.property.1)
    (h₁.comp hg.continuousOn hgO)

theorem ambient_shared_jump_limit {ι : Type*} {L : Filter ι} {f : ι → ℂ → ℂ} {v z : ι → ℂ}
    {b : ℝ} (hb : 0<b) (h : Tendsto (fun t => dslope (f t) (v t) (z t)) L (𝓝 (b:ℂ)))
    (hupper : ∀ᶠ t in L, (v t).im<(z t).im ∧ (f t (v t)).im<(f t (z t)).im) :
    Tendsto (fun t => arg (f t (z t)-f t (v t))-arg (z t-v t)) L (𝓝 0) := by
  have hslit : (b:ℂ)∈slitPlane := ofReal_mem_slitPlane.2 hb
  have harg := (continuousAt_arg hslit).tendsto.comp h
  rw [arg_ofReal_of_nonneg hb.le] at harg
  apply harg.congr'
  filter_upwards [hupper] with t ht
  rw [← (shared_jump ht.1 ht.2).2,log_im]
  rfl

theorem ambient_remote_left_limit {ι : Type*} {L : Filter ι} {z : ι → ℂ} {v : ι → ℝ}
    {δ : ℝ} (hd : 0<δ) (hgap : ∀ᶠ t in L, v t+δ≤(z t).re)
    (hlim : Tendsto (fun t => (z t).im) L (𝓝 0)) :
    Tendsto (fun t => arg (z t-v t)) L (𝓝 0) := by
  have h := hlim.abs.const_mul δ⁻¹
  simp only [abs_zero,mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [hgap] with t ht
  simpa only [Real.norm_eq_abs] using remote_left_bound hd ht

theorem ambient_remote_right_limit {ι : Type*} {L : Filter ι} {z : ι → ℂ} {v : ι → ℝ}
    {δ : ℝ} (hd : 0<δ) (hgap : ∀ᶠ t in L, (z t).re+δ≤v t ∧ 0<(z t).im)
    (hlim : Tendsto (fun t => (z t).im) L (𝓝 0)) :
    Tendsto (fun t => π-arg (z t-v t)) L (𝓝 0) := by
  have h := hlim.abs.const_mul δ⁻¹
  simp only [abs_zero,mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [hgap] with t ht
  simpa only [Real.norm_eq_abs] using remote_right_bound hd ht.1 ht.2

end IGBlueprint.Lib.N4_1
