import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N5_2InverseLift
import IGBlueprint.Lib.N6_6Region
import IGBlueprint.Lib.N5_3PocketWordAssemble

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_2L

/-- Translated coordinate identity on a genuine subdomain where the
embedding takes finite values. -/
theorem localCoord_embedAt_on {D : Window} {f : SphereMap} (hm : MapsTo f (onSphere D) half)
    (x₀ c : ℝ) {z : ℂ} (hz : z+x₀∈points D) :
    localCoord (embedAt f x₀ c) z=localCoord f (z+x₀)-(c:ℂ) := by
  obtain ⟨y,_,hy⟩ := hm (show pt (z+x₀)∈onSphere D from ⟨_,hz,rfl⟩)
  show value (translate (-(c:ℂ)) (f (pt (z+x₀))))=value (f (pt (z+x₀)))-(c:ℂ)
  rw [←hy]
  rfl

/-- The comparison launch only needs a conformal coordinate on a
neighbourhood of its outer cap, even when the rest of the half-plane
lies outside the pocket. -/
theorem launch_valid_restricted {N : Nest} (hN : N.valid) {w : Word} (hw : w.ready)
    {D : Window} {f : SphereMap} {a : ℂ → ℝ} {S : Set ℝ} {g : ℝ → ℝ} {x₀ c : ℝ}
    (hc : ContinuousOn f (closure (onSphere D))) (hi : InjOn f (closure (onSphere D)))
    (hm : MapsTo f (onSphere D) half) (hd : DifferentiableOn ℂ (localCoord f) (points D))
    (ha : Lift (points D) (localCoord f) a)
    (hcl : MapsTo (translate (x₀:ℂ)) (closure (onSphere N.outer.inside)) (closure (onSphere D)))
    (hopen : ∀ z∈points N.outer.inside,z+x₀∈points D)
    (hfin : ∀ z∈closure (onSphere N.outer.inside), f (translate (x₀:ℂ) z)≠pole)
    (hS : ∀ y∈S, f (realPt y)=realPt (g y)) (hmono : StrictMonoOn g S)
    (h0 : f (realPt x₀)=realPt c) (hflat : ∀ y∈N.outer.flat,y+x₀∈S) :
    Launch.valid N ⟨w,embedAt f x₀ c,fun z=>a (z+x₀)⟩ := by
  refine ⟨hw,embedAt_zero h0,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (continuous_translate (-(c:ℂ))).comp_continuousOn
      (hc.comp (continuous_translate (x₀:ℂ)).continuousOn hcl)
  · intro p hp q hq hpq
    exact translate_injective (x₀:ℂ) (hi (hcl hp) (hcl hq) (translate_injective (-(c:ℂ)) hpq))
  · rintro _ ⟨z,hz,rfl⟩
    apply translate_half (a := -(c:ℂ)) (by simp)
    apply hm
    exact ⟨z+x₀,hopen z hz,rfl⟩
  · rintro ⟨z,hz,he⟩
    exact hfin z hz (translate_eq_pole he)
  · intro z hz
    have hz' := hopen z hz
    have hdz := (hd _ hz').differentiableAt (D.isOpen.mem_nhds hz')
    have hg : DifferentiableAt ℂ (fun y=>localCoord f (y+x₀)-(c:ℂ)) z :=
      (hdz.comp z (differentiableAt_id.add_const (x₀:ℂ))).sub_const _
    exact hg.differentiableWithinAt.congr (fun y hy=>localCoord_embedAt_on hm x₀ c (hopen y hy))
      (localCoord_embedAt_on hm x₀ c hz')
  · refine ⟨ha.1.comp (continuous_id.add continuous_const).continuousOn hopen,fun z hz=>?_⟩
    have hz' := hopen z hz
    have hev : localCoord (embedAt f x₀ c)=ᶠ[𝓝 z] fun y=>localCoord f (y+x₀)-(c:ℂ) := by
      filter_upwards [(continuous_id.add continuous_const).continuousAt (D.isOpen.mem_nhds hz')] with y hy
      exact localCoord_embedAt_on hm x₀ c hy
    rw [hev.deriv_eq,deriv_sub_const,deriv_comp_add_const]
    exact ha.2 _ hz'
  · intro x hx y hy hxy
    rw [wall_embedAt hS (hflat x hx),wall_embedAt hS (hflat y hy)]
    exact sub_lt_sub_right (hmono (hflat x hx) (hflat y hy) (by linarith)) _
  · intro x hx
    rw [wall_embedAt hS (hflat x hx)]
    exact embedAt_real hS (hflat x hx)

end IGBlueprint.Lib.N5_2
