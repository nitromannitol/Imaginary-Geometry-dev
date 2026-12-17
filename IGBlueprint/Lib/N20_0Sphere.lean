import IGBlueprint.Lib.N20_0ExteriorAnalytic
import IGBlueprint.Lib.N20_0ExteriorBoundary
import IGBlueprint.Lib.KoebeChartUnique
import IGBlueprint.Lib.SphereRiemann

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N20_0

open SphereRiemann SphereTopology

/-- Convergence on punctured closed-disk coordinates gives a continuous
boundary extension at every non-pole coordinate. -/
theorem continuousOn_exterior_limit {U : ℝ → ℝ} (hU : Continuous U) (hg : exteriorGenerated U)
    {F : ℝ → ℂ → ℂ} (hF : ∀ a : ℝ, TendstoUniformlyOn
      (fun n : ℕ => fun p : ℝ × ℂ => finiteExterior U (-(n : ℝ)) p.1 p.2)
      (fun p => F p.1 p.2) atTop (Ici a ×ˢ (closure D \ {0}))) (t : ℝ) :
    ContinuousOn (F t) (closure D \ {0}) := by
  have hl : TendstoUniformlyOn (fun n : ℕ => finiteExterior U (-(n : ℝ)) t) (F t) atTop (closure D \ {0}) := by
    intro v hv
    filter_upwards [hF t v hv] with n hn z hz
    exact hn (t, z) ⟨mem_Ici.2 le_rfl, hz⟩
  apply hl.continuousOn (Eventually.of_forall fun n => ?_).frequently
  have hgen := (hg (-(n : ℝ))).2 ((t - -(n : ℝ)).toNNReal)
  exact continuousOn_const.mul ((hgen.1.mono diff_subset).inv₀ fun z hz =>
    radialInv_nonzero_on_closure (continuous_exteriorDriver hU _) hgen hz.1 hz.2)

/-- The sphere chart places the single pole at the disk center and has fixed
values outside the closed disk. -/
def exteriorSphere (F : ℝ → ℂ → ℂ) (t : ℝ) (w : Sph) : Sph :=
  if w ∈ closure disc then if value w = 0 then pole else pt (F t (value w)) else pole

theorem closure_disc_eq_image : closure disc = pt '' closure D := by
  apply Subset.antisymm
  · rw [show closure D = closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero]
    exact closure_disc_subset
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_closure_image (show ContinuousAt pt z from OnePoint.continuous_coe.continuousAt) hz

theorem exteriorSphere_pt {F : ℝ → ℂ → ℂ} (t : ℝ) {z : ℂ} (hz : z ∈ closure D) :
    exteriorSphere F t (pt z) = if z = 0 then pole else pt (F t z) := by
  have hw : pt z ∈ closure disc := closure_disc_eq_image.symm ▸ mem_image_of_mem pt hz
  by_cases h : z = 0 <;> simp [exteriorSphere, hw, value_pt, h]

theorem exteriorSphere_zero (F : ℝ → ℂ → ℂ) (t : ℝ) : exteriorSphere F t (pt 0) = pole := by
  rw [exteriorSphere_pt t (subset_closure (mem_ball_self one_pos))]
  simp

/-- The reciprocal disk coordinate compactifies the locally uniform chart
limit at zero, while retaining continuity on the entire closed disk. -/
theorem exteriorSphere_extended_own_image {F : ℝ → ℂ → ℂ} {g : ℂ → ℂ} {t : ℝ}
    (hF : ContinuousOn (F t) (closure D \ {0})) (hg : DifferentiableOn ℂ g D)
    (hi : InjOn g D) (h0 : g 0 = 0)
    (hrec : ∀ z ∈ D, z ≠ 0 → F t z ≠ 0 ∧ g z = (F t z)⁻¹) :
    Extended (exteriorSphere F t) disc (exteriorSphere F t '' disc) ∧
      EqOn (localCoord (invert ∘ exteriorSphere F t)) g D := by
  let f := exteriorSphere F t
  let S (z : ℂ) := f (pt z)
  have he (z : ℂ) (hz : z ∈ D) : S z = invert (pt (g z)) := by
    rcases eq_or_ne z 0 with rfl | hz₀
    · rw [show S 0 = pole from exteriorSphere_zero F t, h0]
      exact invert_pt_zero.symm
    · rw [show S z = _ from exteriorSphere_pt t (subset_closure hz), if_neg hz₀,
        (hrec z hz hz₀).2, invert_pt_of_ne (inv_ne_zero (hrec z hz hz₀).1), inv_inv]
  have hScD : ContinuousOn S D :=
    ((continuous_invert.comp OnePoint.continuous_coe).comp_continuousOn hg.continuousOn).congr (fun z hz => he z hz)
  have hSc : ContinuousOn S (closure D) := by
    intro z hz
    by_cases hD : z ∈ D
    · exact ((hScD z hD).continuousAt (isOpen_ball.mem_nhds hD)).continuousWithinAt
    have hz₀ : z ≠ 0 := fun h => hD (h ▸ mem_ball_self one_pos)
    have hmem : closure D \ {0} ∈ 𝓝[closure D] z :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hz₀))
    have hc : ContinuousOn S (closure D \ {0}) :=
      (OnePoint.continuous_coe.comp_continuousOn hF).congr fun w hw => by
        change exteriorSphere F t (pt w) = pt (F t w)
        rw [exteriorSphere_pt t hw.1, if_neg (show w ≠ 0 from hw.2)]
    exact (hc z ⟨hz, hz₀⟩).mono_of_mem_nhdsWithin hmem
  have hcl : ContinuousOn f (closure disc) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := closure_disc_eq_image ▸ hx
    have hval : ContinuousWithinAt (S ∘ value) (closure disc) (pt z) :=
      (hSc z hz).comp (continuousAt_value z).continuousWithinAt (by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := closure_disc_eq_image ▸ hx
        simpa only [value_pt] using hw)
    exact hval.congr (fun x hx => by
      obtain ⟨w, hw, rfl⟩ := closure_disc_eq_image ▸ hx
      simp [S, value_pt]) (by simp [S, value_pt])
  have hImg : f '' disc = invert '' (pt '' (g '' D)) := by
    rw [disc, image_image, image_image, image_image]
    exact image_congr (fun z hz => he z hz)
  have hopen : IsOpen (f '' disc) := by
    rw [hImg]
    exact invertHomeo.isOpenMap _ (OnePoint.isOpenMap_coe _ (QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball hg hi))
  have hcon : IsConnected (f '' disc) := isRegion_disc.2.image _ (hcl.mono subset_closure)
  have hb : BijOn f disc (f '' disc) := by
    apply InjOn.bijOn_image
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    change S z = S w at h
    rw [he z hz, he w hw] at h
    exact congrArg pt (hi hz hw (pt_injective (invertHomeo.injective h)))
  have hcoord : EqOn (localCoord (invert ∘ f)) g D := by
    intro z hz
    change value (invert (S z)) = g z
    rw [he z hz, invert_invert, value_pt]
  refine ⟨⟨⟨isRegion_disc, ⟨hopen, hcon⟩, hb, hcl.mono subset_closure, ?_⟩, hcl⟩, hcoord⟩
  intro z hz hp
  have hzD : z ∈ D := ArcNonconstancy.mem_ball_of_pt_mem_disc hz
  have hz₀ : z ≠ 0 := fun h => hp (h ▸ exteriorSphere_zero F t)
  have hgz : g z ≠ 0 := by rw [(hrec z hzD hz₀).2]; exact inv_ne_zero (hrec z hzD hz₀).1
  apply ((hg.differentiableAt (isOpen_ball.mem_nhds hzD)).inv hgz).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hzD, isOpen_ne.mem_nhds hz₀] with w hw hw₀
  change value (S w) = (g w)⁻¹
  rw [he w hw, invert_pt_of_ne (by rw [(hrec w hw hw₀).2]; exact inv_ne_zero (hrec w hw hw₀).1), value_pt]

end IGBlueprint.Lib.N20_0
