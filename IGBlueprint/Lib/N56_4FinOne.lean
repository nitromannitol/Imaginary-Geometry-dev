import IGBlueprint.Lib.N56_4FinLft
import IGBlueprint.Lib.N46_3FinCht
import IGBlueprint.Lib.N75_0FinAccess
import IGBlueprint.Lib.N38_6Fin

/-!
# Node 56.4: the tip at the cut has one access

`inv_disk`: the inverted exterior map of the ray is a normalized map onto the domain of the lift. `f_eq`: so it is the disk map of the lift, also on
the circle. `acc_of`: the single access, from 38.6.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N56_4Fin

open IGBlueprint IGBlueprint.Lib SphereTopology
open IGBlueprint.Lib.N45_1Fin (spast)
open IGBlueprint.Lib.N34_5Fin IGBlueprint.Lib.N29_1

variable {e : PlaneRay} {j : ℤ} {w : ℝ → ℝ}

/-- The past of the lift is the inverted past of the ray. -/
theorem past_inv (hv : (e.logInward j).valid) (s : ℝ) : invertHomeo '' (pt '' e.trace s)ᶜ = (spast (e.logInward j) s)ᶜ := by
  have h0 : ∀ t, e.η t ≠ 0 := fun t h => (hv.2.2.2.2.1 t).2 (show (e.η t)⁻¹ = 0 by rw [h, inv_zero])
  rw [image_compl_eq invertHomeo.bijective]
  congr 1
  have h1 : ∀ t, invertHomeo (pt (e.η t)) = pt (e.η t)⁻¹ := fun t => invert_pt_of_ne (h0 t)
  ext x
  constructor
  · rintro ⟨_, ⟨z, rfl | ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
    · exact .inl invert_pt_zero
    · exact .inr ⟨_, ⟨t, ht, rfl⟩, (h1 t).symm⟩
  · rintro (rfl | ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
    · exact ⟨pt 0, ⟨0, .inl rfl, rfl⟩, invert_pt_zero⟩
    · exact ⟨_, ⟨_, .inr ⟨t, ht, rfl⟩, rfl⟩, h1 t⟩

/-- The domain of the lift is the inverted domain of the ray. -/
theorem dom_inv (hv : (e.logInward j).valid) (s : ℝ) : invertHomeo '' e.domain s = onSphere (win ((e.logInward j).dom s)) := by
  have hp : pole ∈ (pt '' e.trace s)ᶜ := fun ⟨z, _, h⟩ => OnePoint.coe_ne_infty z h
  have h1 : invertHomeo '' e.domain s = connectedComponentIn (spast (e.logInward j) s)ᶜ (pt 0) := by
    show invertHomeo '' connectedComponentIn (pt '' e.trace s)ᶜ pole = _
    rw [invertHomeo.image_connectedComponentIn hp, past_inv hv]
    congr 1
  obtain ⟨z, -, h2⟩ := N45_1Fin.dom_comp hv s
  have h3 : pt 0 ∈ onSphere (win ((e.logInward j).dom s)) := by
    unfold onSphere
    rw [N45_1Fin.points_dom hv]
    exact ⟨0, N45_1Fin.zero_dom hv s, rfl⟩
  rw [h1, h2]
  rw [h2] at h3
  exact (connectedComponentIn_eq h3).symm

/-- **The inverted exterior map** is a normalized map onto the domain of the lift. -/
theorem inv_disk (hg : e.generated) (hv : (e.logInward j).valid) (s : ℝ) :
    normalizedDisk (win ((e.logInward j).dom s)) s (invert ∘ e.inv s) := by
  obtain ⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7, h8⟩ := N29_7Fin.gen_disk hg s
  have hK : (0:ℂ) ∈ e.trace s := mem_insert _ _
  refine ⟨⟨h1, ?_, ?_, continuous_invert.comp_continuousOn h4, ?_⟩, ?_, h8⟩
  · rw [← dom_inv hv]
    exact ⟨invertHomeo.isOpenMap _ h2.1, h2.2.image _ continuous_invert.continuousOn⟩
  · rw [← dom_inv hv]
    exact (invertHomeo.injective.injOn.bijOn_image).comp h3
  · rintro z ⟨z', hz, he⟩ -
    obtain rfl := OnePoint.coe_injective he
    exact (IGBlueprint.Lib.N21_3.differentiableOn_recipChart ⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7, h8⟩ hK).differentiableAt (isOpen_ball.mem_nhds hz)
  · show invert (e.inv s (pt 0)) = pt 0
    rw [h7, invert_pole]

/-- **The disk map of the lift**, also on the circle. -/
theorem f_eq (hg : e.generated) (R : Dr (e.logInward j) w) (s : ℝ) {z : ℂ} (hz : z ∈ closure D) :
    (e.logInward j).f s (pt z) = invert (e.inv s (pt z)) := by
  obtain ⟨h1, h2⟩ := R.drv.1.2.2.2 s
  unfold InwardLift.regionAt at h1
  rw [R.phys] at h1
  have h3 := inv_disk hg R.val s
  have h4 : EqOn ((e.logInward j).f s ∘ pt) ((invert ∘ e.inv s) ∘ pt) D := fun ζ hζ => by
    obtain ⟨H, -, hH⟩ := N46_3Fin.exists_reads ζ hζ
    have e1 := (hH _ _ _ h1).symm.trans (hH _ _ _ h3)
    simp only [Prod.mk.injEq] at e1
    have e2 : value ((e.logInward j).f s (pt ζ)) = value ((invert ∘ e.inv s) (pt ζ)) := e1.2.1
    obtain ⟨u, -, hu⟩ := h1.1.2.2.1.mapsTo (mem_image_of_mem pt hζ)
    obtain ⟨u', -, hu'⟩ := h3.1.2.2.1.mapsTo (mem_image_of_mem pt hζ)
    show (e.logInward j).f s (pt ζ) = (invert ∘ e.inv s) (pt ζ)
    rw [← hu, ← hu'] at e2 ⊢
    exact congrArg pt e2
  have hm : MapsTo pt (closure D) (closure disc) := fun ζ hζ => image_closure_subset_closure_image OnePoint.continuous_coe ⟨ζ, hζ, rfl⟩
  have c1 : ContinuousOn ((e.logInward j).f s ∘ pt) (closure D) := h2.comp OnePoint.continuous_coe.continuousOn hm
  have c2 : ContinuousOn ((invert ∘ e.inv s) ∘ pt) (closure D) :=
    (continuous_invert.comp_continuousOn (N29_7Fin.gen_disk hg s).1.2).comp OnePoint.continuous_coe.continuousOn hm
  exact h4.of_subset_closure c1 c2 subset_closure subset_rfl hz

/-- **The single access.** -/
theorem acc_of (hg : e.generated) (R : Dr (e.logInward j) w) (h : accesses (e.inv 0) (pt (e.η 0)) = {cpt (e.w 0)}) : Acc (e.logInward j) w := by
  have hcl : ∀ ζ ∈ circle, ζ ∈ closure D := fun ζ hζ => by
    rw [closure_D_eq]; exact sphere_subset_closedBall hζ
  have key : ∀ ζ ∈ circle, (e.logInward j).f 0 (pt ζ) = pt ((e.logInward j).X 0) → pt ζ = cpt (e.w 0) := fun ζ hζ h1 => by
    rw [f_eq hg R 0 (hcl ζ hζ)] at h1
    have h0 : e.η 0 ≠ 0 := fun h => (R.val.2.2.2.2.1 0).2 (show (e.η 0)⁻¹ = 0 by rw [h, inv_zero])
    have h2 : e.inv 0 (pt ζ) = pt (e.η 0) := by
      rw [← invert_invert (e.inv 0 (pt ζ)), h1]
      show invert (pt (e.η 0)⁻¹) = _
      rw [invert_pt_of_ne (inv_ne_zero h0), inv_inv]
    have h3 : pt ζ ∈ accesses (e.inv 0) (pt (e.η 0)) := ⟨⟨ζ, hζ, rfl⟩, h2⟩
    rw [h] at h3; exact h3
  intro ζ hζ h1
  have h2 : cis (w 0) ∈ circle := mem_sphere_zero_iff_norm.2 (norm_cis _)
  have h3 := (R.drv.2.2 0).1
  rw [R.phys] at h3
  exact OnePoint.coe_injective ((key ζ hζ h1).trans (key _ h2 h3).symm)

end IGBlueprint.Lib.N56_4Fin
