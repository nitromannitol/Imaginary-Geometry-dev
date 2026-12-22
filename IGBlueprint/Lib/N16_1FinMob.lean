import IGBlueprint.Lib.N16_1FinBank
import IGBlueprint.Lib.N16_1FinClock
import IGBlueprint.Lib.N6_3FinTrans
import IGBlueprint.Lib.N3_2Select
import IGBlueprint.Lib.DefectA03Arc

/-!
# Node 16.1: real Möbius maps of the half-plane and charts

`Mob S`: a homeomorphism of the sphere which preserves the half-plane and is holomorphic there.  Charts may be
composed with such maps on both sides.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N16_1Fin

open IGBlueprint IGBlueprint.Lib

structure Mob (S : SphereMap) : Prop where
  cont : Continuous S
  bij : Function.Bijective S
  half : BijOn S half half
  hol : ∀ z ∈ H, DifferentiableAt ℂ (localCoord S) z

variable {S R : SphereMap}

theorem half_ne_pole {q : Sph} (h : q ∈ half) : q ≠ pole := fun e =>
  N17_2Comp.pole_not_mem_half (e ▸ h)

theorem pt_value_half {q : Sph} (h : q ∈ half) : pt (value q) = q := N4_5.pt_value' (half_ne_pole h)

theorem Mob.at (h : Mob S) {z : ℂ} (hz : z ∈ H) : S (pt z) = pt (localCoord S z) ∧ localCoord S z ∈ H := by
  have h1 := h.half.mapsTo (N6_6.pt_mem_half hz)
  have h2 : S (pt z) = pt (localCoord S z) := (pt_value_half h1).symm
  exact ⟨h2, N6_6.mem_of_pt_mem_half (h2 ▸ h1)⟩

theorem Mob.comp (h : Mob S) (k : Mob R) : Mob (S ∘ R) := by
  refine ⟨h.cont.comp k.cont, h.bij.comp k.bij, h.half.comp k.half, fun z hz => ?_⟩
  have h1 := k.at hz
  refine ((h.hol _ h1.2).comp z (k.hol z hz)).congr_of_eventuallyEq ?_
  filter_upwards [N1_1.isOpen_H.mem_nhds hz] with w hw
  show value (S (R (pt w))) = value (S (pt (localCoord R w)))
  rw [← (k.at hw).1]

theorem Mob.closed (h : Mob S) : MapsTo S (closure IGBlueprint.half) (closure IGBlueprint.half) :=
  h.half.mapsTo.closure h.cont

def Mob.homeo (h : Mob S) : Sph ≃ₜ Sph :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective S h.bij) h.cont

theorem Mob.homeo_apply (h : Mob S) (z : Sph) : h.homeo z = S z := rfl

theorem Mob.pre (h : Mob S) {g : SphereMap} {U : Region} (hg : Extended g IGBlueprint.half U) :
    Extended (g ∘ S) IGBlueprint.half U := by
  obtain ⟨⟨hH, hU, hb, hc, hd⟩, hcl⟩ := hg
  refine ⟨⟨hH, hU, hb.comp h.half, hc.comp h.cont.continuousOn h.half.mapsTo, fun z hz hne => ?_⟩,
    hcl.comp h.cont.continuousOn h.closed⟩
  have hz' : z ∈ H := N6_6.mem_of_pt_mem_half hz
  have h1 := h.at hz'
  have h2 := hd _ (N6_6.pt_mem_half h1.2) (by rw [← h1.1]; exact hne)
  refine (h2.comp z (h.hol z hz')).congr_of_eventuallyEq ?_
  filter_upwards [N1_1.isOpen_H.mem_nhds hz'] with w hw
  show value (g (S (pt w))) = value (g (pt (localCoord S w)))
  rw [← (h.at hw).1]

theorem Mob.post (h : Mob S) {f : SphereMap} {U : Region} (hU : U ⊆ IGBlueprint.half)
    (hf : Extended f IGBlueprint.half U) : Extended (S ∘ f) IGBlueprint.half (S '' U) := by
  obtain ⟨⟨hH, hUr, hb, hc, hd⟩, hcl⟩ := hf
  have hv : ∀ w ∈ H, f (pt w) = pt (localCoord f w) ∧ localCoord f w ∈ H := fun w hw => by
    have h1 := hU (hb.mapsTo (N6_6.pt_mem_half hw))
    have h2 : f (pt w) = pt (localCoord f w) := (pt_value_half h1).symm
    exact ⟨h2, N6_6.mem_of_pt_mem_half (h2 ▸ h1)⟩
  refine ⟨⟨hH, ⟨h.homeo.isOpenMap _ hUr.1, hUr.2.image _ h.cont.continuousOn⟩,
    h.bij.1.injOn.bijOn_image.comp hb, h.cont.comp_continuousOn hc, fun z hz _ => ?_⟩,
    h.cont.comp_continuousOn hcl⟩
  have hz' : z ∈ H := N6_6.mem_of_pt_mem_half hz
  have h1 := hv z hz'
  have h2 := hd _ hz (by rw [h1.1]; exact OnePoint.coe_ne_infty _)
  refine ((h.hol _ h1.2).comp z h2).congr_of_eventuallyEq ?_
  filter_upwards [N1_1.isOpen_H.mem_nhds hz'] with w hw
  show value (S (f (pt w))) = value (S (pt (localCoord f w)))
  rw [← (hv w hw).1]

theorem mob_exchange : Mob exchange := by
  refine ⟨N17_2Rev.continuous_exchange, ⟨N7_1C.exchange_injective, fun x => ⟨exchange x,
    N3_2.exchange_exchange x⟩⟩, DefectA03.bijOn_exchange, fun z hz => ?_⟩
  have h0 : ∀ w ∈ H, w ≠ 0 := by
    rintro w hw rfl
    exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hw)
  refine ((differentiableAt_inv (h0 z hz)).neg).congr_of_eventuallyEq ?_
  filter_upwards [N1_1.isOpen_H.mem_nhds hz] with w hw
  show value (exchange (pt w)) = _
  rw [N6_3.exchange_pt (h0 w hw)]
  rfl

theorem translate_pt (a z : ℂ) : translate a (pt z) = pt (z + a) := rfl

theorem translate_pole (a : ℂ) : translate a pole = pole := rfl

theorem dilation_pt' (a : ℝ) (z : ℂ) : dilation a (pt z) = pt (a * z) := rfl

theorem translate_cancel (a : ℂ) (x : Sph) : translate a (translate (-a) x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (by simp)

theorem mob_translate (y : ℝ) : Mob (translate y) := by
  have hinv : ∀ x, translate (-(y : ℂ)) (translate y x) = x := fun x => by
    have := translate_cancel (-(y : ℂ)) x
    rwa [neg_neg] at this
  refine ⟨N5_2.continuous_translate _, ⟨fun x x' h => ?_, fun x => ⟨_, translate_cancel _ x⟩⟩,
    (N6_3Fin.chordChart_translate y).1.1.2.2.1, fun z _ => ?_⟩
  · rw [← hinv x, h, hinv]
  · show DifferentiableAt ℂ (fun z : ℂ => z + (y : ℂ)) z
    fun_prop

theorem dilation_cancel {a : ℝ} (ha : a ≠ 0) (x : Sph) : dilation a (dilation a⁻¹ x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    refine congrArg pt ?_
    have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
    push_cast
    field_simp

theorem mob_dilation {a : ℝ} (ha : 0 < a) : Mob (dilation a) := by
  have h1 := dilation_cancel ha.ne'
  have h2 : ∀ x, dilation a⁻¹ (dilation a x) = x := fun x => by
    have := dilation_cancel (inv_ne_zero ha.ne') x
    rwa [inv_inv] at this
  have hm : ∀ b : ℝ, 0 < b → MapsTo (dilation b) half half := by
    rintro b hb _ ⟨z, hz, rfl⟩
    refine ⟨b * z, ?_, rfl⟩
    show 0 < ((b : ℂ) * z).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos hb hz
  have hi : Function.Injective (dilation a) := fun x x' h => by rw [← h2 x, h, h2]
  refine ⟨?_, ⟨hi, fun x => ⟨_, h1 x⟩⟩, ⟨hm a ha, hi.injOn, fun x hx =>
    ⟨_, hm _ (inv_pos.2 ha) hx, h1 x⟩⟩, fun z _ => ?_⟩
  · exact N61_1.continuous_dilation ha.ne'
  · show DifferentiableAt ℂ (fun z : ℂ => (a : ℂ) * z) z
    fun_prop

theorem mob_mob (v : ℝ) : Mob (mob v) := by
  have h := mob_exchange.comp ((mob_translate (-v)).comp mob_exchange)
  have e : mob v = exchange ∘ (translate ((-v : ℝ) : ℂ) ∘ exchange) := by
    funext z
    simp only [mob, Function.comp_apply]
    push_cast
    rfl
  rwa [e]

end IGBlueprint.Lib.N16_1Fin
