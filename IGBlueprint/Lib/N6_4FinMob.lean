import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N5_2FinN
import IGBlueprint.Lib.N61_1C
import IGBlueprint.Lib.DefectA03Arc

/-!
# Node 6.4: real Möbius maps of the closed half-plane

`mb p c d` is the sphere map `z ↦ d - c / (z - p)`, a homeomorphism with inverse `mb d c p`, which
preserves the half-plane for `0 < c`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint

/-- The finite coordinate of `mb`. -/
def mc (p c d : ℝ) (z : ℂ) : ℂ := d - c / (z - p)

/-- The real Möbius map `z ↦ d - c / (z - p)` of the sphere. -/
def mb (p c d : ℝ) : SphereMap := fun x =>
  translate (d : ℂ) (dilation c (exchange (translate (-(p : ℂ)) x)))

variable {p c d : ℝ}

theorem mb_pt {z : ℂ} (hz : z ≠ p) : mb p c d (pt z) = pt (mc p c d z) := by
  show translate (d : ℂ) (dilation c (exchange (pt (z + -(p : ℂ))))) = _
  rw [N6_3.exchange_pt (by rwa [← sub_eq_add_neg, sub_ne_zero])]
  show pt ((c : ℂ) * -(z + -(p : ℂ))⁻¹ + d) = pt (d - c / (z - p))
  congr 1
  rw [← sub_eq_add_neg, div_eq_mul_inv]
  ring

theorem mb_self : mb p c d (pt p) = pole := by
  show translate (d : ℂ) (dilation c (exchange (pt ((p : ℂ) + -(p : ℂ))))) = _
  rw [add_neg_cancel, N6_3.exchange_zero]
  rfl

theorem mb_pole : mb p c d pole = pt d := by
  show translate (d : ℂ) (dilation c (exchange pole)) = _
  rw [N6_3.exchange_pole]
  show pt ((c : ℂ) * 0 + d) = _
  simp

theorem mc_ne {z : ℂ} (hc : c ≠ 0) (hz : z ≠ p) : mc p c d z ≠ d := by
  intro h
  have h1 : (c : ℂ) / (z - p) = 0 := by simpa [mc] using h
  rcases div_eq_zero_iff.1 h1 with h | h
  · exact hc (by exact_mod_cast h)
  · exact hz (sub_eq_zero.1 h)

theorem mc_mc {z : ℂ} (hc : c ≠ 0) (hz : z ≠ p) : mc d c p (mc p c d z) = z := by
  have h1 : z - p ≠ 0 := sub_ne_zero.2 hz
  have h2 : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  unfold mc
  rw [show (d : ℂ) - c / (z - p) - d = -(c / (z - p)) by ring]
  field_simp
  ring

theorem mb_mb (hc : c ≠ 0) (x : Sph) : mb d c p (mb p c d x) = x := by
  induction x using OnePoint.rec with
  | infty =>
    show mb d c p (mb p c d pole) = pole
    rw [mb_pole, mb_self]
  | coe z =>
    show mb d c p (mb p c d (pt z)) = pt z
    by_cases hz : z = p
    · rw [hz, mb_self, mb_pole]
    · rw [mb_pt hz, mb_pt (mc_ne hc hz), mc_mc hc hz]

theorem mb_inj (hc : c ≠ 0) : Function.Injective (mb p c d) :=
  Function.LeftInverse.injective (g := mb d c p) (mb_mb hc)

theorem continuous_mb (hc : c ≠ 0) : Continuous (mb p c d) :=
  (N5_2.continuous_translate _).comp ((N61_1.continuous_dilation hc).comp
    (N17_2Rev.continuous_exchange.comp (N5_2.continuous_translate _)))

theorem mc_im (z : ℂ) : (mc p c d z).im = c * z.im / Complex.normSq (z - p) := by
  unfold mc
  rw [Complex.sub_im, Complex.ofReal_im, Complex.div_im]
  simp

theorem mc_real (x : ℝ) : mc p c d x = ((d - c / (x - p) : ℝ) : ℂ) := by
  unfold mc
  push_cast
  rfl

theorem ne_real_of_im {z : ℂ} (hz : 0 < z.im) (p : ℝ) : z ≠ p := by
  rintro rfl
  simp at hz

theorem mc_im_pos (hc : 0 < c) {z : ℂ} (hz : 0 < z.im) : 0 < (mc p c d z).im := by
  rw [mc_im]
  have h1 : 0 < Complex.normSq (z - p) := Complex.normSq_pos.2 (sub_ne_zero.2 (ne_real_of_im hz p))
  positivity

theorem mb_half (hc : 0 < c) : MapsTo (mb p c d) half half := by
  rintro _ ⟨z, hz, rfl⟩
  have hz' : 0 < z.im := hz
  rw [mb_pt (ne_real_of_im hz' p)]
  exact ⟨_, mc_im_pos hc hz', rfl⟩

theorem mb_closure (hc : 0 < c) : MapsTo (mb p c d) (closure half) (closure half) :=
  (mb_half hc).closure (continuous_mb hc.ne')

theorem mb_real {x : ℝ} (hx : x ≠ p) : mb p c d (realPt x) = realPt (d - c / (x - p)) := by
  show mb p c d (pt (x : ℂ)) = _
  rw [mb_pt (by exact_mod_cast hx), mc_real]
  rfl

theorem mb_image_half (hc : 0 < c) : mb p c d '' half = half := by
  refine Subset.antisymm (mb_half hc).image_subset fun x hx => ⟨mb d c p x, mb_half hc hx, mb_mb hc.ne' x⟩

theorem hasDerivAt_mc {z : ℂ} (hz : z ≠ p) : HasDerivAt (mc p c d) (c / (z - p) ^ 2) z := by
  have h1 : z - p ≠ 0 := sub_ne_zero.2 hz
  have h := (((hasDerivAt_id z).sub_const (p : ℂ)).inv h1).const_mul (c : ℂ)
  have h2 := h.const_sub (d : ℂ)
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [id]
    ring
  · exact Eventually.of_forall fun w => by simp [mc, div_eq_mul_inv]

theorem localCoord_mb {z : ℂ} (hz : z ≠ p) : localCoord (mb p c d) z = mc p c d z := by
  show value (mb p c d (pt z)) = _
  rw [mb_pt hz]
  rfl

theorem diff_mc : DifferentiableOn ℂ (mc p c d) H := fun _ hz =>
  (hasDerivAt_mc (ne_real_of_im hz p)).differentiableAt.differentiableWithinAt

end IGBlueprint.Lib.N6_4Fin
