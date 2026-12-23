import IGBlueprint.Lib.N69_1FinRnd
import IGBlueprint.Lib.N47_2FinLawChtMea
import IGBlueprint.Lib.N57_2FinCel
import IGBlueprint.Lib.N57_2FinCls

/-!
# Node 69.1: the code of the chart of a gap

The code of a gap consists of the chart with its lifts (`ChtRel` of 47.2), the base point, and the continuous extension of the chart into the disk.
`Crl` is the relation between the two banks and a code. `chart_of`: the map into the disk is a `Chart`. `Efld`: the field of the gap, read from the code.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (Cod ChtRel cl_iff dil_mem dil_memH)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_eq ext_cont)
open IGBlueprint.Lib.N57_2Fin (gi gi_mem clH_half Cht)

/-- The space of codes. -/
abbrev Cx : Type := (Cod × ℂ) × Maps

/-- The scale of a code. -/
def rh (y : Cx) : ℝ := ‖y.1.2‖

/-- **The code of a gap between two curves.** -/
structure Crl (u : ℂ) (L R : Curve) (n : ℕ) (y : Cx) : Prop where
  rel : ChtRel L R n y.1.1
  h0 : y.1.2 ∈ H
  e0 : y.1.1.f y.1.2 = planeList n
  one : rh y = 1
  cov : ∀ p : HP, p.1 ∈ half → y.2 p = coverDisk u (y.1.1.sp p.1)
  inj : ∀ p r : HP, p.1 ∈ half → y.2 p = y.2 r → p = r

/-- The map into the disk. -/
def Fy (y : Cx) : SphereMap := ext y.2 ∘ dilation (rh y)

theorem dilation_inj {a : ℝ} (ha : 0 < a) : Function.Injective (dilation a) := fun x y e => by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  induction x using OnePoint.rec with
  | infty => induction y using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd e.symm (OnePoint.coe_ne_infty _)
  | coe z => induction y using OnePoint.rec with
    | infty => exact absurd e (OnePoint.coe_ne_infty _)
    | coe w => exact congrArg pt (mul_left_cancel₀ ha' (OnePoint.coe_injective e))

theorem dil_maps_cl {a : ℝ} (ha : 0 < a) : MapsTo (dilation a) (closure half) (closure half) := fun x hx => by
  rcases N47_2FinLaw.half_cases hx with rfl | ⟨z, hz, rfl⟩
  · exact N17_2Chart.pole_mem
  · exact clH_half (dil_mem ha hz)

namespace Crl

variable {u : ℂ} {L R : Curve} {n : ℕ} {y : Cx} (h : Crl u L R n y)
include h

theorem pos : 0 < rh y := norm_pos_iff.2 fun e => by
  have := h.h0; rw [e] at this; exact lt_irrefl (0:ℝ) this

theorem sp_pt {z : ℂ} (hz : z ∈ H) : y.1.1.sp (pt z) = pt (y.1.1.f z) := h.rel.val z (subset_closure hz)

theorem Fy_pt {z : ℂ} (hz : z ∈ H) : Fy y (pt z) = coverDisk u (pt (y.1.1.f (rh y * z))) := by
  have h1 := dil_memH h.pos hz
  show ext y.2 (pt (rh y * z)) = _
  rw [ext_eq y.2 (clH_half (subset_closure h1)), h.cov _ ⟨_, h1, rfl⟩, h.sp_pt h1]

theorem chart : Chart (Fy y) := by
  have hρ := h.pos
  have hhol : DifferentiableOn ℂ (fun z => cis (2 * u.arg) * Complex.exp (coverTurn (y.1.1.f (rh y * z)))) H := by
    have h1 : DifferentiableOn ℂ (fun z => y.1.1.f (rh y * z)) H :=
      h.rel.hol.comp ((differentiable_id.const_mul _).differentiableOn) fun z hz => dil_memH hρ hz
    have h2 : DifferentiableOn ℂ (fun z => coverTurn (y.1.1.f (rh y * z))) H := by
      unfold coverTurn
      exact (differentiableOn_const _).div h1 fun z hz e => by
        have := h.rel.up _ (dil_memH hρ hz); rw [e] at this; exact lt_irrefl (0:ℝ) this
    exact h2.cexp.const_mul _
  have hval : ∀ z ∈ H, Fy y (pt z) = pt (cis (2 * u.arg) * Complex.exp (coverTurn (y.1.1.f (rh y * z)))) := fun z hz => by
    rw [h.Fy_pt hz]; unfold coverDisk
    rw [ite_eq_right (fun e => by
      have := h.rel.up _ (dil_memH hρ hz); rw [OnePoint.coe_injective e] at this; exact lt_irrefl (0:ℝ) this)]; rfl
  have hdi := dilation_inj hρ
  have key : ∀ p ∈ half, ∀ r ∈ closure half, Fy y p = Fy y r → p = r := fun p hp r hr e => by
    obtain ⟨z, hz, rfl⟩ := hp
    have h1 := dil_memH hρ hz
    have h2 := dil_maps_cl hρ hr
    refine hdi ?_
    have h3 : ext y.2 (pt (rh y * z)) = ext y.2 (dilation (rh y) r) := e
    rw [ext_eq y.2 (clH_half (subset_closure h1)), ext_eq y.2 h2] at h3
    exact congrArg Subtype.val (h.inj _ _ ⟨_, h1, rfl⟩ h3)
  have hinj : InjOn (Fy y) half := fun p hp r hr e => key p hp r (subset_closure hr) e
  refine ⟨((ext_cont _).comp (N17_2Rev.continuous_dilation hρ)).continuousOn, hinj, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [h.Fy_pt hz]; exact N57_2Fin.cov_disc u ⟨_, h.rel.up _ (dil_memH hρ hz), rfl⟩
  · have e : Fy y '' half = pt '' ((fun z => cis (2 * u.arg) * Complex.exp (coverTurn (y.1.1.f (rh y * z)))) '' H) := by
      ext p; constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, (hval z hz).symm⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, hval z hz⟩
    rw [e]
    refine OnePoint.isOpenEmbedding_coe.isOpenMap _ (QuantumZipper.CA.isOpen_image_of_injOn' QuantumZipper.isOpen_H hhol fun z hz w hw e1 => ?_)
    exact OnePoint.coe_injective (hinj ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ ((hval z hz).trans ((congrArg pt e1).trans (hval w hw).symm)))
  · rintro x ⟨hx, hn⟩ ⟨p, hp, e⟩
    exact hn (key p hp x hx e ▸ hp)

end Crl

end IGBlueprint.Lib.N69_1Fin
