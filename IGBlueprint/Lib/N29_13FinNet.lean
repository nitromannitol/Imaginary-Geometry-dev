import IGBlueprint.Lib.N31_2FinNet
import IGBlueprint.Lib.N31_2FinRec
import IGBlueprint.Lib.N31_1Fin
import IGBlueprint.Lib.N29_13FinDefs

/-!
# Node 29.13: a good plane field with finite nets

`Gn`: a good plane field (`Gd`) in which the rays of angle `φ` from the dyadic points have finite nets (31.1), are transient, obey
the contact rule with the rays from the rational points and give short helpers on fresh intervals (27.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N31_2Fin (dy Nets dy_countable dy_nonempty nets_of_joiningNets ae_short_dy PlaneNets31_1)
open IGBlueprint.Lib.N31_1Fin (ae_tame)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {φ : ℝ} {w : ℂ}

/-- **Finite nets** at every angle. -/
theorem ae_nets (h1 : N28_4Fin.Frozen27_1) (h27 : N28_4Fin.Frozen27_5) (h28 : N28_4Fin.Frozen28_2) (hk : flowing k)
    (hG : PlaneGraph (sd k)) (hF : PlaneVersion (sd k) F) (φ : ℝ) :
    ∀ᵐ g ∂plaw (sd k), Nets fun a => ln F φ a g := by
  have h31 : PlaneNets31_1 := fun P b k θ z h γ hs hz => (N31_1Fin.n31_1 P b k θ z h γ hs hz).1
  obtain ⟨z, hz⟩ := dy_countable.exists_eq_range dy_nonempty
  choose S hSm hS hS' using fun i => exists_ray_sample hk hF φ (z i)
  have hfam : SameField (.plane (sd k).r) k (plaw (sd k)) z (fun _ => φ) id (fun h i => S i h) :=
    ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, fun i => hS i⟩
  have h1' := h31 (plaw (sd k)) (.plane (sd k).r) k φ z id (fun h i => S i h) hfam hz.symm rfl
  have h2 : ∀ᵐ g ∂plaw (sd k), ∀ a ∈ dy, ∀ b ∈ dy, Mrg (ln F φ a g) (ln F φ b g) :=
    (ae_ball_iff dy_countable).2 fun a _ => (ae_ball_iff dy_countable).2 fun b _ => ae_mrg h1 h27 h28 hk hG hF φ a b
  filter_upwards [h1', h2, ae_tame hk hF φ, ae_all_iff.2 hS', ae_all_iff.2 fun i => ae_ray hk hF φ (z i)]
    with g a1 a2 a3 a4 a5
  refine nets_of_joiningNets (L := fun w => ln F φ w g) a3 a2 hz.symm (fun i => ?_) a1
  obtain ⟨j, hj⟩ := a4 i
  show Ray.limitPath ⊤ (z i) (S i g) = _
  rw [hj]
  exact (a5 i).limitPath j (z i)

/-- A good plane field with nets. -/
structure Gn (hk : flowing k) (hG : PlaneGraph (sd k)) (F : WPField (sd k).r → PlaneRay) (φ : ℝ) (w : ℂ)
    (g : PlaneField) : Prop where
  gd : Gd hk hG F φ w g
  nets : Nets fun a => ln F φ a g
  ridge : ∀ a ∈ dy, Ridge (ln F φ a g) a
  rule : ∀ a ∈ dy, ∀ j s t, ln F φ a g s = ln F φ (rs j) g t → CR (ln F φ a g) (ln F φ (rs j) g) s t
  nice : ∀ j, Nice (ray F φ (rs j) g)
  short : ∀ j r u v, r < u → u < v → (∀ s ∈ Icc r v, Fr (ln F φ (rs j) g) s) → ∀ O ∈ 𝓝 (ln F φ (rs j) g r),
    ∃ a ∈ dy, ∃ s ∈ Ioo r u, ∃ t, (∀ q ≤ t, ln F φ a g q ∈ O) ∧ Co (ln F φ (rs j) g) (ln F φ a g) s t

theorem ae_gn (h1 : N28_4Fin.Frozen27_1) (h273 : Frozen27_3) (h27 : N28_4Fin.Frozen27_5) (h28 : N28_4Fin.Frozen28_2)
    (hk : flowing k) (hG : PlaneGraph (sd k)) (hF : PlaneVersion (sd k) F) (φ : ℝ) (w : ℂ) :
    ∀ᵐ g ∂plaw (sd k), Gn hk hG F φ w g := by
  have h2 : ∀ᵐ g ∂plaw (sd k), ∀ a ∈ dy, Nice (ray F φ a g) ∧ ∀ j s t, ln F φ a g s = ln F φ (rs j) g t →
      CR (ln F φ a g) (ln F φ (rs j) g) s t := (ae_ball_iff dy_countable).2 fun a _ => by
    filter_upwards [ae_ray hk hF φ a, ae_all_iff.2 fun j => ae_contact h27 h28 hk hG hF φ a (rs j)] with g a1 a2
    exact ⟨a1, fun j s t hst => (a2 j s t hst).1⟩
  filter_upwards [ae_gd h273 h27 h28 hk hG hF φ w, ae_nets h1 h27 h28 hk hG hF φ, h2,
    ae_all_iff.2 fun j => ae_ray hk hF φ (rs j), ae_all_iff.2 fun j => ae_short_dy hk hF φ (rs j)] with g b1 b2 b3 b4 b5
  exact ⟨b1, b2, fun a ha => (b3 a ha).1.ridge a, fun a ha => (b3 a ha).2, b4, b5⟩

end IGBlueprint.Lib.N29_13Fin
