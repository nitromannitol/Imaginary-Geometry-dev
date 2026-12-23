import IGBlueprint.Lib.N53_1FinGenShf
import IGBlueprint.Lib.N29_12FinFlow

/-!
# Node 53.1: good plane fields with the contact data of two angles

`Gp`: one plane field which is good for the angles `θ` and `φ`, and for which each contact of a rational ray of the angle `θ` with a rational ray of the angle `φ` has
the data of 62.8, with the test `tst`. `ae_gp`: almost every plane field is of this kind. With `ae_lift` of node 29.12 each disk of the cone carries such a field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (IsPath LocArc locArc_of)
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_12Fin (Gd ae_gd rs sk frozen27_3 frozen27_5)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N63_3Fin (Meet meet_ae)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {θ φ : ℝ} {w : ℂ} {S : Set Sample} {g : PlaneField}

/-- The ray at the seed `z` as a passage. -/
structure Rp (k θ : ℝ) (x : ℝ → ℂ) (a : Passage) : Prop where
  pos : a.pos = x
  dom : a.I = univ
  path : IsPath a
  offset : a.offset = -(θ * chi k)

theorem Rp.loc {x : ℝ → ℂ} {a : Passage} (h : Rp k θ x a) (t : ℝ) : LocArc a.pos t := locArc_of (h.path.arc t (h.dom ▸ mem_univ _))

/-- A plane field with the data of 62.8 for two angles. -/
structure Gp (hk : flowing k) (hG : PlaneGraph (sd k)) (F : WPField (sd k).r → PlaneRay) (θ φ : ℝ) (w : ℂ) (S : Set Sample) (g : PlaneField) : Prop where
  fst : Gd hk hG F θ w g
  snd : Gd hk hG F φ w g
  meet : ∀ i j, ∃ a b, Rp k θ (ln F θ (rs i) g) a ∧ Rp k φ (ln F φ (rs j) g) b ∧ Meet k (tst k S) g a b

theorem rp_ray {e : PlaneRay} {z : ℂ} (h : Nice e) (j : ℤ) : Rp k θ (pos e z) (Passage.ray ⊤ z (e.addIndex j).sequence k θ) := by
  refine ⟨funext h.pos_eq, h.dom, h.isPath, ?_⟩
  show -θ * chi k - ((0 : ℤ) : ℝ) * _ = _
  push_cast; ring

/-- **Almost every plane field has the data.** -/
theorem ae_gp (hk : flowing k) (hG : PlaneGraph (sd k)) (hF : PlaneVersion (sd k) F) (θ φ : ℝ) (w : ℂ) (hS : Carrier k S) :
    ∀ᵐ g ∂plaw (sd k), Gp hk hG F θ φ w S g := by
  let A : Bool → ℝ := fun e => bif e then θ else φ
  choose T hTm hT hT' using fun p : Bool × ℕ => exists_ray_sample hk hF (A p.1) (rs p.2)
  have hfam : SameField (.plane (sd k).r) k (plaw (sd k)) (fun p : Bool × ℕ => rs p.2) (fun p => A p.1) id (fun h p => T p h) :=
    ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, fun p => hT p⟩
  filter_upwards [ae_gd frozen27_3 frozen27_5 @N28_2Proof.n28_2 hk hG hF θ w, ae_gd frozen27_3 frozen27_5 @N28_2Proof.n28_2 hk hG hF φ w,
    meet_ae hk hfam (usual_tst hk hS), ae_all_iff.2 hT', ae_all_iff.2 fun p : Bool × ℕ => ae_ray hk hF (A p.1) (rs p.2)] with g a1 a2 a3 a4 a5
  refine ⟨a1, a2, fun i j => ?_⟩
  have h1 := (a3 (true, i) (false, j)).2
  obtain ⟨m, hm⟩ := a4 (true, i)
  obtain ⟨n, hn⟩ := a4 (false, j)
  dsimp only at h1
  rw [hm, hn] at h1
  exact ⟨_, _, rp_ray (a5 (true, i)) m, rp_ray (a5 (false, j)) n, h1⟩

end IGBlueprint.Lib.N53_1Fin
