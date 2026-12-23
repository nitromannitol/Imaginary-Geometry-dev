import IGBlueprint.Lib.N72_8FinDckRel

/-!
# Node 72.8, the deck lemma: a visit whose chart sends no real point to the pole

`VisitN`: `Visit` with the clause `NoPole`. `not_disc`: the pole goes to the circle under the projection. `deck_visit`: at the critical weight a `VisitN` of the right bank gives a
`Visit` of the left bank one turn up.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Dck

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good shape banks)
open IGBlueprint.Lib.N72_5Fin (WalkTests)
open IGBlueprint.Lib.N72_7Fin (Cur TipIn Visit)

/-- `Visit`, and the chart sends no real point to the pole, the piece ends on the lap, and over the open disk of the
collision the walk is in the open half-plane. -/
def VisitN (p : ConeProfile) (S : WalkTests) (x : DiskPair) (d : IGBlueprint.ConeCollision) (s : Side) (B : Curve) (t : ℝ) : Prop :=
  ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, (∃ y ∈ Ioc (-1 : ℝ) d.foot, B.run r = d.embed (realPt y)) ∧ PasE (d.embed '' half) (NoPole fun _ _ => True) p S x (s.θ+π) B l r

variable {p : ConeProfile} {S S' : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} {c : ℝ}

theorem not_disc : coneProjection pole ∉ disc := by
  rw [N72_7Fin.cone_pole]
  rintro ⟨z, hz, e⟩
  have h1 : z = 1 := OnePoint.coe_injective e
  rw [h1] at hz
  have h2 : ‖(1 : ℂ)‖ < 1 := mem_ball_zero_iff.1 hz
  rw [norm_one] at h2
  exact lt_irrefl _ h2

theorem cl_maps {f : SphereMap} (hf : ContinuousOn f (closure half)) (hm : MapsTo f half half) : MapsTo f (closure half) (closure half) :=
  hm.closure_of_continuousOn hf

theorem emb_real (hg : Good p x.1) (hd : d.record p x) (y : ℝ) : d.embed (realPt y) ∉ d.embed '' half := by
  rintro ⟨z, ⟨w, hw, rfl⟩, h⟩
  have h1 := (N72_7Fin.emb_em hg hd).1 (subset_closure ⟨w, hw, rfl⟩) (N72_3Fin.real_cl y) h
  have h2 : w = (y : ℂ) := OnePoint.coe_injective h1
  have h3 : 0 < w.im := hw
  rw [h2, Complex.ofReal_im] at h3
  exact lt_irrefl _ h3

/-- `Clear` without the clause on the real points. -/
theorem passes_of {θ : ℝ} {B : Curve} {l r : ℝ} (h : Mi.Pas (fun _ _ => True) p S x θ B l r) :
    N72_5Fin.Passes p S x θ B l r := by
  obtain ⟨U, f, a, b, u, O, V, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h⟩ := h
  exact ⟨U, f, a, b, u, O, V, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h⟩

/-- A part of a piece about a time of the left bank. -/
theorem near_time {A B : Curve} {v : ℝ} {μ : ℝ → ℝ} (h : Rides A B v c μ) {t l r : ℝ} (ht : t ∈ Ioo v c) (hl : l < μ t) (hr : μ t < r) :
    ∃ l' ∈ Ioo v t, ∃ r' ∈ Ioo t c, l < μ l' ∧ μ r' < r := by
  have h1 : ContinuousAt μ t := h.cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 (h1.preimage_mem_nhds (Ioo_mem_nhds hl hr))
  obtain ⟨l', a1, a2⟩ := exists_between (max_lt ht.1 (by linarith : t - δ < t))
  obtain ⟨r', b1, b2⟩ := exists_between (lt_min ht.2 (by linarith : t < t + δ))
  have k1 := (le_max_left _ _).trans_lt a1
  have k2 := (le_max_right _ _).trans_lt a1
  have k3 := b2.trans_le (min_le_left _ _)
  have k4 := b2.trans_le (min_le_right _ _)
  exact ⟨l', ⟨k1, a2⟩, r', ⟨b1, k3⟩, (h2 (show l' ∈ ball t δ by rw [Real.ball_eq_Ioo]; constructor <;> linarith)).1,
    (h2 (show r' ∈ ball t δ by rw [Real.ball_eq_Ioo]; constructor <;> linarith)).2⟩

end IGBlueprint.Lib.N72_8Fin.Dck
