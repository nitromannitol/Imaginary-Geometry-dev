import IGBlueprint.Lib.N11_4GeoCut

/-!
# Node 11.4: the labels of one configuration are apart in the sense of the routes

`sep_of`: from the draft `N11_4Sep` of the other group, over `N11_4GeoApart`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N11_4Geo
open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA

/-- A set which hugs one curve misses a set carried by a far one. -/
theorem off_curve {ρ Λ h h1 R μ f : ℝ} {c d : Curve} {A S : Set Sph}
    (K : Setting ρ Λ h R μ c d) (hA : Hugs ρ Λ f h1 c A) (r1 : |h1 - h| + Λ + 1 ≤ R)
    (hS : ∀ z ∈ S, dilation (Real.exp f) z ∈ d.trace) : Disjoint A S := by
  rw [Set.disjoint_left]
  intro z hzA hzS
  obtain ⟨w, -, hw, hw0, hl, -, -⟩ := hA z hzA
  have hB : Hugs ρ Λ f h1 d {z} := by
    intro y hy
    rw [mem_singleton_iff.1 hy]
    refine ⟨w, w, hw, hw0, hl, hw ▸ hS z hzS, ?_⟩
    rw [sub_self, norm_zero]
    exact mul_nonneg K.nonneg (norm_nonneg _)
  exact Set.disjoint_left.1 (K.disjoint (hA.mono (singleton_subset_iff.2 hzA)) hB r1 r1)
    (mem_singleton z) (mem_singleton z)

/-! ### A chord moved by the zoom of its offset -/

theorem shift_moved (e : End) (D t : ℝ) (c : Curve) :
    shift e t (moveHeight (e.sign * (D + t)) c).trace =
      dilation (Real.exp (-(e.sign * D))) '' c.trace := by
  unfold shift
  rw [trace_moved, dil_exp_image,
    show e.sign * t + -(e.sign * (D + t)) = -(e.sign * D) by ring]

theorem unframe {f : ℝ} {S : Set Sph} :
    ∀ z ∈ dilation (Real.exp (-f)) '' S, dilation (Real.exp f) z ∈ S := by
  rintro _ ⟨p, hp, rfl⟩
  rw [dil_exp, add_neg_cancel, dil_zero_exp]
  exact hp

theorem ends_turn (e : End) {p : Sph} (hp : p = pt 0 ∨ p = pole) :
    p = e.turn (pt 0) ∨ p = e.turn pole := by
  cases e
  · exact hp
  · have h0 : End.top.turn (pt 0) = pole := N17_2Ends.exchange_pt_zero
    have h1 : End.top.turn pole = pt 0 := Lib.N17_2Ends.exchange_pole
    rw [h0, h1]
    exact hp.symm

theorem meet_moved {e : End} {D t t' : ℝ} {c c' : Curve}
    (h : ∀ p ∈ c.trace, p ∈ c'.trace → p = pt 0 ∨ p = pole) :
    shift e t (moveHeight (e.sign * (D + t)) c).trace ∩
      shift e t' (moveHeight (e.sign * (D + t')) c').trace ⊆ {e.turn (pt 0), e.turn pole} := by
  rw [shift_moved, shift_moved, ← image_inter (dil_inj _)]
  rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
  have fix : dilation (Real.exp (-(e.sign * D))) p = p := by
    rcases h p h1 h2 with rfl | rfl
    exacts [congrArg pt (mul_zero _), rfl]
  rw [fix]
  exact ends_turn e (h p h1 h2)

/-! ### Boxes, crossings and chords in the common frame -/

/-- One label in the frame `f`: its box and its crossings hug the chord `c` at the level `h`, and
its own chord `a`, moved, is carried by `c`. -/
structure Lab (ρ Λ f : ℝ) (e : End) (t h : ℝ) (c a : Curve) (B : EndBox) (U : Set Sph) : Prop where
  box : Hugs ρ Λ f h c (shift e t B.area)
  set : Hugs ρ Λ f h c (shift e t U)
  arc : ∀ z ∈ shift e t a.trace, dilation (Real.exp f) z ∈ c.trace

theorem lab_of {ρ Λ D t : ℝ} {e : End} {c : Curve} {B : EndBox} {K : Set Curve}
    (hA : Hugs ρ Λ (e.sign * (D + t)) (e.sign * (D + t)) c B.area)
    (hK : ∀ x ∈ K, Hugs ρ Λ (e.sign * (D + t)) (e.sign * (D + t)) c x.trace) :
    Lab ρ Λ (e.sign * D) e t (e.sign * (D + t)) c (moveHeight (e.sign * (D + t)) c) B
      (closure (⋃ x ∈ K, x.trace)) := by
  have fr : e.sign * D + e.sign * t = e.sign * (D + t) := (mul_add _ _ _).symm
  refine ⟨hA.frame _ _ fr, ?_, fun z hz => ?_⟩
  · have hU : Hugs ρ Λ (e.sign * (D + t)) (e.sign * (D + t)) c (⋃ x ∈ K, x.trace) := by
      intro z hz
      obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 hz
      exact hK x hx z hz
    exact hU.closure.frame _ _ fr
  · rw [shift_moved] at hz
    exact unframe z hz

theorem sep_of {ρ Λ f h h1 h2 R μ t t' : ℝ} {e : End} {c c' a a' : Curve} {B B' : EndBox}
    {U U' : Set Sph} (K : Setting ρ Λ h R μ c c') (A : Lab ρ Λ f e t h1 c a B U)
    (A' : Lab ρ Λ f e t' h2 c' a' B' U') (r1 : |h1 - h| + Λ + 1 ≤ R) (r2 : |h2 - h| + Λ + 1 ≤ R)
    (meet : shift e t a.trace ∩ shift e t' a'.trace ⊆ {e.turn (pt 0), e.turn pole}) :
    Sep e t t' B B' a a' U U' :=
  ⟨K.disjoint A.box A'.box r1 r2, K.disjoint A.box A'.set r1 r2, off_curve K A.box r1 A'.arc,
    (off_curve (K.swap) A'.set r2 A.arc).symm, meet⟩

theorem Sep.symm {e : End} {s t : ℝ} {B B' : EndBox} {a a' : Curve} {U U' : Set Sph}
    (h : Sep e s t B B' a a' U U') (h1 : Disjoint (shift e t B'.area) (shift e s U))
    (h2 : Disjoint (shift e t B'.area) (shift e s a.trace))
    (h3 : Disjoint (shift e t a'.trace) (shift e s U)) : Sep e t s B' B a' a U' U :=
  ⟨h.boxes.symm, h1, h2, h3, by rw [inter_comm]; exact h.chords⟩

end IGBlueprint.Lib.N11_4Geo
