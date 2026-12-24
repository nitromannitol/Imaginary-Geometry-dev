import IGBlueprint.Lib.N11_4TfaWrd
import IGBlueprint.Lib.N11_4TffLev

/-! # Node 11.4, the third gate: levels

The change of coordinates `up` and the levels; the box of the middle lies in the half plane, in the window, and in `lev 2`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

theorem dilP_near (e : End) (h d : ℝ) (w : Sph) : dilation (Real.exp (e.sign * h)) w ∈ e.near d ↔ w ∈ e.near (d - h) := by
  have k := N11_4F.near_dil e (-h) d w
  rwa [show -(e.sign * -h) = e.sign * h by ring, ← sub_eq_add_neg] at k

theorem up_near (J : Junction) (D d : ℝ) (p : Sph) : up J D p ∈ J.e.near d ↔ p ∈ J.e.near (d - J.deep D) := dilP_near _ _ _ _

theorem dilP_half {r : ℝ} (hr : 0 < r) (p : Sph) : dilation r p ∈ half ↔ p ∈ half := dilationHomeo_mem_half hr p

/-- What lies in a band about the level `0` is near the end for each lower level. -/
theorem band_sub (e : End) {L r : ℝ} (hr : r < -(L / 2)) : band 0 (L / 2) ⊆ e.near r := by
  rintro q ⟨h1, h2⟩
  rw [zero_add] at h1
  rw [zero_sub] at h2
  unfold high at h1
  unfold low at h2
  push Not at h1 h2
  cases e
  · show low (-r) q
    by_cases h0 : q = pt 0
    · exact Or.inl h0
    · exact Or.inr ⟨h1.1, by have := h1.2 h0; linarith⟩
  · refine N11_4.near_top.2 ?_
    by_cases h0 : q = pole
    · exact Or.inl h0
    · exact Or.inr ⟨h2.1, by have := h2.2 h0; linarith⟩

variable {J : Junction} {κ : Shape} {x : MidChord}

theorem mid_half (hJ : J.OK) (hκ : J.allows κ) : midArea J κ x ⊆ half := by
  rintro _ ⟨p, hp, rfl⟩
  exact (dilP_half (Real.exp_pos _) p).2 ((box_data hJ hκ).1.valid.1.2.2 hp)

theorem off_nonneg (hJ : J.OK) (κ : Shape) : 0 ≤ (J.box κ).off := by
  have := hJ.pos.le
  cases κ <;> exact mul_nonneg (Nat.cast_nonneg _) this

theorem mid_near (hJ : J.OK) (hκ : J.allows κ) {r : ℝ} (hr : r < x.D₁ - J.L / 2) : midArea J κ x ⊆ J.e.near r := by
  rintro _ ⟨p, hp, rfl⟩
  refine (dilP_near _ _ _ _).2 (band_sub J.e ?_ (N11_4Tff.box_area hJ hκ hp))
  have h : x.height₁ J κ = x.D₁ + (J.box κ).off := rfl
  have := off_nonneg hJ κ
  linarith

theorem mid_window (hJ : J.OK) (hκ : J.allows κ) : midArea J κ x ⊆ window J x.D₁ := mid_near hJ hκ (by have := hJ.pos; linarith)

theorem deep_le (hJ : J.OK) (D : ℝ) : J.deep D ≤ D + J.L := by
  have h : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1
  have := hJ.pos
  unfold Junction.deep
  nlinarith

theorem le_deep (hJ : J.OK) (D : ℝ) : D ≤ J.deep D := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hJ.pos.le)

/-- Back to the coordinates of the shields. -/
def dn (J : Junction) (D : ℝ) : SphereMap := dilation (Real.exp (-(J.e.sign * J.deep D)))

theorem up_dn (J : Junction) (D : ℝ) (p : Sph) : up J D (dn J D p) = p := by
  have := N11_4Rdn.zm_dil J.e (-(J.deep D)) p
  simpa [N11_4Rdn.zm, up, dn] using this

theorem dn_up (J : Junction) (D : ℝ) (p : Sph) : dn J D (up J D p) = p := by
  have := N11_4Rdn.zm_dil J.e (J.deep D) p
  simpa [N11_4Rdn.zm, up, dn] using this

theorem dn_near (J : Junction) (D d : ℝ) (p : Sph) : dn J D p ∈ J.e.near d ↔ p ∈ J.e.near (d + J.deep D) := N11_4F.near_dil _ _ _ _

theorem mem_up {J : Junction} {D : ℝ} {A : Set Sph} {p : Sph} : p ∈ up J D '' A ↔ dn J D p ∈ A :=
  ⟨by rintro ⟨q, hq, rfl⟩; rwa [dn_up], fun h => ⟨_, h, up_dn J D p⟩⟩

/-- `Reads.boxNear`. -/
theorem box_lev (hJ : J.OK) (hκ : J.allows κ) : midArea J κ x ⊆ up J x.D₁ '' lev J 2 := fun p hp => by
  have hL := hJ.pos
  have := deep_le hJ x.D₁
  exact mem_up.2 ((dn_near _ _ _ _).2 (mid_near hJ hκ (by linarith) hp))

end IGBlueprint.Lib.N11_4Tfa
