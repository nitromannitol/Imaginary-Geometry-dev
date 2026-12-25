import Mathlib.Topology.Compactification.OnePoint.Sphere
import MoT.TopExc

/-!
# The rectangle with its boundary collapsed is a sphere

The open rectangle is the image of the plane under an open embedding; sending the boundary to the point at
infinity of the plane is then continuous, and the one-point compactification of the plane is the sphere.
-/

open Set Function Topology OnePoint MoT.Top

namespace MoT.Pf.S01_D2

variable {T C : ℝ}

/-- **D2.** The rectangle with its boundary collapsed is a sphere. -/
theorem exists_collapse (hT : 0 < T) (hC : 0 < C) : ∃ f : Rect T C → S2, Continuous f ∧
    Function.Surjective f ∧
      ∀ p q, f p = f q ↔ p = q ∨ (p.1 ∈ bdryRect T C ∧ q.1 ∈ bdryRect T C) := by
  set e := (OpenPartialHomeomorph.univBall (T / 2) (T / 2)).prod
    (OpenPartialHomeomorph.univBall (C / 2) (C / 2)) with he
  have hsrc : e.source = univ := by
    simp [he, OpenPartialHomeomorph.univBall_source]
  have htgt : e.target = Ioo 0 T ×ˢ Ioo 0 C := by
    simp [he, OpenPartialHomeomorph.univBall_target _ (half_pos hT),
      OpenPartialHomeomorph.univBall_target _ (half_pos hC), Real.ball_eq_Ioo]
  have hopen : IsOpenEmbedding e := e.isOpenEmbedding hsrc
  have hmem : ∀ a : ℝ × ℝ, e a ∈ Ioo 0 T ×ˢ Ioo 0 C := fun a =>
    htgt ▸ e.map_source (hsrc ▸ mem_univ a)
  -- the plane in the rectangle
  set k : ℝ × ℝ → Rect T C := fun a =>
    ⟨e a, Ioo_subset_Icc_self (hmem a).1, Ioo_subset_Icc_self (hmem a).2⟩ with hk
  have hkc : Continuous k := hopen.continuous.subtype_mk _
  have hki : Injective k := fun a b h => hopen.injective (congrArg Subtype.val h)
  have hko : IsOpenMap k := by
    intro W hW
    have : k '' W = Subtype.val ⁻¹' (e '' W) := by
      ext p
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, h⟩
        exact ⟨a, ha, Subtype.ext h⟩
    rw [this]
    exact (hopen.isOpenMap W hW).preimage continuous_subtype_val
  have hrange : ∀ p : Rect T C, p ∈ range k ↔ p.1 ∉ bdryRect T C := by
    intro p
    constructor
    · rintro ⟨a, rfl⟩ ⟨-, h⟩
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hmem a
      rcases h with h | h | h | h
      exacts [h1.ne' h, h2.ne h, h3.ne' h, h4.ne h]
    · intro h
      have hp : p.1 ∈ e.target := by
        rw [htgt]
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := p.2
        exact ⟨⟨lt_of_le_of_ne h1 fun c => h ⟨p.2, Or.inl c.symm⟩,
            lt_of_le_of_ne h2 fun c => h ⟨p.2, Or.inr (Or.inl c)⟩⟩,
          lt_of_le_of_ne h3 fun c => h ⟨p.2, Or.inr (Or.inr (Or.inl c.symm))⟩,
          lt_of_le_of_ne h4 fun c => h ⟨p.2, Or.inr (Or.inr (Or.inr c))⟩⟩
      exact ⟨e.symm p.1, Subtype.ext (e.right_inv hp)⟩
  -- the collapse to the point at infinity
  set g : Rect T C → OnePoint (ℝ × ℝ) := extend k (fun a => (a : OnePoint (ℝ × ℝ))) fun _ => ∞
    with hg
  have gk : ∀ a, g (k a) = a := fun a => hki.extend_apply _ _ a
  have gb : ∀ p : Rect T C, p.1 ∈ bdryRect T C → g p = ∞ := fun p hp =>
    extend_apply' _ _ _ fun h => (hrange p).1 h hp
  have gcases : ∀ p : Rect T C, (∃ a, k a = p) ∨ (p.1 ∈ bdryRect T C ∧ g p = ∞) := by
    intro p
    by_cases hp : p.1 ∈ bdryRect T C
    exacts [Or.inr ⟨hp, gb p hp⟩, Or.inl ((hrange p).2 hp)]
  have hgc : Continuous g := by
    refine continuous_def.2 fun U hU => ?_
    by_cases hinf : ∞ ∈ U
    · obtain ⟨-, hK⟩ := (isOpen_iff_of_mem hinf).1 hU
      have : g ⁻¹' U = (k '' ((↑) ⁻¹' U : Set (ℝ × ℝ))ᶜ)ᶜ := by
        ext p
        rcases gcases p with ⟨a, rfl⟩ | ⟨hp, hgp⟩
        · rw [mem_preimage, gk, mem_compl_iff, hki.mem_set_image, mem_compl_iff, not_not,
            mem_preimage]
        · refine iff_of_true (show g p ∈ U from hgp.symm ▸ hinf) ?_
          rintro ⟨a, -, rfl⟩
          exact (hrange _).1 ⟨a, rfl⟩ hp
      rw [this]
      exact (hK.image hkc).isClosed.isOpen_compl
    · have : g ⁻¹' U = k '' ((↑) ⁻¹' U : Set (ℝ × ℝ)) := by
        ext p
        rcases gcases p with ⟨a, rfl⟩ | ⟨hp, hgp⟩
        · rw [mem_preimage, gk, hki.mem_set_image, mem_preimage]
        · refine iff_of_false (fun h => hinf (hgp ▸ h)) ?_
          rintro ⟨a, -, rfl⟩
          exact (hrange _).1 ⟨a, rfl⟩ hp
      rw [this]
      exact hko _ (hU.preimage OnePoint.continuous_coe)
  set φ : OnePoint (ℝ × ℝ) ≃ₜ S2 :=
    onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℝ × ℝ) (by simp) with hφ
  refine ⟨φ ∘ g, φ.continuous.comp hgc, φ.surjective.comp ?_, fun p q => ?_⟩
  · intro z
    induction z using OnePoint.rec with
    | infty =>
      have h0 : ((0, 0) : ℝ × ℝ) ∈ Rect T C := ⟨left_mem_Icc.2 hT.le, left_mem_Icc.2 hC.le⟩
      exact ⟨⟨_, h0⟩, gb _ ⟨h0, Or.inl rfl⟩⟩
    | coe a => exact ⟨k a, gk a⟩
  · rw [comp_apply, comp_apply, φ.injective.eq_iff]
    constructor
    · intro h
      rcases gcases p with ⟨a, rfl⟩ | ⟨hp, hgp⟩ <;> rcases gcases q with ⟨b, rfl⟩ | ⟨hq, hgq⟩
      · rw [gk, gk, OnePoint.coe_eq_coe] at h
        exact Or.inl (by rw [h])
      · rw [gk, hgq] at h
        exact absurd h (OnePoint.coe_ne_infty _)
      · rw [gk, hgp] at h
        exact absurd h.symm (OnePoint.coe_ne_infty _)
      · exact Or.inr ⟨hp, hq⟩
    · rintro (rfl | ⟨hp, hq⟩)
      exacts [rfl, (gb p hp).trans (gb q hq).symm]

end MoT.Pf.S01_D2
