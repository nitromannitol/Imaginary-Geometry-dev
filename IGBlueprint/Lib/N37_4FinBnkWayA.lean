import IGBlueprint.Lib.N27_1FinCapB

/-!
# Node 37.4, `FreeStep`: two lemmas on connected sets of the plane

`way_diff`: a connected open set stays connected without a relatively closed piece which has a connected collar.
`way_out`: the half-plane without a closed circle cap is connected.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (kcap closure_kcap)

/-- **Taking away a piece with a connected collar** does not disconnect. -/
theorem way_diff {E W K : Set ℂ} (hE : IsOpen E) (hEc : IsPreconnected E) (hK : IsClosed K) (hW : IsOpen W) (hWE : W ⊆ E)
    (hKW : K ∩ E ⊆ W) (hS : IsPreconnected (W \ K)) (hne : (W \ K).Nonempty) : IsPreconnected (E \ K) := by
  have hO : IsOpen (E \ K) := hE.sdiff hK
  have key : ∀ u v : Set ℂ, IsOpen u → IsOpen v → E \ K ⊆ u ∪ v → (E \ K) ∩ (u ∩ v) = ∅ → W \ K ⊆ u → E \ K ⊆ u := by
    intro u v hu hv huv h0 hWu
    have h1 : E ⊆ ((E \ K) ∩ u ∪ W) ∪ ((E \ K) ∩ v) := fun z hz => by
      by_cases hzK : z ∈ K
      · exact Or.inl (Or.inr (hKW ⟨hzK, hz⟩))
      · rcases huv ⟨hz, hzK⟩ with h | h
        · exact Or.inl (Or.inl ⟨⟨hz, hzK⟩, h⟩)
        · exact Or.inr ⟨⟨hz, hzK⟩, h⟩
    have h2 : E ∩ (((E \ K) ∩ u ∪ W) ∩ ((E \ K) ∩ v)) = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro z ⟨-, h3, h4, h5⟩
      have h6 : z ∈ u := h3.elim (fun h => h.2) fun h => hWu ⟨h, h4.2⟩
      exact (h0 ▸ (⟨h4, h6, h5⟩ : z ∈ (E \ K) ∩ (u ∩ v)) : z ∈ (∅ : Set ℂ))
    rcases isPreconnected_iff_subset_of_disjoint.1 hEc _ _ ((hO.inter hu).union hW) (hO.inter hv) h1 h2 with h | h
    · intro z hz
      rcases h hz.1 with h3 | h3
      · exact h3.2
      · exact hWu ⟨h3, hz.2⟩
    · obtain ⟨z, hz⟩ := hne
      exact ((h0 ▸ (⟨⟨hWE hz.1, hz.2⟩, hWu hz, (h (hWE hz.1)).2⟩ : z ∈ (E \ K) ∩ (u ∩ v)) : z ∈ (∅ : Set ℂ))).elim
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv h0 => ?_
  have h1 : W \ K ⊆ E \ K := sdiff_subset_sdiff_left hWE
  rcases isPreconnected_iff_subset_of_disjoint.1 hS u v hu hv (h1.trans huv)
    (subset_empty_iff.1 (h0 ▸ inter_subset_inter_left _ h1)) with h | h
  · exact Or.inl (key u v hu hv huv h0 h)
  · exact Or.inr (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h)

theorem way_mem {h b : ℝ} (hh : 0 < h) (hb : 0 < b) {z : ℂ} :
    z ∈ H \ closure (kcap h b) ↔ 0 < z.im ∧ b ^ 2 < z.re ^ 2 + z.im ^ 2 - 2 * h * z.im := by
  rw [closure_kcap hh hb]
  constructor
  · rintro ⟨h1, h2⟩
    have h1 : 0 < z.im := h1
    exact ⟨h1, not_le.1 fun h => h2 ⟨h1.le, h⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h => absurd h.2 (not_le.2 h2)⟩

/-- **The half-plane without a closed circle cap is connected.** -/
theorem way_out {h b : ℝ} (hh : 0 < h) (hb : 0 < b) : IsConnected (H \ closure (kcap h b)) := by
  set A : Set ℂ := {z | b + h < z.re} ∩ {z | 0 < z.im} with hA
  set B : Set ℂ := {z | z.re < -(b + h)} ∩ {z | 0 < z.im} with hB
  set C : Set ℂ := {z | b + 2 * h < z.im} with hC
  have cA : Convex ℝ A := (convex_halfSpace_re_gt _).inter (convex_halfSpace_im_gt _)
  have cB : Convex ℝ B := (convex_halfSpace_re_lt _).inter (convex_halfSpace_im_gt _)
  have cC : Convex ℝ C := convex_halfSpace_im_gt _
  have sA : A ⊆ H \ closure (kcap h b) := fun z ⟨h1, h2⟩ => (way_mem hh hb).2 ⟨h2, by
    have h1 : b + h < z.re := h1
    nlinarith [sq_nonneg (z.im - h), mul_pos hh hb]⟩
  have sB : B ⊆ H \ closure (kcap h b) := fun z ⟨h1, h2⟩ => (way_mem hh hb).2 ⟨h2, by
    have h1 : z.re < -(b + h) := h1
    nlinarith [sq_nonneg (z.im - h), mul_pos hh hb]⟩
  have sC : C ⊆ H \ closure (kcap h b) := fun z h1 => by
    have h1 : b + 2 * h < z.im := h1
    exact (way_mem hh hb).2 ⟨by linarith, by nlinarith [sq_nonneg z.re, mul_pos hh hb]⟩
  set p : ℂ := ⟨b + h + 1, b + 2 * h + 1⟩ with hp
  set p' : ℂ := ⟨-(b + h + 1), b + 2 * h + 1⟩ with hp'
  have pA : p ∈ A := ⟨show b + h < b + h + 1 by linarith, show 0 < b + 2 * h + 1 by linarith⟩
  have pB : p' ∈ B := ⟨show -(b + h + 1) < -(b + h) by linarith, show 0 < b + 2 * h + 1 by linarith⟩
  have pC : p ∈ C := show b + 2 * h < b + 2 * h + 1 by linarith
  have pC' : p' ∈ C := show b + 2 * h < b + 2 * h + 1 by linarith
  have hBC : IsPreconnected (B ∪ C) := cB.isPreconnected.union p' pB pC' cC.isPreconnected
  refine ⟨⟨p, sA pA⟩, isPreconnected_of_forall p fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := (way_mem hh hb).1 hz
  rcases le_total 0 z.re with h3 | h3
  · set L : Set ℂ := {w | z.re ≤ w.re} ∩ ({w | z.im ≤ w.im} ∩ {w | w.im ≤ z.im}) with hL
    have cL : Convex ℝ L := (convex_halfSpace_re_ge _).inter ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))
    have sL : L ⊆ H \ closure (kcap h b) := fun w ⟨h4, h5, h6⟩ => by
      have h4 : z.re ≤ w.re := h4
      have h7 : w.im = z.im := le_antisymm h6 h5
      exact (way_mem hh hb).2 ⟨by rw [h7]; exact h1, by rw [h7]; nlinarith⟩
    let m : ℂ := ⟨z.re + (b + h + 1), z.im⟩
    have mL : m ∈ L := ⟨show z.re ≤ z.re + (b + h + 1) by linarith, le_refl z.im, le_refl z.im⟩
    have mA : m ∈ A := ⟨show b + h < z.re + (b + h + 1) by linarith, h1⟩
    exact ⟨L ∪ A, union_subset sL sA, Or.inr pA, Or.inl ⟨le_refl z.re, le_refl z.im, le_refl z.im⟩, cL.isPreconnected.union m mL mA cA.isPreconnected⟩
  · set L : Set ℂ := {w | w.re ≤ z.re} ∩ ({w | z.im ≤ w.im} ∩ {w | w.im ≤ z.im}) with hL
    have cL : Convex ℝ L := (convex_halfSpace_re_le _).inter ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))
    have sL : L ⊆ H \ closure (kcap h b) := fun w ⟨h4, h5, h6⟩ => by
      have h4 : w.re ≤ z.re := h4
      have h7 : w.im = z.im := le_antisymm h6 h5
      exact (way_mem hh hb).2 ⟨by rw [h7]; exact h1, by rw [h7]; nlinarith⟩
    let m : ℂ := ⟨z.re - (b + h + 1), z.im⟩
    have mL : m ∈ L := ⟨show z.re - (b + h + 1) ≤ z.re by linarith, le_refl z.im, le_refl z.im⟩
    have mB : m ∈ B := ⟨show z.re - (b + h + 1) < -(b + h) by linarith, h1⟩
    exact ⟨L ∪ (B ∪ C), union_subset sL (union_subset sB sC), Or.inr (Or.inr pC), Or.inl ⟨le_refl z.re, le_refl z.im, le_refl z.im⟩,
      cL.isPreconnected.union m mL (Or.inl mB) hBC⟩

end IGBlueprint.Lib.N37_4Fin
