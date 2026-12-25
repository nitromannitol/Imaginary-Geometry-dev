import MoT.S08E2A

/-!
# Piece 8e2: the components of the ray

Text: `paper/parts/11-geometry.tex`, lines 96 to 108 and 146 to 162, where these facts are used silently.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_7Fin (slit)
open scoped Real

namespace MoT.S08E2
open Anc7 Anc8 S08C S08D S08E

/-- **8e2, the components of the ray.** Almost surely, for the strip charts `Ψ` of the lifted components between consecutive contacts
(`LensChart`), also for different lifts:
1. `exp ∘ Ψ` maps the strip onto a component of the slit plane;
2. two charts for the same gap `(v₀, v₁)` of times differ by a translation of the strip;
3. charts for different gaps have disjoint images;
4. if `w < k/2`, each component of the slit plane is obtained. -/
theorem components_of_charts {k w : ℝ} (hk0 : 0 < k) (hk : k < 4) (hw : 0 < w) :
    ∀ᵐ a ∂wpLaw k (w - 2) 0,
      (∀ l : ℝ → ℂ, Continuous l → Function.Injective l → (∀ t, Complex.exp (l t) = a.η t) →
        ∀ s₀ u₀ s₁ u₁, Consecutive l s₀ u₀ s₁ u₁ → ∀ Ψ x₁ x₂, LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂ →
          IsComp (S08G.slitPlane a) ((fun z => Complex.exp (Ψ z)) '' S) ∧
          ∀ l' : ℝ → ℂ, Continuous l' → Function.Injective l' → (∀ t, Complex.exp (l' t) = a.η t) →
            ∀ s₀' u₀' s₁' u₁', Consecutive l' s₀' u₀' s₁' u₁' → ∀ Ψ' x₁' x₂', LensChart l' s₀' u₀' s₁' u₁' Ψ' x₁' x₂' →
              ((max s₀' u₀' = max s₀ u₀ ∧ max s₁' u₁' = max s₁ u₁) →
                ∃ c : ℝ, ∀ z ∈ S, Complex.exp (Ψ' z) = Complex.exp (Ψ (z + c))) ∧
              (¬(max s₀' u₀' = max s₀ u₀ ∧ max s₁' u₁' = max s₁ u₁) →
                Disjoint ((fun z => Complex.exp (Ψ z)) '' S) ((fun z => Complex.exp (Ψ' z)) '' S))) ∧
      (w < k / 2 → ∀ U, IsComp (S08G.slitPlane a) U →
        ∃ l : ℝ → ℂ, Continuous l ∧ Function.Injective l ∧ (∀ t, Complex.exp (l t) = a.η t) ∧
          ∃ s₀ u₀ s₁ u₁, Consecutive l s₀ u₀ s₁ u₁ ∧ ∃ Ψ x₁ x₂, LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂ ∧
            U = (fun z => Complex.exp (Ψ z)) '' S) := by
  have hae := S08C.ae_ln (p := ⟨k, w - 2, 0⟩) ⟨hk0, by show -2 < w - 2; linarith⟩ hk
  rw [show Seed.rayLaw ⟨k, w - 2, 0⟩ = wpLaw k (w - 2) 0 by simp [Seed.rayLaw, Seed.μ]] at hae
  filter_upwards [hae, components_gaps hk0 hk hw] with a h hg
  refine ⟨fun l hl hi he s₀ u₀ s₁ u₁ c Ψ x₁ x₂ ch => ⟨exp_comp h hl he c ch, ?_⟩, fun hc U hU => ?_⟩
  · intro l' hl' _ he' s₀' u₀' s₁' u₁' c' Ψ' x₁' x₂' ch'
    obtain ⟨n, hn⟩ := lift_diff h hl he hl' he'
    have d := consecutive_lift hn c'
    have dh := lensChart_lift hn ch'
    have hexp : ∀ z, Complex.exp (Ψ' z + n * (2 * π * Complex.I)) = Complex.exp (Ψ' z) := fun z => by
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have e0 := pair_of_max h hl he d.first c.first (by simpa only [max_comm] using e.1)
      have e1 := pair_of_max h hl he d.second c.second (by simpa only [max_comm] using e.2)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
      obtain ⟨r, hr⟩ := translate h hl hi he c ch dh
      exact ⟨r, fun z hz => by rw [← hr z hz, hexp]⟩
    · refine comp_disjoint (exp_comp h hl he c ch) (exp_comp h hl' he' c' ch') fun hE => e ?_
      have hE' : (fun z => Complex.exp (Ψ z)) '' S = (fun z => Complex.exp (Ψ' z + n * (2 * π * Complex.I))) '' S := by
        simp only [hexp]; exact hE
      rw [image_exp, image_exp (fun z => Ψ' z + n * (2 * π * Complex.I)), inv_injective.image_injective.eq_iff,
        image_E h hl he c ch, image_E h hl he d dh] at hE'
      obtain ⟨_, _, _, _, A⟩ := cell_of_gap h hl he c.first c.second (gap_of_consecutive h hl he c).2
      obtain ⟨_, _, _, _, A'⟩ := cell_of_gap h hl he d.first d.second (gap_of_consecutive h hl he d).2
      obtain ⟨e0, e1⟩ := A.unique (lift_line h hl he) (lift_below h hl he) A' hE'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
      exact ⟨rfl, rfl⟩
  · have hl := h.fine.cont
    have he := h.fine.exp
    obtain ⟨⟨x, y⟩, ⟨hx, hy, g, hUe⟩, -⟩ := ((hg a.tipLog hl he).1 hc).2.2.2 _ (isComp_inv' hU)
    have h1 := (gap_iff h hl he hx hy).1 g
    have c : Consecutive a.tipLog x.2 x.1 y.2 y.1 := ⟨hx, hy, (pair_order h hl he hx hy).1 h1.1, fun z hz hzI =>
      h1.2 z hz ⟨(pair_order h hl he hx hz).2 hzI.1, (pair_order h hl he hz hy).2 hzI.2⟩⟩
    obtain ⟨Ψ, x₁, x₂, ch⟩ := exists_lensChart h hl he hx hy g
    refine ⟨a.tipLog, hl, h.fine.line.inj, he, _, _, _, _, c, Ψ, x₁, x₂, ch, ?_⟩
    rw [image_exp, image_E h hl he c ch]
    exact (by rw [hUe, image_image]; simp : Inv.inv '' (Complex.exp '' _) = U).symm

end MoT.S08E2
