import MoT.S08GA
import MoT.S08EF
import MoT.S08GDef

/-!
# Piece 8e2, lemmas for one fixed ray

* `isComp_inv`: `z ↦ 1/z` exchanges the components of `S08D`'s slit (outward ray) and of `S08G.slitPlane` (inward ray).
* `exp_comp`: the image of `exp ∘ Ψ` is a component of the slit plane.
* `inv_ends`: the inverse of a strip chart `Ψ` has the limits `-∞`, `+∞` at the closing and at the opening point.
* `translate`: two strip charts of the same lifted component differ by a translation.
* `consecutive_lift`, `lensChart_lift`: contacts and charts of another lift, moved to the given lift.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_7Fin (slit)
open InteractingSLE.WangWu (jordanIn)
open scoped Real

namespace MoT.S08E2
open Anc8 S08C S08D S08E

/-! ### Inversion -/

theorem mem_slitPlane {a : PlaneRay} {z : ℂ} : z ∈ S08G.slitPlane a ↔ z⁻¹ ∈ slit a := by
  simp [S08G.slitPlane, slit]

/-- An injective map which is continuous on `A` with inverse continuous on `B` maps components to components. -/
theorem isComp_image {A B U : Set ℂ} {f : ℂ → ℂ} (hf : ContinuousOn f A) (hf' : ContinuousOn f B) (hAB : MapsTo f A B) (hBA : MapsTo f B A)
    (hi : ∀ z, f (f z) = z) (hU : IsComp A U) : IsComp B (f '' U) := by
  obtain ⟨x, hx, rfl⟩ := hU
  refine ⟨f x, hAB hx, Subset.antisymm ?_ ?_⟩
  all_goals first
    | exact (isPreconnected_connectedComponentIn.image f (hf.mono (connectedComponentIn_subset _ _))).subset_connectedComponentIn
        (mem_image_of_mem f (mem_connectedComponentIn hx)) (hAB.mono_left (connectedComponentIn_subset _ _)).image_subset
    | exact fun z hz => ⟨f z, (isPreconnected_connectedComponentIn.image f (hf'.mono (connectedComponentIn_subset _ _))).subset_connectedComponentIn
        ⟨f x, mem_connectedComponentIn (hAB hx), hi x⟩ (hBA.mono_left (connectedComponentIn_subset _ _)).image_subset
        (mem_image_of_mem f hz), hi z⟩

theorem isComp_inv {a : PlaneRay} {U : Set ℂ} (hU : IsComp (slit a) U) : IsComp (S08G.slitPlane a) (Inv.inv '' U) := by
  refine isComp_image ?_ ?_ ?_ ?_ inv_inv hU
  · exact continuousOn_inv₀.mono fun z hz h => hz (Or.inl h)
  · exact continuousOn_inv₀.mono fun z hz => hz.1
  · intro z hz; rw [mem_slitPlane, inv_inv]; exact hz
  · intro z hz; exact mem_slitPlane.1 hz

theorem isComp_inv' {a : PlaneRay} {U : Set ℂ} (hU : IsComp (S08G.slitPlane a) U) : IsComp (slit a) (Inv.inv '' U) := by
  refine isComp_image ?_ ?_ ?_ ?_ inv_inv hU
  · exact continuousOn_inv₀.mono fun z hz => hz.1
  · exact continuousOn_inv₀.mono fun z hz h => hz (Or.inl h)
  · intro z hz; exact mem_slitPlane.1 hz
  · intro z hz; rw [mem_slitPlane, inv_inv]; exact hz

theorem image_exp (Ψ : ℂ → ℂ) : (fun z => Complex.exp (Ψ z)) '' S = Inv.inv '' (E Ψ '' S) := by
  rw [image_image]; refine image_congr fun z _ => ?_
  rw [E, Complex.exp_neg, inv_inv]

theorem comp_disjoint {A U V : Set ℂ} (hU : IsComp A U) (hV : IsComp A V) (h : U ≠ V) : Disjoint U V := by
  obtain ⟨x, -, rfl⟩ := hU
  obtain ⟨y, -, rfl⟩ := hV
  exact disjoint_left.2 fun z hz hz' => h ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm)

/-! ### One lift -/

section Lift
variable {a : PlaneRay} {l : ℝ → ℂ} (h : N37_4Fin.Ln a) (hl : Continuous l) (hi : Function.Injective l) (he : ∀ t, Complex.exp (l t) = a.η t)
  {s₀ u₀ s₁ u₁ : ℝ} (c : Consecutive l s₀ u₀ s₁ u₁)
include h hl he c

theorem exists_cut {Ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} (ch : LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂) : ∃ v, Cut a l s₀ u₀ s₁ u₁ Ψ x₁ x₂ v := by
  have g := (gap_of_consecutive h hl he c).2
  rw [max_comm u₀, max_comm u₁] at g
  obtain ⟨v, hv⟩ := exists_between g.lt
  exact ⟨v, h, hl, he, c, ch, hv⟩

/-- **`exp ∘ Ψ` maps the strip onto a component of the slit plane.** -/
theorem exp_comp {Ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} (ch : LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂) :
    IsComp (S08G.slitPlane a) ((fun z => Complex.exp (Ψ z)) '' S) := by
  obtain ⟨v, C⟩ := exists_cut h hl he c ch
  rw [image_exp]; exact isComp_inv C.E_comp

/-- The image is the one of `S08D`. -/
theorem image_E {Ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} (ch : LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂) :
    E Ψ '' S = Complex.exp '' jordanIn (wallLoop l (u₀, s₀) (u₁, s₁)) := by
  obtain ⟨v, C⟩ := exists_cut h hl he c ch
  rw [← C.image_eq, image_image]
  refine image_congr fun z _ => ?_
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; rfl

include hi

/-- **The inverse of a chart at the two ends.** -/
theorem inv_ends {Ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} (ch : LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂) {G : ℂ → ℂ} {X : Set ℂ}
    (hG : ∀ w ∈ X, G w ∈ S ∧ Ψ (G w) = w) :
    Tendsto G (𝓝 (-l s₁) ⊓ 𝓟 X) endNeg ∧ Tendsto G (𝓝 (-l s₀) ⊓ 𝓟 X) endPos := by
  obtain ⟨v, C⟩ := exists_cut h hl he c ch
  have hu01 := C.ult
  have hx1 : l u₀ = l s₀ + 2 * π * Complex.I := c.first
  have hy1 : l u₁ = l s₁ + 2 * π * Complex.I := c.second
  have key : ∀ (s u : ℝ) (𝒰 : Ultrafilter ℂ), l u = l s + 2 * π * Complex.I → s ∉ Ioo s₀ s₁ → u ∉ Ioo u₀ u₁ →
      (𝒰 : Filter ℂ) ≤ 𝓝 (-l s) ⊓ 𝓟 X → (Tendsto G 𝒰 endNeg ∧ s = s₁) ∨ (Tendsto G 𝒰 endPos ∧ s = s₀) := by
    intro s u 𝒰 hsu hs hu hle
    have hin : X ∈ (𝒰 : Filter ℂ) := le_principal_iff.1 (hle.trans inf_le_right)
    have hid : Tendsto (fun w => Ψ (G w)) 𝒰 (𝓝 (-l s)) :=
      Tendsto.congr' (mem_of_superset hin fun w hw => (hG w hw).2.symm) (tendsto_id.mono_left (hle.trans inf_le_left))
    have hS : S ∈ Ultrafilter.map G 𝒰 := Ultrafilter.mem_map.2 (mem_of_superset hin fun w hw => (hG w hw).1)
    have hq : ∀ {F : Filter ℂ} {d : ℂ}, ((Ultrafilter.map G 𝒰 : Ultrafilter ℂ) : Filter ℂ) ≤ F → Tendsto Ψ F (𝓝 d) → -l s = d :=
      fun hF hd => tendsto_nhds_unique hid (hd.comp hF)
    rcases strip_ultra (Ultrafilter.map G 𝒰) hS with ⟨z, hz, h1⟩ | ⟨r, h1 | h1⟩ | h1 | h1
    · have e := hq h1 (ch.diff.continuousOn.continuousAt (isOpen_S.mem_nhds hz)).tendsto
      refine absurd ?_ (C.E_ne hz s)
      rw [E, ← e, neg_neg, he]
    · obtain ⟨t, ht, rfl⟩ := Runs.exists_eq ch.run₁ r
      exact absurd (hi (neg_injective (hq h1 (ch.low t ht))) ▸ ht) hs
    · obtain ⟨t, ht, rfl⟩ := Runs.exists_eq ch.run₂ r
      have e := hq h1 (ch.up t ht)
      have e2 : l u = l t := by rw [hsu]; linear_combination -e
      exact absurd (hi e2 ▸ ht) hu
    · exact Or.inl ⟨h1, hi (neg_injective (hq h1 ch.neg))⟩
    · exact Or.inr ⟨h1, hi (neg_injective (hq h1 ch.pos))⟩
  constructor
  · refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 hle => ?_
    rcases key s₁ u₁ 𝒰 hy1 (fun h => lt_irrefl _ h.2) (fun h => lt_irrefl _ h.2) hle with h1 | h1
    · exact h1.1
    · exact absurd h1.2 c.lt.ne'
  · refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 hle => ?_
    rcases key s₀ u₀ 𝒰 hx1 (fun h => lt_irrefl _ h.1) (fun h => lt_irrefl _ h.1) hle with h1 | h1
    · exact absurd h1.2 c.lt.ne
    · exact h1.1

/-- **Two charts of one lifted component differ by a translation.** -/
theorem translate {Ψ Ψ' : ℂ → ℂ} {x₁ x₂ x₁' x₂' : ℝ → ℝ} (ch : LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂)
    (ch' : LensChart l s₀ u₀ s₁ u₁ Ψ' x₁' x₂') : ∃ r : ℝ, ∀ z ∈ S, Ψ' z = Ψ (z + r) := by
  obtain ⟨v, C⟩ := exists_cut h hl he c ch
  obtain ⟨v', C'⟩ := exists_cut h hl he c ch'
  have inj : ∀ {Φ : ℂ → ℂ}, InjOn (fun z => Complex.exp (Φ z)) S → InjOn Φ S := fun hΦ z hz w hw e =>
    hΦ hz hw (congrArg Complex.exp e)
  have him : Ψ' '' S = Ψ '' S := by
    have e : (fun w : ℂ => -w + 2 * π * Complex.I) '' (Ψ' '' S) = (fun w : ℂ => -w + 2 * π * Complex.I) '' (Ψ '' S) := by
      rw [image_image, image_image]; exact C'.image_eq.trans C.image_eq.symm
    have hj : Function.Injective fun w : ℂ => -w + 2 * π * Complex.I := fun x y hxy => neg_injective (add_right_cancel hxy)
    exact hj.image_injective e
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, ∀ w ∈ Ψ '' S, G w ∈ S ∧ Ψ (G w) = w :=
    ⟨Function.invFunOn Ψ S, fun w hw => ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩⟩
  obtain ⟨g0, g1⟩ := inv_ends h hl hi he c ch hG
  exact S08G.translate_of_charts ch.diff (inj ch.inj).bijOn_image ch'.diff (him ▸ (inj ch'.inj).bijOn_image) hG g0 g1 ch'.neg ch'.pos

end Lift

/-! ### Two lifts -/

section Two
variable {a : PlaneRay} {l l' : ℝ → ℂ}

/-- Two lifts differ by a multiple of `2πi`. -/
theorem lift_diff (h : N37_4Fin.Ln a) (hl : Continuous l) (he : ∀ t, Complex.exp (l t) = a.η t)
    (hl' : Continuous l') (he' : ∀ t, Complex.exp (l' t) = a.η t) : ∃ n : ℤ, ∀ t, l' t = l t + n * (2 * π * Complex.I) := by
  obtain ⟨n, hn⟩ := lift_eq h hl he
  obtain ⟨m, hm⟩ := lift_eq h hl' he'
  refine ⟨m - n, fun t => ?_⟩
  rw [hn, hm]; simp only [IGBlueprint.deck, fullTurn]; push_cast; ring

variable {n : ℤ} (hn : ∀ t, l' t = l t + n * (2 * π * Complex.I)) {s₀ u₀ s₁ u₁ : ℝ}
include hn

theorem pairs_lift : contactPairs l' = contactPairs l := by
  ext x
  show l' x.1 = l' x.2 + 2 * π * Complex.I ↔ l x.1 = l x.2 + 2 * π * Complex.I
  rw [hn, hn]
  constructor <;> intro e <;> linear_combination e

theorem consecutive_lift (c : Consecutive l' s₀ u₀ s₁ u₁) : Consecutive l s₀ u₀ s₁ u₁ := by
  have e := pairs_lift hn
  exact ⟨e ▸ c.first, e ▸ c.second, c.lt, e ▸ c.none⟩

theorem lensChart_lift {Ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} (ch : LensChart l' s₀ u₀ s₁ u₁ Ψ x₁ x₂) :
    LensChart l s₀ u₀ s₁ u₁ (fun z => Ψ z + n * (2 * π * Complex.I)) x₁ x₂ := by
  have key : ∀ {F : Filter ℂ} {p q : ℂ}, Tendsto Ψ F (𝓝 p) → p + n * (2 * π * Complex.I) = q →
      Tendsto (fun z => Ψ z + n * (2 * π * Complex.I)) F (𝓝 q) := fun h e => e ▸ h.add_const _
  refine ⟨ch.diff.add_const _, ?_, ch.run₁, ch.run₂, fun s hs => key (ch.low s hs) ?_, fun u hu => key (ch.up u hu) ?_,
    key ch.neg ?_, key ch.pos ?_⟩
  · intro z hz w hw e
    refine ch.inj hz hw ?_
    simpa only [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one] using e
  all_goals rw [hn]; ring

end Two

/-- The pair of a contact is determined by its maximum. -/
theorem pair_of_max {a : PlaneRay} {l : ℝ → ℂ} (h : N37_4Fin.Ln a) (hl : Continuous l) (he : ∀ t, Complex.exp (l t) = a.η t)
    {x y : ℝ × ℝ} (hx : x ∈ contactPairs l) (hy : y ∈ contactPairs l) (e : max x.1 x.2 = max y.1 y.2) : x = y := by
  have h1 : x.1 = y.1 := le_antisymm (not_lt.1 fun h1 => ((max_lt_iff_lt h hl he hy hx).1 h1).ne' e)
    (not_lt.1 fun h1 => ((max_lt_iff_lt h hl he hx hy).1 h1).ne e)
  exact Prod.ext h1 (le_antisymm (not_lt.1 fun h2 => ((pair_order h hl he hy hx).2 h2).ne' h1)
    (not_lt.1 fun h2 => ((pair_order h hl he hx hy).2 h2).ne h1))

end MoT.S08E2
