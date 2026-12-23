import IGBlueprint.Lib.N62_5FinCmp
import IGBlueprint.Lib.N62_5FinDefs

/-!
# Node 62.5: the tour of the slit

`Tour z γ c D l r p κ`: between the corners `l < r` the chart runs along the ray: the clock `κ` decreases on `(l, p)` and increases on
`(p, r)`. `exists_tour`: there is such a point `p`, and near every point of an open bank the chart is read on one bank of the past.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N62_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N62_2Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N27_1Fin (Reads Lb Rb Times)
open IGBlueprint.Lib.N43_3Fin.Rst (Frm)
open IGBlueprint.Lib.N59_2Fin (hf)

variable {z : ℂ} {γ : Ray} {c : Curve} {x l r p : ℝ} {D : Set ℝ} {s₁ : ℝ} {κ : ℝ → ℝ}

/-- The clock of the chart between the corners. -/
structure Tour (z : ℂ) (γ : Ray) (c : Curve) (D : Set ℝ) (l r p : ℝ) (κ : ℝ → ℝ) : Prop where
  mem : p ∈ Ioo l r
  val : ∀ t ∈ Ioo l r, t ≠ p → κ t ∈ D ∧ hf c t = N43_1Fin.pos hWin z γ (κ t)
  mono : StrictMonoOn κ (Ioo p r)
  anti : StrictAntiOn κ (Ioo l p)

/-- Two late frames have the same point over the first access. -/
theorem late_unique (hD : Dom z γ D s₁) {e e' : PlaneRay} {q q' a b a' b' p' : ℝ} {Z Z' κ' : ℝ → ℝ} {F : ℂ → ℂ}
    (h : Late F z γ D e q a b p Z κ) (h' : Late F z γ D e' q' a' b' p' Z' κ') (hp : p ∈ Ioo a' b') : p' = p := by
  have heq : ∀ t ∈ Ioo a b, t ∈ Ioo a' b' → t ≠ p → t ≠ p' → κ t = κ' t := fun t h1 h2 h3 h4 => by
    obtain ⟨m1, m2⟩ := h.val t h1 h3
    obtain ⟨n1, n2⟩ := h'.val t h2 h4
    exact hD.inj m1 n1 (m2.symm.trans n2)
  rcases lt_trichotomy p' p with hlt | heq' | hlt
  · exfalso
    obtain ⟨u, hu1, hu2⟩ := exists_between (show max p' a < p from max_lt hlt h.mem.1)
    obtain ⟨v, hv1, hv2⟩ := exists_between hu2
    have a1 : p' < u := (le_max_left _ _).trans_lt hu1
    have a2 : a < u := (le_max_right _ _).trans_lt hu1
    have b1 := h.anti ⟨a2, hu2⟩ ⟨a2.trans hv1, hv2⟩ hv1
    have b2 := h'.mono ⟨a1, hu2.trans hp.2⟩ ⟨a1.trans hv1, hv2.trans hp.2⟩ hv1
    rw [heq u ⟨a2, hu2.trans h.mem.2⟩ ⟨h'.mem.1.trans a1, hu2.trans hp.2⟩ hu2.ne a1.ne',
      heq v ⟨a2.trans hv1, hv2.trans h.mem.2⟩ ⟨h'.mem.1.trans (a1.trans hv1), hv2.trans hp.2⟩ hv2.ne (a1.trans hv1).ne'] at b1
    exact lt_asymm b1 b2
  · exact heq'
  · exfalso
    obtain ⟨v, hv1, hv2⟩ := exists_between (show p < min p' b from lt_min hlt h.mem.2)
    obtain ⟨u, hu1, hu2⟩ := exists_between hv1
    have a1 : v < p' := hv2.trans_le (min_le_left _ _)
    have a2 : v < b := hv2.trans_le (min_le_right _ _)
    have b1 := h.mono ⟨hu1, hu2.trans a2⟩ ⟨hv1, a2⟩ hu2
    have b2 := h'.anti ⟨hp.1.trans hu1, hu2.trans a1⟩ ⟨hp.1.trans hv1, a1⟩ hu2
    rw [heq u ⟨h.mem.1.trans hu1, hu2.trans a2⟩ ⟨hp.1.trans hu1, (hu2.trans a1).trans h'.mem.2⟩ hu1.ne' (hu2.trans a1).ne,
      heq v ⟨h.mem.1.trans hv1, a2⟩ ⟨hp.1.trans hv1, a1.trans h'.mem.2⟩ hv1.ne' a1.ne] at b1
    exact lt_asymm b1 b2

/-- **The tour.** -/
theorem exists_tour (h : Hyd z γ c x l r) (hpl : Pl z γ) (hD : Dom z γ D s₁) : ∃ p κ, Tour z γ c D l r p κ ∧ Banked z γ c l r p := by
  classical
  have hr := h.lnd
  -- a late rational time for a compact set
  have hpick : ∀ {t₁ t₂ : ℝ}, l < t₁ → t₂ < r → ∃ q : ℚ, (q : ℝ) ∈ Alive (around hWin z) γ ∧ s₁ < q ∧
      ∀ t ∈ Icc t₁ t₂, hf c t ∉ Fut z γ x q := fun h1 h2 => by
    obtain ⟨s₀, hs₀, h3⟩ := exists_late h h1 h2
    obtain ⟨q, hq, h4, h5⟩ := hr.exists_rat hs₀ hD.live
    exact ⟨q, hq, h5, h3 q h4⟩
  obtain ⟨m, hm⟩ := exists_between h.lt
  obtain ⟨q₀, hq₀, h1, h2⟩ := hpick hm.1 hm.2
  obtain ⟨e₀, he₀, hR₀⟩ := hpl q₀ hq₀
  obtain ⟨a₀, b₀, h3, h4, h5, h6, h7, h8, h9⟩ := exists_comp h hpl hD hq₀ h1 hm.1 le_rfl hm.2 h2
  obtain ⟨p, gL₀, ζ₀, Z₀, κ₀, -, hL₀⟩ := frame_at h hpl hD h1 he₀ hR₀ (h4.trans h5) h7 h8 h9
  have hp : p ∈ Ioo l r := ⟨h3.trans_lt hL₀.mem.1, hL₀.mem.2.trans_le h6⟩
  have key : ∀ t₁ t₂, l < t₁ → t₁ ≤ p → p ≤ t₂ → t₂ < r → ∃ q : ℚ, (q : ℝ) ∈ Alive (around hWin z) γ ∧ ∀ e, Fine e → Reads hWin z γ e q →
      ∃ a b gL ζ Z κ', l ≤ a ∧ a < t₁ ∧ t₂ < b ∧ b ≤ r ∧ Frm (hf c) z e q a b gL ζ Z ∧ Late (hf c) z γ D e q a b p Z κ' := by
    intro t₁ t₂ k1 k2 k3 k4
    obtain ⟨q, hq, k5, k6⟩ := hpick k1 k4
    refine ⟨q, hq, fun e he hR => ?_⟩
    obtain ⟨a, b, l1, l2, l3, l4, l5, l6, l7⟩ := exists_comp h hpl hD hq k5 k1 (k2.trans k3) k4 k6
    obtain ⟨p', gL, ζ, Z, κ', hf1, hL⟩ := frame_at h hpl hD k5 he hR (l2.trans_le ((k2.trans k3).trans l3.le)) l5 l6 l7
    have e1 := late_unique hD hL₀ hL ⟨l2.trans_le k2, k3.trans_lt l3⟩
    subst e1
    exact ⟨a, b, gL, ζ, Z, κ', l1, l2, l3, l4, hf1, hL⟩
  let κ : ℝ → ℝ := fun t => if h : ∃ s ∈ D, hf c t = N43_1Fin.pos hWin z γ s then h.choose else 0
  have hκ : ∀ {t s : ℝ}, s ∈ D → hf c t = N43_1Fin.pos hWin z γ s → κ t = s := fun {t s} hs he => by
    have h10 : ∃ s ∈ D, hf c t = N43_1Fin.pos hWin z γ s := ⟨s, hs, he⟩
    have h11 : κ t = h10.choose := dite_eq_left h10
    rw [h11]
    exact hD.inj h10.choose_spec.1 hs (h10.choose_spec.2.symm.trans he)
  -- two points on one side
  have hget : ∀ t₁ t₂, l < t₁ → t₁ ≤ p → p ≤ t₂ → t₂ < r → ∃ (e : PlaneRay) (q a b : ℝ) (Z κ' : ℝ → ℝ), a < t₁ ∧ t₂ < b ∧
      Late (hf c) z γ D e q a b p Z κ' ∧ ∀ t ∈ Ioo a b, t ≠ p → κ t = κ' t := fun t₁ t₂ k1 k2 k3 k4 => by
    obtain ⟨q, hq, k5⟩ := key t₁ t₂ k1 k2 k3 k4
    obtain ⟨e, he, hR⟩ := hpl q hq
    obtain ⟨a, b, gL, ζ, Z, κ', -, l2, l3, -, -, hL⟩ := k5 e he hR
    exact ⟨e, q, a, b, Z, κ', l2, l3, hL, fun t ht hne => hκ (hL.val t ht hne).1 (hL.val t ht hne).2⟩
  refine ⟨p, κ, ⟨hp, fun t ht hne => ?_, fun t ht t' ht' htt => ?_, fun t ht t' ht' htt => ?_⟩, fun s t ht => ?_⟩
  · obtain ⟨e, q, a, b, Z, κ', k1, k2, hL, k3⟩ := hget (min t p) (max t p) (lt_min ht.1 hp.1) (min_le_right _ _) (le_max_right _ _) (max_lt ht.2 hp.2)
    have h10 : t ∈ Ioo a b := ⟨k1.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt k2⟩
    rw [k3 t h10 hne]; exact hL.val t h10 hne
  · obtain ⟨e, q, a, b, Z, κ', k1, k2, hL, k3⟩ := hget p t' hp.1 le_rfl ht'.1.le ht'.2
    rw [k3 t ⟨k1.trans ht.1, htt.trans k2⟩ ht.1.ne', k3 t' ⟨k1.trans ht'.1, k2⟩ ht'.1.ne']
    exact hL.mono ⟨ht.1, htt.trans k2⟩ ⟨ht'.1, k2⟩ htt
  · obtain ⟨e, q, a, b, Z, κ', k1, k2, hL, k3⟩ := hget t p ht.1 ht.2.le le_rfl hp.2
    rw [k3 t ⟨k1, ht.2.trans k2⟩ ht.2.ne, k3 t' ⟨k1.trans htt, ht'.2.trans k2⟩ ht'.2.ne]
    exact hL.anti ⟨k1, ht.2⟩ ⟨k1.trans htt, ht'.2⟩ htt
  · -- the banks
    cases s
    · have ht' : t ∈ Ioo l p := ht
      obtain ⟨q, hq, k5⟩ := key t p ht'.1 ht'.2.le le_rfl hp.2
      refine ⟨q, hq, fun e he hR => ?_⟩
      obtain ⟨a, b, gL, ζ, Z, κ', l1, l2, l3, -, hf1, hL⟩ := k5 e he hR
      refine ⟨a, p, _, _, _, ⟨l2, ht'.2⟩, Ioo_subset_Ioo l1 le_rfl,
        (hf1.shift 1).sub (Ioo_subset_Ioo le_rfl l3.le), fun u hu => ?_⟩
      show Z u + 2 * π * ((1 : ℤ) : ℝ) ∈ Rb e q
      have := hL.right u hu
      rwa [Int.cast_one, mul_one]
    · have ht' : t ∈ Ioo p r := ht
      obtain ⟨q, hq, k5⟩ := key p t hp.1 le_rfl ht'.1.le ht'.2
      refine ⟨q, hq, fun e he hR => ?_⟩
      obtain ⟨a, b, gL, ζ, Z, κ', -, l2, l3, l4, hf1, hL⟩ := k5 e he hR
      exact ⟨p, b, gL, ζ, Z, ⟨ht'.1, l3⟩, Ioo_subset_Ioo le_rfl l4, hf1.sub (Ioo_subset_Ioo l2.le le_rfl), fun u hu => hL.left u hu⟩

end IGBlueprint.Lib.N62_5Fin
