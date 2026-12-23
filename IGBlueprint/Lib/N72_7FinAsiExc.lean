import IGBlueprint.Lib.N72_7FinAsiPoc

/-!
# Node 72.7, `AbkSid`: the excursions of a wall

`Wa α`: a simple path from `∞` (at the time `0`) to `0` (at the time `1`) in the closed half-plane, with positive contacts which decrease. `Ec α u₁ u₂`: an excursion of it.
`Ec.ew`: moved by its end point it is an `Ew`. `Ec.rest`: the rest of the wall is above its line. So the pocket `Ec.L` is free of the wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Asi

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N72_7Fin.Ccb (Lw lwl)
open IGBlueprint.Lib.N72_7Fin.Abo (real_up)

/-- A wall as a function. -/
structure Wa (α : ℝ → ℂ) : Prop where
  cont : ContinuousOn α (Ioc 0 1)
  inj : InjOn α (Ioc 0 1)
  im : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ (α t).im
  one : α 1 = 0
  far : ∀ M : ℝ, ∃ δ > 0, ∀ t ∈ Ioo 0 δ, M < ‖α t‖
  pos : ∀ t ∈ Ioo (0 : ℝ) 1, (α t).im = 0 → 0 < (α t).re
  ord : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, s < t → (α s).im = 0 → (α t).im = 0 → (α t).re < (α s).re

/-- An excursion of the wall. -/
structure Ec (α : ℝ → ℂ) (u₁ u₂ : ℝ) : Prop where
  wall : Wa α
  pos : 0 < u₁
  lt : u₁ < u₂
  le : u₂ ≤ 1
  im₁ : (α u₁).im = 0
  im₂ : (α u₂).im = 0
  up : ∀ t ∈ Ioo u₁ u₂, 0 < (α t).im

/-- **Around a time in the open half-plane there is an excursion.** -/
theorem exists_ec {α : ℝ → ℂ} (W : Wa α) {l u : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) (h0 : (α l).im = 0) (hu : u ∈ Icc l 1) (hi : 0 < (α u).im) :
    ∃ u₁ u₂, Ec α u₁ u₂ ∧ l ≤ u₁ ∧ u ∈ Ioo u₁ u₂ := by
  have hsub : ∀ {a b : ℝ}, l ≤ a → b ≤ 1 → Icc a b ⊆ Ioc (0 : ℝ) 1 := fun ha hb t ht => ⟨hl.1.trans_le (ha.trans ht.1), ht.2.trans hb⟩
  have cp : ∀ {a b : ℝ}, l ≤ a → b ≤ 1 → IsCompact {t ∈ Icc a b | (α t).im = 0} := fun {a b} ha hb => by
    have h1 : ContinuousOn (fun t => (α t).im) (Icc a b) := Complex.continuous_im.comp_continuousOn (W.cont.mono (hsub ha hb))
    exact isCompact_Icc.of_isClosed_subset (h1.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))) fun t ht => ht.1
  obtain ⟨u₁, ⟨a1, a2⟩, a3⟩ := (cp (a := l) (b := u) le_rfl hu.2).exists_isGreatest ⟨l, ⟨le_rfl, hu.1⟩, h0⟩
  obtain ⟨u₂, ⟨b1, b2⟩, b3⟩ := (cp (a := u) (b := 1) hu.1 le_rfl).exists_isLeast ⟨1, ⟨hu.2, le_rfl⟩, by rw [W.one]; simp⟩
  have h1 : u₁ < u := lt_of_le_of_ne a1.2 fun e => by rw [e] at a2; exact hi.ne' a2
  have h2 : u < u₂ := lt_of_le_of_ne b1.1 fun e => by rw [← e] at b2; exact hi.ne' b2
  refine ⟨u₁, u₂, ⟨W, hl.1.trans_le a1.1, h1.trans h2, b1.2, a2, b2, fun t ht => ?_⟩, a1.1, h1, h2⟩
  refine lt_of_le_of_ne (W.im t ⟨hl.1.trans (a1.1.trans_lt ht.1), ht.2.le.trans b1.2⟩) fun e => ?_
  rcases le_total t u with h3 | h3
  · exact ht.1.not_ge (a3 ⟨⟨a1.1.trans ht.1.le, h3⟩, e.symm⟩)
  · exact ht.2.not_ge (b3 ⟨⟨h3, ht.2.le.trans b1.2⟩, e.symm⟩)

namespace Ec

/-- The excursion moved to `0`. -/
def B (α : ℝ → ℂ) (u₁ u₂ t : ℝ) : ℂ := α (u₁ + (u₂ - u₁) * t) - (α u₂).re

variable {α : ℝ → ℂ} {u₁ u₂ : ℝ} (E : Ec α u₁ u₂)
include E

theorem mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : u₁ + (u₂ - u₁) * t ∈ Icc u₁ u₂ := by
  have h := E.lt
  constructor <;> nlinarith [ht.1, ht.2]

theorem sub : Icc u₁ u₂ ⊆ Ioc (0 : ℝ) 1 := fun _ ht => ⟨E.pos.trans_le ht.1, ht.2.trans E.le⟩

theorem inv {t : ℝ} (ht : t ∈ Icc u₁ u₂) : (t - u₁) / (u₂ - u₁) ∈ Icc (0 : ℝ) 1 ∧ B α u₁ u₂ ((t - u₁) / (u₂ - u₁)) = α t - (α u₂).re := by
  have h : 0 < u₂ - u₁ := sub_pos.2 E.lt
  refine ⟨⟨div_nonneg (by linarith [ht.1]) h.le, (div_le_one h).2 (by linarith [ht.2])⟩, ?_⟩
  unfold B
  rw [mul_div_cancel₀ _ h.ne', add_sub_cancel]

theorem re₁ : α u₁ = ((α u₁).re : ℂ) := Complex.ext rfl (by simp [E.im₁])
theorem re₂ : α u₂ = ((α u₂).re : ℂ) := Complex.ext rfl (by simp [E.im₂])

theorem u₁_mem : u₁ ∈ Ioo (0 : ℝ) 1 := ⟨E.pos, E.lt.trans_le E.le⟩

theorem end_le : 0 ≤ (α u₂).re := by
  rcases E.le.eq_or_lt with h | h
  · rw [h, E.wall.one]; simp
  · exact (E.wall.pos u₂ ⟨E.pos.trans E.lt, h⟩ E.im₂).le

theorem ends : (α u₂).re < (α u₁).re := by
  rcases E.le.eq_or_lt with h | h
  · rw [h, E.wall.one]; exact E.wall.pos u₁ E.u₁_mem E.im₁
  · exact E.wall.ord u₁ E.u₁_mem u₂ ⟨E.pos.trans E.lt, h⟩ E.lt E.im₁ E.im₂

/-- **The excursion as an arc.** -/
theorem ew : Ew (B α u₁ u₂) ((α u₁).re - (α u₂).re) := by
  have h : 0 < u₂ - u₁ := sub_pos.2 E.lt
  refine ⟨⟨?_, fun t ht t' ht' e => ?_, sub_pos.2 E.ends, ?_, ?_, fun t ht => ?_⟩, fun t ht => ?_⟩
  · exact (E.wall.cont.comp (by fun_prop) fun t ht => E.sub (E.mem ht)).sub continuousOn_const
  · have h1 := E.wall.inj (E.sub (E.mem ht)) (E.sub (E.mem ht')) (sub_left_injective e)
    exact mul_left_cancel₀ h.ne' (add_left_cancel h1)
  · unfold B; rw [mul_zero, add_zero, E.re₁]; push_cast; simp
  · unfold B; rw [mul_one, add_sub_cancel]; nth_rewrite 1 [E.re₂]; exact sub_self _
  · unfold B; rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact E.wall.im _ (E.sub (E.mem ht))
  · unfold B; rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact E.up _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

/-- The part below the line of the excursion. -/
def Dn (α : ℝ → ℂ) (u₁ u₂ : ℝ) : Set ℂ := {z | z - (α u₂).re ∈ downSet (lwl (B α u₁ u₂) ((α u₁).re - (α u₂).re))}

/-- The pocket of the excursion. -/
def L (α : ℝ → ℂ) (u₁ u₂ : ℝ) : Set ℂ := Dn α u₁ u₂ ∩ QuantumZipper.H

theorem dn_open : IsOpen (Dn α u₁ u₂) := E.ew.line.sides.2.1.preimage (continuous_id.sub continuous_const)

omit E in
theorem mem_L {z : ℂ} : z ∈ L α u₁ u₂ ↔ z - (α u₂).re ∈ Pk (B α u₁ u₂) ((α u₁).re - (α u₂).re) := by
  unfold L Pk
  refine and_congr Iff.rfl ?_
  show 0 < z.im ↔ 0 < (z - (α u₂).re).im
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero]

omit E in
theorem L_eq : L α u₁ u₂ = (fun z : ℂ => z + (α u₂).re) '' Pk (B α u₁ u₂) ((α u₁).re - (α u₂).re) := by
  ext z
  rw [mem_L]
  exact ⟨fun h => ⟨_, h, sub_add_cancel _ _⟩, by rintro ⟨w, hw, rfl⟩; rwa [add_sub_cancel_right]⟩

theorem L_conn : IsPreconnected (L α u₁ u₂) := by
  rw [L_eq]; exact E.ew.conn.image _ (by fun_prop)

omit E in
theorem mem_cl {z : ℂ} : z ∈ closure (L α u₁ u₂) ↔ z - (α u₂).re ∈ closure (Pk (B α u₁ u₂) ((α u₁).re - (α u₂).re)) := by
  have h1 := (Homeomorph.addRight ((α u₂).re : ℂ)).image_closure (Pk (B α u₁ u₂) ((α u₁).re - (α u₂).re))
  rw [show L α u₁ u₂ = (Homeomorph.addRight ((α u₂).re : ℂ)) '' Pk (B α u₁ u₂) ((α u₁).re - (α u₂).re) from L_eq, ← h1]
  exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun h => ⟨_, h, by simp⟩⟩

theorem arc_cl {t : ℝ} (ht : t ∈ Ioo u₁ u₂) : α t ∈ closure (L α u₁ u₂) := by
  have h : 0 < u₂ - u₁ := sub_pos.2 E.lt
  rw [mem_cl, ← (E.inv ⟨ht.1.le, ht.2.le⟩).2]
  exact E.ew.arc_cl ⟨div_pos (by linarith [ht.1]) h, (div_lt_one h).2 (by linarith [ht.2])⟩

theorem dn_real {x : ℝ} : (x : ℂ) ∈ Dn α u₁ u₂ ↔ x ∈ Ioo (α u₂).re (α u₁).re := by
  show (x : ℂ) - (α u₂).re ∈ downSet (lwl (B α u₁ u₂) ((α u₁).re - (α u₂).re)) ↔ _
  rw [← Complex.ofReal_sub, E.ew.real_dn]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem seg_cl {x : ℝ} (hx : x ∈ Ioo (α u₂).re (α u₁).re) : (x : ℂ) ∈ closure (L α u₁ u₂) := half_cl E.dn_open (E.dn_real.2 hx)

theorem real_cl {x : ℝ} (h : (x : ℂ) ∈ closure (L α u₁ u₂)) : x ≤ (α u₁).re := by
  rw [mem_cl, ← Complex.ofReal_sub] at h
  linarith [(E.ew.real_cl h).2]

theorem small {ρ : ℝ} (hρ : ∀ t ∈ Icc u₁ u₂, ‖α t‖ < ρ) {z : ℂ} (hz : z ∈ L α u₁ u₂) : ‖z‖ < ρ := by
  have h1 := E.ew.out (p := -(α u₂).re) (ρ := ρ) (fun t ht => by
    unfold B; push_cast; rw [sub_neg_eq_add, sub_add_cancel]; exact hρ _ (E.mem ht)) (mem_L.1 hz)
  push_cast at h1
  rwa [sub_neg_eq_add, sub_add_cancel] at h1

/-- A connected set of the closed half-plane which avoids the excursion is above, if one of its points is above. -/
theorem above {S : Set ℂ} (hS : IsPreconnected S) (h : ∀ z ∈ S, 0 ≤ z.im ∧ ∀ t ∈ Icc u₁ u₂, α t ≠ z) :
    (∀ z ∈ S, z ∉ closure (Dn α u₁ u₂)) ∨ S ⊆ Dn α u₁ u₂ := by
  have h1 := E.ew.side (S := (fun z : ℂ => z - (α u₂).re) '' S) (hS.image _ (by fun_prop)) (by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨by rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact (h z hz).1, fun t ht e => ?_⟩
    exact (h z hz).2 _ (E.mem ht) (sub_left_injective e))
  rcases h1 with h1 | h1
  · left
    intro z hz hc
    have h2 : z - (α u₂).re ∈ closure (downSet (lwl (B α u₁ u₂) ((α u₁).re - (α u₂).re))) :=
      map_mem_closure (f := fun z : ℂ => z - (α u₂).re) (by fun_prop) hc fun w hw => hw
    exact E.ew.not_up h2 (h1 ⟨z, hz, rfl⟩)
  · exact Or.inr fun z hz => h1 ⟨z, hz, rfl⟩

/-- **The rest of the wall is above.** -/
theorem rest {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (hn : t ∉ Icc u₁ u₂) : α t ∉ closure (Dn α u₁ u₂) := by
  have W := E.wall
  have key : ∀ J : Set ℝ, IsPreconnected J → J ⊆ Ioc 0 1 → Disjoint J (Icc u₁ u₂) → (∃ s ∈ J, α s ∉ Dn α u₁ u₂) → ∀ s ∈ J, α s ∉ closure (Dn α u₁ u₂) :=
      fun J c1 c2 c3 ⟨s₀, c4, c5⟩ s hs => by
    rcases E.above (c1.image α (W.cont.mono c2)) (by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨W.im s (c2 hs), fun t ht e => disjoint_left.1 c3 hs (W.inj (E.sub ht) (c2 hs) e ▸ ht)⟩) with h | h
    · exact h _ ⟨s, hs, rfl⟩
    · exact absurd (h ⟨s₀, c4, rfl⟩) c5
  rcases lt_or_ge t u₁ with h1 | h1
  · refine key (Ioo 0 u₁) isPreconnected_Ioo (fun s hs => ⟨hs.1, hs.2.le.trans E.u₁_mem.2.le⟩) (disjoint_left.2 fun s hs hs' => hs.2.not_ge hs'.1) ?_ t ⟨ht.1, h1⟩
    obtain ⟨R, hR⟩ := far_up E.ew.toLw
    obtain ⟨δ, hδ, h2⟩ := W.far (R + |(α u₂).re|)
    have hm : 0 < min δ u₁ / 2 := half_pos (lt_min hδ E.pos)
    have hs : min δ u₁ / 2 ∈ Ioo 0 u₁ := ⟨hm, by linarith [min_le_right δ u₁]⟩
    refine ⟨_, hs, fun h3 => disjoint_left.1 E.ew.line.sides.2.2.1 (hR _ ?_ ?_) h3⟩
    · rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact W.im _ ⟨hs.1, hs.2.le.trans E.u₁_mem.2.le⟩
    · have h4 := h2 _ ⟨hm, by linarith [min_le_left δ u₁]⟩
      have h5 := norm_sub_norm_le (α (min δ u₁ / 2)) ((α u₂).re : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h5
      linarith
  · have h2 : u₂ < t := not_le.1 fun h => hn ⟨h1, h⟩
    refine key (Ioc u₂ 1) isPreconnected_Ioc (fun s hs => ⟨E.pos.trans (E.lt.trans hs.1), hs.2⟩) (disjoint_left.2 fun s hs hs' => hs.1.not_ge hs'.2) ?_ t ⟨h2, ht.2⟩
    refine ⟨1, ⟨h2.trans_le ht.2, le_rfl⟩, fun h3 => ?_⟩
    rw [W.one, ← Complex.ofReal_zero, E.dn_real] at h3
    exact h3.1.not_ge E.end_le

/-- The excursion itself is not below. -/
theorem off {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : α t ∉ Dn α u₁ u₂ := fun h => by
  by_cases h1 : t ∈ Icc u₁ u₂
  · refine E.ew.off_dn h ?_
    obtain ⟨h2, h3⟩ := E.inv h1
    rw [← h3]; exact E.ew.wall_mem h2
  · exact E.rest ht h1 (subset_closure h)

end Ec

end IGBlueprint.Lib.N72_7Fin.Asi
