import IGBlueprint.Lib.N14_1FinTrcChnArcBnk

/-!
# Two cuts across a slit

`Bas`: a slit `S` which is off two disjoint crosscuts `κ i` around `0` up to the time `u₁` and inside the half plane from then on; its tip is joined
with `∞` off the cuts. The two sides are symmetric: `ori s j` turns the cut so that it begins on the ray of the side `j`.
`Bas.cut`: the part of `κ i` from the ray of the side `j` to its first point on the slit, read in the chart of the slit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not)

local notation "I" => unitInterval

/-- The path `κ` from the side `s`, turned so that it begins on the side `j`. -/
def ori {α : Type} (s j : Side) (κ : ℝ → α) : ℝ → α := if j = s then κ else fun t => κ (1 - t)

/-- Its beginning. -/
def orb (s j : Side) (y₁ y₀ : ℝ) : ℝ := if j = s then y₁ else y₀

theorem ori_self {α : Type} (s : Side) (κ : ℝ → α) : ori s s κ = κ := ite_eq_left rfl

theorem ori_opp {α : Type} (s : Side) (κ : ℝ → α) : ori s s.opp κ = fun t => κ (1 - t) := ite_eq_right (by cases s <;> simp [Side.opp])

theorem side_or (s j : Side) : j = s ∨ j = s.opp := by cases s <;> cases j <;> simp [Side.opp]

theorem ori_mem {α : Type} (s j : Side) (κ : ℝ → α) {t : ℝ} (ht : t ∈ I) : ∃ t' ∈ I, ori s j κ t = κ t' ∧ t' = (if j = s then t else 1 - t) := by
  rcases side_or s j with rfl | rfl
  · exact ⟨t, ht, by rw [ori_self], by simp⟩
  · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [ori_opp], by rw [ite_eq_right (by cases s <;> simp [Side.opp])]⟩

theorem ori_map {α β : Type} (s j : Side) (κ : ℝ → α) (f : α → β) (t : ℝ) : f (ori s j κ t) = ori s j (fun t => f (κ t)) t := by
  unfold ori; split_ifs <;> rfl

structure Bas (s : Side) (Z : SphereMap) (S : ℝ → Sph) (κ : Bool → ℝ → ℂ) (y₁ y₀ : Bool → ℝ) (u₁ : ℝ) : Prop where
  slt : Slt Z S
  cx : ∀ i, Cx (κ i) (y₁ i) (y₀ i)
  end₁ : ∀ i, y₁ i ∈ s.ray
  end₀ : ∀ i, y₀ i ∈ s.opp.ray
  dis : ∀ i, Disjoint (κ i '' I) (κ (!i) '' I)
  mem : u₁ ∈ I
  pre : ∀ u ∈ Icc 0 u₁, ∀ i, ∀ t ∈ I, S u ≠ pt (κ i t)
  mid : ∀ u ∈ Icc u₁ 1, S u ∈ half
  way : ∃ Q : Set Sph, IsPreconnected Q ∧ Q ⊆ closure half ∧ pt 0 ∈ Q ∧ pole ∈ Q ∧ ∀ p ∈ Q, ∀ i, ∀ t ∈ I, Z p ≠ pt (κ i t)

namespace Bas
variable {s : Side} {Z : SphereMap} {S : ℝ → Sph} {κ : Bool → ℝ → ℂ} {y₁ y₀ : Bool → ℝ} {u₁ : ℝ}

theorem i0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
theorem i1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩

theorem orc (h : Bas s Z S κ y₁ y₀ u₁) (i : Bool) (j : Side) : Cx (ori s j (κ i)) (orb s j (y₁ i) (y₀ i)) (orb s j.opp (y₁ i) (y₀ i)) ∧
    orb s j (y₁ i) (y₀ i) ∈ j.ray ∧ orb s j.opp (y₁ i) (y₀ i) ∈ j.opp.ray := by
  have e : s.opp ≠ s := by cases s <;> simp [Side.opp]
  have e' : s.opp.opp = s := by cases s <;> rfl
  rcases side_or s j with rfl | rfl
  · rw [ori_self]; unfold orb; rw [ite_eq_left rfl, ite_eq_right e]; exact ⟨h.cx i, h.end₁ i, h.end₀ i⟩
  · rw [ori_opp]; unfold orb; rw [e', ite_eq_left rfl, ite_eq_right e]; exact ⟨(h.cx i).rev, h.end₀ i, h.end₁ i⟩

/-- The real points of the slit are between the ends of each cut. -/
theorem free (h : Bas s Z S κ y₁ y₀ u₁) (i : Bool) (j : Side) {y : ℝ} (hy : y ∈ j.ray) (hle : |orb s j (y₁ i) (y₀ i)| ≤ |y|) : realPt y ∉ S '' I := by
  rintro ⟨u, hu, e⟩
  rcases le_total u u₁ with h1 | h1
  swap
  · exact real_not y (e ▸ h.mid u ⟨h1, hu.2⟩)
  obtain ⟨hc, hb, hb'⟩ := h.orc i j
  have hsub : Icc 0 u₁ ⊆ I := Icc_subset_Icc_right h.mem.2
  have h2 := (sep_real hc (opp_zero hb hb') (K := S '' Icc 0 u₁) (isPreconnected_Icc.image _ (h.slt.scont.mono hsub))
    (by rintro _ ⟨v, hv, rfl⟩; exact (h.slt.sub v (hsub hv)).1) (by
      rintro _ ⟨v, hv, rfl⟩ ⟨_, ⟨t, ht, rfl⟩, e1⟩
      obtain ⟨t', ht', e2, -⟩ := ori_mem s j (κ i) ht
      rw [e2] at e1
      exact h.pre v hv i t' ht' e1.symm) ⟨0, ⟨le_rfl, h.mem.1⟩, by rw [h.slt.s0, ray_zero]⟩).2 y ⟨u, ⟨hu.1, h1⟩, e⟩
  have h3 : min (orb s j (y₁ i) (y₀ i)) (orb s j.opp (y₁ i) (y₀ i)) < y ∧ y < max (orb s j (y₁ i) (y₀ i)) (orb s j.opp (y₁ i) (y₀ i)) := h2
  rw [abs_ray hb, abs_ray hy] at hle
  cases j <;> simp only [Side.ray, Side.sign, Side.opp, mem_ofPred_eq] at hb hb' hy hle h3
  · rw [min_eq_left (by linarith)] at h3; linarith [h3.1]
  · rw [max_eq_left (by linarith)] at h3; linarith [h3.2]

/-- The slit meets both cuts. -/
theorem hits (h : Bas s Z S κ y₁ y₀ u₁) (i : Bool) (j : Side) : ∃ t ∈ I, pt (ori s j (κ i) t) ∈ S '' I := by
  by_contra hn
  push Not at hn
  obtain ⟨hc, hb, hb'⟩ := h.orc i j
  obtain ⟨Q, q1, q2, q3, q4, q5⟩ := h.way
  have hK : IsPreconnected (S '' I ∪ Z '' Q) :=
    (isPreconnected_Icc.image _ h.slt.scont).union (S 1) ⟨1, i1, rfl⟩ ⟨_, q3, h.slt.tip⟩ (q1.image _ (h.slt.zp.cont.mono q2))
  refine (sep_real hc (opp_zero hb hb') hK ?_ ?_ (.inl ⟨0, i0, by rw [h.slt.s0, ray_zero]⟩)).1 (.inr ⟨_, q4, h.slt.inf⟩)
  · rintro _ (⟨u, hu, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact (h.slt.sub u hu).1
    · exact h.slt.zp.maps (q2 hp)
  · rintro _ (⟨u, hu, rfl⟩ | ⟨p, hp, rfl⟩) ⟨_, ⟨t, ht, rfl⟩, e⟩
    · exact hn t ht ⟨u, hu, e.symm⟩
    · obtain ⟨t', ht', e2, -⟩ := ori_mem s j (κ i) ht
      rw [e2] at e
      exact q5 p hp i t' ht' e.symm

/-- The first point of the cut on the slit. -/
theorem exists_first (h : Bas s Z S κ y₁ y₀ u₁) (i : Bool) (j : Side) : ∃ τ, IsLeast {t ∈ I | pt (ori s j (κ i) t) ∈ S '' I} τ := by
  have hc : IsCompact {t ∈ I | pt (ori s j (κ i) t) ∈ S '' I} := by
    refine isCompact_Icc.of_isClosed_subset ?_ (fun t ht => ht.1)
    exact (OnePoint.continuous_coe.comp_continuousOn (h.orc i j).1.cont).preimage_isClosed_of_isClosed isClosed_Icc h.slt.closedS
  obtain ⟨t, ht, ht'⟩ := h.hits i j
  exact hc.exists_isLeast ⟨t, ht, ht'⟩

theorem first_in (h : Bas s Z S κ y₁ y₀ u₁) {i : Bool} {j : Side} {τ : ℝ} (hτ : IsLeast {t ∈ I | pt (ori s j (κ i) t) ∈ S '' I} τ) : τ ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hc, hb, hb'⟩ := h.orc i j
  refine ⟨lt_of_le_of_ne hτ.1.1.1 fun e => ?_, lt_of_le_of_ne hτ.1.1.2 fun e => ?_⟩
  · have h1 := hτ.1.2; rw [← e, hc.zero] at h1; exact h.free i j hb le_rfl h1
  · have h1 := hτ.1.2; rw [e, hc.one] at h1; exact h.free i j.opp hb' le_rfl h1

/-- **The cut in the chart of the slit.** -/
theorem cut (h : Bas s Z S κ y₁ y₀ u₁) {i : Bool} {j : Side} {τ : ℝ} (hτ : IsLeast {t ∈ I | pt (ori s j (κ i) t) ∈ S '' I} τ) :
    ∃ (κ' : ℝ → ℂ) (b c : ℝ), Sct j κ' b c ∧ (∀ t ∈ I, Z (pt (κ' t)) = pt (ori s j (κ i) (τ * t))) ∧
      Z (realPt b) = realPt (orb s j (y₁ i) (y₀ i)) := by
  obtain ⟨hc, hb, hb'⟩ := h.orc i j
  obtain ⟨Q, q1, q2, q3, q4, q5⟩ := h.way
  refine lift_cut h.slt hc hb (fun y' hy' hle => h.free i j hy' hle) (h.first_in hτ) hτ.1.2
    (fun r hr hs => absurd (hτ.2 ⟨⟨hr.1, hr.2.le.trans hτ.1.1.2⟩, hs⟩) (not_le.2 hr.2)) (fun e => ?_) ⟨Q, q1, q2, q3, q4, fun p hp t ht e => ?_⟩
  · obtain ⟨t', ht', e2, -⟩ := ori_mem s j (κ i) hτ.1.1
    exact q5 _ q3 i t' ht' (by rw [h.slt.tip, ← e2, e])
  · obtain ⟨t', ht', e2, -⟩ := ori_mem s j (κ i) ht
    exact q5 p hp i t' ht' (by rw [← e2, e])

end Bas

end IGBlueprint.Lib.N14_1FinTrc
