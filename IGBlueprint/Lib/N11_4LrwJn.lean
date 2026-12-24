import IGBlueprint.Lib.N11_4LrwWal
import IGBlueprint.Lib.N11_4RbaTop

/-!
# Node 11.4, the short curve at a label: the join in the ring

`outer r R`: the outside of the half ring `r < |z| < R`.  `wall_link`: two paths to the same wall in the half ring are joined along the wall, off a closed set which
misses them and the wall there.  `ring_join`: two connected sets with the same two points, each off one of two disjoint closed sets, give one off both.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Lrw
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N11_4Lrs (pt_half isOpen_half)

/-- The outside of the half ring. -/
def outer (r R : ℝ) : Set Sph := halfᶜ ∪ frame r R

theorem outer_closed (r R : ℝ) : IsClosed (outer r R) := isOpen_half.isClosed_compl.union (frame_closed r R)

theorem outer_conn {r R : ℝ} (hR : 0 < R) : IsPreconnected (outer r R) :=
  N15_3Acc.isConnected_compl_half.isPreconnected.union pole N17_2Comp.pole_not_mem_half (pole_frame r R) (frame_conn hR)

/-- The points inside. -/
theorem not_outer {r R : ℝ} {q : Sph} : q ∉ outer r R ↔ ∃ z : ℂ, q = pt z ∧ 0 < z.im ∧ r < ‖z‖ ∧ ‖z‖ < R := by
  constructor
  · intro h
    have h1 : q ∈ half := by by_contra hn; exact h (Or.inl hn)
    have h2 : q ∈ pt '' dom r R := by by_contra hn; exact h (Or.inr hn)
    obtain ⟨z, hz, rfl⟩ := h2
    exact ⟨z, rfl, pt_half.1 h1, hz.1, hz.2.1⟩
  · rintro ⟨z, rfl, h0, h1, h2⟩ (h | h)
    · exact h (pt_half.2 h0)
    · exact mem_frame.1 h ⟨h1, h2, Or.inl h0⟩

/-- A path of the closed half ring, which ends on the wall `s` and before is in the half plane. -/
structure Lane (s : Side) (r R : ℝ) (g : ℝ → Sph) : Prop where
  cont : ContinuousOn g (Icc 0 1)
  half : ∀ u ∈ Ico (0 : ℝ) 1, g u ∈ half
  wall : g 1 ∈ s.physicalRay
  ring : ∀ u ∈ Icc (0 : ℝ) 1, ∃ z : ℂ, g u = pt z ∧ r < ‖z‖ ∧ ‖z‖ < R

theorem Lane.fin {s : Side} {r R : ℝ} {g : ℝ → Sph} (h : Lane s r R g) : ∃ y ∈ Ioo r R, g 1 = realPt (s.sign * y) := by
  obtain ⟨x, hx, e⟩ := h.wall
  obtain ⟨z, hz, h1, h2⟩ := h.ring 1 ⟨zero_le_one, le_rfl⟩
  have hx' : 0 < s.sign * x := hx
  have e1 : z = (x : ℂ) := OnePoint.coe_injective (hz.symm.trans e.symm)
  have e2 : ‖z‖ = s.sign * x := by
    rw [e1, Complex.norm_real, Real.norm_eq_abs, ← abs_of_pos hx', abs_mul]
    have : |s.sign| = 1 := by cases s <;> norm_num [Side.sign]
    rw [this, one_mul]
  refine ⟨s.sign * x, ⟨e2 ▸ h1, e2 ▸ h2⟩, ?_⟩
  rw [← mul_assoc, sgn_sq, one_mul]; exact e.symm

theorem Lane.inside {s : Side} {r R : ℝ} {g : ℝ → Sph} (h : Lane s r R g) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : g u ∉ outer r R := by
  obtain ⟨z, hz, h1, h2⟩ := h.ring u ⟨hu.1, hu.2.le⟩
  exact not_outer.2 ⟨z, hz, pt_half.1 (hz ▸ h.half u hu), h1, h2⟩

/-- **Two lanes to the same wall are joined along the wall.** -/
theorem wall_link {s : Side} {r R : ℝ} (hr : 0 ≤ r) {O : Set Sph} (hO : IsClosed O) {g₁ g₂ : ℝ → Sph} (h₁ : Lane s r R g₁) (h₂ : Lane s r R g₂)
    (o₁ : ∀ u ∈ Icc (0 : ℝ) 1, g₁ u ∉ O) (o₂ : ∀ u ∈ Icc (0 : ℝ) 1, g₂ u ∉ O) (hw : ∀ x ∈ s.physicalRay, x ∉ O) :
    ∃ E, IsPreconnected E ∧ g₁ 0 ∈ E ∧ g₂ 0 ∈ E ∧ Disjoint E (outer r R ∪ O) := by
  obtain ⟨y₁, hy₁, e₁⟩ := h₁.fin
  obtain ⟨y₂, hy₂, e₂⟩ := h₂.fin
  obtain ⟨a, ra, ha⟩ := exists_between (lt_min hy₁.1 hy₂.1)
  obtain ⟨b, hb, bR⟩ := exists_between (max_lt hy₁.2 hy₂.2)
  have a0 : 0 ≤ a := hr.trans ra.le
  obtain ⟨ε, hε, hε', hrim⟩ := exists_rim s hO a b fun y hy => hw _ ⟨_, (by
    change 0 < s.sign * (s.sign * y)
    rw [← mul_assoc, sgn_sq, one_mul]; exact (hr.trans_lt ra).trans_le hy.1), rfl⟩
  have m₁ : y₁ ∈ Ioo a b := ⟨ha.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hb⟩
  have m₂ : y₂ ∈ Ioo a b := ⟨ha.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hb⟩
  obtain ⟨u₁, hu₁, r₁⟩ := enters_rim s hε hε' a0 m₁ h₁.cont h₁.half e₁
  obtain ⟨u₂, hu₂, r₂⟩ := enters_rim s hε hε' a0 m₂ h₂.cont h₂.half e₂
  have c : ∀ {g : ℝ → Sph}, Lane s r R g → ∀ {u : ℝ}, u ∈ Ioo (0 : ℝ) 1 → IsPreconnected (g '' Icc 0 u) := fun h u hu =>
    isPreconnected_Icc.image _ (h.cont.mono (Icc_subset_Icc le_rfl hu.2.le))
  have d : ∀ {g : ℝ → Sph}, Lane s r R g → (∀ u ∈ Icc (0 : ℝ) 1, g u ∉ O) → ∀ {u : ℝ}, u ∈ Ioo (0 : ℝ) 1 → Disjoint (g '' Icc 0 u) (outer r R ∪ O) := by
    intro g h o u hu
    rw [disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ (h' | h')
    · exact h.inside ⟨hv.1, hv.2.trans_lt hu.2⟩ h'
    · exact o v ⟨hv.1, hv.2.trans hu.2.le⟩ h'
  have i₁ : g₁ u₁ ∈ g₁ '' Icc 0 u₁ := ⟨u₁, ⟨hu₁.1.le, le_rfl⟩, rfl⟩
  have i₂ : g₂ u₂ ∈ g₂ '' Icc 0 u₂ := ⟨u₂, ⟨hu₂.1.le, le_rfl⟩, rfl⟩
  have j₁ : g₁ 0 ∈ g₁ '' Icc 0 u₁ := ⟨0, ⟨le_rfl, hu₁.1.le⟩, rfl⟩
  have j₂ : g₂ 0 ∈ g₂ '' Icc 0 u₂ := ⟨0, ⟨le_rfl, hu₂.1.le⟩, rfl⟩
  have kk : IsPreconnected (g₁ '' Icc 0 u₁ ∪ rim s ε a b) := (c h₁ hu₁).union _ i₁ r₁ (rim_conn s ε a b)
  refine ⟨(g₁ '' Icc 0 u₁ ∪ rim s ε a b) ∪ g₂ '' Icc 0 u₂, kk.union _ (Or.inr r₂) i₂ (c h₂ hu₂), Or.inl (Or.inl j₁), Or.inr j₂,
    ((d h₁ o₁ hu₁).union_left ?_).union_left (d h₂ o₂ hu₂)⟩
  rw [disjoint_left]
  rintro _ ⟨⟨ρ, φ⟩, ⟨h1, h2⟩, rfl⟩ h
  have h1' : ρ ∈ Ioo a b := h1
  have h2' : φ ∈ Ioo 0 ε := h2
  rcases h with h | h
  · have ρ0 : 0 < ρ := a0.trans_lt h1'.1
    refine not_outer.2 ⟨_, rfl, turned_im s ρ0 ⟨h2'.1, by linarith [h2'.2, Real.pi_pos]⟩, ?_, ?_⟩ h
    · rw [turned_norm s ρ0.le]; exact ra.trans h1'.1
    · rw [turned_norm s ρ0.le]; exact h1'.2.trans bR
  · exact hrim ρ (Ioo_subset_Icc_self h1') φ (Ioo_subset_Icc_self h2') h

/-- **The join.** -/
theorem ring_join {r R : ℝ} (hR : 0 < R) {O₁ O₂ : Set Sph} (c₁ : IsClosed O₁) (c₂ : IsClosed O₂) (hd : Disjoint O₁ O₂) {E₁ E₂ : Set Sph} (k₁ : IsPreconnected E₁)
    (k₂ : IsPreconnected E₂) (d₁ : Disjoint E₁ (outer r R ∪ O₁)) (d₂ : Disjoint E₂ (outer r R ∪ O₂)) {p q : Sph} (p₁ : p ∈ E₁) (q₁ : q ∈ E₁) (p₂ : p ∈ E₂)
    (q₂ : q ∈ E₂) : ∃ E, IsPreconnected E ∧ p ∈ E ∧ q ∈ E ∧ Disjoint E (outer r R ∪ (O₁ ∪ O₂)) := by
  have e : (outer r R ∪ O₁) ∩ (outer r R ∪ O₂) = outer r R := by rw [← union_inter_distrib_left, hd.inter_eq, union_empty]
  obtain ⟨E, h1, h2, h3, h4⟩ := N11_4Rba.jan_join ((outer_closed r R).union c₁) ((outer_closed r R).union c₂) (by rw [e]; exact outer_conn hR) k₁ k₂ d₁ d₂ p₁ q₁
    p₂ q₂
  refine ⟨E, h1, h2, h3, h4.mono_right ?_⟩
  rintro x (h | h | h)
  exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr (Or.inr h)]

end IGBlueprint.Lib.N11_4Lrw
