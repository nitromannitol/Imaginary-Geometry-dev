import MoT.S13GD

/-!
# 13.G, part G: times off the other wall are dense

`dense_chord`: if the chord covers no interval of the ray `s`, then every interval of times of the chord has a time off the ray. `dense_ray`: if every interval
of times of the chord has a time off the ray `s`, then every interval of times of the ray has a time off the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT.Anc MoT.S13C0 MoT.S12E1 MoT.S13C1
open IGBlueprint.Lib.N5_3Fin (Good shore contacts contact_order height_inj shore_cases)
open IGBlueprint.Lib.N3_2 (heightOf)

namespace MoT.S13G

variable {W : Curve} {s : Side} {p p' : Piece}

theorem run_ne_pole (hc : Good W) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : W.run t ≠ pole := fun h =>
  ht.2.ne (hc.1 ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans hc.2.2.1.symm))

/-- The chord covers no interval of the ray `s`. -/
def Thin (W : Curve) (s : Side) : Prop := ∀ x y : ℝ, x < y → Ioo x y ⊆ s.ray → ¬ Ioo x y ⊆ W.realTrace

theorem dense_chord (hc : Good W) (ht : Thin W s) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ t ∈ Ioo a b, W.run t ∉ shore s := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, h1, h1'⟩ := exists_between hab
  obtain ⟨t₂, h2, h2'⟩ := exists_between h1'
  have m1 : t₁ ∈ Ioo a b := ⟨h1, h1'⟩
  have m2 : t₂ ∈ Ioo a b := ⟨h1.trans h2, h2'⟩
  have hI : ∀ {t}, t ∈ Ioo a b → t ∈ Icc (0 : ℝ) 1 := fun h => ⟨ha.trans h.1.le, h.2.le.trans hb⟩
  have hx : ∀ t ∈ Ioo a b, ∃ x : ℝ, 0 ≤ s.sign * x ∧ W.run t = realPt x := fun t h =>
    (shore_cases (hcon t h)).resolve_left (run_ne_pole hc ⟨(hI h).1, h.2.trans_le hb⟩)
  obtain ⟨x₁, p1, e1⟩ := hx t₁ m1
  obtain ⟨x₂, p2, e2⟩ := hx t₂ m2
  have ho : heightOf (W.run t₁) < heightOf (W.run t₂) := contact_order hc ⟨hI m1, hcon _ m1⟩ ⟨hI m2, hcon _ m2⟩ h2
  have hne : x₁ ≠ x₂ := by rintro rfl; rw [e1, e2] at ho; exact lt_irrefl _ ho
  have habs : |x₁| < |x₂| := by
    by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with h | h
    · rcases abs_eq_abs.1 h with h | h
      · exact hne h.symm
      · have : x₁ = 0 := by
          rw [h, mul_neg] at p2
          have h0 : s.sign * x₁ = 0 := le_antisymm (by linarith) p1
          exact (mul_eq_zero.1 h0).resolve_left (N4_5G.sign_ne s)
        exact hne (by rw [h, this, neg_zero])
    · have := N5_3Fin.height_abs h
      rw [e1, e2] at ho; exact lt_asymm ho this
  have hs1 : |x₁| = s.sign * x₁ := by rw [← abs_of_nonneg p1, abs_mul, N14_1.abs_sign, one_mul]
  have hs2 : |x₂| = s.sign * x₂ := by rw [← abs_of_nonneg p2, abs_mul, N14_1.abs_sign, one_mul]
  have key : ∀ v ∈ Ioo (min x₁ x₂) (max x₁ x₂), 0 < s.sign * v ∧ |x₁| < |v| ∧ |v| < |x₂| := by
    intro v hv
    have hv' : s.sign * x₁ < s.sign * v ∧ s.sign * v < s.sign * x₂ := by
      rw [hs1, hs2] at habs
      cases s
      · simp only [Side.sign, neg_one_mul, neg_lt_neg_iff] at habs ⊢
        rw [min_eq_right habs.le, max_eq_left habs.le] at hv; exact ⟨hv.2, hv.1⟩
      · simp only [Side.sign, one_mul] at habs ⊢
        rw [min_eq_left habs.le, max_eq_right habs.le] at hv; exact hv
    have h0 : 0 < s.sign * v := p1.trans_lt hv'.1
    have h3 : |v| = s.sign * v := by rw [← abs_of_pos h0, abs_mul, N14_1.abs_sign, one_mul]
    rw [hs1, hs2, h3]; exact ⟨h0, hv'⟩
  refine ht (min x₁ x₂) (max x₁ x₂) (min_lt_max.2 hne) (fun v hv => (key v hv).1) fun v hv => ?_
  obtain ⟨h0, k1, k2⟩ := key v hv
  have hcont : ContinuousOn (heightOf ∘ W.run) (Icc t₁ t₂) :=
    (N3_2.height_cont.comp (N17_2Window.continuous_run W).continuousOn fun t ht =>
      N5_3Fin.shore_subset (hcon t ⟨h1.trans_le ht.1, ht.2.trans_lt h2'⟩))
  have h5 : heightOf (realPt v) ∈ Icc (heightOf (W.run t₁)) (heightOf (W.run t₂)) := by
    rw [e1, e2]; exact ⟨(N5_3Fin.height_abs k1).le, (N5_3Fin.height_abs k2).le⟩
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc h2.le hcont h5
  have m : t ∈ Ioo a b := ⟨h1.trans_le ht.1, ht.2.trans_lt h2'⟩
  have : W.run t = realPt v := height_inj (hcon t m) (subset_closure ⟨v, h0, rfl⟩) e
  exact ⟨t, hI m, this⟩

theorem dense_ray (hc : Good W) (hd : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b, W.run t ∉ shore s)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ t ∈ Ioo a b, (rayCurve s).run t ∉ W.trace := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, h1, h1'⟩ := exists_between hab
  obtain ⟨t₂, h2, h2'⟩ := exists_between h1'
  have m1 : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ha.trans h1.le, h1'.le.trans hb⟩
  have m2 : t₂ ∈ Icc (0 : ℝ) 1 := ⟨m1.1.trans h2.le, h2'.le.trans hb⟩
  obtain ⟨r₁, n1, e1⟩ := hcon t₁ ⟨h1, h1'⟩
  obtain ⟨r₂, n2, e2⟩ := hcon t₂ ⟨h1.trans h2, h2'⟩
  have hr := (contact hc n1 n2 m1 m2 e1 e2).2 h2
  obtain ⟨r, hr1, hr2⟩ := hd r₁ r₂ n1.1 hr n2.2
  obtain ⟨p, hp, hpr⟩ := (chord_iff hc ⟨n1.1.trans hr1.1.le, hr1.2.le.trans n2.2⟩).1 hr2
  have k1 : r₁ ≤ p.a s.opp := by
    by_contra hn
    exact gap hc hp ⟨not_le.1 hn, hr1.1.trans hpr.2⟩ (e1 ▸ ray_mem_shore s m1)
  have k2 : p.b s.opp ≤ r₂ := by
    by_contra hn
    exact gap hc hp ⟨hpr.1.trans hr1.2, not_le.1 hn⟩ (e2 ▸ ray_mem_shore s m2)
  have k3 : t₁ ≤ p.a s := not_lt.1 fun h => not_lt.2 k1 ((contact hc (time_a hp _) n1 (time_a hp _) m1 (marks hp).1 e1).2 h)
  have k4 : p.b s ≤ t₂ := not_lt.1 fun h => not_lt.2 k2 ((contact hc n2 (time_b hp _) m2 (time_b hp _) e2 (marks hp).2).2 h)
  obtain ⟨v, hv⟩ := nonempty_Ioo.2 (times hp s).2.1
  have hv' : v ∈ Ioo a b := ⟨h1.trans_le (k3.trans hv.1.le), (hv.2.le.trans k4).trans_lt h2'⟩
  exact (ray_iff hc ⟨ha.trans hv'.1.le, hv'.2.le.trans hb⟩).2 ⟨p, hp, hv⟩ (hcon v hv')

end MoT.S13G
