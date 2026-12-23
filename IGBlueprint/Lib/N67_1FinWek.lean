import IGBlueprint.Lib.N67_1FinBeg

/-!
# Node 67.1: the first stop of a bank

`Weak u s x`: the point `x` of the cover lies over the shore `s` (of the outward plane) with the lap in the stop interval; marks are allowed. `weak_tr`: the translation
between the two covers exchanges the weak stops of the two sheets. `Sheet.first_weak`: if there is a weak stop, there is a first one, and the bank comes to it through the
half-plane. `Sheet.unmarked`: so it is not a mark (`Rays.ride_lands`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N57_2Fin (wp wc_wp wp_wc wp_ne)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N43_2Fin (Lands)

variable {C : Set Sample} {K : ℝ} {w : Word} {z : ℕ → ℂ} {u : ℂ} {g : HField} {s : Side} {c c' : Curve} {x : Sph} {t : ℝ} {ζ y : ℝ}

/-- The point over the shore, on the sheet of the stop. -/
def Weak (u : ℂ) (s : Side) (x : Sph) : Prop := ∃ ζ y : ℝ, x = wp ζ ∧ coverOut u x = realPt y ∧ y ∈ s.ray ∧
  ζ / (2 * π) ∈ Ioo ((s.select 0 (-1) : ℤ) : ℝ) ((s.select 0 (-1) : ℤ) + 1)

theorem inv_ray (hy : y ∈ s.ray) : -y⁻¹ ∈ s.opp.ray := by
  have h1 : 0 < s.sign * y := hy
  show 0 < s.opp.sign * (-y⁻¹)
  cases s
  · have h2 : y < 0 := by simp only [Side.sign] at h1; linarith
    have := inv_lt_zero.2 h2
    simp only [Side.opp, Side.sign]; linarith
  · have h2 : 0 < y := by simp only [Side.sign] at h1; linarith
    have := inv_pos.2 h2
    simp only [Side.opp, Side.sign]; linarith

theorem ray_ne' (hy : y ∈ s.ray) : y ≠ 0 := N56_9Fin.ray_ne hy

/-- The numbers of a weak stop, seen in the other cover. -/
theorem lap_opp (hu : u ∈ H) (h : coverOut u (wp ζ) = realPt y) (hy : y ∈ s.ray) :
    ζ / (2 * π) ∈ Ioo ((s.select 0 (-1) : ℤ) : ℝ) ((s.select 0 (-1) : ℤ) + 1) ↔
      (ζ + gap u (s.select 0 1)) / (2 * π) ∈ Ioo ((s.opp.select 0 (-1) : ℤ) : ℝ) ((s.opp.select 0 (-1) : ℤ) + 1) := by
  have hp : 0 < 2 * π := by positivity
  have him : 0 < u.im := hu
  have h0 : 0 < u.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) fun e => him.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
  have h1 : u.arg < π := Complex.arg_lt_pi_iff.2 (Or.inr him.ne')
  obtain ⟨n, h2, h3, h4, -⟩ := shore_of hu h
  have hpi := Real.pi_pos
  set l := ζ / (2 * π) with hl
  set β := 1 - u.arg / π with hβ
  have hη : ζ = 2 * π * l := by rw [hl]; field_simp
  have hu' : 2 * π - 2 * u.arg = 2 * π * β := by rw [hβ]; field_simp
  have hg : (ζ + gap u (s.select 0 1)) / (2 * π) = l - β + (s.select 0 1 : ℤ) := by unfold gap; rw [hl, hβ]; field_simp; ring
  have β0 : 0 < β := by rw [hβ]; have := (div_lt_one hpi).2 h1; linarith
  have β1 : β < 1 := by rw [hβ]; have := div_pos h0 hpi; linarith
  rw [hu', hη, show 2 * π * l - 2 * π * n = 2 * π * (l - n) by ring] at h3 h4
  rw [hη, show 2 * π * l - 2 * π * n = 2 * π * (l - n) by ring] at h2
  have f1 : 0 < l - n := by have := h2.1; exact (mul_pos_iff_of_pos_left hp).1 this
  have f2 : l - n < 1 := by have := h2.2; exact lt_of_mul_lt_mul_left (this.trans_eq (mul_one _).symm) hp.le
  have hy' : 0 < s.sign * y := hy
  rw [hg]
  have bd : ∀ {N M : ℤ}, (N : ℝ) < M → N + 1 ≤ M := fun {N M} h => by exact_mod_cast h
  cases s
  · simp only [Side.sign] at hy'
    have g := lt_of_mul_lt_mul_left (h3 (by linarith)) hp.le
    simp only [Side.select, Side.opp, reduceCtorEq, ite_true, ite_false, Int.cast_zero, Int.cast_neg, Int.cast_one, mem_Ioo]
    constructor
    · rintro ⟨a, b⟩
      have hn0 : n = 0 := by
        have k1 := bd (N := n) (M := 1) (by push_cast; linarith)
        have k2 := bd (N := -1) (M := n) (by push_cast; linarith)
        omega
      rw [hn0, Int.cast_zero, sub_zero] at g; constructor <;> linarith
    · rintro ⟨a, b⟩
      have hn0 : n = 0 := by
        have k1 := bd (N := n) (M := 1) (by push_cast; linarith)
        have k2 := bd (N := -1) (M := n) (by push_cast; linarith)
        omega
      rw [hn0, Int.cast_zero, sub_zero] at f1 f2; constructor <;> linarith
  · simp only [Side.sign] at hy'
    have g := lt_of_mul_lt_mul_left (h4 (by linarith)) hp.le
    simp only [Side.select, Side.opp, reduceCtorEq, ite_true, ite_false, Int.cast_zero, Int.cast_neg, Int.cast_one, mem_Ioo]
    constructor
    · rintro ⟨a, b⟩
      have hn0 : n = -1 := by
        have k1 := bd (N := n) (M := 0) (by push_cast; linarith)
        have k2 := bd (N := -2) (M := n) (by push_cast; linarith)
        omega
      rw [hn0, Int.cast_neg, Int.cast_one] at g; constructor <;> linarith
    · rintro ⟨a, b⟩
      have hn0 : n = -1 := by
        have k1 := bd (N := n) (M := 0) (by push_cast; linarith)
        have k2 := bd (N := -2) (M := n) (by push_cast; linarith)
        omega
      rw [hn0, Int.cast_neg, Int.cast_one] at f1 f2; constructor <;> linarith

/-- **The weak stops of the two sheets correspond.** -/
theorem weak_tr (hu : u ∈ H) (hx : x ≠ pt 0) : Weak (-u⁻¹) s.opp (tr (gap u (s.select 0 1)) x) ↔ Weak u s x := by
  constructor
  · rintro ⟨ζ', y', h1, h2, h3, h4⟩
    have e1 : x = wp ((ζ' - gap u (s.select 0 1) : ℝ) : ℂ) := by
      refine wc_inj hx (wp_ne _) ?_
      have := congrArg wc h1
      rw [wc_tr hx, wc_wp] at this
      rw [wc_wp]; push_cast; linear_combination this
    have hy' := ray_ne' h3
    have e2 : coverOut u x = realPt (-y'⁻¹) := by
      rw [cover_tr' hu] at h2
      rw [← ex_real hy', ← h2, N3_2.exchange_exchange]
    have h5 := inv_ray h3
    rw [N9_4Fin.opp_opp'] at h5
    refine ⟨_, _, e1, e2, h5, (lap_opp hu (e1 ▸ e2) h5).2 ?_⟩
    rw [sub_add_cancel]; exact h4
  · rintro ⟨ζ, y, h1, h2, h3, h4⟩
    refine ⟨ζ + gap u (s.select 0 1), -y⁻¹, by rw [h1, tr_wp]; push_cast; rfl, ?_, inv_ray h3, (lap_opp hu (h1 ▸ h2) h3).1 h4⟩
    rw [cover_tr' hu, h2, ex_real (ray_ne' h3)]

/-- The real part of the image and the lap are continuous along the bank. -/
theorem Sheet.cts (h : Sheet C K w z u g s c) (ht : t ∈ Ioo (0 : ℝ) 1) (hy : coverOut u (c.run t) = realPt y) :
    ContinuousAt (fun r => (value (coverOut u (c.run r))).re) t ∧ ContinuousAt (fun r => (wc (c.run r)).re / (2 * π)) t := by
  have h0 := h.nz t ⟨ht.1, ht.2.le⟩
  have hc := (N17_2Window.continuous_run c).continuousAt (x := t)
  refine ⟨?_, ((Complex.continuous_re.continuousAt.comp ((N59_2Fin.continuousAt_wc h0).comp hc))).div_const _⟩
  have h1 : ContinuousAt value (coverOut u (c.run t)) := N4_5.continuousAt_value (by rw [hy]; exact OnePoint.coe_ne_infty _)
  exact Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := fun r => coverOut u (c.run r)) h1
    (ContinuousAt.comp (f := c.run) (N59_2Fin.continuousAt_coverOut h.up h0) hc))

/-- **The first weak stop**, and the bank comes to it through the half-plane. -/
theorem Sheet.first_weak (h : Sheet C K w z u g s c) {t₀ t₁ : ℝ} (h₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hh : ∀ r ∈ Ioo 0 t₀, c.run r ∈ half) (h₁ : t₁ ∈ Ioo (0 : ℝ) 1)
    (hw : Weak u s (c.run t₁)) : ∃ T ∈ Ioo (0 : ℝ) 1, T ≤ t₁ ∧ Weak u s (c.run T) ∧ (∀ t ∈ Ioo 0 T, ¬ Weak u s (c.run t)) ∧
      ∃ a ∈ Ico (0 : ℝ) T, ∀ r ∈ Ioo a T, c.run r ∈ half := by
  have nh : ∀ {r : ℝ}, Weak u s (c.run r) → c.run r ∉ half := fun {r} ⟨_, y, _, h2, _⟩ h3 =>
    N59_1Fin.real_not_half y (h2 ▸ cover_half h.up h3)
  set W : Set ℝ := {t | t ∈ Icc t₀ t₁ ∧ Weak u s (c.run t)} with hW
  have later : ∀ t ∈ Ioo (0 : ℝ) 1, Weak u s (c.run t) → t₀ ≤ t := fun t ht h1 => by
    by_contra h2; exact nh h1 (hh t ⟨ht.1, not_le.1 h2⟩)
  have val : ∀ {r : ℝ}, Weak u s (c.run r) → 0 < s.sign * (value (coverOut u (c.run r))).re ∧
      (wc (c.run r)).re / (2 * π) ∈ Ioo ((s.select 0 (-1) : ℤ) : ℝ) ((s.select 0 (-1) : ℤ) + 1) := fun {r} ⟨ζ, y, h1, h2, h3, h4⟩ => by
    rw [h2]
    refine ⟨h3, ?_⟩
    rw [h1, wc_wp, Complex.ofReal_re]; exact h4
  have hcl : IsClosed W := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have m1 : t ∈ Icc t₀ t₁ := closure_minimal (fun t ht => ht.1) isClosed_Icc ht
    have m2 : t ∈ Ioo (0 : ℝ) 1 := ⟨h₀.1.trans_le m1.1, m1.2.trans_lt h₁.2⟩
    have hf := mem_closure_iff_frequently.1 ht
    refine ⟨m1, ?_⟩
    rcases h.cases m2 with h2 | ⟨ζ, y, h2, h3⟩
    · obtain ⟨r, h4, h5⟩ := (hf.and_eventually (near_half h2)).exists
      exact absurd h5 (nh h4.2)
    · obtain ⟨c1, c2⟩ := h.cts m2 h3
      have d1 : 0 ≤ s.sign * (value (coverOut u (c.run t))).re :=
        (isClosed_Ici (a := (0 : ℝ))).mem_of_frequently_of_tendsto (hf.mono fun r hr => (val hr.2).1.le) (continuousAt_const.mul c1).tendsto
      have d2 : (wc (c.run t)).re / (2 * π) ∈ Icc ((s.select 0 (-1) : ℤ) : ℝ) ((s.select 0 (-1) : ℤ) + 1) :=
        isClosed_Icc.mem_of_frequently_of_tendsto (hf.mono fun r hr => Ioo_subset_Icc_self (val hr.2).2) c2.tendsto
      rw [h3, show (value (realPt y)).re = y from rfl] at d1
      rw [h2, wc_wp, Complex.ofReal_re] at d2
      have hy0 : y ≠ 0 := fun e => h.miss t ⟨m2.1.le, m2.2.le⟩ (by rw [h3, e, N7_3Fin.realPt_zero])
      have hs0 : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
      obtain ⟨n, h5, -⟩ := shore_of h.up (h2 ▸ h3)
      have hp : 0 < 2 * π := by positivity
      have e1 : ζ / (2 * π) ≠ ((s.select 0 (-1) : ℤ) : ℝ) ∧ ζ / (2 * π) ≠ ((s.select 0 (-1) : ℤ) : ℝ) + 1 := by
        have key : ∀ m : ℤ, ζ / (2 * π) ≠ m := fun m e => by
          rw [div_eq_iff hp.ne'] at e
          rw [e, show (m : ℝ) * (2 * π) - 2 * π * n = 2 * π * (m - n) by ring] at h5
          have a1 : (0 : ℝ) < m - n := (mul_pos_iff_of_pos_left hp).1 h5.1
          have a2 : (m - n : ℝ) < 1 := lt_of_mul_lt_mul_left (h5.2.trans_eq (mul_one _).symm) hp.le
          have a1' : 0 < m - n := by exact_mod_cast a1
          have a2' : m - n < 1 := by exact_mod_cast a2
          omega
        exact ⟨key _, by have := key (s.select 0 (-1) + 1); push_cast at this; exact this⟩
      exact ⟨ζ, y, h2, h3, lt_of_le_of_ne d1 (mul_ne_zero hs0 hy0).symm, lt_of_le_of_ne d2.1 e1.1.symm, lt_of_le_of_ne d2.2 e1.2⟩
  obtain ⟨T, ⟨hT1, hT2⟩, hT3⟩ := (isCompact_Icc.of_isClosed_subset hcl fun t ht => ht.1).exists_isLeast ⟨t₁, ⟨later t₁ h₁ hw, le_rfl⟩, hw⟩
  have mT : T ∈ Ioo (0 : ℝ) 1 := ⟨h₀.1.trans_le hT1.1, hT1.2.trans_lt h₁.2⟩
  have least : ∀ t ∈ Ioo 0 T, ¬ Weak u s (c.run t) := fun t ht h1 => by
    have m2 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans mT.2⟩
    exact not_le.2 ht.2 (hT3 ⟨⟨later t m2 h1, ht.2.le.trans hT1.2⟩, h1⟩)
  refine ⟨T, mT, hT1.2, hT2, least, ?_⟩
  obtain ⟨ζ, y, h2, h3, h4, h5⟩ := hT2
  obtain ⟨c1, c2⟩ := h.cts mT h3
  have k1 : ∀ᶠ r in 𝓝 T, 0 < s.sign * (value (coverOut u (c.run r))).re := (continuousAt_const.mul c1).eventually (lt_mem_nhds (by
    show 0 < s.sign * (value (coverOut u (c.run T))).re
    rw [h3]; exact h4))
  have e5 : (wc (c.run T)).re / (2 * π) = ζ / (2 * π) := by rw [h2, wc_wp, Complex.ofReal_re]
  have k2 : ∀ᶠ r in 𝓝 T, (wc (c.run r)).re / (2 * π) ∈ Ioo ((s.select 0 (-1) : ℤ) : ℝ) ((s.select 0 (-1) : ℤ) + 1) :=
    c2.eventually (Ioo_mem_nhds (h5.1.trans_eq e5.symm) (e5.trans_lt h5.2))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (k1.and k2)
  refine ⟨max 0 (T - ε), ⟨le_max_left _ _, max_lt mT.1 (by linarith)⟩, fun r hr => ?_⟩
  have r0 := (le_max_left 0 (T - ε)).trans_lt hr.1
  have r1 := (le_max_right 0 (T - ε)).trans_lt hr.1
  obtain ⟨g1, g2⟩ := hb r (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.2])
  rcases h.cases ⟨r0, hr.2.trans mT.2⟩ with h6 | ⟨ζ', y', h6, h7⟩
  · exact h6
  · refine absurd ⟨ζ', y', h6, h7, ?_, ?_⟩ (least r ⟨r0, hr.2⟩)
    · rw [h7] at g1; exact g1
    · rw [h6, wc_wp, Complex.ofReal_re] at g2; exact g2

/-- **A real point which is reached through the half-plane is not a mark.** -/
theorem Sheet.unmarked (h : Sheet C K w z u g s c) {T a : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ico (0 : ℝ) T) (hh : ∀ r ∈ Ioo a T, c.run r ∈ half)
    (hy : coverOut u (c.run T) = realPt y) (hy0 : y ≠ 0) : y ∉ (w.outerSteps K).changes := by
  obtain ⟨φ, p, sp⟩ := h.pic
  have hT' : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le, hT.2.le⟩
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.le.trans hT.2.le⟩
  have back : ∀ r ∈ Ioo (φ a) (φ T), ∃ r' ∈ Ioo a T, φ r' = r := fun r hr => by
    obtain ⟨r', hr', e⟩ := p.surj ha.1 ha.2.le hT.2.le (x := r) ⟨hr.1.le, hr.2.le⟩
    exact ⟨r', ⟨lt_of_le_of_ne hr'.1 fun e0 => hr.1.ne (by rw [e0, e]), lt_of_le_of_ne hr'.2 fun e0 => hr.2.ne (by rw [← e0, e])⟩, e⟩
  have hin : ∀ r ∈ Ioo (φ a) (φ T), (c.map (coverOut u)).run r ∈ half := fun r hr => by
    obtain ⟨r', hr', rfl⟩ := back r hr
    exact h.run_half p ⟨ha.1.trans hr'.1.le, hr'.2.le.trans hT.2.le⟩ (hh r' hr')
  have loc : ∀ r ∈ Ioo (φ a) (φ T), ∃ O ∈ 𝓝 r, InjOn (c.map (coverOut u)).run O := fun r hr => by
    obtain ⟨r', hr', rfl⟩ := back r hr
    have m : r' ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hr'.1.le, hr'.2.le.trans hT.2.le⟩
    obtain ⟨O, hO, hi⟩ := N59_2Fin.loc_inj h.up (h.nz r' ⟨ha.1.trans_lt hr'.1, m.2⟩)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 ((N17_2Window.continuous_run c).continuousAt.preimage_mem_nhds hO)
    obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt hr'.1 (show r' - ε < r' by linarith))
    obtain ⟨d, hd1, hd2⟩ := exists_between (lt_min hr'.2 (show r' < r' + ε by linarith))
    have mb : b ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans ((le_max_left _ _).trans hb1.le), hb2.le.trans m.2⟩
    have md : d ∈ Icc (0 : ℝ) 1 := ⟨m.1.trans hd1.le, (hd2.le.trans (min_le_left _ _)).trans hT.2.le⟩
    refine ⟨Ioo (φ b) (φ d), Ioo_mem_nhds (sp mb m hb2) (sp m md hd1), fun p₁ hp₁ p₂ hp₂ e => ?_⟩
    obtain ⟨q₁, hq₁, rfl⟩ := p.surj mb.1 (hb2.le.trans hd1.le) md.2 (x := p₁) ⟨hp₁.1.le, hp₁.2.le⟩
    obtain ⟨q₂, hq₂, rfl⟩ := p.surj mb.1 (hb2.le.trans hd1.le) md.2 (x := p₂) ⟨hp₂.1.le, hp₂.2.le⟩
    have mq : ∀ q ∈ Icc b d, q ∈ Icc (0 : ℝ) 1 ∧ c.run q ∈ O := fun q hq => ⟨⟨mb.1.trans hq.1, hq.2.trans md.2⟩, hb (by
      rw [mem_ball, Real.dist_eq, abs_lt]
      have g1 := (le_max_right a (r' - ε)).trans_lt hb1
      have g2 := hd2.trans_le (min_le_right T (r' + ε))
      constructor <;> linarith [hq.1, hq.2])⟩
    rw [p.run q₁ (mq q₁ hq₁).1, p.run q₂ (mq q₂ hq₂).1] at e
    rw [h.simple (mq q₁ hq₁).1 (mq q₂ hq₂).1 (hi (mq q₁ hq₁).2 (mq q₂ hq₂).2 e)]
  obtain ⟨i, hi⟩ := h.rays.ride_lands (s := s) (X := c.map (coverOut u)) (a := φ a) (t := φ T) (y := y) (p.mem ha').1 (sp ha' hT' ha.2) (p.mem hT').2
    loc hin (by rw [p.run T hT', hy]) fun r hr => h.ride r ⟨(p.mem ha').1.trans_lt hr.1, hr.2.trans_le (p.mem hT').2⟩ (hin r hr)
  exact fun hm => h.rays.mark i s y hm hy0 hi

end IGBlueprint.Lib.N67_1Fin
