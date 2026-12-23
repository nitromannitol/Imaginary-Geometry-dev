import IGBlueprint.Lib.N14_1FinTrcFwdChr

/-!
# A second crosscut next to a crosscut

`par_crs`: next to a crosscut `κ` of the half plane, in each open set which contains it, there is a second crosscut `κ'` which does not meet it, with ends of the
same signs. It is the picture of the arc `x ↦ (1 + ε) x + i ε (1 - x ^ 2)` in the chart of the inner side of `κ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed half_cases closed_pt Ct Cap crosscut_chart)

local notation "I" => unitInterval

/-- The arc over the cut `[-1, 1]`. -/
def bow (ε x : ℝ) : ℂ := ⟨(1 + ε) * x, ε * (1 - x ^ 2)⟩

theorem bow_cont : Continuous fun q : ℝ × ℝ => bow q.1 q.2 := by
  have e : (fun q : ℝ × ℝ => bow q.1 q.2) = fun q => (((1 + q.1) * q.2 : ℝ) : ℂ) + ((q.1 * (1 - q.2 ^ 2) : ℝ) : ℂ) * Complex.I := by
    funext q
    exact Complex.ext (by rw [Complex.add_re, Complex.re_ofReal_mul]; simp [bow]) (by rw [Complex.add_im, Complex.im_ofReal_mul]; simp [bow])
  rw [e]; fun_prop

theorem bow_nonneg {ε x : ℝ} (hε : 0 ≤ ε) (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ (bow ε x).im :=
  mul_nonneg hε (by nlinarith [hx.1, hx.2])

/-- **A second crosscut.** -/
theorem par_crs {κ : ℝ → ℂ} {y₁ y₀ : ℝ} (h : N14_1FinTrcFwd.Crs κ y₁ y₀) {O : Set Sph} (hO : IsOpen O) (hκ : ∀ t ∈ I, pt (κ t) ∈ O) :
    ∃ (κ' : ℝ → ℂ) (y₁' y₀' : ℝ), N14_1FinTrcFwd.Crs κ' y₁' y₀' ∧ 0 < y₁ * y₁' ∧ 0 < y₀ * y₀' ∧ (∀ t ∈ I, pt (κ' t) ∈ O) ∧
      ∀ t ∈ I, ∀ r ∈ I, κ' t ≠ κ r := by
  obtain ⟨m, s, hs, hm, -, hC, e1, e0, hp, hb⟩ := crosscut_chart h
  have s1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have s2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsI : s ∈ Icc (-1 : ℝ) 1 := abs_le.1 s1.le
  have hsI' : -s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hsI.2], by linarith [hsI.1]⟩
  -- open conditions on the size
  have near : ∀ {V : Set Sph}, IsOpen V → ∀ {J : Set ℝ}, IsCompact J → J ⊆ Icc (-1 : ℝ) 1 → (∀ x ∈ J, m (realPt x) ∈ V) →
      ∃ δ > 0, ∀ ε, 0 ≤ ε → ε < δ → ∀ x ∈ J, m (pt (bow ε x)) ∈ V := by
    intro V hV J hJ hJ1 h0
    have hc : ContinuousOn (fun q : ℝ × ℝ => m (pt (bow q.1 q.2))) (Ici 0 ×ˢ J) :=
      hm.cht.cont.comp (OnePoint.continuous_coe.comp bow_cont).continuousOn fun q hq => closed_pt (bow_nonneg hq.1 (hJ1 hq.2))
    obtain ⟨W, hW, e⟩ := continuousOn_iff'.1 hc V hV
    have h1 : ({0} : Set ℝ) ×ˢ J ⊆ W := by
      rintro ⟨ε, x⟩ ⟨rfl, hx⟩
      have h2 : ((0 : ℝ), x) ∈ (fun q : ℝ × ℝ => m (pt (bow q.1 q.2))) ⁻¹' V ∩ (Ici 0 ×ˢ J) := by
        refine ⟨?_, le_refl (0 : ℝ), hx⟩
        have : bow 0 x = (x : ℂ) := Complex.ext (by simp [bow]) (by simp [bow])
        show m (pt (bow 0 x)) ∈ V
        rw [this]; exact h0 x hx
      exact (e ▸ h2).1
    obtain ⟨A, C, hA, -, hA0, hJC, hAC⟩ := generalized_tube_lemma isCompact_singleton hJ hW h1
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hA 0 (hA0 rfl)
    refine ⟨δ, hδ, fun ε i0 i1 x hx => ?_⟩
    have h3 : (ε, x) ∈ W ∩ (Ici (0 : ℝ) ×ˢ J) := ⟨hAC ⟨hb (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg i0]; exact i1), hJC hx⟩, i0, hx⟩
    exact (e.symm ▸ h3 : (ε, x) ∈ (fun q : ℝ × ℝ => m (pt (bow q.1 q.2))) ⁻¹' V ∩ (Ici 0 ×ˢ J)).1
  have sgn : ∀ y : ℝ, y ≠ 0 → IsOpen (pt '' {z : ℂ | 0 < y * z.re}) ∧ realPt y ∈ pt '' {z : ℂ | 0 < y * z.re} := fun y hy =>
    ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const (by fun_prop)), y, by simpa using mul_self_pos.2 hy, rfl⟩
  have n1 : y₁ ≠ 0 := fun e => by have := h.opp; rw [e] at this; simp at this
  have n0 : y₀ ≠ 0 := fun e => by have := h.opp; rw [e] at this; simp at this
  obtain ⟨δ₁, d1, f1⟩ := near hO isCompact_Icc subset_rfl fun x hx => by
    have : m (realPt x) ∈ pt '' (κ '' I) := hC ▸ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := this
    rw [← e]; exact hκ t ht
  obtain ⟨δ₂, d2, f2⟩ := near (sgn y₁ n1).1 (isCompact_singleton (x := s)) (by rintro _ rfl; exact hsI) (by rintro _ rfl; rw [e1]; exact (sgn y₁ n1).2)
  obtain ⟨δ₃, d3, f3⟩ := near (sgn y₀ n0).1 (isCompact_singleton (x := -s)) (by rintro _ rfl; exact hsI') (by rintro _ rfl; rw [e0]; exact (sgn y₀ n0).2)
  obtain ⟨ε, h0, h1⟩ := exists_between (lt_min d1 (lt_min d2 d3))
  have i1 := h1.trans_le (min_le_left _ _)
  have i2 := h1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have i3 := h1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- the arc
  set x : ℝ → ℝ := fun t => s * (1 - 2 * t)
  have hx : ∀ t ∈ I, x t ∈ Icc (-1 : ℝ) 1 := fun t ht => abs_le.1 (by
    show |s * (1 - 2 * t)| ≤ 1
    rw [abs_mul, s1, one_mul, abs_le]; constructor <;> linarith [ht.1, ht.2])
  have hcl : ∀ t ∈ I, pt (bow ε (x t)) ∈ closure half := fun t ht => closed_pt (bow_nonneg h0.le (hx t ht))
  have fin : ∀ t ∈ I, pt (value (m (pt (bow ε (x t))))) = m (pt (bow ε (x t))) := fun t ht => by
    have h2 : m (pt (bow ε (x t))) ≠ pole := fun e => hp ⟨_, hcl t ht, e⟩
    revert h2
    generalize m (pt (bow ε (x t))) = q
    intro h2
    induction q using OnePoint.rec with
    | infty => exact absurd rfl h2
    | coe z => rfl
  have endp : ∀ r : ℝ, r = s ∨ r = -s → ∃ y : ℝ, m (pt (bow ε r)) = realPt y := by
    intro r hr
    have hr2 : r ^ 2 = 1 := by rcases hr with rfl | rfl <;> nlinarith
    have hr1 : |r| = 1 := by rcases hr with rfl | rfl <;> simp [s1]
    have e : bow ε r = (((1 + ε) * r : ℝ) : ℂ) := Complex.ext (by simp [bow]) (by simp [bow, hr2])
    obtain ⟨y, -, hy⟩ := hb ((1 + ε) * r) (by rw [abs_mul, hr1, mul_one, abs_of_pos (by linarith)]; linarith)
    exact ⟨y, by rw [e]; exact hy⟩
  have x0 : x 0 = s := by simp [x]
  have x1 : x 1 = -s := by simp only [x]; ring
  obtain ⟨z₁, g1⟩ := endp (x 0) (.inl x0)
  obtain ⟨z₀, g0⟩ := endp (x 1) (.inr x1)
  have p1 : 0 < y₁ * z₁ := by
    obtain ⟨z, hz, e⟩ := f2 ε h0.le i2 s rfl
    rw [← x0, g1] at e
    have e := OnePoint.coe_injective e
    rw [e] at hz; simpa using hz
  have p0 : 0 < y₀ * z₀ := by
    obtain ⟨z, hz, e⟩ := f3 ε h0.le i3 (-s) rfl
    rw [← x1, g0] at e
    have e := OnePoint.coe_injective e
    rw [e] at hz; simpa using hz
  have xc : Continuous x := by simp only [x]; fun_prop
  have cm : ContinuousOn (fun t => m (pt (bow ε (x t)))) I :=
    hm.cht.cont.comp (OnePoint.continuous_coe.comp (bow_cont.comp (continuous_const.prodMk xc))).continuousOn hcl
  have hup : ∀ t ∈ Ioo (0 : ℝ) 1, pt (bow ε (x t)) ∈ half := fun t ht => ⟨_, by
    show 0 < ε * (1 - x t ^ 2)
    have : x t ^ 2 = (1 - 2 * t) ^ 2 := by simp only [x]; rw [mul_pow, s2, one_mul]
    rw [this]; exact mul_pos h0 (by nlinarith [ht.1, ht.2]), rfl⟩
  refine ⟨fun t => value (m (pt (bow ε (x t)))), z₁, z₀, ⟨?_, ?_, ?_, ?_, fun t ht => ?_, ?_⟩, p1, p0, fun t ht => ?_, fun t ht r hr e => ?_⟩
  · exact fun t ht => OnePoint.isOpenEmbedding_coe.isInducing.continuousWithinAt_iff.2 ((cm t ht).congr (fun r hr => fin r hr) (fin t ht))
  · intro t ht r hr e
    have h2 := congrArg pt e
    rw [fin t ht, fin r hr] at h2
    have h3 := congrArg Complex.re (OnePoint.coe_injective (hm.cht.inj (hcl t ht) (hcl r hr) h2))
    have h4 : (1 + ε) * x t = (1 + ε) * x r := h3
    have h5 : s * (1 - 2 * t) = s * (1 - 2 * r) := mul_left_cancel₀ (by linarith : (1 + ε) ≠ 0) h4
    have h6 := mul_left_cancel₀ (fun e => by rw [e] at s1; simp at s1) h5
    linarith
  · show value (m (pt (bow ε (x 0)))) = _; rw [g1]; rfl
  · show value (m (pt (bow ε (x 1)))) = _; rw [g0]; rfl
  · obtain ⟨z, hz, e⟩ := hm.cht.up (hup t ht)
    show 0 < (value (m (pt (bow ε (x t))))).im
    rw [← e]; exact hz
  · have h2 := h.opp
    have h3 : 0 < (y₁ * y₀) * (z₁ * z₀) := by nlinarith [mul_pos p1 p0]
    by_contra h4
    nlinarith [mul_nonneg (neg_nonneg.2 h2.le) (not_lt.1 h4)]
  · show pt (value _) ∈ O
    rw [fin t ht]; exact f1 ε h0.le i1 _ (hx t ht)
  · have h2 := congrArg pt e
    rw [fin t ht] at h2
    have h3 : m (pt (bow ε (x t))) ∈ m '' Ct := by rw [hC, h2]; exact ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    obtain ⟨y, hy, e3⟩ := (hm.mem_ct (hcl t ht)).1 h3
    have e4 := OnePoint.coe_injective e3
    have e5 := congrArg Complex.im e4
    have e6 := congrArg Complex.re e4
    have e5 : 0 = ε * (1 - x t ^ 2) := e5
    have e6 : y = (1 + ε) * x t := e6
    have e7 : x t ^ 2 = 1 := by rcases mul_eq_zero.1 e5.symm with h | h <;> linarith
    have e8 : y ^ 2 = (1 + ε) ^ 2 := by rw [e6, mul_pow, e7, mul_one]
    nlinarith [hy.1, hy.2]

end IGBlueprint.Lib.N14_1FinTrc
