import IGBlueprint.Lib.N68_4FinWin

/-!
# Node 68.4: a cut near the identity gives no winding at its ends, end of the proof

`Win.flat`: with the two outer rays the winding is zero. `Win.zero`: so it is zero between two times near the ends of `q`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N68_4Fin.Win

variable {φ : ℂ → ℂ} {q X : ℝ → ℂ} {s₁ l₁ s l θ θ₂ : ℝ} {m m₂ : ℂ} (W : Win φ q X s₁ l₁ s l m m₂ θ θ₂) {b c : ℝ}
include W

/-- **With the outer rays the winding is zero.** -/
theorem flat (hb : s < b) (hbc : b ≤ c) (hc : c < l) (nb : ∀ t ∈ Icc s b, jm m₂ (X t) < 0) (nc : ∀ t ∈ Icc c l, 0 < jm m₂ (X t))
    (Xb : ‖X b‖ < 1) (Xc : ‖X c‖ < 1) : Gd W.Pq (s₁ - 1) b W.Qq c (l₁ + 1) ∧ box W.Pq (s₁ - 1) b W.Qq c (l₁ + 1) = 0 := by
  have hbl : b ≤ l := hbc.trans hc.le
  have hcs : s ≤ c := hb.le.trans hbc
  have hs := W.hs
  have hl := W.hl
  have sθ := W.sθ
  have hab : s₁ - 1 ≤ b := by linarith
  have hcd : c ≤ l₁ + 1 := by linarith
  have Fn : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc s b, W.Fq b r t = φ (W.Yy b r t) ∧ ‖W.Yy b r t‖ ≤ 1 ∧ jm m₂ (W.Yy b r t) < 0 := fun r hr t ht =>
    ⟨W.F_ge ht.1, W.Yy_facts hb hbl nb hr ht⟩
  have Gn : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc c l, W.Gq c r t = φ (W.Zz c r t) ∧ ‖W.Zz c r t‖ ≤ 1 ∧ 0 < jm m₂ (W.Zz c r t) := fun r hr t ht =>
    ⟨W.G_le ht.2, W.Zz_facts hc hcs nc hr ht⟩
  -- every value is in the closed disc or on its ray
  have Fc : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (s₁ - 1) b, ‖W.Fq b r t‖ ≤ 1 ∨ jm m (W.Fq b r t) < 0 := fun r hr t ht => by
    rcases le_total s t with h | h
    · obtain ⟨e, n, -⟩ := Fn r hr t ⟨h, ht.2⟩
      rw [e]; exact Or.inl (W.φ1 _ (mem_closedBall_zero_iff.2 n))
    · rw [W.F_le h]
      rcases le_total s₁ t with h' | h'
      · rw [W.P_ge h']; exact Or.inl (W.q1 t ⟨h', by linarith [W.hsl]⟩)
      · rw [W.jP h']; exact Or.inr (by linarith)
  have Gc : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc c (l₁ + 1), ‖W.Gq c r t‖ ≤ 1 ∨ 0 < jm m (W.Gq c r t) := fun r hr t ht => by
    rcases le_total t l with h | h
    · obtain ⟨e, n, -⟩ := Gn r hr t ⟨ht.1, h⟩
      rw [e]; exact Or.inl (W.φ1 _ (mem_closedBall_zero_iff.2 n))
    · rw [W.G_ge h]
      rcases le_total t l₁ with h' | h'
      · rw [W.Q_le h']; exact Or.inl (W.q1 t ⟨by linarith [W.hsl], h'⟩)
      · rw [W.jQ h']; exact Or.inr (by linarith)
  -- the two outer ends
  have Fa : ∀ r, W.Fq b r (s₁ - 1) = W.Pq (s₁ - 1) := fun r => W.F_le (by linarith)
  have Gd' : ∀ r, W.Gq c r (l₁ + 1) = W.Qq (l₁ + 1) := fun r => W.G_ge (by linarith)
  have n0 := W.nP (t := s₁ - 1) (by linarith)
  have n1 := W.nQ (t := l₁ + 1) (by linarith)
  have j0 := W.jP (t := s₁ - 1) (by linarith)
  have j1 := W.jQ (t := l₁ + 1) (by linarith)
  -- the two inner ends
  have mb : ∀ r ∈ Icc (0 : ℝ) 1, W.Yy b r b ∈ ball (0 : ℂ) 1 := fun r hr => by
    rw [W.Yy_b hb]; exact mem_ball_zero_iff.2 (mix_lt hr Xb (by rw [W.pp_norm.1]; norm_num))
  have mc : ∀ r ∈ Icc (0 : ℝ) 1, W.Zz c r c ∈ ball (0 : ℂ) 1 := fun r hr => by
    rw [W.Zz_c hc]; exact mem_ball_zero_iff.2 (mix_lt hr Xc (by rw [W.pp_norm.2]; norm_num))
  have bI : b ∈ Icc s b := ⟨hb.le, le_rfl⟩
  have cI : c ∈ Icc c l := ⟨le_rfl, hc.le⟩
  have p0 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc c (l₁ + 1), W.Fq b r (s₁ - 1) ≠ W.Gq c r t := fun r hr t ht e => by
    rw [Fa] at e
    rcases Gc r hr t ht with h | h
    · rw [← e] at h; linarith
    · rw [← e, j0] at h; linarith
  have q1 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (s₁ - 1) b, W.Fq b r x ≠ W.Gq c r (l₁ + 1) := fun r hr x hx e => by
    rw [Gd'] at e
    rcases Fc r hr x hx with h | h
    · rw [e] at h; linarith
    · rw [e, j1] at h; linarith
  have p1 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc c (l₁ + 1), W.Fq b r b ≠ W.Gq c r t := fun r hr t ht e => by
    obtain ⟨e1, n2, j2⟩ := Fn r hr b bI
    rw [e1] at e
    rcases le_or_gt t l with h | h
    · obtain ⟨e3, n3, j3⟩ := Gn r hr t ⟨ht.1, h⟩
      rw [e3] at e
      have h1 := W.φs _ (mem_closedBall_zero_iff.2 n3) (e ▸ ⟨_, mb r hr, rfl⟩)
      have h2 := W.φi (mb r hr) h1 e
      rw [h2] at j2; linarith
    · rw [W.G_ge h.le] at e
      rcases le_or_gt t l₁ with h' | h'
      · rw [W.Q_le h'] at e
        exact absurd (W.off t ⟨by linarith [W.hsl], h'⟩ (e ▸ ⟨_, mb r hr, rfl⟩)).2 (not_le.2 h)
      · have := W.nQ h'
        rw [← e] at this
        linarith [W.φ1 _ (mem_closedBall_zero_iff.2 n2)]
  have q0 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (s₁ - 1) b, W.Fq b r x ≠ W.Gq c r c := fun r hr x hx e => by
    obtain ⟨e1, n2, j2⟩ := Gn r hr c cI
    rw [e1] at e
    rcases le_or_gt s x with h | h
    · obtain ⟨e3, n3, j3⟩ := Fn r hr x ⟨h, hx.2⟩
      rw [e3] at e
      have h1 := W.φs _ (mem_closedBall_zero_iff.2 n3) (e ▸ ⟨_, mc r hr, rfl⟩)
      have h2 := W.φi h1 (mc r hr) e
      rw [h2] at j3; linarith
    · rw [W.F_le h.le] at e
      rcases le_or_gt s₁ x with h' | h'
      · rw [W.P_ge h'] at e
        exact absurd (W.off x ⟨h', by linarith [W.hsl]⟩ (e ▸ ⟨_, mc r hr, rfl⟩)).1 (not_le.2 h)
      · have := W.nP h'
        rw [e] at this
        linarith [W.φ1 _ (mem_closedBall_zero_iff.2 n2)]
  have cF := W.F_cont hb hbl nb
  have cG := W.G_cont hc hcs nc
  have k := box_hom hab hcd cF cG p0 p1 q0 q1
  have o0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have sl : ∀ (r : ℝ), r ∈ Icc (0 : ℝ) 1 → ContinuousOn (W.Fq b r) (Icc (s₁ - 1) b) ∧ ContinuousOn (W.Gq c r) (Icc c (l₁ + 1)) := fun r hr =>
    ⟨cF.comp (f := fun t => (r, t)) (by fun_prop) fun t ht => ⟨hr, ht⟩, cG.comp (f := fun t => (r, t)) (by fun_prop) fun t ht => ⟨hr, ht⟩⟩
  -- the start of the homotopy
  have E0 : EqOn W.Pq (W.Fq b 0) (Icc (s₁ - 1) b) := fun t ht => by
    rcases le_total s t with h | h
    · rw [W.F_ge h, W.P_ge (hs.trans h), W.lift t ⟨h, ht.2.trans hbl⟩]; unfold Yy; rw [mix_zero]
    · rw [W.F_le h]
  have E1 : EqOn W.Qq (W.Gq c 0) (Icc c (l₁ + 1)) := fun t ht => by
    rcases le_total t l with h | h
    · rw [W.G_le h, W.Q_le (h.trans hl), W.lift t ⟨hcs.trans ht.1, h⟩]; unfold Zz; rw [mix_zero]
    · rw [W.G_ge h]
  have g0 : Gd (W.Fq b 0) (s₁ - 1) b (W.Gq c 0) c (l₁ + 1) := ⟨hab, hcd, (sl 0 o0).1, (sl 0 o0).2, p0 0 o0, p1 0 o0, q0 0 o0, q1 0 o0⟩
  obtain ⟨g1, e1⟩ := gd_congr g0 E0 E1
  refine ⟨g1, e1.trans (k.trans ?_)⟩
  -- the end of the homotopy
  have Fu : ∀ t ∈ Icc (s₁ - 1) b, jm m (W.Fq b 1 t) ≤ 1 / 8 := fun t ht => by
    rcases le_total s t with h | h
    · obtain ⟨e, n, j⟩ := Fn 1 o1 t ⟨h, ht.2⟩
      rw [e]; linarith [(abs_le.1 (W.jφ n)).2]
    · rw [W.F_le h]
      rcases le_total s₁ t with h' | h'
      · have h1 := (abs_le.1 ((jm_le W.hm _).trans (W.n1 t ⟨h', h⟩))).2
        have h2 := W.jP (t := s₁) le_rfl
        rw [W.P_ge le_rfl] at h2
        rw [jm_sub, h2] at h1
        rw [W.P_ge h']; linarith
      · rw [W.jP h']; linarith
  have Gl : ∀ t ∈ Icc c (l₁ + 1), -(1 / 8) ≤ jm m (W.Gq c 1 t) := fun t ht => by
    rcases le_total t l with h | h
    · obtain ⟨e, n, j⟩ := Gn 1 o1 t ⟨ht.1, h⟩
      rw [e]; linarith [(abs_le.1 (W.jφ n)).1]
    · rw [W.G_ge h]
      rcases le_total t l₁ with h' | h'
      · have h1 := (abs_le.1 ((jm_le W.hm _).trans (W.n2 t ⟨h, h'⟩))).1
        have h2 := W.jQ (t := l₁) le_rfl
        rw [W.Q_le le_rfl] at h2
        rw [jm_sub, h2] at h1
        rw [W.Q_le h']; linarith
      · rw [W.jQ h']; linarith
  have Fb : jm m (W.Fq b 1 b) ≤ -(3 / 8) := by
    obtain ⟨e, n, -⟩ := Fn 1 o1 b bI
    have h1 := (abs_le.1 (W.jφ n)).2
    rw [e]
    rw [W.Yy_b hb, mix_one, W.jpp.1] at h1
    rw [W.Yy_b hb, mix_one]; linarith
  have Gb : 3 / 8 ≤ jm m (W.Gq c 1 c) := by
    obtain ⟨e, n, -⟩ := Gn 1 o1 c cI
    have h1 := (abs_le.1 (W.jφ n)).1
    rw [e]
    rw [W.Zz_c hc, mix_one, W.jpp.2] at h1
    rw [W.Zz_c hc, mix_one]; linarith
  refine box_half W.hm hab hcd (sl 1 o1).1 (sl 1 o1).2 (fun t ht => ?_) (fun t ht => ?_) (fun x hx => ?_) fun x hx => ?_
  · rw [Fa, j0]; linarith [Gl t ht]
  · linarith [Gl t ht]
  · linarith [Fu x hx]
  · rw [Gd', j1]; linarith [Fu x hx]

/-- **No winding near the two ends of the cut.** -/
theorem zero : ∃ b₀ > s, ∃ c₀ < l, b₀ ≤ c₀ ∧ ∀ b ∈ Ioo s b₀, ∀ c ∈ Ioo c₀ l, ‖X b‖ < 1 → ‖X c‖ < 1 →
    ∃ a₀ > s₁, ∃ d₀ < l₁, ∀ a ∈ Ioo s₁ a₀, ∀ d ∈ Ioo d₀ l₁, a ≤ b → c ≤ d → Gd q a b q c d → box q a b q c d = 0 := by
  have hsl := W.hsl
  have hs := W.hs
  have hl := W.hl
  have sθ := W.sθ
  have cj : ContinuousOn (fun t => jm m₂ (X t)) (Icc s l) := (jm_cont m₂).comp_continuousOn W.Xc
  have h1 : ∀ᶠ t in 𝓝[Icc s l] s, jm m₂ (X t) < 0 := (cj s ⟨le_rfl, hsl.le⟩).eventually (gt_mem_nhds (by show jm m₂ (X s) < 0; rw [W.jXs]; linarith [W.sθ₂]))
  have h2 : ∀ᶠ t in 𝓝[Icc s l] l, 0 < jm m₂ (X t) := (cj l ⟨hsl.le, le_rfl⟩).eventually (lt_mem_nhds (by show 0 < jm m₂ (X l); rw [W.jXl]; exact W.sθ₂))
  obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.1 h1
  obtain ⟨ε', hε', h4⟩ := Metric.mem_nhdsWithin_iff.1 h2
  refine ⟨min (s + ε) ((s + l) / 2), lt_min (by linarith) (by linarith), max (l - ε') ((s + l) / 2), max_lt (by linarith) (by linarith),
    (min_le_right _ _).trans (le_max_right _ _), fun b hb c hc Xb Xc => ?_⟩
  have hb1 := hb.2.trans_le (min_le_left _ _)
  have hb2 := hb.2.trans_le (min_le_right _ _)
  have hc1 := (le_max_left _ _).trans_lt hc.1
  have hc2 := (le_max_right _ _).trans_lt hc.1
  have hbc : b ≤ c := by linarith
  have nb : ∀ t ∈ Icc s b, jm m₂ (X t) < 0 := fun t ht => h3 ⟨by rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2], ht.1, by linarith [ht.2]⟩
  have nc : ∀ t ∈ Icc c l, 0 < jm m₂ (X t) := fun t ht => h4 ⟨by rw [mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1], by linarith [ht.1], ht.2⟩
  obtain ⟨g, k⟩ := W.flat hb.1 hbc hc.2 nb nc Xb Xc
  have sI : s₁ ∈ Icc s₁ l₁ := ⟨le_rfl, W.s_lt.le⟩
  have lI : l₁ ∈ Icc s₁ l₁ := ⟨W.s_lt.le, le_rfl⟩
  have csb : s₁ < c := by linarith [hb.1]
  have bl : b < l₁ := by linarith [hc.2]
  have Qn : ∀ t ∈ Icc c (l₁ + 1), ‖W.Qq t‖ ≤ 1 ∨ 0 < jm m (W.Qq t) := fun t ht => by
    rcases le_total t l₁ with h | h
    · rw [W.Q_le h]; exact Or.inl (W.q1 t ⟨csb.le.trans ht.1, h⟩)
    · rw [W.jQ h]; exact Or.inr (by linarith)
  have Pn : ∀ t ∈ Icc (s₁ - 1) b, ‖W.Pq t‖ ≤ 1 ∨ jm m (W.Pq t) < 0 := fun t ht => by
    rcases le_total s₁ t with h | h
    · rw [W.P_ge h]; exact Or.inl (W.q1 t ⟨h, ht.2.trans bl.le⟩)
    · rw [W.jP h]; exact Or.inr (by linarith)
  have cQ : ContinuousOn W.Qq (Icc c (l₁ + 1)) := g.cQ
  have cP : ContinuousOn W.Pq (Icc (s₁ - 1) b) := g.cP
  obtain ⟨δ, hδ, o1⟩ := off_near W.hq sI cQ fun t ht e => by
    rcases le_or_gt t l₁ with h | h
    · rw [W.Q_le h] at e; exact W.rs t ⟨csb.trans_le ht.1, h⟩ e.symm
    · have h5 := W.jQ h.le
      have h6 := W.jP (t := s₁) le_rfl
      rw [W.P_ge le_rfl, e, h5] at h6; linarith
  obtain ⟨δ', hδ', o2⟩ := off_near W.hq lI cP fun t ht e => by
    rcases le_or_gt s₁ t with h | h
    · rw [W.P_ge h] at e; exact W.rl t ⟨h, ht.2.trans_lt bl⟩ e.symm
    · have h5 := W.jP h.le
      have h6 := W.jQ (t := l₁) le_rfl
      rw [W.Q_le le_rfl, e, h5] at h6; linarith
  refine ⟨s₁ + δ, by linarith, l₁ - δ', by linarith, fun a ha d hd hab hcd gq => ?_⟩
  have eP : EqOn W.Pq q (Icc a b) := fun t ht => W.P_ge (ha.1.le.trans ht.1)
  have eQ : EqOn W.Qq q (Icc c d) := fun t ht => W.Q_le (ht.2.trans hd.2.le)
  -- the past before `a` is off the future
  have z1 : ∀ x ∈ Icc (s₁ - 1) a, ∀ t ∈ Icc c (l₁ + 1), W.Pq x ≠ W.Qq t := fun x hx t ht => by
    rcases le_or_gt s₁ x with h | h
    · rw [W.P_ge h]; exact o1 x ⟨h, by linarith [hx.2]⟩ (by rw [abs_of_nonneg (by linarith)]; linarith [hx.2, ha.2]) t ht
    · intro e
      rcases Qn t ht with h5 | h5
      · rw [← e] at h5; linarith [W.nP h]
      · rw [← e, W.jP h.le] at h5; linarith
  have z2 : ∀ x ∈ Icc (s₁ - 1) b, ∀ t ∈ Icc d (l₁ + 1), W.Pq x ≠ W.Qq t := fun x hx t ht => by
    rcases le_or_gt t l₁ with h | h
    · rw [W.Q_le h]; exact (o2 t ⟨by linarith [ht.1], h⟩ (by rw [abs_of_nonpos (by linarith)]; linarith [ht.1, hd.1]) x hx).symm
    · intro e
      rcases Pn x hx with h5 | h5
      · rw [e] at h5; linarith [W.nQ h]
      · rw [e, W.jQ h.le] at h5; linarith
  have sa : s₁ - 1 ≤ a := by linarith [ha.1]
  have dl : d ≤ l₁ + 1 := by linarith [hd.2]
  have aI := left_mem_Icc.2 hab
  have dI : d ∈ Icc c (l₁ + 1) := ⟨hcd, dl⟩
  have b1 := box_left g sa hab
  have b2 := box_disj sa g.hcd (g.cP.mono (Icc_subset_Icc le_rfl hab)) g.cQ z1
  have g2 : Gd W.Pq a b W.Qq c (l₁ + 1) := ⟨hab, g.hcd, g.cP.mono (Icc_subset_Icc sa le_rfl), g.cQ, z1 a ⟨sa, le_rfl⟩, g.p1,
    fun x hx => g.q0 x ⟨sa.trans hx.1, hx.2⟩, fun x hx => g.q1 x ⟨sa.trans hx.1, hx.2⟩⟩
  have b3 := box_right g2 hcd dl
  have b4 := box_disj hab dl g2.cP (g.cQ.mono (Icc_subset_Icc hcd le_rfl)) fun x hx t ht => z2 x ⟨sa.trans hx.1, hx.2⟩ t ht
  have b5 := (gd_congr gq eP eQ).2
  rw [← b5]
  rw [b1, b2, b3, b4] at k
  simpa using k

end IGBlueprint.Lib.N68_4Fin.Win
