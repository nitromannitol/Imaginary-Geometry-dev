import IGBlueprint.Lib.N68_4FinFwe

/-!
# Node 68.4: no winding, from the two directions of the filling

`apart`: no winding if neither seed is in the cell of the other one (in the two directions). If the two blocks overlap, their roots are different, since the past winds around
the later seed when its block begins; the winding is the alternating sum of three windings of `far0`. `near`: no winding in one cell. The value is constant there; it is the
value for a seed before the block, since the path touches its past at once. `two_zero`: no winding for any two seeds.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N68_4Fin

variable {q : ℝ → ℂ} {S S' : Set ℝ} {s l s' l' : ℝ → ℝ} {a b c d : ℝ}

/-- Near a time the path is near its value. -/
theorem Pth.near (h : Pth q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 < r) : ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, |u - t| < δ → q u ∈ ball (q t) r := by
  obtain ⟨δ, h1, h2⟩ := Metric.continuousOn_iff.1 h.cont t ht r hr
  exact ⟨δ, h1, fun u hu h3 => h2 u hu h3⟩

namespace Fw

variable (X : Fw q S s l)
include X

/-- **The path touches its past at the beginning of the block.** -/
theorem touch (hc : c ∈ S) {ε : ℝ} (hε : 0 < ε) : ∃ b₁ ∈ S, ∃ b₂ ∈ S, b₁ ∈ Ioo (s c - ε) (s c) ∧ b₂ ∈ Ioo (s c) c ∧ Mq q b₁ c = Mq q b₂ c := by
  have hs0 := X.s0 hc
  have hm := X.mem c hc
  have rc := X.reg c hc
  have hsI : s c ∈ Icc (0 : ℝ) 1 := ⟨hs0.le, by linarith [rc.1.2]⟩
  have hne : 0 < ‖q c - q (s c)‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => by have := rc.2 _ hsI e.symm; linarith)
  obtain ⟨δ, hδ, h1⟩ := X.pth.near hsI (half_pos hne)
  obtain ⟨p, hp, p', hp', p0, e, hoff⟩ := X.tch c hc (min (min ε δ) (c - s c)) (lt_min (lt_min hε hδ) (by linarith))
  have k1 : min (min ε δ) (c - s c) ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : min (min ε δ) (c - s c) ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : min (min ε δ) (c - s c) ≤ c - s c := min_le_right _ _
  have hp'I : p' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp'.1], by linarith [hp'.2, rc.1.2]⟩
  have hpI : p ∈ Icc (0 : ℝ) 1 := ⟨p0, by linarith [hp.2, hsI.2]⟩
  -- a ball at the common point which the later path does not meet
  obtain ⟨ρ, hρ, h2⟩ : ∃ ρ > 0, ∀ t ∈ Icc c 2, qx q t ∉ ball (q p) ρ := by
    have hK : IsClosed (qx q '' Icc c 2) := (isCompact_Icc.image X.pth.qx_cont).isClosed
    have hn : q p ∈ (qx q '' Icc c 2)ᶜ := by
      rintro ⟨t, ht, e'⟩
      rcases le_or_gt t 1 with h | h
      · rw [qx_mid ⟨rc.1.1.trans ht.1, h⟩] at e'; exact hoff t ⟨ht.1, h⟩ e'.symm
      · have := X.pth.norm_high h
        rw [e'] at this; exact absurd (X.pth.disc p hpI) this.not_ge
    obtain ⟨ρ, hρ, h3⟩ := Metric.isOpen_iff.1 hK.isOpen_compl _ hn
    exact ⟨ρ, hρ, fun t ht h4 => h3 h4 ⟨t, ht, rfl⟩⟩
  obtain ⟨δ₁, hδ₁, n1⟩ := X.pth.near hpI hρ
  obtain ⟨δ₂, hδ₂, n2⟩ := X.pth.near hp'I hρ
  obtain ⟨b₁, m1, i1⟩ := X.pick (x := p) (y := min (s c) (p + δ₁)) p0 (lt_min hp.2 (by linarith)) ((min_le_left _ _).trans hsI.2)
  obtain ⟨b₂, m2, i2⟩ := X.pick (x := p') (y := min c (min (p' + δ₂) (s c + δ))) hp'I.1
    (lt_min (by linarith [hp'.2]) (lt_min (by linarith) (by linarith [hp'.2]))) ((min_le_left _ _).trans rc.1.2)
  have i1' := lt_min_iff.1 i1.2
  have i2' := lt_min_iff.1 i2.2
  have i3' := lt_min_iff.1 i2'.2
  refine ⟨b₁, m1, b₂, m2, ⟨by linarith [hp.1, i1.1], i1'.1⟩, ⟨by linarith [hp'.1, i2.1], i2'.1⟩, ?_⟩
  have hb : b₁ ≤ b₂ := by linarith [i1'.1, i2.1, hp'.1]
  have r1 := X.reg b₁ m1
  have r2 := X.reg b₂ m2
  have c2 : c ≤ 2 := rc.1.2.trans (by norm_num)
  have q1 : q b₁ ∈ ball (q p) ρ := n1 _ r1.1 (by rw [abs_lt]; constructor <;> linarith [i1.1, i1'.2])
  have q2 : q b₂ ∈ ball (q p) ρ := by rw [e]; exact n2 _ r2.1 (by rw [abs_lt]; constructor <;> linarith [i2.1, i3'.1])
  -- the piece between the seeds stays near the root
  have near : ∀ t ∈ Icc b₁ b₂, q t ∈ ball (q (s c)) (‖q c - q (s c)‖ / 2) := fun t ht =>
    h1 t ⟨r1.1.1.trans ht.1, ht.2.trans r2.1.2⟩ (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, i1.1, hp.1, i3'.2])
  have hsub : Icc b₁ b₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc r1.1.1 r2.1.2
  let E : ℝ → ℂ := fun t => q b₂ + (t : ℂ) * (q b₁ - q b₂)
  have hE : ∀ {x : ℂ} {r : ℝ}, q b₁ ∈ ball x r → q b₂ ∈ ball x r → ∀ t ∈ Icc (0 : ℝ) 1, E t ∈ ball x r := fun h h' t ht => by
    have h3 := (convex_ball _ _) h' h (sub_nonneg.2 ht.2) ht.1 (by ring)
    have e' : (1 - t) • q b₂ + t • q b₁ = E t := by show _ = q b₂ + (t : ℂ) * (q b₁ - q b₂); rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
    rwa [e'] at h3
  have hEc : Continuous E := by show Continuous fun t : ℝ => q b₂ + (t : ℂ) * (q b₁ - q b₂); fun_prop
  have E0 : E 0 = q b₂ := by show q b₂ + ((0 : ℝ) : ℂ) * _ = _; simp
  have E1 : E 1 = q b₁ := by show q b₂ + ((1 : ℝ) : ℂ) * _ = _; simp
  have t1 := near b₁ ⟨le_rfl, hb⟩
  have t2 := near b₂ ⟨hb, le_rfl⟩
  have loop : ∀ w, w ∉ ball (q (s c)) (‖q c - q (s c)‖ / 2) → inc (fun t => q t - w) b₁ b₂ + inc (fun t => E t - w) 0 1 = 0 := fun w hw => by
    obtain ⟨L, h3, h4⟩ := log_open (E := ℂ) (F := fun z => z - w) isOpen_ball (convex_ball (q (s c)) (‖q c - q (s c)‖ / 2)) (by fun_prop)
      fun z hz e' => hw (sub_eq_zero.1 e' ▸ hz)
    rw [inc_of_log h3 h4 (X.pth.cont.mono hsub) near hb, inc_of_log h3 h4 hEc.continuousOn (hE t1 t2) zero_le_one, E0, E1]; ring
  have b0 : box E 0 1 (qx q) c 2 = 0 := box_disj zero_le_one c2 hEc.continuousOn X.pth.qx_cont.continuousOn fun t ht u hu e' => h2 u hu (e' ▸ hE q1 q2 t ht)
  have b1 := box_loop (P₁ := q) (P₂ := E) (Q := qx q) (c := c) (d := 2) E0.symm E1
  have w1 : qx q c ∉ ball (q (s c)) (‖q c - q (s c)‖ / 2) := by
    rw [qx_mid rc.1, mem_ball, dist_eq_norm]; linarith
  have w2 : qx q 2 ∉ ball (q (s c)) (‖q c - q (s c)‖ / 2) := by
    rw [X.pth.high (by norm_num), ea_zero, mem_ball, dist_eq_norm, mul_one]
    have h3 := X.pth.disc _ rc.1
    have h4 := X.pth.disc _ hsI
    have h5 := norm_sub_le (q c) (q (s c))
    have h6 := norm_sub_norm_le ((2 : ℝ) : ℂ) (q (s c))
    have h7 : ‖((2 : ℝ) : ℂ)‖ = 2 := by simp
    linarith
  rw [loop _ w1, loop _ w2, b0, sub_zero, add_zero] at b1
  have G2 := X.pth.gd r2 rc i2'.1
  have g1 := (X.pth.gd r1 rc (by linarith [i1'.1])).p1
  have G := gd_sub G2 (m := b₁) (n := b₂) ⟨by linarith [r1.1.1], hb⟩ ⟨G2.hab, le_rfl⟩ hb g1 G2.p1
  have b2 := (gd_congr G (P' := q) (Q' := qx q) (fun t ht => (qx_mid (hsub ht)).symm) fun _ _ => rfl).2
  have b3 := box_left G2 (m := b₁) (by linarith [r1.1.1]) hb
  unfold Mq
  rw [b3, ← b2, b1, add_zero]

end Fw

namespace Twd

variable (T : Twd q S s l S' s' l')
include T

/-- **Twd overlapping blocks have different roots.** -/
theorem roots (hb : b ∈ S) (hc : c ∈ S) (hbs : b < s c) (h1 : s c ≤ 1 - s' (1 - b)) (h2 : 1 - s' (1 - b) < c) : q (1 - l' (1 - b)) ≠ q (s c) := by
  intro e
  have hb' := T.mS hb
  obtain ⟨g, B', -⟩ := T.Y.cell _ hb'
  have B := B'.rev
  have hm := T.Y.mem _ hb'
  have rc := T.X.reg c hc
  have hL1 := T.Y.l1 hb'
  have offc := B.reg_off rc fun h => by linarith [h.2]
  have nz : ∀ {x y : ℝ}, 0 ≤ x → y < c → Nz (fun t => q t - q c) x y := fun hx hy =>
    nz_left (T.X.pth.cont.mono (Icc_subset_Icc hx (by linarith [rc.1.2]))) fun t ht e' => by
      have := rc.2 t ⟨hx.trans ht.1, by linarith [ht.2, rc.1.2]⟩ e'; linarith [ht.2]
  obtain ⟨t₀, ht₀, e₀, hne⟩ := T.X.turn c hc
  have hsc := (T.X.mem c hc).1
  rcases le_or_gt (1 - l' (1 - b)) t₀ with h | h
  · exact hne (B.loop_zero T.X.pth.cont offc h ht₀.2.le h1 e₀)
  · obtain ⟨κ, θ, -, k1, k2, k3, k4, k5⟩ := T.X.free c hc (1 - l' (1 - b)) ⟨by linarith, by linarith⟩
    have i1 := loop_free h.le (T.X.pth.cont.mono (Icc_subset_Icc ht₀.1 (by linarith [rc.1.2])))
      (fun t ht => T.X.pth.disc t ⟨ht₀.1.trans ht.1, by linarith [ht.2, rc.1.2]⟩) (e₀.trans e.symm) k1 k4 fun t ht u hu => k5 t ht u ⟨ht₀.1.trans hu.1, hu.2⟩
    rw [k3] at i1
    have i2 := B.loop_zero T.X.pth.cont offc le_rfl (by linarith) h1 e
    have i3 := inc_add (nz ht₀.1 hsc) h.le (by linarith : 1 - l' (1 - b) ≤ s c)
    exact hne (by rw [← i3, i1, i2, add_zero])

/-- **No winding for two seeds in different cells**, in the two directions. -/
theorem apart (hb : b ∈ S) (hc : c ∈ S) (hbs : b < s c) (h2 : 1 - s' (1 - b) < c) : Mq q b c = 0 := by
  rcases lt_or_ge (1 - s' (1 - b)) (s c) with h1 | h1
  · exact T.far0 hb hc h1
  have hb' := T.mS hb
  have hne := T.roots hb hc hbs h1 h2
  have hm := T.Y.mem _ hb'
  have hmc := T.X.mem c hc
  have hY0 := T.Y.s0 hb'
  have hY1 := T.Y.l1 hb'
  have hX0 := T.X.s0 hc
  have hX1 := T.X.l1 hc
  have hd : 0 < ‖q (1 - l' (1 - b)) - q (s c)‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨δ₁, hδ₁, n1⟩ := T.X.pth.near (t := 1 - l' (1 - b)) ⟨by linarith, by linarith⟩ (half_pos hd)
  obtain ⟨δ₂, hδ₂, n2⟩ := T.X.pth.near (t := l c) ⟨by linarith, hX1.le⟩ (half_pos hd)
  obtain ⟨b₁, mb₁, x1, x1'⟩ := T.X.pick (x := max 0 (1 - l' (1 - b) - δ₁)) (y := 1 - l' (1 - b)) (le_max_left _ _) (max_lt (by linarith) (by linarith)) (by linarith)
  obtain ⟨b₂, mb₂, x2, x2'⟩ := T.X.pick (x := 1 - l' (1 - b)) (y := min b (1 - l' (1 - b) + δ₁)) (by linarith) (lt_min (by linarith) (by linarith))
    ((min_le_left _ _).trans (T.X.reg b hb).1.2)
  obtain ⟨c₂, mc₂, y2, y2'⟩ := T.X.pick (x := max c (l c - δ₂)) (y := l c) ((T.X.reg c hc).1.1.trans (le_max_left _ _)) (max_lt hmc.2 (by linarith)) hX1.le
  obtain ⟨c₁, mc₁, y1, y1'⟩ := T.X.pick (x := l c) (y := min 1 (l c + δ₂)) (by linarith) (lt_min hX1 (by linarith)) (min_le_left _ _)
  have x1a := max_lt_iff.1 x1
  have x2a := lt_min_iff.1 x2'
  have y2a := max_lt_iff.1 y2
  have y1a := lt_min_iff.1 y1'
  -- the blocks of the new seeds
  have z1 : 1 - s' (1 - b₁) < 1 - l' (1 - b) := by
    have h3 := T.Y.mem _ (T.mS mb₁)
    rcases T.Y.dis _ hb' _ (T.mS mb₁) with h | h | h
    · linarith [h.2]
    · linarith
    · linarith
  have z2 : s' (1 - b₂) = s' (1 - b) := (T.Y.same hb' (T.mS mb₂) (by linarith [x2a.1]) (by linarith)).1
  have w2 : s c₂ = s c := (T.X.same hc mc₂ (by linarith) y2').1
  have w1 : l c < s c₁ := by
    have h3 := T.X.mem _ mc₁
    rcases T.X.dis _ hc _ mc₁ with h | h | h
    · linarith [h.2]
    · exact h
    · linarith
  have f1 := T.far0 mb₁ mc₂ (by linarith)
  have f2 := T.far0 mb₂ mc₁ (by linarith)
  have f3 := T.far0 mb₁ mc₁ (by linarith)
  have r1 := T.X.reg _ mb₁
  have r2 := T.X.reg _ mb₂
  have t1 := T.X.reg _ mc₁
  have t2 := T.X.reg _ mc₂
  have hbb : b₁ ≤ b₂ := by linarith
  have hcc : c₂ ≤ c₁ := by linarith
  have hbc : b₂ < c₂ := by linarith [x2a.1]
  have G := T.X.pth.gd r2 t2 hbc
  have G' := T.X.pth.gd r2 t1 (by linarith)
  have a1 := box_left G (m := b₁) (by linarith [r1.1.1]) hbb
  have a2 := box_left G' (m := b₁) (by linarith [r1.1.1]) hbb
  have G1 := gd_sub G (m := b₁) (n := b₂) ⟨by linarith [r1.1.1], hbb⟩ ⟨G.hab, le_rfl⟩ hbb (T.X.pth.gd r1 t2 (by linarith)).p1 G.p1
  have a3 := box_right G1 hcc (by linarith [t1.1.2])
  have a4 : box (qx q) b₁ b₂ (qx q) c₂ c₁ = 0 := by
    refine box_disj hbb hcc T.X.pth.qx_cont.continuousOn T.X.pth.qx_cont.continuousOn fun t ht u hu e => ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨r1.1.1.trans ht.1, ht.2.trans r2.1.2⟩
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨t2.1.1.trans hu.1, hu.2.trans t1.1.2⟩
    rw [qx_mid ht', qx_mid hu'] at e
    have h3 := n1 t ht' (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, x2a.2])
    have h4 := n2 u hu' (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, y1a.2])
    rw [(T.X.root c hc).1, ← e, mem_ball'] at h4
    rw [mem_ball'] at h3
    have h5 := dist_triangle_right (q (1 - l' (1 - b))) (q (s c)) (q t)
    rw [dist_eq_norm] at h5; linarith
  have m1 := T.moveB hb mb₂ hc h2 x2 (by linarith [x2a.1])
  have m2 := T.X.moveC mb₂ hc mc₂ (by linarith [x2a.1]) (by linarith) y2'
  rw [m1, m2]
  unfold Mq at f1 f2 f3 ⊢
  rw [f1, zero_add] at a1
  rw [f2, f3, zero_add] at a2
  rw [a4, zero_add, ← a2] at a3
  rw [a1, a3]

/-- **No winding for two seeds in one cell.** -/
theorem near (hb : b ∈ S) (hc : c ∈ S) (hbs : s c < b) (hbc : b < c) : Mq q b c = 0 := by
  have hmc := T.X.mem c hc
  obtain ⟨b₁, mb₁, b₂, mb₂, i1, i2, e⟩ := T.X.touch hc (T.X.s0 hc)
  have e1 := T.X.con c hc b hb c hc b₂ mb₂ c hc hbs hbc hmc.2 i2.1 i2.2 hmc.2
  rw [e1, ← e]
  have mb' := T.mS mb₁
  have hm := T.Y.mem _ mb'
  rcases lt_or_ge (1 - s' (1 - b₁)) c with h | h
  · exact T.apart mb₁ hc i1.2 h
  have h' : c < 1 - s' (1 - b₁) := h.lt_of_ne fun e' => (T.Y.ne_ends mb' (T.mS hc)).1 (by linarith)
  rcases lt_or_ge (1 - s' (1 - b₁)) (l c) with h3 | h3
  · -- another seed of the cell of `c` is after the reversed block
    obtain ⟨c', mc', y1, y2⟩ := T.X.pick (x := 1 - s' (1 - b₁)) (y := l c) (by linarith [(T.X.reg c hc).1.1]) h3 (T.X.l1 hc).le
    rw [T.X.moveC mb₁ hc mc' i1.2 (by linarith) y2]
    exact T.apart mb₁ mc' (by rw [(T.X.same hc mc' (by linarith) y2).1]; exact i1.2) y1
  · -- the reversed path touches its past at the end of the reversed block
    obtain ⟨c₁, mc₁, c₂, mc₂, j1, j2, e2⟩ := T.Y.touch mb' (T.Y.s0 mb')
    have mc₁' : 1 - c₁ ∈ S := (T.hS _).1 mc₁
    have mc₂' : 1 - c₂ ∈ S := (T.hS _).1 mc₂
    have k1 := T.mq mb₁ mc₁' (by linarith [j1.2])
    have k2 := T.mq mb₁ mc₂' (by linarith [j2.2])
    rw [sub_sub_cancel] at k1 k2
    have k3 := T.Y.con _ mb' (1 - c) (T.mS hc) (1 - b₁) mb' c₂ mc₂ (1 - b₁) mb' (by linarith) (by linarith [i1.2]) hm.2 j2.1 j2.2 hm.2
    rw [T.mq mb₁ hc (by linarith [i1.2]), ← e2, k1] at k3
    rw [neg_injective k3]
    have h4 : l c < s (1 - c₁) := by
      have h5 := T.X.mem _ mc₁'
      rcases T.X.dis _ hc _ mc₁' with h | h | h
      · linarith [h.2, j1.2]
      · exact h
      · linarith [j1.2]
    exact T.apart mb₁ mc₁' (by linarith [i1.2]) (by linarith [j1.2])

/-- **No winding for any two seeds.** -/
theorem two_zero (hb : b ∈ S) (hc : c ∈ S) (hbc : b < c) : Mq q b c = 0 := by
  rcases lt_trichotomy (s c) b with h | h | h
  · exact T.near hb hc h hbc
  · exact absurd h.symm (T.X.ne_ends hc hb).1
  rcases lt_trichotomy (1 - s' (1 - b)) c with h' | h' | h'
  · exact T.apart hb hc h h'
  · exact absurd (by linarith : 1 - c = s' (1 - b)) (T.Y.ne_ends (T.mS hb) (T.mS hc)).1
  · have h1 := T.symm.near (T.mS hc) (T.mS hb) (by linarith) (by linarith)
    rw [T.mq hb hc hbc] at h1
    exact neg_eq_zero.1 h1

end Twd
end IGBlueprint.Lib.N68_4Fin
