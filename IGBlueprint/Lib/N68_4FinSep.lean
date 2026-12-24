import IGBlueprint.Lib.N68_4FinWin

/-!
# Node 68.4: a cut which keeps the end point

`sep_zero`: the path `q` on `[s₁, l₁]` is `φ ∘ X` from the time `s` to its end. Then the piece before a time `b < s` does not wind around the piece after a time `c > s`:
the lift of the second piece is moved to its end point inside the disc.
`Blk.first'`, `Blk.last'`: the lemmas `Blk.first`, `Blk.last` with a bound which does not depend on the second end of the piece of the block.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N68_4Fin

variable {φ : ℂ → ℂ} {q X Q : ℝ → ℂ} {g : ℂ → ℂ} {s₁ l₁ s l a b c d : ℝ}

theorem mix_strict {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hne : x ≠ y) : ‖mix r x y‖ < 1 := by
  have := norm_combo_lt_of_ne hx hy hne (sub_pos.2 h1) h0 (by ring)
  rwa [Complex.real_smul, Complex.real_smul] at this

/-- **No winding across the start of a block which lasts to the end.** -/
theorem sep_zero (hq : ContinuousOn q (Icc s₁ l₁)) (rs : ∀ t ∈ Ioc s₁ l₁, q t ≠ q s₁) (rl : ∀ t ∈ Ico s₁ l₁, q t ≠ q l₁)
    (φc : ContinuousOn φ (closedBall 0 1)) (Xc : ContinuousOn X (Icc s l₁)) (X1 : ∀ t ∈ Icc s l₁, ‖X t‖ ≤ 1) (lift : ∀ t ∈ Icc s l₁, q t = φ (X t))
    (off : ∀ t ∈ Icc s₁ l₁, q t ∈ φ '' ball 0 1 → s ≤ t) (hb : s₁ < b) (hbs : b < s) (hsc : s < c) (hc : c < l₁) (qc : ‖X c‖ < 1)
    (rb : ∀ t ∈ Icc c l₁, q t ≠ q b) :
    ∃ a₀ > s₁, ∃ d₀ < l₁, ∀ a ∈ Ioo s₁ a₀, ∀ d ∈ Ioo d₀ l₁, a ≤ b → c ≤ d → Gd q a b q c d → box q a b q c d = 0 := by
  have h1 : s₁ < l₁ := by linarith
  have lI : l₁ ∈ Icc s l₁ := ⟨by linarith, le_rfl⟩
  -- a value of the homotopy on the first piece
  have key : ∀ x ∈ Icc s₁ b, ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc c l₁, q x = φ (mix r (X t) (X l₁)) → r = 0 ∧ q x = q t := fun x hx r hr t ht e => by
    have tI : t ∈ Icc s l₁ := ⟨by linarith [ht.1], ht.2⟩
    have xI : x ∈ Icc s₁ l₁ := ⟨hx.1, by linarith [hx.2]⟩
    have xl : q x ≠ q l₁ := rl x ⟨hx.1, by linarith [hx.2]⟩
    have inn : ‖mix r (X t) (X l₁)‖ < 1 → False := fun h => by
      have := off x xI (e ▸ ⟨_, mem_ball_zero_iff.2 h, rfl⟩)
      linarith [hx.2]
    rcases hr.1.eq_or_lt with h | h
    · rw [← h, mix_zero, ← lift t tI] at e; exact ⟨h.symm, e⟩
    · exfalso
      by_cases hne : X t = X l₁
      · rw [hne, mix_self, ← lift l₁ lI] at e; exact xl e
      · rcases hr.2.eq_or_lt with h2 | h2
        · rw [h2, mix_one, ← lift l₁ lI] at e; exact xl e
        · exact inn (mix_strict h h2 (X1 t tI) (X1 l₁ lI) hne)
  have cP : ContinuousOn q (Icc s₁ b) := hq.mono (Icc_subset_Icc le_rfl (by linarith))
  have cQ : ContinuousOn q (Icc c l₁) := hq.mono (Icc_subset_Icc (by linarith) le_rfl)
  have cM : ContinuousOn (fun p : ℝ × ℝ => φ (mix p.1 (X p.2) (X l₁))) (Icc 0 1 ×ˢ Icc c l₁) :=
    φc.comp (mix_cont continuousOn_fst (Xc.comp continuousOn_snd fun p hp => ⟨by linarith [hp.2.1], hp.2.2⟩) continuousOn_const) fun p hp =>
      mem_closedBall_zero_iff.2 (mix_norm hp.1 (X1 _ ⟨by linarith [hp.2.1], hp.2.2⟩) (X1 _ lI))
  have cI : c ∈ Icc c l₁ := ⟨le_rfl, hc.le⟩
  have lI' : l₁ ∈ Icc c l₁ := ⟨hc.le, le_rfl⟩
  have q0 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc s₁ b, q x ≠ φ (mix r (X c) (X l₁)) := fun r hr x hx e => by
    obtain ⟨rfl, -⟩ := key x hx r hr c cI e
    rw [mix_zero] at e
    have := off x ⟨hx.1, by linarith [hx.2]⟩ (e ▸ ⟨_, mem_ball_zero_iff.2 qc, rfl⟩)
    linarith [hx.2]
  have k := box_hom (F := fun _ => q) (G := fun r t => φ (mix r (X t) (X l₁))) hb.le hc.le (cP.comp continuousOn_snd fun p hp => hp.2) cM
    (fun r hr t ht e => rs t ⟨by linarith [ht.1], ht.2⟩ (key s₁ ⟨le_rfl, hb.le⟩ r hr t ht e).2.symm)
    (fun r hr t ht e => rb t ht (key b ⟨hb.le, le_rfl⟩ r hr t ht e).2.symm) q0
    (fun r hr x hx e => rl x ⟨hx.1, by linarith [hx.2]⟩ (key x hx r hr l₁ lI' e).2)
  have E : EqOn q (fun t => φ (mix 0 (X t) (X l₁))) (Icc c l₁) := fun t ht => by
    show q t = φ (mix 0 (X t) (X l₁)); rw [mix_zero]; exact lift t ⟨by linarith [ht.1], ht.2⟩
  have g0 : Gd q s₁ b q c l₁ := ⟨hb.le, hc.le, cP, cQ, fun t ht e => rs t ⟨by linarith [ht.1], ht.2⟩ e.symm, fun t ht e => rb t ht e.symm,
    fun x hx => by have := q0 0 ⟨le_rfl, zero_le_one⟩ x hx; rwa [mix_zero, ← lift c ⟨hsc.le, hc.le⟩] at this,
    fun x hx => rl x ⟨hx.1, by linarith [hx.2]⟩⟩
  have z : box q s₁ b q c l₁ = 0 := by
    obtain ⟨-, e1⟩ := gd_congr (P := q) (P' := q) (Q := fun t => φ (mix 0 (X t) (X l₁))) (Q' := q) (a := s₁) (b := b) (c := c) (d := l₁)
      ((gd_congr g0 (fun _ _ => rfl) fun t ht => (E ht).symm).1) (fun _ _ => rfl) E
    rw [e1]
    refine k.trans (box_disj hb.le hc.le cP ?_ fun x hx t ht => ?_)
    · simp only [mix_one]; exact continuousOn_const
    · simp only [mix_one]; rw [← lift l₁ lI]; exact rl x ⟨hx.1, by linarith [hx.2]⟩
  obtain ⟨δ, hδ, o1⟩ := off_near hq ⟨le_rfl, h1.le⟩ cQ g0.p0
  obtain ⟨δ', hδ', o2⟩ := off_near hq ⟨h1.le, le_rfl⟩ cP fun t ht e => g0.q1 t ht e.symm
  refine ⟨s₁ + δ, by linarith, l₁ - δ', by linarith, fun a ha d hd hab hcd gq => ?_⟩
  have z1 : ∀ x ∈ Icc s₁ a, ∀ t ∈ Icc c l₁, q x ≠ q t := fun x hx => o1 x ⟨hx.1, by linarith [hx.2]⟩ (by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2, ha.2])
  have z2 : ∀ x ∈ Icc s₁ b, ∀ t ∈ Icc d l₁, q x ≠ q t := fun x hx t ht =>
    (o2 t ⟨by linarith [ht.1], ht.2⟩ (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1, hd.1]) x hx).symm
  have b1 := box_left g0 ha.1.le hab
  have b2 := box_disj ha.1.le hc.le (cP.mono (Icc_subset_Icc le_rfl hab)) cQ z1
  have g2 : Gd q a b q c l₁ := ⟨hab, hc.le, cP.mono (Icc_subset_Icc ha.1.le le_rfl), cQ, z1 a ⟨ha.1.le, le_rfl⟩, g0.p1,
    fun x hx => g0.q0 x ⟨ha.1.le.trans hx.1, hx.2⟩, fun x hx => g0.q1 x ⟨ha.1.le.trans hx.1, hx.2⟩⟩
  have b3 := box_right g2 hcd hd.2.le
  have b4 := box_disj hab hd.2.le g2.cP (cQ.mono (Icc_subset_Icc hcd le_rfl)) fun x hx t ht => z2 x ⟨ha.1.le.trans hx.1, hx.2⟩ t ht
  rw [b1, b2, b3, b4] at z
  simpa using z

namespace Blk

variable (B : Blk q g Q s l)
include B

/-- The path near one end of the block, against the pieces of the block in `[x, y]`. -/
theorem side' {t₀ x y : ℝ} (h0 : ‖Q t₀‖ = 1) (hxy : x ≤ y) (hsub : Icc x y ⊆ Icc s l) (hr : ∀ t ∈ Icc x y, Q t ≠ Q t₀) :
    ∃ ρ > 0, MapsTo Q (Icc x y) (lune (Q t₀) ρ) ∧ ∀ c ∈ Icc x y, ∀ d ∈ Icc x y, ‖Q c‖ < 1 → ‖Q d‖ < 1 → ∀ t ∈ Icc s l, 1 - ρ < (conj (Q t₀) * Q t).re →
      (∀ z ∈ segment ℝ (Q c) (Q d), q t ≠ g z) ∧ (‖Q t‖ < 1 → ∀ z ∈ lune (Q t₀) ρ, q t ≠ g z) := by
  have hcont : ContinuousOn (fun t => (conj (Q t₀) * Q t).re) (Icc x y) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_const.mul (B.Qc.mono hsub))
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, left_mem_Icc.2 hxy⟩ hcont
  have h1 : (conj (Q t₀) * Q m).re < 1 := re_lt h0 (B.Q1 m (hsub hm)) (hr m hm)
  have mQ : MapsTo Q (Icc x y) (lune (Q t₀) (1 - (conj (Q t₀) * Q m).re)) := fun t ht =>
    ⟨mem_closedBall_zero_iff.2 (B.Q1 t (hsub ht)), by have := hmax ht; simp only [mem_ofPred_eq] at this ⊢; linarith⟩
  refine ⟨1 - (conj (Q t₀) * Q m).re, by linarith, mQ, fun c hc d hd qc qd t ht hlt => ⟨fun z hz e => ?_, fun hq z hz e => ?_⟩⟩
  · have z1 : z ∈ ball (0 : ℂ) 1 := (convex_ball _ _).segment_subset (mem_ball_zero_iff.2 qc) (mem_ball_zero_iff.2 qd) hz
    have z2 := (lune_convex _ _).segment_subset (mQ hc) (mQ hd) hz
    rw [B.lift t ht] at e
    have h2 := B.sep _ (mem_closedBall_zero_iff.2 (B.Q1 t ht)) (e ▸ ⟨z, z1, rfl⟩)
    have h3 := B.inj h2 z1 e
    have h4 := z2.2
    rw [← h3] at h4; simp only [mem_ofPred_eq] at h4; linarith
  · rw [B.lift t ht] at e
    have h1' : Q t ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hq
    have h2 := B.sep z hz.1 (e ▸ ⟨_, h1', rfl⟩)
    have h3 := B.inj h1' h2 e
    have h4 := hz.2
    rw [← h3] at h4; simp only [mem_ofPred_eq] at h4; linarith

/-- **The past before a time close to the start of the block**, for all pieces after `c`. -/
theorem first' (hne : Q s ≠ Q l) (hc : c ∈ Ioo s l) (qc : ‖Q c‖ < 1) :
    ∃ m > s, ∀ b ∈ Ioo s m, ‖Q b‖ < 1 → ∀ d ∈ Ico c l, ‖Q d‖ < 1 → box (qx q) (-1) b (qx q) c d = 0 := by
  have hsl : s ≤ l := (hc.1.trans hc.2).le
  have ms := left_mem_Icc.2 hsl
  obtain ⟨ρ, hρ, mQ, hS⟩ := B.side' B.ns hc.2.le (Icc_subset_Icc hc.1.le le_rfl) fun t ht => by
    rcases ht.2.eq_or_lt with h | h
    · rw [h]; exact hne.symm
    · exact B.rs t ⟨hc.1.trans_le ht.1, h⟩
  have h1 : ContinuousWithinAt (fun t => (conj (Q s) * Q t).re) (Icc s l) s := Complex.continuous_re.continuousAt.comp_continuousWithinAt (continuousWithinAt_const.mul (B.Qc s ms))
  have h2 : (conj (Q s) * Q s).re = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, B.ns]; simp
  have h3 : ∀ᶠ t in 𝓝[Icc s l] s, 1 - ρ < (conj (Q s) * Q t).re := h1.eventually (lt_mem_nhds (by show 1 - ρ < (conj (Q s) * Q s).re; rw [h2]; linarith))
  obtain ⟨ε, hε, h4⟩ := Metric.mem_nhdsWithin_iff.1 h3
  refine ⟨min (s + ε) c, lt_min (by linarith) hc.1, fun b hb qb d hd qd => ?_⟩
  have hbc : b < c := hb.2.trans_le (min_le_right _ _)
  have near : ∀ t ∈ Icc s b, 1 - ρ < (conj (Q s) * Q t).re := fun t ht => h4 ⟨by
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2, hb.2, min_le_left (s + ε) c], ht.1, by linarith [ht.2, hc.2]⟩
  have hbI : b ∈ Icc s l := ⟨hb.1.le, by linarith [hc.2]⟩
  have hS' := hS c ⟨le_rfl, hc.2.le⟩ d ⟨hd.1, hd.2.le⟩ qc qd
  have e : EqOn (qx q) (fun t => g (Q t)) (Icc c d) := fun t ht => by
    have ht' : t ∈ Icc s l := ⟨by linarith [hc.1, ht.1], by linarith [hd.2, ht.2]⟩
    rw [qx_mid (B.sub01 ht')]; exact B.lift t ht'
  have qxI : ∀ t ∈ Icc s l, qx q t = q t := fun t ht => qx_mid (B.sub01 ht)
  obtain ⟨G, k⟩ := box_lift (P := qx q) (lune_convex (Q s) ρ) (B.gc.mono inter_subset_left) (a := -1) (b := b) (by linarith [B.s0, hb.1]) hd.1 B.pth.qx_cont.continuousOn
    (B.Qc.mono fun t ht => ⟨by linarith [hc.1, ht.1], by linarith [hd.2, ht.2]⟩) (mQ.mono_left (Icc_subset_Icc le_rfl hd.2.le)) (fun z hz => B.out_ne (Or.inl (by norm_num)) z hz.1)
    (fun z hz => by rw [qxI b hbI]; exact (hS' b hbI (near b ⟨hb.1.le, le_rfl⟩)).2 qb z hz) fun t ht z hz => by
      have zb : z ∈ ball (0 : ℂ) 1 := (convex_ball _ _).segment_subset (mem_ball_zero_iff.2 qc) (mem_ball_zero_iff.2 qd) hz
      rcases lt_or_ge t s with h | h
      · exact B.far_ne (fun h' => absurd h'.1 (not_le.2 h)) z zb
      · have ht' : t ∈ Icc s l := ⟨h, by linarith [ht.2, hbI.2]⟩
        rw [qxI t ht']; exact (hS' t ht' (near t ⟨h, ht.2⟩)).1 z hz
  exact (gd_congr G (P' := qx q) (fun _ _ => rfl) e).2.trans k

/-- **The future after a time close to the end of the block**, for all pieces before `d`. -/
theorem last' (hne : Q s ≠ Q l) (hd : d ∈ Ioo s l) (qd : ‖Q d‖ < 1) :
    ∃ m < l, ∀ b ∈ Ioo m l, ‖Q b‖ < 1 → ∀ c ∈ Ioc s d, ‖Q c‖ < 1 → box (qx q) c d (qx q) b 2 = 0 := by
  have hsl : s ≤ l := (hd.1.trans hd.2).le
  have ml := right_mem_Icc.2 hsl
  obtain ⟨ρ, hρ, mQ, hS⟩ := B.side' B.nl hd.1.le (Icc_subset_Icc le_rfl hd.2.le) fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; exact hne
    · exact B.rl t ⟨h, ht.2.trans_lt hd.2⟩
  have h1 : ContinuousWithinAt (fun t => (conj (Q l) * Q t).re) (Icc s l) l := Complex.continuous_re.continuousAt.comp_continuousWithinAt (continuousWithinAt_const.mul (B.Qc l ml))
  have h2 : (conj (Q l) * Q l).re = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, B.nl]; simp
  have h3 : ∀ᶠ t in 𝓝[Icc s l] l, 1 - ρ < (conj (Q l) * Q t).re := h1.eventually (lt_mem_nhds (by show 1 - ρ < (conj (Q l) * Q l).re; rw [h2]; linarith))
  obtain ⟨ε, hε, h4⟩ := Metric.mem_nhdsWithin_iff.1 h3
  refine ⟨max (l - ε) d, max_lt (by linarith) hd.2, fun b hb qb c hc qc => ?_⟩
  have hbc : d < b := (le_max_right _ _).trans_lt hb.1
  have near : ∀ t ∈ Icc b l, 1 - ρ < (conj (Q l) * Q t).re := fun t ht => h4 ⟨by
    rw [mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
    linarith [ht.1, hb.1, le_max_left (l - ε) d], by linarith [ht.1, hd.1], ht.2⟩
  have hbI : b ∈ Icc s l := ⟨by linarith [hd.1], hb.2.le⟩
  have hS' := hS c ⟨hc.1.le, hc.2⟩ d ⟨hd.1.le, le_rfl⟩ qc qd
  have e : EqOn (qx q) (fun t => g (Q t)) (Icc c d) := fun t ht => by
    have ht' : t ∈ Icc s l := ⟨by linarith [hc.1, ht.1], by linarith [hd.2, ht.2]⟩
    rw [qx_mid (B.sub01 ht')]; exact B.lift t ht'
  have qxI : ∀ t ∈ Icc s l, qx q t = q t := fun t ht => qx_mid (B.sub01 ht)
  obtain ⟨G, k⟩ := box_lift (P := qx q) (lune_convex (Q l) ρ) (B.gc.mono inter_subset_left) (a := b) (b := 2) (by linarith [B.l1, hb.2]) hc.2 B.pth.qx_cont.continuousOn
    (B.Qc.mono fun t ht => ⟨by linarith [hc.1, ht.1], by linarith [hd.2, ht.2]⟩) (mQ.mono_left (Icc_subset_Icc hc.1.le le_rfl))
    (fun z hz => by rw [qxI b hbI]; exact (hS' b hbI (near b ⟨le_rfl, hb.2.le⟩)).2 qb z hz) (fun z hz => B.out_ne (Or.inr (by norm_num)) z hz.1) fun t ht z hz => by
      have zb : z ∈ ball (0 : ℂ) 1 := (convex_ball _ _).segment_subset (mem_ball_zero_iff.2 qc) (mem_ball_zero_iff.2 qd) hz
      rcases lt_or_ge l t with h | h
      · exact B.far_ne (fun h' => absurd h'.2 (not_le.2 h)) z zb
      · have ht' : t ∈ Icc s l := ⟨by linarith [ht.1, hbI.1], h⟩
        rw [qxI t ht']; exact (hS' t ht' (near t ⟨ht.1, h⟩)).1 z hz
  obtain ⟨G', k'⟩ := gd_congr G (P' := qx q) (fun _ _ => rfl) e
  rw [box_swap G', k', k, neg_zero]

end Blk

end IGBlueprint.Lib.N68_4Fin
