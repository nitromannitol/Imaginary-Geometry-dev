import IGBlueprint.Lib.N31_5FinDefsB

/-!
# Node 31.5, step `TurnNear`: the short secants along a common arc

`exists_match`: the change of time between two simple parametrizations of one arc, increasing or decreasing.
`turnNear : TurnNear`: near each visit the difference of the two secant arguments is continuous and a multiple of the
whole turn (up to a half turn), so it is constant there; the constant is locally constant along the arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Fine IsPath arc arc_back piece_arc neg contOn_neg)

/-! ### The change of time -/

/-- `σ` is the change of time from `a` on `[s, t]` to `b` between `u` and `v`. -/
structure Match (a b : Passage) (s t u v : ℝ) (σ : ℝ → ℝ) : Prop where
  cont : ContinuousOn σ (Icc s t)
  up : u < v → StrictMonoOn σ (Icc s t)
  down : v < u → StrictAntiOn σ (Icc s t)
  left : σ s = u
  right : σ t = v
  pos : ∀ r ∈ Icc s t, b.pos (σ r) = a.pos r

theorem exists_match {a b : Passage} {s t u v : ℝ} (hal : a.along b s t u v) (ca : ContinuousOn a.pos (Icc s t))
    (cb : ContinuousOn b.pos (uIcc u v)) : ∃ σ, Match a b s t u v σ := by
  obtain ⟨hst, huv, -, -, -, hp, ia, ib⟩ := hal
  rcases lt_or_gt_of_ne huv with h | h
  · rw [uIcc_of_le h.le] at cb ib
    obtain ⟨σ, h1, h2, h3, h4, h5⟩ := N27_3Fin.follow_of_piece hst h ca cb ia ib hp
    exact ⟨σ, h1, fun _ => h2, fun h' => absurd h h'.asymm, h3, h4, h5⟩
  · rw [uIcc_of_ge h.le] at cb ib
    have hm : MapsTo (fun r : ℝ => -r) (Icc (-u) (-v)) (Icc v u) := fun r hr =>
      ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hp' : a.piece s t = (⟨univ, neg b.pos, fun _ _ => 0, 0⟩ : Passage).piece (-u) (-v) :=
      hp.trans arc_back
    obtain ⟨σ, h1, h2, h3, h4, h5⟩ := N27_3Fin.follow_of_piece
      (b := ⟨univ, neg b.pos, fun _ _ => 0, 0⟩) hst (neg_lt_neg h) ca
      (ContinuousOn.comp (g := b.pos) (f := fun r : ℝ => -r) cb continuous_neg.continuousOn hm) ia
      (fun x hx y hy (hxy : b.pos (-x) = b.pos (-y)) => neg_injective (ib (hm hx) (hm hy) hxy)) hp'
    refine ⟨fun r => -σ r, h1.neg, fun h' => absurd h h'.asymm, fun _ x hx y hy hxy => neg_lt_neg (h2 hx hy hxy), ?_, ?_, h5⟩
    · show -σ s = u; rw [h3, neg_neg]
    · show -σ t = v; rw [h4, neg_neg]

section Match

variable {a b : Passage} {s t u v : ℝ} {σ : ℝ → ℝ}

theorem Match.maps (h : Match a b s t u v σ) (huv : u ≠ v) {r : ℝ} (hr : r ∈ Ioo s t) : σ r ∈ uIoo u v := by
  have hst := hr.1.trans hr.2
  have h1 : s ∈ Icc s t := ⟨le_rfl, hst.le⟩
  have h2 : t ∈ Icc s t := ⟨hst.le, le_rfl⟩
  have h3 := Ioo_subset_Icc_self hr
  rcases lt_or_gt_of_ne huv with h' | h'
  · rw [uIoo_of_lt h', ← h.left, ← h.right]; exact ⟨h.up h' h1 h3 hr.1, h.up h' h3 h2 hr.2⟩
  · rw [uIoo_of_gt h', ← h.left, ← h.right]; exact ⟨h.down h' h3 h2 hr.2, h.down h' h1 h3 hr.1⟩

/-- Matched visits are matched by the change of time. -/
theorem Match.eq (h : Match a b s t u v σ) (huv : u ≠ v) (ib : InjOn b.pos (uIcc u v)) {r j : ℝ} (hr : r ∈ Ioo s t)
    (hj : j ∈ uIoo u v) (he : a.pos r = b.pos j) : j = σ r := by
  have h1 := h.maps huv hr
  exact ib ⟨hj.1.le, hj.2.le⟩ ⟨h1.1.le, h1.2.le⟩ (he.symm.trans (h.pos r (Ioo_subset_Icc_self hr)).symm)

theorem Match.contAt (h : Match a b s t u v σ) {r : ℝ} (hr : r ∈ Ioo s t) : ContinuousAt σ r :=
  h.cont.continuousAt (Icc_mem_nhds hr.1 hr.2)

end Match

/-! ### Arguments -/

theorem argOf_neg {x : ℝ} {w : ℂ} (h : ArgOf x w) : ArgOf (x + π) (-w) := by
  refine ⟨neg_ne_zero.2 h.1, ?_⟩
  have h1 : cis (x + π) = -cis x := by
    unfold cis
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [norm_neg, h1, mul_neg, ← h.2]

/-- The difference of the arguments of the secants of the two passages. -/
def dif (a b : Passage) (σ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  a.arg p.1 p.2 - b.arg (min (σ p.1) (σ p.2)) (max (σ p.1) (σ p.2))

theorem convex_secants (i d : ℝ) : Convex ℝ (secantDomain (Ioo (i - d) (i + d))) := by
  intro x hx y hy α β hα hβ hab
  refine ⟨convex_Ioo _ _ hx.1 hy.1 hα hβ hab, convex_Ioo _ _ hx.2.1 hy.2.1 hα hβ hab, ?_⟩
  have h4 := hx.2.2
  have h5 := hy.2.2
  show α * x.1 + β * y.1 < α * x.2 + β * y.2
  rcases hα.eq_or_lt with rfl | hα
  · rw [zero_add] at hab; subst hab; simpa using h5
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h4 hα) (mul_le_mul_of_nonneg_left h5.le hβ)

/-- **Near one visit the difference is constant.** -/
theorem dif_near {a b : Passage} {s t u v : ℝ} {σ : ℝ → ℝ} (hσ : Match a b s t u v σ) (huv : u ≠ v) {i : ℝ}
    (hi : i ∈ Ioo s t) (ha : a.localArc i) (hb : b.localArc (σ i)) :
    ∃ d > 0, Ioo (i - d) (i + d) ⊆ Ioo s t ∧ ∃ n : ℤ, ∀ p ∈ secantDomain (Ioo (i - d) (i + d)),
      dif a b σ p = if u < v then n * fullTurn else n * fullTurn - π := by
  obtain ⟨d₁, hd₁, -, -, -, l1, l2⟩ := ha
  obtain ⟨d₂, hd₂, -, -, -, m1, m2⟩ := hb
  obtain ⟨d₃, hd₃, h3⟩ := Metric.continuousAt_iff.1 (hσ.contAt hi) d₂ hd₂
  obtain ⟨d₄, hd₄, h4⟩ := Metric.isOpen_iff.1 (isOpen_Ioo (a := s) (b := t)) i hi
  set d := min (min d₁ d₃) d₄ with hd
  have hd0 : 0 < d := lt_min (lt_min hd₁ hd₃) hd₄
  have e1 : d ≤ d₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e3 : d ≤ d₃ := (min_le_left _ _).trans (min_le_right _ _)
  have e4 : d ≤ d₄ := min_le_right _ _
  have hdist : ∀ r ∈ Ioo (i - d) (i + d), dist r i < d := fun r hr => by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
  have hsub : Ioo (i - d) (i + d) ⊆ Ioo s t := fun r hr => h4 ((hdist r hr).trans_le e4)
  have hA : ∀ r ∈ Ioo (i - d) (i + d), r ∈ Icc (i - d₁) (i + d₁) := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hB : ∀ r ∈ Ioo (i - d) (i + d), σ r ∈ Icc (σ i - d₂) (σ i + d₂) := fun r hr => by
    have := h3 ((hdist r hr).trans_le e3)
    rw [Real.dist_eq, abs_lt] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hσc : ContinuousOn σ (Ioo (i - d) (i + d)) := hσ.cont.mono (hsub.trans Ioo_subset_Icc_self)
  have hσ1 : ContinuousOn (fun p : ℝ × ℝ => σ p.1) (secantDomain (Ioo (i - d) (i + d))) :=
    hσc.comp continuousOn_fst fun p hp => hp.1
  have hσ2 : ContinuousOn (fun p : ℝ × ℝ => σ p.2) (secantDomain (Ioo (i - d) (i + d))) :=
    hσc.comp continuousOn_snd fun p hp => hp.2.1
  have hinj : ∀ p ∈ secantDomain (Ioo (i - d) (i + d)), σ p.1 ≠ σ p.2 := fun p hp => by
    have k1 := Ioo_subset_Icc_self (hsub hp.1)
    have k2 := Ioo_subset_Icc_self (hsub hp.2.1)
    rcases lt_or_gt_of_ne huv with h | h
    · exact (hσ.up h k1 k2 hp.2.2).ne
    · exact (hσ.down h k1 k2 hp.2.2).ne'
  have hmm : MapsTo (fun p : ℝ × ℝ => (min (σ p.1) (σ p.2), max (σ p.1) (σ p.2)))
      (secantDomain (Ioo (i - d) (i + d))) (secantDomain (Icc (σ i - d₂) (σ i + d₂))) := fun p hp => by
    have k1 := hB _ hp.1
    have k2 := hB _ hp.2.1
    refine ⟨⟨le_min k1.1 k2.1, (min_le_left _ _).trans k1.2⟩, ⟨k1.1.trans (le_max_left _ _), max_le k1.2 k2.2⟩, ?_⟩
    exact min_lt_max.2 (hinj p hp)
  have hcont : ContinuousOn (dif a b σ) (secantDomain (Ioo (i - d) (i + d))) := by
    refine (l1.mono fun p hp => ⟨hA _ hp.1, hA _ hp.2.1, hp.2.2⟩).sub ?_
    exact m1.comp ((continuous_min.comp_continuousOn (hσ1.prodMk hσ2)).prodMk (continuous_max.comp_continuousOn (hσ1.prodMk hσ2))) hmm
  set c : ℝ := if u < v then 0 else -π with hc
  have hint : ∀ p ∈ secantDomain (Ioo (i - d) (i + d)), ∃ n : ℤ, dif a b σ p - c = n * fullTurn := fun p hp => by
    have k1 := Ioo_subset_Icc_self (hsub hp.1)
    have k2 := Ioo_subset_Icc_self (hsub hp.2.1)
    have x1 := l2 p ⟨hA _ hp.1, hA _ hp.2.1, hp.2.2⟩
    have x2 := m2 _ (hmm hp)
    dsimp only at x2
    unfold dif
    rcases lt_or_gt_of_ne huv with h | h
    · have hlt := hσ.up h k1 k2 hp.2.2
      rw [min_eq_left hlt.le, max_eq_right hlt.le] at x2 ⊢
      rw [hσ.pos _ k1, hσ.pos _ k2] at x2
      obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff x1 x2
      exact ⟨n, by rw [hc, ite_eq_left h, sub_zero]; exact hn⟩
    · have hlt := hσ.down h k1 k2 hp.2.2
      rw [min_eq_right hlt.le, max_eq_left hlt.le] at x2 ⊢
      rw [hσ.pos _ k1, hσ.pos _ k2] at x2
      have x3 := argOf_neg x2
      rw [neg_sub] at x3
      obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff x1 x3
      refine ⟨n + 1, ?_⟩
      rw [hc, ite_eq_right h.asymm]
      push_cast
      unfold fullTurn at hn ⊢
      linarith
  have hp0 : ((i, i + d / 2) : ℝ × ℝ) ∈ secantDomain (Ioo (i - d) (i + d)) :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  obtain ⟨n, hn⟩ := hint _ hp0
  refine ⟨d, hd0, hsub, n, fun p hp => ?_⟩
  have h5 := N29_1.connected_turn_constant (convex_secants i d).isPreconnected (hcont.sub continuousOn_const) hint hp hp0
  have h6 : dif a b σ p - c = n * fullTurn := h5.trans hn
  rw [hc] at h6
  split_ifs at h6 ⊢ <;> linarith

/-- **Step 1.** -/
theorem turnNear : TurnNear := by
  intro U U' z z' γ γ' k θ θ' hF hF' a b s t u v hal
  have hPa : IsPath a := hF.isPath
  have hPb : IsPath b := hF'.isPath
  have huv := hal.2.1
  obtain ⟨σ, hσ⟩ := exists_match hal (hPa.cont.mono hal.2.2.1) (hPb.cont.mono hal.2.2.2.1)
  have ib := hal.2.2.2.2.2.2.2
  have hnear : ∀ i ∈ Ioo s t, ∃ d > 0, Ioo (i - d) (i + d) ⊆ Ioo s t ∧ ∃ n : ℤ,
      ∀ p ∈ secantDomain (Ioo (i - d) (i + d)), dif a b σ p = if u < v then n * fullTurn else n * fullTurn - π :=
    fun i hi => dif_near hσ huv hi (hPa.arc i (hal.2.2.1 (Ioo_subset_Icc_self hi))) (hPb.arc _ (hal.2.2.2.1 (by
      have := hσ.maps huv hi; exact ⟨this.1.le, this.2.le⟩)))
  choose! d hd hsub n hn using hnear
  have hT : 0 < fullTurn := by unfold fullTurn; positivity
  have hloc : ContinuousOn n (Ioo s t) := fun i hi => by
    refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => n i) continuousWithinAt_const ?_ rfl
    refine mem_of_superset (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (sub_lt_self i (hd i hi))
      (lt_add_of_pos_right i (hd i hi)))) fun i' hi' => ?_
    have hi's := hsub i hi hi'
    have h1 : ∃ y, i' < y ∧ y < i + d i ∧ y < i' + d i' := by
      obtain ⟨y, h1, h2⟩ := exists_between (lt_min hi'.2 (lt_add_of_pos_right i' (hd i' hi's)))
      exact ⟨y, h1, h2.trans_le (min_le_left _ _), h2.trans_le (min_le_right _ _)⟩
    obtain ⟨y, y1, y2, y3⟩ := h1
    have e1 := hn i hi (i', y) ⟨hi', ⟨hi'.1.trans y1, y2⟩, y1⟩
    have e2 := hn i' hi's (i', y) ⟨⟨sub_lt_self i' (hd i' hi's), lt_add_of_pos_right i' (hd i' hi's)⟩,
      ⟨(sub_lt_self i' (hd i' hi's)).trans y1, y3⟩, y1⟩
    have e3 : (n i' : ℝ) * fullTurn = n i * fullTurn := by
      rw [e1] at e2
      split_ifs at e2 <;> linarith
    exact_mod_cast mul_right_cancel₀ hT.ne' e3
  have hm : (s + t) / 2 ∈ Ioo s t := ⟨by linarith [hal.1], by linarith [hal.1]⟩
  refine ⟨n ((s + t) / 2), fun i hi => ⟨Ioo (i - d i) (i + d i), Ioo_mem_nhds (sub_lt_self i (hd i hi))
    (lt_add_of_pos_right i (hd i hi)), ?_⟩⟩
  intro i₁ n1 i₂ n2 m1 m2 j₁ m3 j₂ m4 h12 e1 e2
  rw [isPreconnected_Ioo.constant hloc hm hi, hσ.eq huv ib m1 m3 e1, hσ.eq huv ib m2 m4 e2]
  exact hn i hi (i₁, i₂) ⟨n1, n2, h12⟩

end IGBlueprint.Lib.N31_5Fin
