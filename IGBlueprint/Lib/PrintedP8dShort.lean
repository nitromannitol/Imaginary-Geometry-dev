import IGBlueprint.Lib.PrintedP8dLocal
import IGBlueprint.Lib.PrintedP8dPart

/-!
# One size for short parts

`uniform_one_cross`: on compact sets of times there is one radius such that each box of that radius
holds at most one crossing.

`short_parts`: on compact windows there is one size below which two parts meet all the size
conditions of `pairRule_clocks`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.PrintedIV.P8d

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin

theorem uniform_one_cross {x y : ℝ → ℂ} {k : ℝ} (hx : Continuous x) (hy : Continuous y)
    (lx : ∀ s, LocArc x s) (ly : ∀ t, LocArc y t)
    (hR : ∀ s t, x s = y t → ∃ D, ∀ᶠ q in 𝓝 (s, t), x q.1 = y q.2 → Con k D x y q.1 q.2)
    {K L : Set ℝ} (hK : IsCompact K) (hL : IsCompact L) :
    ∃ δ > 0, ∀ s ∈ K, ∀ t ∈ L, ({q : ℝ × ℝ | XP x y q.1 q.2} ∩ ball (s, t) δ).Subsingleton := by
  have loc : ∀ p : ℝ × ℝ, ∃ N ∈ 𝓝 p, ({q : ℝ × ℝ | XP x y q.1 q.2} ∩ N).Subsingleton := by
    rintro ⟨s, t⟩
    by_cases h : x s = y t
    · obtain ⟨D, hD⟩ := hR s t h
      exact local_one_cross (lx s) (ly t) hD
    · refine local_one_cross (k := k) (D := 0) (lx s) (ly t) ?_
      have h1 : ContinuousAt (fun q : ℝ × ℝ => x q.1 - y q.2) (s, t) :=
        ((hx.comp continuous_fst).sub (hy.comp continuous_snd)).continuousAt
      filter_upwards [h1.eventually_ne (sub_ne_zero.2 h)] with q hq e
      exact absurd (sub_eq_zero.2 e) hq
  choose N hN hS using loc
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (s := K ×ˢ L)
    (c := fun p : ℝ × ℝ => interior (N p)) (hK.prod hL) (fun _ => isOpen_interior)
    (fun p _ => mem_iUnion.2 ⟨p, mem_interior_iff_mem_nhds.2 (hN p)⟩)
  refine ⟨δ, hδ, fun s hs t ht => ?_⟩
  obtain ⟨p, hp⟩ := h (s, t) (mk_mem_prod hs ht)
  exact (hS p).anti (inter_subset_inter_right _ (hp.trans interior_subset))

/-- A locally simple path moves a fixed distance in a fixed time, on a compact set of times. -/
theorem moves {y : ℝ → ℂ} (hy : Continuous y) (ly : ∀ t, LocArc y t) {L : Set ℝ}
    (hL : IsCompact L) {M : ℝ} (hM : 0 < M) :
    ∃ h > 0, h ≤ M ∧ ∃ η > 0, (∀ u ∈ L, η ≤ dist (y (u + h)) (y u)) ∧
      ∀ u ∈ L, ∀ v, u < v → y u = y v → h < v - u := by
  have loc : ∀ r : ℝ, ∃ d > 0, InjOn y (Icc (r - d) (r + d)) := fun r => by
    obtain ⟨d, hd, -, hi⟩ := ly r
    exact ⟨d, hd, hi⟩
  choose d hd hi using loc
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (s := L)
    (c := fun r : ℝ => ball r (d r)) hL (fun _ => isOpen_ball)
    (fun r _ => mem_iUnion.2 ⟨r, mem_ball_self (hd r)⟩)
  have inj : ∀ u ∈ L, ∀ a ∈ ball u δ, ∀ b ∈ ball u δ, y a = y b → a = b := by
    intro u hu a ha b hb e
    obtain ⟨r, hr⟩ := h u hu
    have hsub : ball r (d r) ⊆ Icc (r - d r) (r + d r) := by
      rw [← Real.closedBall_eq_Icc]; exact ball_subset_closedBall
    exact hi r (hsub (hr ha)) (hsub (hr hb)) e
  have mem : ∀ u : ℝ, ∀ a, |a - u| < δ → a ∈ ball u δ := fun u a ha => by
    rwa [mem_ball, Real.dist_eq]
  obtain ⟨h1, hh1, h1δ, h1M⟩ : ∃ h1 : ℝ, 0 < h1 ∧ h1 < δ ∧ h1 ≤ M :=
    ⟨min (δ / 2) M, lt_min (by linarith) hM, (min_le_left _ _).trans_lt (by linarith),
      min_le_right _ _⟩
  have h2 : |h1| < δ := by rwa [abs_of_pos hh1]
  have pos : ∀ u ∈ L, 0 < dist (y (u + h1)) (y u) := by
    intro u hu
    refine dist_pos.2 fun e => ?_
    have := inj u hu _ (mem u (u + h1) (by rwa [add_sub_cancel_left])) _ (mem_ball_self hδ) e
    linarith
  have far : ∀ u ∈ L, ∀ v, u < v → y u = y v → h1 < v - u := by
    intro u hu v huv e
    by_contra hc
    have hv : v ∈ ball u δ := mem u v (by
      rw [abs_of_pos (sub_pos.2 huv)]
      linarith [not_lt.1 hc])
    exact huv.ne (inj u hu _ (mem_ball_self hδ) _ hv e)
  rcases L.eq_empty_or_nonempty with rfl | hne
  · exact ⟨h1, hh1, h1M, 1, one_pos, by simp, by simp⟩
  obtain ⟨m, hm, hmin⟩ := hL.exists_isMinOn (f := fun u => dist (y (u + h1)) (y u)) hne
    ((hy.comp (continuous_id.add continuous_const)).dist hy).continuousOn
  exact ⟨h1, hh1, h1M, _, pos m hm, fun u hu => isMinOn_iff.1 hmin u hu, far⟩

/-- **One size for short parts.** The parts of `x` lie in `[α, β]`, those of `y` in `[α', β']`, and
`τ1` is a time of `y` after `β'`. -/
theorem short_parts {x y : ℝ → ℂ} (hx : Continuous x) (hy : Continuous y) (ly : ∀ t, LocArc y t)
    {α β α' β' τ1 : ℝ} (hτ : β' < τ1) :
    ∃ δ > 0, ∀ p q c d : ℝ, α ≤ p → p ≤ q → q ≤ β → q - p < δ → α' ≤ c → c ≤ d → d ≤ β' →
      d - c < δ →
      (¬ y '' Icc d τ1 ⊆ x '' Icc p q) ∧
      ∀ u ∈ Icc c τ1, ∀ v ∈ Icc c τ1, u < v → y u = y v →
        ¬ y '' Icc u v ⊆ x '' Icc p q ∪ y '' Icc c d := by
  obtain ⟨h, hh, hhτ, η, hη, hmove, hloop⟩ :=
    moves hy ly (L := Icc α' τ1) isCompact_Icc (M := τ1 - β') (by linarith)
  have ux : ∃ δ > 0, ∀ a ∈ Icc α β, ∀ b ∈ Icc α β, |a - b| < δ → dist (x a) (x b) < η / 4 := by
    have := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc α β) hx.continuousOn)
      (η / 4) (by linarith)
    obtain ⟨δ, hδ, h⟩ := this
    exact ⟨δ, hδ, fun a ha b hb hab => h a ha b hb (by rwa [Real.dist_eq])⟩
  have uy : ∃ δ > 0, ∀ a ∈ Icc α' τ1, ∀ b ∈ Icc α' τ1, |a - b| < δ →
      dist (y a) (y b) < η / 4 := by
    have := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc α' τ1) hy.continuousOn)
      (η / 4) (by linarith)
    obtain ⟨δ, hδ, h⟩ := this
    exact ⟨δ, hδ, fun a ha b hb hab => h a ha b hb (by rwa [Real.dist_eq])⟩
  obtain ⟨δx, hδx, ux⟩ := ux
  obtain ⟨δy, hδy, uy⟩ := uy
  refine ⟨min (min δx δy) (τ1 - β'), lt_min (lt_min hδx hδy) (by linarith), ?_⟩
  intro p q c d hp hpq hq hqp hc hcd hd hdc
  have m1 : q - p < δx := hqp.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have m2 : d - c < δy := hdc.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have sx : ∀ a ∈ Icc p q, ∀ b ∈ Icc p q, dist (x a) (x b) < η / 4 := fun a ha b hb =>
    ux a ⟨hp.trans ha.1, ha.2.trans hq⟩ b ⟨hp.trans hb.1, hb.2.trans hq⟩
      (abs_lt.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩)
  have hdτ : d ≤ τ1 := hd.trans hτ.le
  have sy : ∀ a ∈ Icc c d, ∀ b ∈ Icc c d, dist (y a) (y b) < η / 4 := fun a ha b hb =>
    uy a ⟨hc.trans ha.1, ha.2.trans hdτ⟩ b ⟨hc.trans hb.1, hb.2.trans hdτ⟩
      (abs_lt.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩)
  -- a connected piece of `y` in the union of the two parts has small diameter
  have small : ∀ u v, u ≤ v → y '' Icc u v ⊆ x '' Icc p q ∪ y '' Icc c d →
      ∀ w ∈ Icc u v, dist (y w) (y u) ≤ η / 2 := by
    intro u v huv hsub w hw
    set A := x '' Icc p q with hA
    set B := y '' Icc c d with hB
    have hAc : IsClosed A := (isCompact_Icc.image hx).isClosed
    have hBc : IsClosed B := (isCompact_Icc.image hy).isClosed
    have dA : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ η / 4 := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact (sx a ha b hb).le
    have dB : ∀ a ∈ B, ∀ b ∈ B, dist a b ≤ η / 4 := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact (sy a ha b hb).le
    have hC : IsPreconnected (y '' Icc u v) := isPreconnected_Icc.image _ hy.continuousOn
    have mw : y w ∈ y '' Icc u v := mem_image_of_mem _ hw
    have mu : y u ∈ y '' Icc u v := mem_image_of_mem _ (left_mem_Icc.2 huv)
    by_cases hAB : (A ∩ B).Nonempty
    · obtain ⟨z, hzA, hzB⟩ := hAB
      have near : ∀ a ∈ A ∪ B, dist a z ≤ η / 4 := fun a ha =>
        ha.elim (fun ha => dA a ha z hzA) (fun ha => dB a ha z hzB)
      have h1 := near _ (hsub mw)
      have h2 := near _ (hsub mu)
      linarith [dist_triangle_right (y w) (y u) z]
    · have one : y '' Icc u v ⊆ A ∨ y '' Icc u v ⊆ B := by
        by_contra hcon
        rw [not_or] at hcon
        obtain ⟨a, ha, haA⟩ := not_subset.1 hcon.1
        obtain ⟨b, hb, hbB⟩ := not_subset.1 hcon.2
        have := isPreconnected_closed_iff.1 hC A B hAc hBc hsub
          ⟨b, hb, (hsub hb).resolve_right hbB⟩ ⟨a, ha, (hsub ha).resolve_left haA⟩
        obtain ⟨z, -, hz⟩ := this
        exact hAB ⟨z, hz⟩
      rcases one with h1 | h1
      · exact (dA _ (h1 mw) _ (h1 mu)).trans (by linarith)
      · exact (dB _ (h1 mw) _ (h1 mu)).trans (by linarith)
  have long : ∀ u v, c ≤ u → u ≤ τ1 → u + h ≤ v →
      ¬ y '' Icc u v ⊆ x '' Icc p q ∪ y '' Icc c d := by
    intro u v hcu huτ huv hsub
    have h1 := small u v (by linarith) hsub (u + h) ⟨by linarith, huv⟩
    have h2 := hmove u ⟨hc.trans hcu, huτ⟩
    linarith
  refine ⟨fun hsub => ?_, fun u hu v hv huv e hsub => ?_⟩
  · have h1 : ∀ w ∈ Icc d τ1, ∀ w' ∈ Icc d τ1, dist (y w) (y w') ≤ η / 4 := by
      intro w hw w' hw'
      obtain ⟨a, ha, e⟩ := hsub (mem_image_of_mem y hw)
      obtain ⟨b, hb, e'⟩ := hsub (mem_image_of_mem y hw')
      rw [← e, ← e']
      exact (sx a ha b hb).le
    -- `y` moves from `y d` within the time `h`
    have h2 := h1 (d + h) ⟨by linarith, by linarith⟩ d ⟨le_rfl, hdτ⟩
    have h3 := hmove d ⟨hc.trans hcd, hdτ⟩
    linarith
  · have := hloop u ⟨hc.trans hu.1, hu.2⟩ v huv e
    exact long u v hu.1 hu.2 (by linarith) hsub

end IGBlueprint.PrintedIV.P8d
