import IGBlueprint.Lib.N30_1FinRuleSelf
import IGBlueprint.Lib.N30_1FinRuleTurn

/-!
# Node 30.1: no crossing is symmetric (`GoalSwap`)

Two paths without common arcs. If `y` does not cross `x` at a contact, then `y` is on one closed side of `x` near the
contact, because it is in the arc of `x` on no interval of time (`no_run`); hence `x` does not cross `y` there
(`no_switch_of_side`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N30_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

/-- Without common arcs no interval of `y` is in a simple arc of `x`. -/
theorem no_run {x y : ℝ → ℂ} (hx : Continuous x) (hy : Continuous y) (hl : ∀ t, LocArc y t)
    (h1 : ∀ s t, ¬ Co x y s t) (h2 : ∀ s t, ¬ Co x (neg y) s (-t)) {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hi : InjOn x (Icc c d)) (h : ∀ u ∈ Ioo a b, y u ∈ x '' Icc c d) : False := by
  obtain ⟨p, hp, hpb⟩ := exists_between hab
  obtain ⟨q, hq, hqb⟩ := exists_between hpb
  obtain ⟨t, -, s, -, hg⟩ := goalRun y x hy hx hl p q c d hq hcd (by
    rintro _ ⟨u, hu, rfl⟩
    exact h u ⟨hp.trans_le hu.1, hu.2.trans_lt hqb⟩) hi
  rcases hg with hg | hg
  · exact h1 s t hg.co.symm
  · have h3 := hg.co_neg
    have h4 : neg (neg x) = x := by funext r; simp [neg]
    rw [h4, neg_neg] at h3
    exact h2 s t h3.symm

/-- A function without switch at `t`, which vanishes on no interval at `t`, has one sign near `t`. -/
theorem side_of_noSwitch {f : ℝ → ℝ} {t : ℝ} (h : NoSwitch f t) (h0 : f t = 0) (hl : ¬ ∀ᶠ u in 𝓝[<] t, f u = 0)
    (hr : ¬ ∀ᶠ u in 𝓝[>] t, f u = 0) : (∀ᶠ u in 𝓝 t, 0 ≤ f u) ∨ ∀ᶠ u in 𝓝 t, f u ≤ 0 := by
  have glue : ∀ p : ℝ → Prop, p t → (∀ᶠ u in 𝓝[<] t, p u) → (∀ᶠ u in 𝓝[>] t, p u) → ∀ᶠ u in 𝓝 t, p u :=
    fun p h1 h2 h3 => by
      rw [← pure_sup_nhdsNE, ← nhdsLT_sup_nhdsGT, eventually_sup, eventually_sup]
      exact ⟨h1, h2, h3⟩
  have key : ∀ l : Filter ℝ, (¬ ∀ᶠ u in l, f u = 0) → (∃ᶠ u in l, 0 < f u) ∨ ∃ᶠ u in l, f u < 0 := fun l hn => by
    by_contra! hc
    refine hn ?_
    filter_upwards [hc.1, hc.2] with u g1 g2 using le_antisymm g1 g2
  have pos : ∀ l : Filter ℝ, (¬ ∃ᶠ u in l, f u < 0) → ∀ᶠ u in l, 0 ≤ f u := fun l hn =>
    (not_frequently.1 hn).mono fun u hu => not_lt.1 hu
  have npos : ∀ l : Filter ℝ, (¬ ∃ᶠ u in l, 0 < f u) → ∀ᶠ u in l, f u ≤ 0 := fun l hn =>
    (not_frequently.1 hn).mono fun u hu => not_lt.1 hu
  rcases key _ hl with g1 | g1
  · have g2 : ¬ ∃ᶠ u in 𝓝[>] t, f u < 0 := fun g => h.1 ⟨g1, g⟩
    have g3 := (key _ hr).resolve_right g2
    exact Or.inl (glue _ h0.ge (pos _ fun g => h.2 ⟨g, g3⟩) (pos _ g2))
  · have g2 : ¬ ∃ᶠ u in 𝓝[>] t, 0 < f u := fun g => h.2 ⟨g1, g⟩
    have g3 := (key _ hr).resolve_left g2
    exact Or.inr (glue _ h0.le (npos _ fun g => h.1 ⟨g, g3⟩) (npos _ g2))

/-- **No crossing is symmetric** for paths without common arcs. -/
theorem goalSwap : GoalSwap := by
  rintro x y z w hx hy h1 h2 hX s t ⟨hyx, e, F, hF, hsw⟩
  have h0 : x s = y t := hyx.symm
  obtain ⟨f, hf⟩ := exists_flat (hx.arc s)
  obtain ⟨d, hd, -, hi⟩ := hx.arc s
  have hno := noSwitch_of_not_xp hyx hf (hX s t)
  -- `y` is in the arc of `x` on no one-sided neighbourhood of `t`
  have harc : ∀ᶠ u in 𝓝 t, (f.F (y u)).im = 0 → y u ∈ x '' Icc (s - d) (s + d) := by
    have h3 := flat_arc hx.cont hd hf
    rw [h0] at h3
    exact hy.cont.continuousAt.eventually h3
  have hzero : f.F (y t) = 0 := by rw [← h0]; exact hf.2.1
  have hside := side_of_noSwitch hno (by rw [hzero]; rfl) (fun h => by
      obtain ⟨l, hl, hl'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (h.and (harc.filter_mono nhdsWithin_le_nhds))
      exact no_run hx.cont hy.cont hy.arc h1 h2 (show l < t from hl) (by linarith) hi fun u hu =>
        (hl' hu).2 (hl' hu).1) fun h => by
      obtain ⟨l, hl, hl'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h.and (harc.filter_mono nhdsWithin_le_nhds))
      exact no_run hx.cont hy.cont hy.arc h1 h2 (show t < l from hl) (by linarith) hi fun u hu =>
        (hl' hu).2 (hl' hu).1
  have hB : ∀ p : ℂ → Prop, (∀ᶠ u in 𝓝 t, p (y u)) → ∃ δ > 0, ∀ v ∈ y '' Icc (t - δ) (t + δ), p v := fun p hp => by
    obtain ⟨δ, hδ, h3⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hp
    rw [Real.closedBall_eq_Icc] at h3
    exact ⟨δ, hδ, by rintro _ ⟨u, hu, rfl⟩; exact h3 hu⟩
  have hnx : NoSwitch (fun u => (F.F (x u)).im) s := by
    have h3 : ∀ δ > 0, ∀ᶠ v in 𝓝 (x s), (F.F v).im = 0 → v ∈ y '' Icc (t - δ) (t + δ) := fun δ hδ => by
      rw [h0]; exact flat_arc hy.cont hδ hF
    rcases hside with h | h
    · obtain ⟨δ, hδ, h4⟩ := hB (fun v => 0 ≤ (f.F v).im) h
      exact no_switch_of_side hx.cont.continuousAt f.F F.F hf.2.1 (flat_real hf) (h3 δ hδ)
        (Or.inl (Eventually.of_forall h4))
    · obtain ⟨δ, hδ, h4⟩ := hB (fun v => (f.F v).im ≤ 0) h
      exact no_switch_of_side hx.cont.continuousAt f.F F.F hf.2.1 (flat_real hf) (h3 δ hδ)
        (Or.inr (Eventually.of_forall h4))
  obtain ⟨g1, g2⟩ := hsw
  cases e <;> simp only [Flattening.height, Side.sign, Side.opp, N28_4Fin.pass, neg_neg, one_mul, neg_mul,
    Left.neg_pos_iff] at g1 g2
  all_goals first
    | exact hnx.1 ⟨g1, g2⟩
    | exact hnx.2 ⟨g1, g2⟩

end IGBlueprint.Lib.N30_1Fin
