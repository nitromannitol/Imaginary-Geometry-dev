import IGBlueprint.Lib.N44_2FinInn

/-!
# Node 44.2, step `EdgeStep`: the order of the two arms on the boundary

`Frame.order`: the chart meets the left arm before the right arm. Otherwise two disjoint half-circles join the arms with points close to the
target on its two sides, and the chords with the real feet of the arms would cross (`chords_meet`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N43_5Fin (Arcs off off2 isClosed_trace')
open IGBlueprint.Lib.N17_2Window (continuous_run)

variable {z : ℂ} {L R : Curve} {X : HalfPath} {t : ℝ≥0} {e p p' : ℝ}

/-- The part of an arm from one of its points to its foot. -/
theorem arm_tail (A : Curve) (hs : A.Simple) (hA : A.trace ⊆ half ∪ range realPt) {v : ℂ} (hv : pt v ∈ A.trace) {p : ℝ} (hf : A.finish = realPt p) :
    ∃ Q : Set ℂ, IsCompact Q ∧ IsPreconnected Q ∧ (∀ q ∈ Q, 0 ≤ q.im ∧ q ∈ A.finiteTrace) ∧ v ∈ Q ∧ (p : ℂ) ∈ Q ∧
      ∀ q ∈ Q, pt q = A.start → pt v = A.start := by
  obtain ⟨b, hb, he⟩ := hv
  have hsub : Icc b 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left hb.1
  have hval : ∀ s ∈ Icc (0:ℝ) 1, A.run s = pt (value (A.run s)) ∧ 0 ≤ (value (A.run s)).im := fun s hs => by
    rcases hA ⟨s, hs, rfl⟩ with ⟨w, hw, h⟩ | ⟨x, h⟩
    · rw [← h]; exact ⟨rfl, le_of_lt hw⟩
    · rw [← h]; exact ⟨rfl, by show 0 ≤ (x : ℂ).im; simp⟩
  have hc : ContinuousOn (fun s => value (A.run s)) (Icc b 1) := fun s hs => by
    have h1 : ContinuousAt value (A.run s) := by rw [(hval s (hsub hs)).1]; exact SphereRiemann.continuousAt_value _
    exact (h1.comp (continuous_run A).continuousAt).continuousWithinAt
  refine ⟨(fun s => value (A.run s)) '' Icc b 1, isCompact_Icc.image_of_continuousOn hc, isPreconnected_Icc.image _ hc, ?_, ⟨b, ⟨le_rfl, hb.2⟩, ?_⟩,
    ⟨1, ⟨hb.2, le_rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨(hval s (hsub hs)).2, ?_⟩
    show pt (value (A.run s)) ∈ A.trace
    rw [← (hval s (hsub hs)).1]; exact ⟨s, hsub hs, rfl⟩
  · show value (A.run b) = v; rw [he]; rfl
  · show value (A.finish) = p; rw [hf]; rfl
  · rintro _ ⟨s, hs', rfl⟩ h
    have h1 : A.run s = A.run 0 := (hval s (hsub hs')).1.trans h
    have h2 : s = 0 := hs (hsub hs') ⟨le_rfl, zero_le_one⟩ h1
    have h3 : b = 0 := le_antisymm (h2 ▸ hs'.1) hb.1
    rw [← he, h3]; rfl

section
variable (ha : X.valid) (he : e ≠ 0)
include ha he

theorem far_right {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ T : ℝ in atTop, Fi X t T ≠ -e ∧ ∃ r : ℝ, Fe X t e T = r ∧ e - ρ < r ∧ r < e := by
  obtain ⟨C, hC, hn⟩ := (Fi_nearId ha t).near
  filter_upwards [eventually_gt_atTop (X.edge .right t), eventually_gt_atTop (C + |e| + e ^ 2 / ρ)] with T h1 h2
  obtain ⟨x, -, hx, -⟩ := Fi_out ha (d := .right) (y := T) (by show (1:ℝ) * _ < 1 * _; linarith)
  have h3 : |x - T| ≤ C := by
    have h := hn T (by simp)
    rw [hx, ← Complex.ofReal_sub, Complex.norm_real] at h; exact h
  have h4 : e ^ 2 / ρ < e + x := by linarith [(abs_le.1 h3).1, neg_abs_le e]
  have h5 : 0 < e + x := (by positivity : 0 ≤ e ^ 2 / ρ).trans_lt h4
  have h6 : x ≠ -e := fun h => by rw [h] at h5; linarith
  have h7 : Fi X t T ≠ -e := by rw [hx]; exact real_ne h6
  refine ⟨h7, e * x / (e + x), by rw [(Fe_val ha (by simp) h7).2, hx, psi_real h6], ?_, ?_⟩
  · rw [lt_div_iff₀ h5]
    rw [div_lt_iff₀ hρ] at h4; nlinarith
  · rw [div_lt_iff₀ h5]
    have := pow_pos (abs_pos.2 he) 2
    rw [sq_abs] at this; nlinarith

theorem far_left {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ T : ℝ in atBot, Fi X t T ≠ -e ∧ ∃ r : ℝ, Fe X t e T = r ∧ e < r ∧ r < e + ρ := by
  obtain ⟨C, hC, hn⟩ := (Fi_nearId ha t).near
  filter_upwards [eventually_lt_atBot (X.edge .left t), eventually_lt_atBot (-(C + |e| + e ^ 2 / ρ))] with T h1 h2
  obtain ⟨x, -, hx, -⟩ := Fi_out ha (d := .left) (y := T) (by show (-1:ℝ) * _ < -1 * _; linarith)
  have h3 : |x - T| ≤ C := by
    have h := hn T (by simp)
    rw [hx, ← Complex.ofReal_sub, Complex.norm_real] at h; exact h
  have h4 : e ^ 2 / ρ < -(e + x) := by linarith [(abs_le.1 h3).2, le_abs_self e]
  have h5 : e + x < 0 := by linarith [(by positivity : 0 ≤ e ^ 2 / ρ)]
  have h6 : x ≠ -e := fun h => by rw [h] at h5; linarith
  have h7 : Fi X t T ≠ -e := by rw [hx]; exact real_ne h6
  refine ⟨h7, e * x / (e + x), by rw [(Fe_val ha (by simp) h7).2, hx, psi_real h6], ?_, ?_⟩
  · rw [lt_div_iff_of_neg h5]
    have := pow_pos (abs_pos.2 he) 2
    rw [sq_abs] at this; nlinarith
  · rw [div_lt_iff_of_neg h5]
    rw [div_lt_iff₀ hρ] at h4; nlinarith

omit he in
/-- The image of a half-circle. -/
theorem seg {a b : ℝ} (hab : a < b) (h1 : Fi X t a ≠ -e) (h2 : Fi X t b ≠ -e) : ∃ S : Set ℂ, IsCompact S ∧ IsPreconnected S ∧ (∀ q ∈ S, 0 ≤ q.im) ∧
    Fe X t e a ∈ S ∧ Fe X t e b ∈ S ∧ ∀ q ∈ S, q = Fe X t e a ∨ q = Fe X t e b ∨ ∃ v ∈ H, a ≤ v.re ∧ v.re ≤ b ∧ q = Fe X t e v := by
  have hval : ∀ v ∈ semi a b, 0 ≤ v.im ∧ Fi X t v ≠ -e := fun v hv => by
    refine ⟨semi_im hab hv, ?_⟩
    rcases semi_cases hab hv with rfl | rfl | h
    exacts [h1, h2, H_ne' (Fi_H ha h).1]
  have hc : ContinuousOn (Fe X t e) (semi a b) := fun v hv => ((Fe_contAt ha (hval v hv).1 (hval v hv).2)).mono fun w hw => (hval w hw).1
  have hcl : ∀ q ∈ Fe X t e '' semi a b, q = Fe X t e a ∨ q = Fe X t e b ∨ ∃ v ∈ H, a ≤ v.re ∧ v.re ≤ b ∧ q = Fe X t e v := by
    rintro _ ⟨v, hv, rfl⟩
    rcases semi_cases hab hv with rfl | rfl | h
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨v, h, (semi_re hab hv).1, (semi_re hab hv).2, rfl⟩)]
  refine ⟨Fe X t e '' semi a b, (semi_compact a b).image_of_continuousOn hc, (semi_conn a b).image _ hc, ?_, ⟨a, semi_left a b, rfl⟩, ⟨b, semi_right a b, rfl⟩, hcl⟩
  rintro _ ⟨v, hv, rfl⟩
  rw [(Fe_val ha (hval v hv).1 (hval v hv).2).2, psi_im (hval v hv).2]
  refine div_nonneg (mul_nonneg (sq_nonneg _) ?_) (normSq_nonneg _)
  rcases semi_cases hab hv with rfl | rfl | h
  · rcases (Fi_bdry ha a (t := t)).2.2 with h | ⟨s, -, h⟩
    exacts [h.ge, by rw [← h]; exact ha.2.2.1 s]
  · rcases (Fi_bdry ha b (t := t)).2.2 with h | ⟨s, -, h⟩
    exacts [h.ge, by rw [← h]; exact ha.2.2.1 s]
  · exact le_of_lt (Fi_H ha h).1

end

namespace Frame

theorem traceL (G : Frame X t e z L R p p') : L.trace ⊆ half ∪ range realPt := by
  rintro _ ⟨s, hs, rfl⟩
  rcases hs.1.eq_or_lt with h | h
  · rw [← h]; left; rw [show L.run 0 = pt z from G.arcs.startL]; exact ⟨z, G.arcs.seed, rfl⟩
  · rcases hs.2.eq_or_lt with h' | h'
    · rw [h']; right; exact ⟨p, G.footL.symm⟩
    · rcases G.arcs.openL ⟨s, ⟨h, h'⟩, rfl⟩ with h2 | ⟨x, -, h2⟩
      exacts [.inl h2, .inr ⟨x, h2⟩]

theorem traceR (G : Frame X t e z L R p p') : R.trace ⊆ half ∪ range realPt := by
  rintro _ ⟨s, hs, rfl⟩
  rcases hs.1.eq_or_lt with h | h
  · rw [← h]; left; rw [show R.run 0 = pt z from G.arcs.startR]; exact ⟨z, G.arcs.seed, rfl⟩
  · rcases hs.2.eq_or_lt with h' | h'
    · rw [h']; right; exact ⟨p', G.footR.symm⟩
    · rcases G.arcs.openR ⟨s, ⟨h, h'⟩, rfl⟩ with h2 | ⟨x, -, h2⟩
      exacts [.inl h2, .inr ⟨x, h2⟩]

/-- Points close to the target. -/
theorem near_e (G : Frame X t e z L R p p') : ∃ ρ > 0, (∀ r : ℝ, |r - e| < ρ → realPt r ∉ L.trace ∧ realPt r ∉ R.trace) ∧ ρ ≤ |p - e| ∧ ρ ≤ |p' - e| := by
  have hc : Continuous fun r : ℝ => realPt r := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds
    (((isClosed_trace' L).union (isClosed_trace' R)).isOpen_compl.mem_nhds (show realPt e ∈ (L.trace ∪ R.trace)ᶜ from fun h => h.elim G.offL G.offR)))
  have h1 : 0 < |p - e| := abs_pos.2 fun h => by rcases G.out with h' | h' <;> linarith [G.lt]
  have h2 : 0 < |p' - e| := abs_pos.2 fun h => by rcases G.out with h' | h' <;> linarith [G.lt]
  refine ⟨min ρ (min |p - e| |p' - e|), lt_min hρ (lt_min h1 h2), fun r hr => ?_, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have h3 := hb (show r ∈ ball e ρ by rw [mem_ball, Real.dist_eq]; exact hr.trans_le (min_le_left _ _))
  exact ⟨fun h => h3 (.inl h), fun h => h3 (.inr h)⟩

/-- **The left arm comes first.** -/
theorem order (G : Frame X t e z L R p p') {y y' : ℝ} (hn : Fi X t y ≠ -e) (hn' : Fi X t y' ≠ -e) (hL : pt (Fe X t e y) ∈ L.trace)
    (hR : pt (Fe X t e y') ∈ R.trace) : y ≤ y' := by
  by_contra hlt
  push Not at hlt
  have hnz : ¬ (pt (Fe X t e y) = pt z ∧ pt (Fe X t e y') = pt z) := fun h =>
    hlt.ne (G.seed_once ((G.val hn').trans h.2) ((G.val hn).trans h.1))
  obtain ⟨ρ, hρ, hoff, hp1, hp2⟩ := G.near_e
  obtain ⟨T, ⟨hT, r, hr, hr1, hr2⟩, hTy⟩ := ((far_right G.va G.ne (t := t) hρ).and (eventually_gt_atTop y)).exists
  obtain ⟨T', ⟨hT', r', hr', hr1', hr2'⟩, hTy'⟩ := ((far_left G.va G.ne (t := t) hρ).and (eventually_lt_atBot y')).exists
  have ho := hoff r (abs_lt.2 ⟨by linarith, by linarith⟩)
  have ho' := hoff r' (abs_lt.2 ⟨by linarith, by linarith⟩)
  obtain ⟨S, c1, c2, c3, c4, c5, c6⟩ := seg G.va hTy hn hT
  obtain ⟨S', d1, d2, d3, d4, d5, d6⟩ := seg G.va hTy' hT' hn'
  obtain ⟨Q, q1, q2, q3, q4, q5, q6⟩ := arm_tail L G.arcs.simL G.traceL hL G.footL
  obtain ⟨Q', r1, r2, r3, r4, r5, r6⟩ := arm_tail R G.arcs.simR G.traceR hR G.footR
  rw [G.arcs.startL] at q6
  rw [G.arcs.startR] at r6
  have hVin : ∀ v ∈ H, Fe X t e v ∈ Ve X t e := fun v hv => G.conf.2.mapsTo hv
  have hzz : ∀ q : ℂ, q ∈ L.finiteTrace → q ∈ R.finiteTrace → pt q = pt z := fun q h1 h2 => by
    have h3 : pt q ∈ L.trace ∩ R.trace := ⟨h1, h2⟩
    rwa [G.arcs.meet] at h3
  have hreal : ∀ (x : ℝ) (v : ℂ), v ∈ H → (x : ℂ) ≠ Fe X t e v := fun x v hv h => H_ne (G.sub (hVin v hv)).1 x h.symm
  have hempty : ¬ ((S ∪ Q) ∩ (S' ∪ Q')).Nonempty := by
    rintro ⟨q, hq | hq, hq' | hq'⟩
    · rcases c6 q hq with h | h | ⟨v, hv, h1, h2, h⟩ <;> rcases d6 q hq' with h' | h' | ⟨v', hv', h1', h2', h'⟩
      · exact ho'.1 (by show pt (r' : ℂ) ∈ _; rw [← hr', ← h', h]; exact hL)
      · refine hnz ⟨hzz _ hL (by rw [← h, h']; exact hR), hzz _ (by rw [← h', h]; exact hL) hR⟩
      · exact (G.sub (hVin v' hv')).2 (.inl (by rw [← h', h]; exact hL))
      · have h3 : (r : ℂ) = r' := by rw [← hr, ← hr', ← h, ← h']
        have h4 : r = r' := by exact_mod_cast h3
        linarith
      · exact ho.2 (by show pt (r : ℂ) ∈ _; rw [← hr, ← h, h']; exact hR)
      · exact hreal r v' hv' (by rw [← hr, ← h, ← h'])
      · exact hreal r' v hv (by rw [← hr', ← h, ← h'])
      · exact (G.sub (hVin v hv)).2 (.inr (by rw [← h, h']; exact hR))
      · have h3 := G.conf.2.injOn hv hv' (h.symm.trans h')
        rw [h3] at h1; linarith
    · rcases c6 q hq with h | h | ⟨v, hv, h1, h2, h⟩
      · have h3 := hzz q (by rw [h]; exact hL) (r3 q hq').2
        exact hnz ⟨by rw [← h]; exact h3, r6 q hq' h3⟩
      · exact ho.2 (by show pt (r : ℂ) ∈ _; rw [← hr, ← h]; exact (r3 q hq').2)
      · exact (G.sub (hVin v hv)).2 (.inr (by rw [← h]; exact (r3 q hq').2))
    · rcases d6 q hq' with h | h | ⟨v, hv, h1, h2, h⟩
      · exact ho'.1 (by show pt (r' : ℂ) ∈ _; rw [← hr', ← h]; exact (q3 q hq).2)
      · have h3 := hzz q (q3 q hq).2 (by rw [h]; exact hR)
        exact hnz ⟨q6 q hq h3, by rw [← h]; exact h3⟩
      · exact (G.sub (hVin v hv)).2 (.inl (by rw [← h]; exact (q3 q hq).2))
    · have h3 := hzz q (q3 q hq).2 (r3 q hq').2
      exact hnz ⟨q6 q hq h3, r6 q hq' h3⟩
  have hC : IsCompact (S ∪ Q) := c1.union q1
  have hN : IsCompact (S' ∪ Q') := d1.union r1
  have hCc : IsPreconnected (S ∪ Q) := c2.union _ c4 q4 q2
  have hNc : IsPreconnected (S' ∪ Q') := d2.union _ d5 r4 r2
  have hCH : ∀ q ∈ S ∪ Q, 0 ≤ q.im := fun q hq => hq.elim (c3 q) fun h => (q3 q h).1
  have hNH : ∀ q ∈ S' ∪ Q', 0 ≤ q.im := fun q hq => hq.elim (d3 q) fun h => (r3 q h).1
  have m1 : (r : ℂ) ∈ S ∪ Q := .inl (hr ▸ c5)
  have m2 : (r' : ℂ) ∈ S' ∪ Q' := .inl (hr' ▸ d4)
  have hlt := G.lt
  rcases G.out with h | h
  · have h1 : r' < p := by rw [abs_of_pos (by linarith)] at hp1; linarith
    exact hempty (chords_meet hC hCc hCH hN hNc hNH m1 (.inr q5) m2 (.inr r5) (by linarith) h1 (.inr hlt))
  · have h1 : p' < r := by rw [abs_of_neg (by linarith)] at hp2; linarith
    exact hempty (chords_meet hC hCc hCH hN hNc hNH (.inr q5) m1 (.inr r5) m2 hlt h1 (.inr (by linarith)))

end Frame

end IGBlueprint.Lib.N44_2Fin
