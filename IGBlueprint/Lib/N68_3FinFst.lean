import IGBlueprint.Lib.N68_3FinDefs
import IGBlueprint.Lib.N67_1FinLaw
import IGBlueprint.Lib.N68_2FinPol
import IGBlueprint.Lib.N67_2FinSit

/-!
# Node 68.3: the stop of a bank is its first real point on the opening sheet

`first_of`: at one field, `First K w u g` follows from the facts on the rays of a dense list (`N67_1Fin.Rays`) and on the ride of the banks along them
(`N65_4Fin.Rides`). `Bnk` is the part of the record `N67_1Fin.Sheet` which is used here: the bank up to its stop, without the local description at real points.
`Bnk.first_weak` and `Bnk.unmarked` are the lemmas `Sheet.first_weak` and `Sheet.unmarked` of `N67_1FinWek` for this record.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N57_2Fin (wp wc_wp wp_wc wp_ne)
open IGBlueprint.Lib.N67_1Fin (Rays Weak Pic run_trace cover_half cover_line shore_of near_half cover_pic ex_real inv_ray ray_ne' ne_of_start)

variable {K : ℝ} {w : Word} {z : ℕ → ℂ} {u : ℂ} {g : HField} {s : Side} {c : Curve} {x : Sph} {τ t : ℝ} {ζ y : ℝ}

/-- What is used about one bank `c` of the cover up to its stop `τ`. -/
structure Bnk (K : ℝ) (w : Word) (z : ℕ → ℂ) (u : ℂ) (g : HField) (s : Side) (c : Curve) (τ : ℝ) : Prop where
  up : u ∈ H
  simple : c.Simple
  start : c.run 0 = pt 0
  sub : c.trace ⊆ closure half
  cont : ContinuousOn (coverOut u) c.trace
  rays : Rays K w z g
  ride : ∀ t ∈ Ioo (0 : ℝ) 1, (c.map (coverOut u)).run t ∈ half → N65_4Fin.Rides K w z s g (c.map (coverOut u)) t
  stop : τ ∈ Ioo (0 : ℝ) 1
  npole : ∀ t ∈ Ioc (0 : ℝ) τ, coverOut u (c.run t) ≠ pole
  miss : ∀ t ∈ Icc (0 : ℝ) 1, coverOut u (c.run t) ≠ pt 0

namespace Bnk

variable (h : Bnk K w z u g s c τ)
include h

theorem nz : ∀ r ∈ Ioc (0 : ℝ) 1, c.run r ≠ pt 0 := ne_of_start h.simple h.start

theorem mem (ht : t ∈ Ioc (0 : ℝ) τ) : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt h.stop.2⟩

theorem cases (ht : t ∈ Ioc (0 : ℝ) τ) : c.run t ∈ half ∨ ∃ ζ y : ℝ, c.run t = wp ζ ∧ coverOut u (c.run t) = realPt y := by
  by_cases hh : c.run t ∈ half
  · exact Or.inl hh
  · right
    have m := h.mem ht
    have h0 := h.nz t ⟨m.1, m.2.le⟩
    have h1 := N57_2Fin.real_of (h.sub (run_trace c ⟨m.1.le, m.2.le⟩)) hh h0
    have h2 : c.run t = wp (((wc (c.run t)).re : ℝ) : ℂ) := by
      rw [show (((wc (c.run t)).re : ℝ) : ℂ) = wc (c.run t) from Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, h1]), wp_wc h0]
    rcases cover_line h.up (wc (c.run t)).re with h3 | ⟨y, h3⟩
    · exact absurd (h2 ▸ h3.1) (h.npole t ht)
    · exact ⟨_, y, h2, by rw [h2]; exact h3⟩

/-- The bank starts in the half-plane. -/
theorem begin_half : ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo 0 t₀, c.run r ∈ half := by
  have h1 : ContinuousWithinAt (fun r => coverOut u (c.run r)) (Icc 0 1) 0 :=
    (h.cont.comp (N17_2Window.continuous_run c).continuousOn fun r hr => run_trace c hr) 0 ⟨le_rfl, zero_le_one⟩
  have h2 : coverOut u (c.run 0) ∈ half := by rw [h.start, N67_1Fin.out_zero h.up]; exact ⟨_, N67_1Fin.inv_uh h.up, rfl⟩
  have h3 : ∀ᶠ r in 𝓝[Icc 0 1] (0 : ℝ), coverOut u (c.run r) ∈ half := h1.eventually (N36_2Fin.isOpen_half.mem_nhds h2)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h3)
  have hτ := h.stop
  refine ⟨min ε τ, ⟨lt_min hε hτ.1, (min_le_right _ _).trans_lt hτ.2⟩, fun r hr => ?_⟩
  have r1 := hr.2.trans_le (min_le_left _ _)
  have r2 := hr.2.trans_le (min_le_right _ _)
  rcases h.cases ⟨hr.1, r2.le⟩ with h4 | ⟨ζ, y, -, h4⟩
  · exact h4
  · have := hb r (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1]) ⟨hr.1.le, (r2.trans hτ.2).le⟩
    rw [h4] at this; exact absurd this (N59_1Fin.real_not_half y)

/-- Interior points of the cover are interior points of the image. -/
theorem run_half {φ : ℝ → ℝ} (p : Pic (coverOut u) c φ) (ht : t ∈ Icc (0 : ℝ) 1) (hh : c.run t ∈ half) : (c.map (coverOut u)).run (φ t) ∈ half := by
  rw [p.run t ht]; exact cover_half h.up hh

/-- The real part of the image and the lap are continuous along the bank. -/
theorem cts (ht : t ∈ Ioo (0 : ℝ) 1) (hy : coverOut u (c.run t) = realPt y) :
    ContinuousAt (fun r => (value (coverOut u (c.run r))).re) t ∧ ContinuousAt (fun r => (wc (c.run r)).re / (2 * π)) t := by
  have h0 := h.nz t ⟨ht.1, ht.2.le⟩
  have hc := (N17_2Window.continuous_run c).continuousAt (x := t)
  refine ⟨?_, ((Complex.continuous_re.continuousAt.comp ((N59_2Fin.continuousAt_wc h0).comp hc))).div_const _⟩
  have h1 : ContinuousAt value (coverOut u (c.run t)) := N4_5.continuousAt_value (by rw [hy]; exact OnePoint.coe_ne_infty _)
  exact Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := fun r => coverOut u (c.run r)) h1
    (ContinuousAt.comp (f := c.run) (N59_2Fin.continuousAt_coverOut h.up h0) hc))

/-- **The first weak stop**, and the bank comes to it through the half-plane. -/
theorem first_weak {t₀ t₁ : ℝ} (h₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hh : ∀ r ∈ Ioo 0 t₀, c.run r ∈ half) (h₁ : t₁ ∈ Ioo (0 : ℝ) 1) (h₂ : t₁ ≤ τ)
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
    rcases h.cases ⟨m2.1, m1.2.trans h₂⟩ with h2 | ⟨ζ, y, h2, h3⟩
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
  rcases h.cases ⟨r0, hr.2.le.trans (hT1.2.trans h₂)⟩ with h6 | ⟨ζ', y', h6, h7⟩
  · exact h6
  · refine absurd ⟨ζ', y', h6, h7, ?_, ?_⟩ (least r ⟨r0, hr.2⟩)
    · rw [h7] at g1; exact g1
    · rw [h6, wc_wp, Complex.ofReal_re] at g2; exact g2

/-- **A real point which is reached through the half-plane is not a mark.** -/
theorem unmarked {T a : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ico (0 : ℝ) T) (hh : ∀ r ∈ Ioo a T, c.run r ∈ half)
    (hy : coverOut u (c.run T) = realPt y) (hy0 : y ≠ 0) : y ∉ (w.outerSteps K).changes := by
  obtain ⟨φ, p, sp⟩ := cover_pic h.up h.simple h.nz h.cont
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

end Bnk

/-- The two forms of a point of the opening sheet. -/
theorem lap_open {β : ℝ} (h : s.opp.sign * β ∈ Ioo 0 (2 * π)) : β / (2 * π) ∈ Ioo ((s.select 0 (-1) : ℤ) : ℝ) ((s.select 0 (-1) : ℤ) + 1) := by
  have hpi := Real.pi_pos
  cases s
  · rw [N67_2Fin.sheet_left]; simp only [Side.opp, Side.sign] at h
    exact ⟨by have := h.1; apply div_pos <;> linarith, by rw [div_lt_iff₀ (by positivity)]; linarith [h.2]⟩
  · rw [N67_2Fin.sheet_right]; simp only [Side.opp, Side.sign] at h
    exact ⟨by rw [lt_div_iff₀ (by positivity)]; linarith [h.2], by rw [div_lt_iff₀ (by positivity)]; linarith [h.1]⟩

/-- **The stop is the first real point on the opening sheet**, at one field. -/
theorem first_of (hu : u ∈ H) (hS : properShape K w u g (geometricBanks K w u g)) (hl : stoppingLaw K w u g) (hr : Rays K w z g)
    (hb : ∀ s : Side, (geometricBanks K w u g s).map (coverOut u) = N65_4Fin.parentArm (fusedAt K w g u) s)
    (hd : ∀ s : Side, ∀ t ∈ Ioo (0 : ℝ) 1, (N65_4Fin.parentArm (fusedAt K w g u) s).run t ∈ half →
      N65_4Fin.Rides K w z s g (N65_4Fin.parentArm (fusedAt K w g u) s) t)
    (h0 : ∀ s, pt 0 ∉ (stoppedArm K w u g s).trace) (hp : pole ∉ coverIn u '' (geometricBanks K w u g).rim) : First K w u g := by
  intro s τ hτ harm t ht β y hβ hsh hFy hy
  by_contra hlt
  have hlt' : t < τ := not_le.1 hlt
  set c := geometricBanks K w u g s with hc
  have hB := N56_9Fin.ban_of hS hu s
  have enc := hS.2.2.2.2.1
  have ord := enc.1
  have inR : ∀ r ∈ Icc (0 : ℝ) 1, c.run r ∈ (geometricBanks K w u g).rim := fun r hr => by
    cases s; exacts [Or.inl (run_trace _ hr), Or.inr (run_trace _ hr)]
  have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le⟩
  have e1 : ∀ x, coverOut u x = exchange (coverIn u x) := fun _ => rfl
  have hFc : ContinuousOn (coverIn u) (c.part 0 τ).trace := hB.cont.mono (N67_1Fin.part_sub le_rfl hτ.1.le hτ.2.le)
  have hk : Bnk K w z u g s c τ := by
    refine ⟨hu, (ord.1 s).1, hB.start, (N47_2Fin.walk_closed s).trans enc.2.2.1, N67_1Fin.ex_cont.comp_continuousOn hB.cont, hr, ?_, hτ, fun r hr e => ?_, fun r hr e => ?_⟩
    · rw [hb s]; exact hd s
    · refine h0 s ?_
      rw [harm, N67_1Fin.trace_map' hFc, N15_1.trace_part c le_rfl hτ.1.le hτ.2.le]
      refine ⟨c.run r, ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩, ?_⟩
      rw [← N3_2.exchange_exchange (coverIn u (c.run r)), ← e1, e, N17_2Ends.exchange_pole]
    · refine hp ⟨c.run r, inR r hr, ?_⟩
      rw [← N3_2.exchange_exchange (coverIn u (c.run r)), ← e1, e, N17_2Ends.exchange_pt_zero]
  have hy0 : y ≠ 0 := fun e => by rw [e, mul_zero] at hy; exact lt_irrefl _ hy
  have hw : Weak u s (c.run t) := by
    refine ⟨β, -y⁻¹, hβ, by rw [e1, hβ, hFy, ex_real hy0], ?_, lap_open hsh⟩
    have := inv_ray (s := s.opp) (y := y) hy
    rwa [N9_4Fin.opp_opp'] at this
  obtain ⟨t₀, ht₀, hh⟩ := hk.begin_half
  obtain ⟨T, hT, hTt, hTw, -, a, ha, hah⟩ := hk.first_weak ht₀ hh ht hlt'.le hw
  have hTτ : T < τ := hTt.trans_lt hlt'
  have hTS := N67_1Fin.stop_mem (w := w) (K := K) hTw fun y' hy' => hk.unmarked hT ha hah hy' fun e => hk.miss T ⟨hT.1.le, hT.2.le⟩ (by
    rw [hy', e, N7_3Fin.realPt_zero])
  -- the stop is at most `T`
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le, hT.2.le⟩
  have harm' := N56_9Fin.arm_eq hu hB hl
  set S := N56_9Fin.stopSet w s.opp (s.select 0 (-1)) u with hSd
  set σ := c.firstTime S with hσ
  have hσT : σ ≤ T := csInf_le ⟨0, by rintro r (rfl | ⟨h1, -⟩); exacts [zero_le_one, h1.1]⟩ (Or.inr ⟨hTI, hTS⟩)
  have hσI : σ ∈ Icc (0 : ℝ) 1 := N56_9Fin.firstTime_mem_I c S
  have harm'' : stoppedArm K w u g s = (c.part 0 σ).map (coverIn u) := harm'
  have hu0 : pt u ≠ pt 0 := fun e => by have := hu; rw [OnePoint.coe_injective e] at this; exact lt_irrefl (0 : ℝ) this
  obtain ⟨hL, φ, f1, f2, f3, f4, f5, f6⟩ := N67_2Fin.map_clock hB.cont (by
    rw [hB.start, hB.finish, N56_9Fin.coverIn_zero, N56_9Fin.coverIn_pole hu]; exact hu0)
  have k1 := f6 0 τ le_rfl hτI.1 hτI.2
  have k2 := f6 0 σ le_rfl hσI.1 hσI.2
  rw [f3] at k1 k2
  have k3 : φ σ = φ τ := (N56_9Fin.part_mid (f2 σ hσI) (f2 τ hτI) (f1 hσI hτI (hσT.trans hTτ.le)) le_rfl hL
    (k2.trans (harm''.symm.trans (harm.trans k1.symm)))).symm
  have k4 : ∀ r ∈ Icc T τ, coverOut u (c.run r) = coverOut u (c.run T) := fun r hr => by
    have rI : r ∈ Icc (0 : ℝ) 1 := ⟨hTI.1.trans hr.1, hr.2.trans hτI.2⟩
    have key : ∀ r ∈ Icc T τ, φ r = φ τ := fun r hr => by
      have rI : r ∈ Icc (0 : ℝ) 1 := ⟨hTI.1.trans hr.1, hr.2.trans hτI.2⟩
      exact le_antisymm (f1 rI hτI hr.2) (k3 ▸ f1 hσI rI (hσT.trans hr.1))
    rw [e1, e1, ← f5 r rI, ← f5 T hTI, key r hr, key T ⟨le_rfl, hTτ.le⟩]
  obtain ⟨O, hO, hi⟩ := N59_2Fin.loc_inj hu (hk.nz T ⟨hT.1, hT.2.le⟩)
  obtain ⟨ε, hε, hbO⟩ := Metric.mem_nhds_iff.1 ((N17_2Window.continuous_run c).continuousAt.preimage_mem_nhds hO)
  obtain ⟨r, r1, r2⟩ := exists_between (lt_min hTτ (show T < T + ε by linarith))
  have r3 := r2.trans_le (min_le_left _ _)
  have r4 := r2.trans_le (min_le_right _ _)
  have r5 : c.run r ∈ O := hbO (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have r6 := hi r5 (mem_of_mem_nhds hO) (k4 r ⟨r1.le, r3.le⟩)
  exact r1.ne' (hk.simple ⟨hTI.1.trans r1.le, r3.le.trans hτI.2⟩ hTI r6)

end IGBlueprint.Lib.N68_3Fin
