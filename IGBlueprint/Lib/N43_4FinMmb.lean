import IGBlueprint.Lib.N43_4FinMma

/-!
# Node 43.4: the ray and the second arc on one fibre

`slit_meet`: a ray of the field which ends at an accumulating contact of the second arc is, in the slit, a ray which ends at such a
contact of the stage. If the claim holds in the slit then the ray and the arc have met.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N43_2Fin (path_of_fine lands_iff mem_late neBot_late)

local notation "𝕀" => unitInterval

/-- The joined curve on its second part, in a clock. -/
theorem join_second {a b : Curve} (hab : a.finish = b.start) (ha : a.start ≠ a.finish) (hb : b.start ≠ b.finish) (hs : (a.join b).Simple) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ (a.join b).run '' Icc 0 p = a.trace ∧ ∃ ψ : ℝ → ℝ, StrictMonoOn ψ (Icc p 1) ∧ ψ p = 0 ∧ ψ 1 = 1 ∧
      BijOn ψ (Icc p 1) (Icc 0 1) ∧ ∀ σ ∈ Icc p 1, b.run (ψ σ) = (a.join b).run σ := by
  obtain ⟨p, hp0, hp1, e1, e2⟩ := N1_1J.join_parts hab ⟨1, ⟨zero_le_one, le_rfl⟩, ha.symm⟩ hb
  have t2 : (a.join b).run '' Icc p 1 = b.run '' Icc 0 1 := by
    rw [← N15_1.trace_part _ hp0.le hp1.le le_rfl, e2]; rfl
  have s2 : Same (a.join b) p 1 b 0 1 := ⟨by
    rw [← part_start (a.join b) p 1, e2]; rfl, t2⟩
  obtain ⟨φ, -, hm, h0, h1, hB, hd⟩ := s2.clock hs (simple_right hab ha hb hs) hp0.le hp1.le le_rfl le_rfl zero_le_one le_rfl
  refine ⟨p, hp0, hp1, ?_, φ, hm, h0, h1, hB, hd⟩
  rw [← N15_1.trace_part _ le_rfl hp0.le hp1.le, e1]

variable {k θ : ℝ} {b₀ b : Steps} {a : ArmInput} {l : ArmSlit} {u v : ℂ} {g h : HField}

/-- **The ray in the slit is the whole ray**, if the ray does not meet the first arc. -/
theorem slit_whole (hA : Arc a) (hl : l.valid a) (o : One k θ b₀ v h) (hf : N28_2Fin.Fine (around hWin v) (halfRay k θ b₀ v h))
    (hn : ∀ n, (Ray.geometry hWin v (halfRay k θ b₀ v h) n).Prefix (halfPath k θ b₀ v h))
    (hu : u ∈ H) (huv : l.chart (pt u) = pt v)
    (hcov : (∀ t ∈ N43_2Fin.Lv k θ b₀ v h, pt (N43_2Fin.Xr k θ b₀ v h t) ∈ l.chart '' half) →
      ∀ t ∈ N43_2Fin.Lv k θ b₀ v h, ∃ s : ℂ, (s = u ∨ ∃ r ∈ N43_2Fin.Lv k θ b u g, s = N43_2Fin.Xr k θ b u g r) ∧
        l.chart (pt s) = pt (N43_2Fin.Xr k θ b₀ v h t))
    (o' : One k θ b u g) (hf' : N28_2Fin.Fine (around hWin u) (halfRay k θ b u g))
    (hn' : ∀ n, (Ray.geometry hWin u (halfRay k θ b u g) n).Prefix (halfPath k θ b u g))
    (hd : Disjoint a.first.trace ((halfPath k θ b₀ v h).trace ∩ half)) :
    l.chart (halfPath k θ b u g).finish = (halfPath k θ b₀ v h).finish ∧
      l.chart '' (halfPath k θ b u g).trace ⊆ (halfPath k θ b₀ v h).trace := by
  have h1 : ∀ t ∈ N43_2Fin.Lv k θ b₀ v h, pt (N43_2Fin.Xr k θ b₀ v h t) ∈ l.chart '' half := fun t ht => by
    rw [chart_half hl]
    have h2 : pt (N43_2Fin.Xr k θ b₀ v h t) ∈ half := ⟨_, o.rep.path.maps ht, rfl⟩
    exact ⟨h2, fun h3 => Set.disjoint_left.1 hd h3 ⟨mem_trace_live o hf ht hn, h2⟩⟩
  have hP := o.rep.path
  have := neBot_late hP.ne hP.op
  have hm : MapsTo l.chart half half := fun p hp => by
    have : l.chart p ∈ l.chart '' half := ⟨p, hp, rfl⟩
    rw [chart_half hl] at this; exact this.1
  have h2 := end_of_cover (f := l.chart) (Y := fun t => pt (N43_2Fin.Xr k θ b₀ v h t)) (F := late (N43_2Fin.Lv k θ b₀ v h)) o'.rep.path hu
    (fun t ht => trk_live hf' ht) (fun t ⟨n, hn⟩ s hs => ⟨n, hs.trans hn⟩) o'.rep.end_mem o'.rep.lim (chart_cont hl) hm
    o.rep.lim o.finish ((mem_late hP.ne).2 (by
      obtain ⟨t₀, ht₀⟩ := hP.ne
      exact ⟨t₀, ht₀, fun t ht => hcov h1 t ht.1⟩))
  have hsplit : ∀ p ∈ (halfPath k θ b u g).trace, p ∈ half ∨ p = (halfPath k θ b u g).finish := by
    rintro p ⟨t, ht, rfl⟩
    rcases ht.2.eq_or_lt with e | e
    · right; rw [e]; rfl
    · left
      rcases ht.1.eq_or_lt with e0 | e0
      · rw [← e0]; exact ⟨u, hu, o'.start.symm⟩
      · exact o'.inside ⟨t, ⟨e0, e⟩, rfl⟩
  have hvt : pt v ∈ (halfPath k θ b₀ v h).trace := ⟨0, ⟨le_rfl, zero_le_one⟩, o.start⟩
  have hut : pt u ∈ (halfPath k θ b u g).trace := ⟨0, ⟨le_rfl, zero_le_one⟩, o'.start⟩
  refine ⟨h2, cover_onto (chart_cont hl) o'.simple ?_ ?_ ?_ ?_ ?_⟩
  · intro p hp
    rcases hsplit p hp with e | e
    · exact subset_closure e
    · rw [e]; exact frontier_subset_closure o'.rep.end_mem
  · intro p hp p' hp' e
    rcases hsplit p hp with e1 | e1 <;> rcases hsplit p' hp' with e2 | e2
    · exact chart_inj hA hl e1 e2 e
    · refine absurd (hm e1) ?_
      rw [e, e2, h2]; exact o.finish
    · refine absurd (hm e2) ?_
      rw [← e, e1, h2]; exact o.finish
    · rw [e1, e2]
  · rintro _ ⟨t, ht, rfl⟩
    by_cases hin : (halfPath k θ b₀ v h).run t ∈ half
    · rcases o.rep.tail t ht hin with e | ⟨r, hr, e, -⟩
      · rw [e]; exact ⟨_, hut, huv⟩
      · obtain ⟨s, hs, e'⟩ := hcov h1 r hr
        rw [e, ← e']
        refine ⟨_, ?_, rfl⟩
        rcases hs with rfl | ⟨r', hr', rfl⟩
        · exact hut
        · exact mem_trace_live o' hf' hr' hn'
    · have ht1 : t = 1 := by
        by_contra hne
        rcases ht.1.eq_or_lt with e0 | e0
        · exact hin (by rw [← e0, show (halfPath k θ b₀ v h).run 0 = pt v from o.start]
                        obtain ⟨x, hx, e⟩ := hm ⟨u, hu, rfl⟩
                        rw [← huv]; exact ⟨x, hx, e⟩)
        · exact hin (o.inside ⟨t, ⟨e0, lt_of_le_of_ne ht.2 hne⟩, rfl⟩)
      rw [ht1]; exact ⟨_, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, h2⟩
  · rw [show (halfPath k θ b u g).start = pt u from o'.start, huv]; exact hvt
  · rw [h2]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- **The contact in the slit**: the time of the stage at an accumulating contact of the two arcs, and a later time. -/
theorem slit_contact (hA : Arc a) (hl : a.slit.valid a) (hg : (a.slit.stage a).generated) (hS : Second a ∅) {E : Finset ℝ} {t : ℝ≥0}
    (hR : Reaches (a.slit.stage a) (a.slit.M a.slit.other) a.slit.q E t) {R : Curve} (hRf : R.finish ∈ frontier half)
    (hAcc : Acc (two a) R) (hne : R.finish ≠ a.first.finish) :
    ∃ t₀ T : ℝ≥0, 0 < t₀ ∧ t₀ < T ∧ (T : ℝ≥0∞) < (a.slit.stage a).life ∧ ∃ c y : ℝ, (a.slit.stage a).η t₀ = c ∧
      a.slit.chart (realPt c) = realPt y ∧ R.finish = realPt y ∧ y ≠ a.x ∧ y ≠ 0 ∧
      (∀ r < t₀, ∃ r' ∈ Ioo r t₀, ((a.slit.stage a).η r').im = 0) ∧
      ∀ s ∈ Icc 0 T, (a.slit.stage a).η s ∈ H → a.slit.chart (pt ((a.slit.stage a).η s)) ∈ (two a).trace := by
  obtain ⟨φ, hφ0, -, hφ, -⟩ := tail_timed_zero hA hl hR
  obtain ⟨a1, a2, a3, a4, a5⟩ := hAcc
  set l := a.slit with hldef
  set y₀ := l.stage a with hy₀
  have hst : a.first.start ≠ a.first.finish := fun e => absurd (hA.simple ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ e) zero_ne_one
  have hen : (l.tail a).start ≠ (l.tail a).finish := fun e => by
    rw [hS.start, hS.finish, hA.finish] at e
    have e' : (a.x : ℂ) = _ := OnePoint.coe_injective e
    have := hA.pos
    rw [Complex.ofReal_inj.1 e'] at this
    exact lt_asymm this hS.shore
  obtain ⟨p₀, q0, q1, q2, ψ, k1, k2, k3, k4, k5⟩ := join_second hS.start.symm hst hen hS.simple
  have hRn : R.finish ∉ half := frontier_not hRf
  have hsT : (two a).Simple := hS.simple
  have hm : MapsTo l.chart half half := fun p hp => by
    have : l.chart p ∈ l.chart '' half := ⟨p, hp, rfl⟩
    rw [chart_half hl] at this; exact this.1
  -- the time on the curve
  obtain ⟨τ, hτ, eτ⟩ := a1
  have hτ1 : τ < 1 := lt_of_le_of_ne hτ.2 fun e => a2 (by rw [← eτ, e]; rfl)
  have hτ0 : p₀ < τ := by
    by_contra hcon
    have h1 : R.finish ∈ a.first.trace := by rw [← q2, ← eτ]; exact ⟨τ, ⟨hτ.1, not_lt.1 hcon⟩, rfl⟩
    obtain ⟨s, hs, e⟩ := h1
    rcases hs.1.eq_or_lt with e0 | e0
    · refine hRn ?_
      rw [← e, ← e0]; exact ⟨a.z, hA.seed, hA.start.symm⟩
    rcases hs.2.eq_or_lt with e1 | e1
    · exact hne (by rw [← e, e1]; rfl)
    · refine hRn ?_
      rw [← e]; exact hA.inside ⟨s, ⟨e0, e1⟩, rfl⟩
  have mI : ∀ σ, p₀ < σ → σ < 1 → σ ∈ Icc p₀ 1 := fun σ h1 h2 => ⟨h1.le, h2.le⟩
  -- times of the second part
  have hback : ∀ σ, p₀ < σ → σ < 1 → ψ σ ∈ Ioo (0 : ℝ) 1 ∧ (two a).run σ = (l.tail a).run (ψ σ) := fun σ h1 h2 => by
    refine ⟨⟨?_, ?_⟩, (k5 σ (mI σ h1 h2)).symm⟩
    · rw [← k2]; exact k1 ⟨le_rfl, q1.le⟩ (mI σ h1 h2) h1
    · rw [← k3]; exact k1 (mI σ h1 h2) ⟨q1.le, le_rfl⟩ h2
  obtain ⟨m1, m2⟩ := hback τ hτ0 hτ1
  obtain ⟨t₀, l0, e0⟩ := hφ.surj _ m1
  have er : R.finish = l.chart (pt (y₀.η t₀)) := by
    rw [← eτ, m2, ← e0]
    exact hφ.run t₀ l0 (by rw [e0]; exact m1)
  have hreal : ∀ s : ℝ≥0, (s : ℝ≥0∞) < y₀.life → l.chart (pt (y₀.η s)) ∉ half → (y₀.η s).im = 0 := fun s hs hn => by
    have h1 : 0 ≤ (y₀.η s).im := hg.2.1 s hs.le
    by_contra hcon
    exact hn (hm ⟨_, lt_of_le_of_ne h1 (Ne.symm hcon), rfl⟩)
  have hc : y₀.η t₀ = ((y₀.η t₀).re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact hreal t₀ l0 (by rw [← er]; exact hRn))
  obtain ⟨y, hy⟩ : ∃ y : ℝ, R.finish = realPt y := (frontier_real hRf).resolve_left a4
  have ht0 : 0 < t₀ := pos_iff_ne_zero.2 fun e => hne (by
    rw [er, e, hR.zero, hA.finish]; exact chart_zero hA hl)
  -- a later time
  have hm1 := m1.2
  obtain ⟨T, lT, eT⟩ := hφ.surj ((φ t₀ + 1) / 2) (by rw [e0]; exact ⟨by linarith [m1.1], by linarith⟩)
  have hmono : ∀ s s' : ℝ≥0, (s : ℝ≥0∞) < y₀.life → (s' : ℝ≥0∞) < y₀.life → φ s < φ s' → s < s' := fun s s' h1 h2 h3 =>
    not_le.1 fun h4 => absurd (hφ.mono.monotoneOn h2 h1 h4) (not_le.2 h3)
  have htT : t₀ < T := hmono _ _ l0 lT (by rw [eT, e0]; linarith)
  refine ⟨t₀, T, ht0, htT, lT, (y₀.η t₀).re, y, hc, ?_, hy, ?_, ?_, fun r hr => ?_, fun s hs hin => ?_⟩
  · rw [← hy, er]; show l.chart (pt ((y₀.η t₀).re : ℂ)) = _; rw [← hc]
  · rintro rfl; exact hne (hy.trans hA.finish.symm)
  · rintro rfl; exact a3 hy
  · have hrl : (r : ℝ≥0∞) < y₀.life := (ENNReal.coe_lt_coe.2 hr).trans l0
    have h1 : φ r < φ t₀ := hφ.mono hrl l0 hr
    have h0r : 0 ≤ φ r := by rw [← hφ0]; exact hφ.mono.monotoneOn (lt_of_le_of_lt (by simp) hrl) hrl zero_le
    obtain ⟨σ₀, hσ₀, eσ₀⟩ := k4.surjOn (show φ r ∈ Icc (0 : ℝ) 1 from ⟨h0r, h1.le.trans (by rw [e0]; exact m1.2.le)⟩)
    have h2 : σ₀ < τ := (k1.lt_iff_lt hσ₀ (mI τ hτ0 hτ1)).1 (by rw [eσ₀, ← e0]; exact h1)
    obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn h2
    have h3 := hσ₀.1
    have hoff : ∀ ρ' : ℚ, 0 ≤ (ρ' : ℝ) → (ρ' : ℝ) ≤ 1 → (R.finish ∉ ((two a).part 0 ρ').trace ↔ (ρ' : ℝ) < τ) := fun ρ' h4 h5 => by
      rw [N15_1.trace_part _ le_rfl h4 h5, not_iff_comm, not_lt]
      constructor
      · intro h6; exact ⟨τ, ⟨hτ.1, h6⟩, eτ⟩
      · rintro ⟨σ, hσ, e⟩
        rw [← hsT ⟨hσ.1, hσ.2.trans h5⟩ hτ (e.trans eτ.symm)]; exact hσ.2
    have hρ0 : 0 ≤ (ρ : ℝ) := by linarith
    obtain ⟨p, q, ⟨j1, j2, j3⟩, j4, j5⟩ := a5 ρ ⟨hρ0, hρ2.le.trans hτ.2⟩ ((hoff ρ hρ0 (hρ2.le.trans hτ.2)).2 hρ2)
    have j6 := (hoff q (by linarith) j3.le).1 j4
    obtain ⟨_, ⟨σ, hσ, rfl⟩, j7⟩ := not_subset.1 j5
    have u1 : p₀ < σ := by linarith [hσ.1]
    have u2 : σ < τ := by linarith [hσ.2]
    obtain ⟨n1, n2⟩ := hback σ u1 (u2.trans hτ1)
    obtain ⟨r', l', e'⟩ := hφ.surj _ n1
    have n3 : φ r < φ r' := by
      rw [e', ← eσ₀]; exact k1 hσ₀ (mI σ u1 (u2.trans hτ1)) (by linarith [hσ.1])
    have n4 : φ r' < φ t₀ := by
      rw [e', e0]; exact k1 (mI σ u1 (u2.trans hτ1)) (mI τ hτ0 hτ1) u2
    refine ⟨r', ⟨hmono _ _ hrl l' n3, hmono _ _ l' l0 n4⟩, hreal r' l' ?_⟩
    rw [← hφ.run r' l' (by rw [e']; exact n1), e', ← n2]; exact j7
  · have hsl : (s : ℝ≥0∞) < y₀.life := (ENNReal.coe_le_coe.2 hs.2).trans_lt lT
    have hs0 : 0 < s := pos_iff_ne_zero.2 fun e => by
      have h1 : 0 < (y₀.η s).im := hin
      rw [e, hR.zero] at h1; simp at h1
    have h1 : 0 < φ s := by rw [← hφ0]; exact hφ.mono (lt_of_le_of_lt (by simp) hsl) hsl hs0
    have h2 : φ s < 1 := (hφ.mono.monotoneOn hsl lT hs.2).trans_lt (by rw [eT, e0]; linarith)
    obtain ⟨σ, hσ, eσ⟩ := k4.surjOn (show φ s ∈ Icc (0 : ℝ) 1 from ⟨h1.le, h2.le⟩)
    rw [← hφ.run s hsl ⟨h1, h2⟩, ← eσ, k5 σ hσ]
    exact ⟨σ, ⟨q0.le.trans hσ.1, hσ.2⟩, rfl⟩

end IGBlueprint.Lib.N43_4Fin
