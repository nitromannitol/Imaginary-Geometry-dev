import IGBlueprint.Lib.N43_3FinReg

/-!
# Node 43.3: both arms match, and the exchange carries one to the other

`shore`: `matchesShore` for one field; `code`: `exchangesCode` for one field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib

variable {a : ArmInput} {s : Side} {E : Finset ℝ}

namespace Reg

variable (h : Reg a E)
include h

omit h in
/-- What is known of the arm after a landing on the wrong shore. `Y` is its end in the frame of the second stage. -/
theorem wrong_end {r τ} (hL : Launch a s (launch flip a s) (restore flip a s) r τ) (hs : a.land s ∈ s.opp.ray)
    (hS : Second (launch flip a s) (sat E)) :
    let b := launch flip a s
    let Y := b.slit.realAt ((b.slit.stage b).η (b.slit.hit b)).re
    (arm flip a s).path.finish = realPt (r Y) ∧ r Y ∈ s.ray ∧ Y ∉ b.w.breaks ∧ r Y ∉ a.w.breaks ∧
      (arm flip a s).finalGap = -a.w.cum s |r Y| * lam a.K ∧
      b.w.cum .left |Y| = if Lg a s then crit a.K - a.w.cum s |r Y| else a.w.cum s |r Y| := by
  intro b Y
  have hY : Y < 0 := hS.shore
  have hY' : Y ∈ Side.left.ray := left_of_neg hY
  have e1 : (b.first.join (b.slit.tail b)).finish = realPt Y := (join_finish hS.start.symm).trans hS.finish
  have e2 : (arm flip a s).path.finish = realPt (r Y) := by
    rw [path_wrong hL hs hS, hL.sym.finish, e1, hL.sym.real _ hY.ne]
  have h1 : Y ∉ b.w.breaks := fun h' => Set.disjoint_left.1 hS.avoids ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    (Or.inr ⟨Y, Finset.mem_union_left _ h', e1.symm⟩)
  refine ⟨e2, ?_, h1, fun h' => h1 ((hL.breaks Y hY.ne).2 h'), ?_, ?_⟩
  · have := hL.sym.side _ _ hY'
    rwa [hL.left] at this
  · have e3 : (arm flip a s).finalGap = -a.w.cum s |(value (arm flip a s).path.finish).re| * lam a.K := by
      rw [arm_wrong hs]
    rw [e3, e2, value_realPt]
  · have := hL.cum .left Y hY' h1
    rwa [hL.left] at this

/-- **The second stage** as 43.3 states it. -/
theorem reentry_of (hR : Rays a) {r τ} (hL : Launch a s (launch flip a s) (restore flip a s) r τ)
    (hs : a.land s ∈ s.opp.ray) (hS : Second (launch flip a s) (sat E)) : reentry flip a s := by
  have hW := h.launch_wrong hL hR hs
  obtain ⟨-, -, -, -, h5, h6⟩ := wrong_end hL hs hS
  refine ⟨hW.1, hW.2, hL.first, hS.valid, hS.steps, hS.ready, hS.least, hS.pos, hS.beyond, ?_⟩
  have hk : 0 < a.K := K_pos h.big
  have hkk : 0 < dual a.K := (dual_flowing h.big).1.1
  set b := launch flip a s with hb
  set x := ((b.slit.stage b).η (b.slit.hit b)).re with hx
  have hq : b.slit.q < x := hS.beyond
  have hv := hS.valid
  have hq0 : 0 < b.slit.q := by
    have : b.slit.opening < 0 := hv.2.2.2.2.2.1
    show 0 < -b.slit.opening⁻¹
    have := inv_lt_zero.2 this; linarith
  have hM : ∀ y, b.slit.opening < y → b.slit.M y < b.slit.q := fun y hy => by
    show b.slit.q - (y - b.slit.opening)⁻¹ < b.slit.q
    have := inv_pos.2 (sub_pos.2 hy); linarith
  have h8 := hv.2.2.2.2.2
  have hm1 := hM b.slit.seed (h8.1.trans h8.2.1)
  have hm2 := hM b.slit.other ((h8.1.trans h8.2.1).trans h8.2.2.1)
  have hc : b.slit.cum b x = b.k - 4 + b.k * b.w.cum .left |b.slit.realAt x| / 4 := by
    unfold ArmSlit.cum
    simp only [if_neg (not_lt.2 (hq0.trans hq).le), if_neg (not_lt.2 (hm1.trans hq).le),
      if_neg (not_lt.2 (hm2.trans hq).le), if_neg (not_lt.2 hq.le), if_pos hq]
  have hbk : b.k = a.k := by unfold ArmInput.k; rw [hL.K]
  show lam a.k - period a.k - (1 + b.slit.cum b x) * lam a.k = _
  have hpo : period a.k = (4 - a.k) * lam a.k := period_dual _ hkk
  have hla : lam a.K = a.k / 4 * lam a.k := lam_K hk
  rw [hc, hbk, h6, h5, hpo, hla]
  by_cases hl : Lg a s
  · rw [if_pos hl, if_pos (show (asLeft flip a s).large from hl)]; ring
  · rw [if_neg hl, if_neg (show ¬ (asLeft flip a s).large from hl)]; ring

/-- **Each arm matches its shore.** -/
theorem shore (hR : Rays a) (hS : a.land s ∈ s.opp.ray → Second (launch flip a s) (sat E)) : matchesShore flip a s E := by
  obtain ⟨r, τ, hL⟩ := exists_launch h.ends.1.1 hR s
  have h0 : (a.initial s).start = pt a.z := (h.closed s).2.2.1
  have hopen : a.land s ∈ s.ray ∨ a.land s ∈ s.opp.ray ∧
      (a.w.cum s.opp |a.land s| < 0 ∨ crit a.K < a.w.cum s.opp |a.land s|) ∧ reentry flip a s := by
    refine (h.side s).imp id fun hs => ⟨hs, h.sides s hs, h.reentry_of hR hL hs (hS hs)⟩
  have hat : atLanding flip a s := ⟨h.closed s, h.real s, h.gap s, hopen⟩
  rcases h.side s with hs | hs
  · have e : (arm flip a s).path = a.initial s := by rw [arm_right hs]
    show atLanding flip a s ∧ (arm flip a s).path.Simple ∧ _
    rw [e]
    exact ⟨hat, h.simple s, h0, h.real s ▸ ⟨_, hs, rfl⟩, (h.inside s).trans subset_union_left, h.avoid_first⟩
  · have hS' := hS hs
    obtain ⟨h1, h2, -, -, -, -⟩ := wrong_end hL hs hS'
    have e := path_wrong hL hs hS'
    refine ⟨hat, ?_, ?_, h1 ▸ ⟨_, h2, rfl⟩, ?_, ?_⟩
    · rw [e]; exact hL.sym.simple hS'.simple
    · rw [e, hL.sym.start, join_start hS'.start.symm, ← hL.sym.start, hL.first, h0]
    · rw [e, hL.sym.openTrace]
      rintro _ ⟨p, hp, rfl⟩
      rcases hS'.inside hp with hp | ⟨y, hy, rfl⟩
      · exact .inl (hL.sym.hmap p hp)
      · refine .inr ⟨r y, ?_, (hL.sym.real y (ne_of_ray hy)).symm⟩
        have := hL.sym.side _ _ hy
        rwa [hL.right] at this
    · rw [e, hL.sym.trace, Set.disjoint_left]
      have hz : pt 0 ∈ insert pole (realPt '' ((launch flip a s).w.breaks ∪ sat E : Finset ℝ)) :=
        Or.inr ⟨0, Finset.mem_union_left _ (zero_mem_breaks _), zero_real.symm⟩
      rintro _ ⟨p, hp, rfl⟩ hq
      have hn := Set.disjoint_left.1 hS'.avoids hp
      have hends : ¬ (p = pole ∨ p = pt 0) := fun h' => by
        rcases h' with rfl | rfl
        · exact hn (Or.inl rfl)
        · exact hn hz
      rcases hq with hq | ⟨x, hx, hq⟩
      · refine hends ?_
        have : p = restore flip a s pole := by rw [← hq, hL.sym.invol]
        rw [this]; exact hL.sym.atPole
      · by_cases hx0 : x = 0
        · refine hends ?_
          have : p = restore flip a s (pt 0) := by rw [zero_real, ← hx0, hq, hL.sym.invol]
          rw [this]; exact hL.sym.atZero
        · have e1 : p = realPt (r x) := by rw [← hL.sym.invol p, ← hq, hL.sym.real x hx0]
          have hrx := hL.sym.nz hx0
          refine hn (Or.inr ⟨r x, ?_, e1.symm⟩)
          rcases Finset.mem_union.1 hx with hx | hx
          · refine Finset.mem_union_left _ ((hL.breaks _ hrx).2 ?_)
            rwa [hL.sym.back x hx0]
          · refine Finset.mem_union_right _ (hL.sat E _ ?_)
            rwa [hL.sym.back x hx0]

omit h in
theorem arm_gap (a : ArmInput) (s : Side) : (arm flip a s).gap = a.contactGap s := by
  by_cases hs : a.land s ∈ s.ray
  · rw [arm_right hs]
  · exact congrArg MatchedArm.gap (if_neg hs)

omit h in
theorem arm_some (hs : a.land s ∈ s.opp.ray) : (arm flip a s).restart.isSome = true := by rw [arm_wrong hs]; rfl

omit h in
theorem final_wrong (hs : a.land s ∈ s.opp.ray) :
    (arm flip a s).finalGap = -a.w.cum s |(value (arm flip a s).path.finish).re| * lam a.K := by rw [arm_wrong hs]

omit h in
theorem crit_two (hK : 0 < a.K) : period a.k = 2 * (crit a.K + 2) * lam a.K := by
  have := half_period hK
  show period (dual a.K) = _
  linarith

omit h in
theorem land_reversed (hR : Rays a) (hr : (a.initial s).finish = realPt (a.land s)) (h0 : a.land s ≠ 0) :
    (a.reversed.initial s.opp).finish = realPt (-(a.land s)⁻¹) ∧ a.reversed.land s.opp = -(a.land s)⁻¹ := by
  have h1 : (a.reversed.initial s.opp).finish = realPt (-(a.land s)⁻¹) := by
    rw [hR.exch, sym_exchange.finish, hr, exchange_realPt h0]
  exact ⟨h1, by show (value (a.reversed.initial s.opp).finish).re = _; rw [h1, value_realPt]⟩

/-- **The exchange carries the arm of `a` to the arm of the other colour of the exchanged input.** -/
theorem code (hR : Rays a) (hS : a.land s ∈ s.opp.ray → Second (launch flip a s) (sat E)) : exchangesCode flip a s := by
  have hK := K_pos h.big
  have hw := h.ends.1.1
  have hc0 : 0 ≤ crit a.K := by have := h.big; unfold crit; linarith
  have hx := h.ne s
  have hb : a.land s ∉ a.w.breaks := fun h' => h.off s (Finset.mem_union_left _ h')
  obtain ⟨hl0, hl⟩ := land_reversed hR (h.real s) hx
  have hP := crit_two hK
  rcases h.side s with hs | hs
  · have hs' : a.reversed.land s.opp ∈ s.opp.ray := hl ▸ inv_ray hs
    have hg : a.contactGap s + a.reversed.contactGap s.opp = -crit a.K * lam a.K := by
      have e1 : a.contactGap s = -a.w.cum s |a.land s| * lam a.K := if_pos hs
      have e2 : a.reversed.contactGap s.opp = -(a.w.complement a.K).cum s.opp |a.reversed.land s.opp| * lam a.K := if_pos hs'
      rw [e1, e2, hl, cum_compl_at hw hs hb]; ring
    have r1 := arm_right hs
    have r2 := arm_right hs'
    refine ⟨(hR.exch s).symm, ?_, ?_, ?_, ?_⟩
    · show (arm flip a s).path.map exchange = (arm flip a.reversed s.opp).path
      rw [r1, r2]; exact (hR.exch s).symm
    · show (arm flip a s).restart.isSome = (arm flip a.reversed s.opp).restart.isSome
      rw [r1, r2]
    · show (arm flip a s).gap + (arm flip a.reversed s.opp).gap = _
      rw [r1, r2]; exact hg
    · show (arm flip a s).finalGap + (arm flip a.reversed s.opp).finalGap = _
      rw [r1, r2]; exact hg
  · have hs' : a.reversed.land s.opp ∈ s.opp.opp.ray := hl ▸ inv_ray hs
    have hc := cum_compl_at (K := a.K) hw hs hb
    rw [opp_opp] at hc
    have h1 := lg_iff hR.mir (h.real s) hs
    have h2 : Lg a.reversed s.opp ↔ crit a.K < crit a.K - a.w.cum s.opp |a.land s| := by
      have := lg_iff (a := a.reversed) (s := s.opp) hR.mirX (by rw [hl]; exact hl0) hs'
      rw [this, hl, opp_opp]
      show crit a.K < (a.w.complement a.K).cum s _ ↔ _
      rw [hc]
    have hd := h.sides s hs
    have h3 : Lg a.reversed s.opp ↔ ¬ Lg a s := by
      rw [h1, h2]
      constructor
      · intro h4 h5; linarith
      · intro h4
        have := hd.resolve_right h4; linarith
    obtain ⟨hsame, hrest⟩ := launch_exchange h3
    obtain ⟨r, τ, hL⟩ := exists_launch hw hR s
    have hS' := hS hs
    obtain ⟨p1, p2, -, p4, p5, -⟩ := wrong_end hL hs hS'
    have hg : a.contactGap s + a.reversed.contactGap s.opp = -crit a.K * lam a.K := by
      have e1 : a.contactGap s = (2 + a.w.cum s.opp |a.land s|) * lam a.K -
          if a.w.cum s.opp |a.land s| < 0 then 0 else period a.k := if_neg fun h' => not_both s h' hs
      have e2 : a.reversed.contactGap s.opp = (2 + (a.w.complement a.K).cum s.opp.opp |a.reversed.land s.opp|) * lam a.K -
          if (a.w.complement a.K).cum s.opp.opp |a.reversed.land s.opp| < 0 then 0 else period a.k :=
        if_neg fun h' => not_both s.opp h' hs'
      rw [e1, e2, hl, opp_opp, hc]
      rcases hd with hd | hd
      · rw [if_pos hd, if_neg (by linarith), hP]; ring
      · rw [if_neg (by linarith), if_pos (by linarith), hP]; ring
    set b := launch flip a s
    set b' := launch flip a.reversed s.opp
    have ht : b'.slit.tail b' = b.slit.tail b := by rw [hsame.tail, hsame.slit]
    have hj : (a.initial s).finish = ((b.slit.tail b).map (restore flip a s)).start := by
      rw [← hL.first, hL.sym.finish, hL.sym.start, hS'.start]
    have hpath : (arm flip a s).path.map exchange = (arm flip a.reversed s.opp).path := by
      rw [arm_wrong hs, arm_wrong hs']
      show ((a.initial s).join ((b.slit.tail b).map (restore flip a s))).map exchange =
        (a.reversed.initial s.opp).join ((b'.slit.tail b').map (restore flip a.reversed s.opp))
      rw [sym_exchange.join hj, ht, hrest, hR.exch, map_comp hL.sym.iso sym_exchange.iso]
    have hf : (arm flip a.reversed s.opp).finalGap = -(crit a.K - a.w.cum s |r (b.slit.realAt
        ((b.slit.stage b).η (b.slit.hit b)).re)|) * lam a.K := by
      have e3 : (arm flip a.reversed s.opp).finalGap = -(a.w.complement a.K).cum s.opp
          |(value (arm flip a.reversed s.opp).path.finish).re| * lam a.K := final_wrong hs'
      rw [e3, ← hpath, sym_exchange.finish, p1, exchange_realPt (ne_of_ray p2), value_realPt, cum_compl_at hw p2 p4]
    refine ⟨(hR.exch s).symm, hpath, ?_, ?_, ?_⟩
    · exact (arm_some hs).trans (arm_some hs').symm
    · show (arm flip a s).gap + (arm flip a.reversed s.opp).gap = _
      rw [arm_gap, arm_gap]; exact hg
    · show (arm flip a s).finalGap + (arm flip a.reversed s.opp).finalGap = _
      rw [p5, hf]; ring

end Reg

end IGBlueprint.Lib.N43_3Fin
