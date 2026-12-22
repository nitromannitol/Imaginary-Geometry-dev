import IGBlueprint.Lib.N10_7FinStt

/-!
# Node 10.7: the state of a side run at the top end
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N8_1Fin (mvU mvM top_eq)
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_cases rim_real rim_sub cht_exchange opp_opp)
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {b : ℝ} {js : List ℝ}

theorem lev_zero (ρ L : ℝ) : lev ρ L 0 = ρ := by unfold lev; rw [zero_mul, neg_zero, Real.exp_zero, one_mul]

theorem lev_le {ρ L a : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (ha : 0 ≤ a) : lev ρ L a ≤ ρ :=
  (lev_anti hρ hL ha).trans (lev_zero ρ L).le

/-- **The top end.** -/
theorem state_top (hk : ordinary k) (b : ℝ) (js : List ℝ) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {s : Side} {r : SideRun}, Drn k s b js r → End.markFree .top r.u → ∀ {L : ℝ}, 1 ≤ L →
      r.law {h | ¬ StG r .top h (Mv js) L} ≤ ENNReal.ofReal (C * Real.exp (-c * L)) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨B, G, hB, hG, hFam⟩ := exists_bounds hk b js
  obtain ⟨C₁, c₁, hC₁, hc₁, H1⟩ := op_le hk hB (Mv js)
  obtain ⟨C₂, c₂, hC₂, hc₂, H2⟩ := in_states hk hB hG (Mv js)
  obtain ⟨C, c, hC, hc, H⟩ := exp_three hC₁ hc₁ hC₂ hc₂ one_pos one_pos 0
  refine ⟨C, c, hC, hc, fun {s r} hr hfree {L} hL => ?_⟩
  obtain rfl := hr.hs
  have hL0 : 0 < L := one_pos.trans_le hL
  have hprob : IsProbabilityMeasure r.law := N7_1F.isProb_word r.k _
  have hk' : ordinary r.k := by rw [hr.hk]; exact hk
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  obtain ⟨T, hD, hT⟩ := exists_disk hr.mid r.s
  change Dsk r.s r.disk.chart T at hD
  have F0 := fam_alt (hFam hr .top false)
  have F1 := fam_alt (hFam hr .top true)
  have hm : ∀ i ∈ (r.u.inSide r.disk).steps, i.1 ≤ T 1 := fun i hi => by
    obtain ⟨m, hm, e⟩ := steps_side hr hT hi
    have h2 := marks_free hfree hm
    rw [ite_eq_right (by simp)] at h2
    rw [e]; exact T.monotone h2
  have e1 := H1 (L := L) (r := rF (Mv js) L) F1.fresh F1.hk F1.hs F1.he F1.hφ (lev_pos (by norm_num) L _) hL0.le
    (F1.good.mono fun h hh => ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩)
  have e2 := H2 (ρ := rho L) F0 (lev_pos (by norm_num) L 9) hL0.le
  simp only [ph_eq] at e1 e2
  have hl1 : Real.exp (-L) * rF (Mv js) L = lev (1 / 2) L (32 * Mv js + 14) := by
    have h := lev_add (1 / 2) L (32 * Mv js + 13) 1
    rw [one_mul] at h
    unfold rF; rw [h]; congr 1; ring
  refine (union_three (n := 0) (z := ENNReal.ofReal (1 * Real.exp (-1 * L))) (E := fun _ => ∅)
    (measure_mono_null (fun h hh => hh) (ae_iff.1 ((hr.ok hk .top).and (hr.ae hk)))) e1 e2
    (fun j hj => absurd hj (by simp)) fun h hh => ?_).trans (H L hL0.le)
  by_contra hcon
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hcon
  obtain ⟨⟨⟨n1, n2⟩, n3⟩, -⟩ := hcon
  refine hh ?_
  obtain ⟨H, hA⟩ := not_not.1 n1
  have q0 : EqOn (Oc r .top h false) (exchange ∘ r.disk.chart) (closure half) := outF_out H false
  have q1 : EqOn (Oc r .top h true) (exchange ∘ r.disk.chart ∘ (r.up h).retained.chart ∘ exchange)
    (closure half) := outF_out H true
  have hlen : ∀ c n, ((psg r h c).cursor n).done = false → n ≤ Mv js := fun c n h0 =>
    dat_len (H.ord c) (H.reg c) (hA.dat c) h0
  obtain ⟨m, a0, a1⟩ := exists_end (H.ord false) (H.val false) (H.reg false)
  -- the pass toward the tested end
  obtain ⟨y, y1, y2⟩ := top_lad hD (ρ := rho L) (lev_pos (by norm_num) L 9)
    ((lev_le hhalf hL0.le (by norm_num)).trans (by norm_num)) hL0 (4 * Mv js + 4) hm
  have hins := not_not.1 (not_and.1 n3 ⟨y, y1.congr q0.symm, y2⟩)
  obtain ⟨i1, ⟨t, i2, i3⟩, -⟩ := hins m (hlen _ m a0) a0
  have hrF : lev (rho L) L (32 * Mv js + 4) = rF (Mv js) L := by
    rw [show lev (rho L) L (32 * Mv js + 4) = lev (1 / 2) L (9 + (32 * Mv js + 4)) from lev_add _ _ _ _]
    unfold rF; congr 1; ring
  rw [hrF] at i1 i3
  have i1 := i1.congr (H.ord _) (H.val _) (H.reg _) a0 q0
  have i3' : ∀ x, 0 ≤ x → x ≤ t →
      (exchange ∘ r.disk.chart) (realPt ((psg r h false).side.sign * x)) ∉ lowC (rF (Mv js) L) := fun x hx hxt => by
    rw [← q0 (realPt_mem _)]; exact i3 x hx hxt
  -- the pass away from it
  have hfar := (top_far (p := psg r h false) (H.ord false) (H.val false) (H.reg false) hD a0 a1 i1).congr q1.symm
  have hpc := not_not.1 (not_and.1 n2 hfar)
  rw [hl1] at hpc
  refine StG.mk' hL0.le H hlen hfar (fun n hn h0 => (hpc n (hlen true n h0) hn h0).mono
    (lev_anti hhalf hL0.le (by linarith))) (fun hdis => ?_) hins
  have hdis : 0 < -(b + js.sum) := by rwa [displacement_eq hr] at hdis
  have hrd : ¬ ((psg r h false).cursor m).w.ready := fun hrd => by
    obtain ⟨-, -, -, -, h5⟩ := pole_end (H.ord false) (H.val false) (H.reg false) a0 a1
    rw [ite_eq_left hrd] at h5
    have hg := (end_at (H.ord false) (H.val false) (H.reg false) a0 a1).1
    have h6 := (flip_ends (data_of_remaining hg).1).1
    rw [h5, neg_zero] at h6
    have h7 := hA.db
    have h8 : (psg r h true).data.bottom = 0 := h6
    rw [h8, min_eq_left (by linarith)] at h7
    linarith
  exact (top_mono (p := psg r h false) (H.ord false) (H.val false) (H.reg false) hD a0 a1 hrd i1 i2 i3').congr q1.symm

/-- **The state of a side run is good up to an exponentially small probability.** -/
theorem state_le (hk : ordinary k) (b : ℝ) (js : List ℝ) (e : End) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {s : Side} {r : SideRun}, Drn k s b js r → e.markFree r.u → ∀ {L : ℝ}, 1 ≤ L →
      r.law {h | ¬ StG r e h (Mv js) L} ≤ ENNReal.ofReal (C * Real.exp (-c * L)) := by
  cases e
  · exact state_bot hk b js
  · exact state_top hk b js

end IGBlueprint.Lib.N10_7Fin
