import IGBlueprint.Lib.N10_9MkFinCor

/-!
# Node 10.9, step S1: the comparison for a piece that ends at the tested end, from a bound for the states
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_9MkFin

open IGBlueprint IGBlueprint.Lib.N10_7Fin IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.N7_3Fin hiding pth
open IGBlueprint.Lib.N8_1Fin (mvU mvM)
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_cases rim_real rim_sub cht_exchange opp_opp)
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {e : End} {b : ℝ} {js : List ℝ} {F₀ : Wall → Prop}

/-- **A piece that ends at the tested end.** -/
theorem coreF_in (hk : ordinary k) (hst : StBd k e b js F₀) (hd : dsp e b js < 0) : CoreF k s e b js F₀ := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  set N := Mv js with hN
  set δ := dsp e b js with hδ
  set σ : Side := if !aw e then s.opp else s with hσ
  have hav : -2 < avoid k := by unfold avoid; linarith [hk.1]
  have habs : 0 < |δ| := abs_pos.2 hd.ne
  set a₁ := σ.select (-2 + |δ|) (avoid k) with ha₁
  set a₂ := σ.select (avoid k) (-2 + |δ|) with ha₂
  have hsel2 : ∀ (σ : Side) (x y : ℝ), -2 < x → -2 < y → -2 < σ.select x y := fun σ x y hx hy => by
    cases σ <;> assumption
  have h1 : -2 < a₁ := hsel2 _ _ _ (by linarith) hav
  have h2 : -2 < a₂ := hsel2 _ _ _ hav (by linarith)
  obtain ⟨K, hK, hlev⟩ := lev_const N
  obtain ⟨C₁, c₁, hC₁, hc₁, H₁⟩ := hst
  obtain ⟨B, G, hB, hG, hFam⟩ := exists_bounds hk b js
  obtain ⟨C₂, c₂, ε, hC₂, hc₂, hε, H₂⟩ := in_leg hk hB hG h1 h2
  obtain ⟨C, c, hC, hc, H⟩ := exp_three hC₁ hc₁ one_pos one_pos hC₂ hc₂ (N + 1)
  refine ⟨N + 1, K, C, c, ε, hK, hC, hc, hε, fun r hr hfree L hL => ?_⟩
  have hL0 : 0 < L := one_pos.trans_le hL
  have hprob : IsProbabilityMeasure r.law := N7_1F.isProb_word r.k _
  have hk' : ordinary r.k := by rw [hr.hk]; exact hk
  have hdr : e.displacement r.u = δ := displacement_eq hr e
  have hout : ∀ n, r.outside (!aw e, n) = σ := fun n => outside_eq hr _ n
  have F := hFam hr e (!aw e)
  have F' := fam_alt F
  have hrl : ∀ n, 0 < rl L n := fun n => lev_pos (lev_pos (by norm_num) _ _) _ _
  have hRv : 0 < Rv L := two_pos.trans_le (Rv_two L)
  -- the scales
  choose sel A hsel hA hsA using fun n => gate_sel hk F' hRv (rl L n) n
  have htot : ∀ n, ∀ᵐ h ∂r.law, Act (psg r h (!aw e)) n →
      ((psg r h (!aw e)).cursor n).w.total .left = a₁ ∧ ((psg r h (!aw e)).cursor n).w.total .right = a₂ := by
    intro n
    filter_upwards [hr.ok hk e, ae_top hk hr hd] with h Hok ht hact
    obtain ⟨t1, t2⟩ := totals Hok (!aw e) hact.1
    rw [ht, hr.hk, show (psg r h (!aw e)).side = σ from F.hs h] at *
    rw [show -dsp e b js = |δ| from (abs_of_neg hd).symm] at t1
    clear_value σ
    cases σ
    · exact ⟨t1, t2⟩
    · exact ⟨t2, t1⟩
  -- one grid for all pieces
  have hev : ∀ᶠ j : ℕ in atTop, ∀ n ∈ Finset.range (N + 1), _ := (Filter.eventually_all_finset _).2 fun n hn =>
    H₂ F' (hrl n) hL0.le n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)) (htot n) (hsel n) (hA n) (hsA n)
  obtain ⟨j, hj⟩ := hev.exists
  have hj' := fun n (hn : n ≤ N) => hj n (Finset.mem_range.2 (Nat.lt_succ_iff.2 hn))
  simp only [ph_eq, chm_alt] at hj' hsA
  choose hE Γ θ hθm hΓm hΓ hrect hbad using hj'
  have hmk := cker_markov hk (if aw e then s.opp else s) |δ|
  set Θ : Leg → Kernel HField Curve := fun i =>
    if h : i.1 = !aw e ∧ i.2 ≤ N then θ i.2 h.2 else cker k (if aw e then s.opp else s) |δ| with hΘ
  have hΘm : ∀ i, IsMarkovKernel (Θ i) := fun i => by
    by_cases h : i.1 = !aw e ∧ i.2 ≤ N
    · rw [show Θ i = θ i.2 h.2 from dite_eq_left h]; exact hθm _ _
    · rw [show Θ i = cker k (if aw e then s.opp else s) |δ| from dite_eq_right h]; exact hmk
  have hΘi : ∀ n (hn : n ≤ N), Θ (!aw e, n) = θ n hn := fun n hn => dite_eq_left ⟨rfl, hn⟩
  have hΘa : ∀ n, Θ (aw e, n) = cker k (if aw e then s.opp else s) |δ| := fun n =>
    dite_eq_right fun h => absurd h.1 (by simp)
  obtain ⟨P, hP1, hP2, hP3⟩ := exists_joint r.law Θ
  have hPi : ∀ n (hn : n ≤ N), ∀ S : Set (HField × Curve), MeasurableSet S →
      P {p | (p.1, p.2 (!aw e, n)) ∈ S} = ∫⁻ h, θ n hn h (Prod.mk h ⁻¹' S) ∂r.law := fun n hn => by
    have := hP3 (!aw e, n); rwa [hΘi n hn] at this
  set q : Par := ⟨True, e, r.s, f0 r e, Rv L, ε, rl L, j⟩ with hq
  refine ⟨q.plan r, P, q.plan_allowed r, ⟨hP1, hP2, fun i hi => ?_⟩, fun d hd' => ?_⟩
  · obtain ⟨c', n⟩ := i
    have hn : n ≤ N := Nat.lt_succ_iff.1 hi
    rcases Bool.eq_or_eq_not c' (aw e) with rfl | rfl
    · have hPa := hP3 (aw e, n)
      rw [hΘa] at hPa
      refine given_away hk' hP2 (hr.ok hk e) hPa (by rw [hr.hk]; exact (hFam hr e (aw e)).fresh) _
        fun A D hA hD => ?_
      rw [hr.hk, hdr, outside_eq hr]
      rfl
    · refine given_in (q := q) (sel := sel n) (A := A n) (Γ := Γ n hn) (a₁ := a₁) (a₂ := a₂) (B := B) (G := G) (N₀ := N)
        (s := σ) hk' hP2 (hr.ok hk e) (hPi n hn) ?_ rfl rfl rfl trivial hε (Rv_two L) (hsel n) (hsA n) (hE n hn)
        (hΓm n hn) (hΓ n hn) (by rw [hout, hr.hk, hdr]) (by rw [hout, hr.hk, hdr]) ?_
      · rw [hr.hk]; exact F
      · rw [hr.hk]; exact hrect n hn
  · have hd0 : 0 < d := by nlinarith [mul_pos hK hL0]
    have hl1 : Real.exp (-(d / 2)) ≤ lo N L := (Real.exp_le_exp.2 (by linarith)).trans (hlev L hL).1
    have hb : ∀ n ∈ Finset.range (N + 1), P {p | (p.1, p.2 (!aw e, n)) ∈ {z : HField × Curve |
        Act (psg r z.1 (!aw e)) n ∧ (∃ i, N10_7Fin.Gate σ (Rv L) (rl L n) (chr r e (!aw e) n z.1)
          ((psg r z.1 (!aw e)).cursor n).w (bs i)) ∧ (stg (psg r z.1 (!aw e)) n).life = ⊤ ∧
          ¬ InGood (psg r z.1 (!aw e)) (Oc r e z.1 (!aw e)) (Rv L) (rl L n) (Real.exp (-L) * rl L n) ε j n z.2}} ≤
        ENNReal.ofReal (C₂ * Real.exp (-c₂ * L)) := fun n hn => by
      have hn : n ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      have := hθm n hn
      exact (joint_event (hPi n hn) _).trans (hbad n hn)
    refine (union_three (N := ∅) (B := ∅) (y := ENNReal.ofReal (1 * Real.exp (-1 * L))) (n := N + 1)
      measure_empty ((fst_event hP2 {h | ¬ StG r e h N L}).trans (H₁ hr hfree hL))
      (by rw [measure_empty]; exact zero_le) hb fun p hp => ?_).trans (H L hL0.le)
    by_contra hcon
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hcon
    obtain ⟨⟨⟨-, n2⟩, -⟩, n4⟩ := hcon
    have hS : StG r e p.1 N L := not_not.1 n2
    refine hp (succ_in hS hL0.le hd0 hl1 (by rw [hdr]; exact hd) hε (Nat.lt_succ_self N) (q := q) rfl rfl rfl trivial
      rfl rfl rfl rfl fun n hn hact hlife => ?_)
    by_contra hng
    refine n4 n (Finset.mem_range.2 (Nat.lt_succ_iff.2 hn)) ⟨hact, ?_, hlife, hng⟩
    have := (hS.ins n hn hact.1).2.2
    rwa [show (psg r p.1 (!aw e)).side = σ from F.hs p.1] at this

/-- **The comparison at each level**, from a bound for the states. -/
theorem coreF (hk : ordinary k) (s : Side) (hst : StBd k e b js F₀) : CoreF k s e b js F₀ := by
  rcases lt_trichotomy (dsp e b js) 0 with h | h | h
  · exact coreF_in hk hst h
  · exact coreF_zero hk hst h
  · exact coreF_aw hk hst h

end IGBlueprint.Lib.N10_9MkFin
