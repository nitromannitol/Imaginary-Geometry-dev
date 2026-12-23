import IGBlueprint.Lib.N10_7FinCin

/-!
# Node 10.9, step S1: the comparison at one level, from a bound for the states

`coreF_zero`, `coreF_aw`: the comparisons of 10.7 for a neutral end and for a piece that starts at the tested end. The
condition on the marks enters only through the bound `StBd` for the states, so it is a parameter `F₀` here.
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

/-- The bound for the states of the side runs whose wall satisfies `F₀`. -/
def StBd (k : ℝ) (e : End) (b : ℝ) (js : List ℝ) (F₀ : Wall → Prop) : Prop := ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ {s : Side} {r : SideRun}, Drn k s b js r → F₀ r.u → ∀ {L : ℝ}, 1 ≤ L →
    r.law {h | ¬ StG r e h (Mv js) L} ≤ ENNReal.ofReal (C * Real.exp (-c * L))

/-- The comparison at each level, for the side runs whose wall satisfies `F₀`. -/
def CoreF (k : ℝ) (s : Side) (e : End) (b : ℝ) (js : List ℝ) (F₀ : Wall → Prop) : Prop :=
  ∃ (m : ℕ) (K C c ε : ℝ), 0 < K ∧ 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ r : SideRun, Drn k s b js r → F₀ r.u →
    ∀ L : ℝ, 1 ≤ L → ∃ (T : TailPlan) (P : Measure (HField × (Leg → Curve))), T.allowed r ∧ T.samples r e m P ∧
      ∀ d : ℝ, K * L ≤ d / 2 → P {p | ¬ T.success r e m d ε p} ≤ ENNReal.ofReal (C * Real.exp (-c * L))

theorem coreF_zero (hk : ordinary k) (hst : StBd k e b js F₀) (hd : dsp e b js = 0) : CoreF k s e b js F₀ := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨K, hK, hlev⟩ := lev_const (Mv js)
  obtain ⟨C, c, hC, hc, H⟩ := hst
  refine ⟨0, K, C, c, 1, hK, hC, hc, one_pos, fun r hr hfree L hL => ?_⟩
  have hprob : IsProbabilityMeasure r.law := N7_1F.isProb_word r.k _
  have hmk := cker_markov hk s 1
  obtain ⟨P, hP1, hP2, -⟩ := exists_joint r.law fun _ : Leg => cker k s 1
  set q : Par := ⟨False, e, r.s, f0 r e, 1, 1, fun _ => 1, 0⟩
  refine ⟨q.plan r, P, q.plan_allowed r, ⟨hP1, hP2, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, fun d hd' => ?_⟩
  refine (measure_mono fun p hp => ?_).trans ((fst_event hP2 {h | ¬ StG r e h (Mv js) L}).trans (H hr hfree hL))
  intro hS
  refine hp (succ_zero hS (le_trans (Real.exp_le_exp.2 ?_) (hlev L hL).1) (by rw [displacement_eq hr]; exact hd) _ _ _ _)
  nlinarith [mul_pos hK (one_pos.trans_le hL)]

/-- **A piece that starts at the tested end.** -/
theorem coreF_aw (hk : ordinary k) (hst : StBd k e b js F₀) (hd : 0 < dsp e b js) : CoreF k s e b js F₀ := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨K, hK, hlev⟩ := lev_const (Mv js)
  obtain ⟨C₁, c₁, hC₁, hc₁, H₁⟩ := hst
  obtain ⟨B, G, hB, hG, hFam⟩ := exists_bounds hk b js
  obtain ⟨C₂, c₂, hC₂, hc₂, H₂⟩ := away_leg hk hd hG
  obtain ⟨C, c, hC, hc, H⟩ := exp_three hC₁ hc₁ hC₂ hc₂ one_pos one_pos 0
  refine ⟨1, K, C, c, 1, hK, hC, hc, one_pos, fun r hr hfree L hL => ?_⟩
  have hL0 : 0 < L := one_pos.trans_le hL
  have hprob : IsProbabilityMeasure r.law := N7_1F.isProb_word r.k _
  have hk' : ordinary r.k := by rw [hr.hk]; exact hk
  have hdr : e.displacement r.u = dsp e b js := displacement_eq hr e
  have F := hFam hr e (aw e)
  obtain ⟨θ, hθm, hrect, hbad⟩ := H₂ (fam_alt F) (r := rF (Mv js) L) (L := L) (lev_pos (by norm_num) _ _) hL0.le
    (ae_bottom hk hr hd)
  simp only [ph_eq] at hbad
  have hmk := cker_markov hk s 1
  set Θ : Leg → Kernel HField Curve := fun i => if i = (aw e, 0) then θ else cker k s 1 with hΘ
  have hΘm : ∀ i, IsMarkovKernel (Θ i) := fun i => by simp only [hΘ]; split_ifs <;> infer_instance
  obtain ⟨P, hP1, hP2, hP3⟩ := exists_joint r.law Θ
  have hΘ0 : Θ (aw e, 0) = θ := ite_eq_left rfl
  set q : Par := ⟨False, e, r.s, f0 r e, 1, 1, fun _ => 1, 0⟩ with hq
  have hP30 := hP3 (aw e, 0)
  rw [hΘ0] at hP30
  refine ⟨q.plan r, P, q.plan_allowed r, ⟨hP1, hP2, fun i hi => ?_⟩, fun d hd' => ?_⟩
  · obtain ⟨c', n⟩ := i
    obtain rfl : n = 0 := by have : n < 1 := hi; omega
    rcases Bool.eq_or_eq_not c' (aw e) with rfl | rfl
    · refine given_away hk' hP2 (hr.ok hk e) hP30 (by rw [hr.hk]; exact F.fresh) _ fun A D hA hD => ?_
      rw [hr.hk, hdr, abs_of_pos hd, outside_eq hr]
      exact hrect A D hA hD
    · have hemp : {p : HField × (Leg → Curve) | (q.plan r).available r e (!aw e, 0) p.1} = ∅ := by
        refine eq_empty_of_forall_notMem fun p hp => ?_
        rcases hp.2 with h1 | h1
        · exact absurd ((away_iff _ _).1 h1) (by simp)
        · have h3 : (q.plan r).cut (!aw e, 0) p.1 = triv := by
            show q.ct _ (r.pre (!aw e, 0) p.1) = _
            unfold Par.ct; rw [ite_eq_right fun h => h.1]
          rw [h3] at h1
          exact h1.1
      rw [hemp, Measure.restrict_empty]
      exact given_zero _ _ _
  · have hd0 : 0 < d := by nlinarith [mul_pos hK hL0]
    have hl1 : Real.exp (-(d / 2)) ≤ lo (Mv js) L := (Real.exp_le_exp.2 (by linarith)).trans (hlev L hL).1
    have hl2 : Real.exp (-d) ≤ lvl L (rF (Mv js) L) := (Real.exp_le_exp.2 (by linarith)).trans (hlev L hL).2
    set Q : Set (HField × Curve) := {z | FarHigh (psg r z.1 (aw e)) (Oc r e z.1 (aw e)) (rF (Mv js) L) ∧
      BankMono (if aw e then s.opp else s) (Oc r e z.1 (aw e)) (rF (Mv js) L) ∧
      ¬ OutGood (psg r z.1 (aw e)) (Oc r e z.1 (aw e)) (lvl L (rF (Mv js) L)) z.2} with hQ
    have hb2 : P {p | (p.1, p.2 (aw e, 0)) ∈ {z : HField × Curve | z.1 ∈ {h | Act (psg r h (aw e)) 0} ∧ z ∈ Q}} ≤
        ENNReal.ofReal (C₂ * Real.exp (-c₂ * L)) :=
      (joint_event hP30 _).trans ((joint_restrict (null_act hk F.fresh F.hk F.hs 0) Q).trans hbad)
    refine (union_three (N := ∅) (n := 0) (z := ENNReal.ofReal (1 * Real.exp (-1 * L))) (E := fun _ => ∅)
      measure_empty ((fst_event hP2 {h | ¬ StG r e h (Mv js) L}).trans (H₁ hr hfree hL)) hb2
      (fun j hj => absurd hj (by simp)) fun p hp => ?_).trans (H L hL0.le)
    by_contra hcon
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hcon
    obtain ⟨⟨⟨-, n2⟩, n3⟩, -⟩ := hcon
    have hS : StG r e p.1 (Mv js) L := not_not.1 n2
    have hdp : 0 < e.displacement r.u := by rw [hdr]; exact hd
    obtain ⟨hst, -⟩ := active_aw hS.ok hS.end_ ((Real.exp_le_exp.2 (by linarith)).trans hl1 : Real.exp (-d) ≤ _) hdp
    have hact := (stoch_iff hS.ok _ _).1 hst
    refine hp (succ_aw hS hd0 hl1 hl2 hdp _ one_pos _ ?_)
    by_contra hng
    refine n3 ⟨hact, hS.far, ?_, hng⟩
    have := hS.mono hdp
    rwa [show (psg r p.1 (aw e)).side = if aw e then s.opp else s from F.hs p.1] at this

end IGBlueprint.Lib.N10_9MkFin
