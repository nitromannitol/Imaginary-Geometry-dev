import IGBlueprint.Lib.N10_7FinSuc
import IGBlueprint.Lib.N10_7FinInl
import IGBlueprint.Lib.N10_7FinAwl

/-!
# Node 10.7: the comparison at one level

`Core`: at each level there is a plan with samples that succeeds up to an exponentially small probability.
`core_zero`, `core_aw`, `core_in`: the neutral end, a piece that starts there, a piece that ends there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.StrongMarkov (rpathAt cutM)
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim)
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem lev_const (N : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, 1 ≤ L →
    Real.exp (-(K * L)) ≤ lo N L ∧ Real.exp (-(K * L)) ≤ lvl L (rF N L) := by
  have hE := eA_pos
  have hpi := Real.pi_pos
  set D : ℝ := 4 * (eA / Real.pi * 11 + Real.pi * eA + 1) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨32 * N + 40 + D, by positivity, fun L hL => ?_⟩
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hhalf : Real.exp (-L) ≤ 1 / 2 := by
    refine (Real.exp_le_exp.2 (neg_le_neg hL)).trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hdep : dep L ≤ D * L := by
    unfold dep
    have h1 : 0 < eA / Real.pi := by positivity
    have h2 : 0 < Real.pi * eA := by positivity
    rw [hD]
    nlinarith [mul_le_mul_of_nonneg_left hL h1.le, mul_le_mul_of_nonneg_left hL h2.le]
  have key : ∀ x : ℝ, x + L ≤ (32 * N + 40 + D) * L →
      Real.exp (-((32 * N + 40 + D) * L)) ≤ Real.exp (-x) * (1 / 2) := fun x hx =>
    calc _ ≤ Real.exp (-x + -L) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (-x) * Real.exp (-L) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hhalf (Real.exp_pos _).le
  constructor
  · exact key _ (by nlinarith)
  · have e : lvl L (rF N L) = Real.exp (-(L + 1 + dep L + (32 * N + 13) * L)) * (1 / 2) := by
      unfold lvl rF lev
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    rw [e]
    exact key _ (by nlinarith)

theorem joint_event {Ω J C : Type} [MeasurableSpace Ω] [MeasurableSpace C] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (Ω × (J → C))} {i : J} {θ : Kernel Ω C} [IsMarkovKernel θ]
    (hθ : ∀ S : Set (Ω × C), MeasurableSet S → P {p | (p.1, p.2 i) ∈ S} = ∫⁻ ω, θ ω (Prod.mk ω ⁻¹' S) ∂μ)
    (Q : Set (Ω × C)) : P {p | (p.1, p.2 i) ∈ Q} ≤ (μ ⊗ₘ θ) Q := by
  have hm : Measurable fun p : Ω × (J → C) => (p.1, p.2 i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have e : P.map (fun p => (p.1, p.2 i)) = μ ⊗ₘ θ := by
    ext S hS
    rw [Measure.map_apply hm hS, Measure.compProd_apply hS]
    exact hθ S hS
  rw [← e]
  exact Measure.le_map_apply hm.aemeasurable _

theorem fst_event {Ω J C : Type} [MeasurableSpace Ω] [MeasurableSpace C] {μ : Measure Ω}
    {P : Measure (Ω × (J → C))} (hP : P.map Prod.fst = μ) (Q : Set Ω) : P {p | p.1 ∈ Q} ≤ μ Q := by
  rw [← hP]; exact Measure.le_map_apply measurable_fst.aemeasurable _

/-- The displacement of the end. -/
def dsp (e : End) (b : ℝ) (js : List ℝ) : ℝ := if aw e then -(b + js.sum) else b

/-- The comparison at each level. -/
def Core (k : ℝ) (s : Side) (e : End) (b : ℝ) (js : List ℝ) : Prop :=
  ∃ (m : ℕ) (K C c ε : ℝ), 0 < K ∧ 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ r : SideRun, Drn k s b js r → e.markFree r.u →
    ∀ L : ℝ, 1 ≤ L → ∃ (T : TailPlan) (P : Measure (HField × (Leg → Curve))), T.allowed r ∧ T.samples r e m P ∧
      ∀ d : ℝ, K * L ≤ d / 2 → P {p | ¬ T.success r e m d ε p} ≤ ENNReal.ofReal (C * Real.exp (-c * L))

variable {k : ℝ} {s : Side} {e : End} {b : ℝ} {js : List ℝ}

/-- The reference law of the pieces that start at the tested end, as a constant kernel. -/
def cker (k : ℝ) (σ : Side) (β : ℝ) : Kernel HField Curve := Kernel.const _ (chordal k (v0 k σ β))

theorem cker_markov (hk : ordinary k) (σ : Side) (β : ℝ) : IsMarkovKernel (cker k σ β) :=
  ⟨fun _ => StageLaw.isProbabilityMeasure_chordal hk.1 (passWord_ordered (const_valid _))⟩

theorem core_zero (hk : ordinary k) (hd : dsp e b js = 0) : Core k s e b js := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨K, hK, hlev⟩ := lev_const (Mv js)
  obtain ⟨C, c, hC, hc, H⟩ := state_le hk b js e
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

theorem ae_bottom (hk : ordinary k) {r : SideRun} (hr : Drn k s b js r) (hd : 0 < dsp e b js) :
    ∀ᵐ h ∂r.law, (psg r h (aw e)).data.bottom = dsp e b js := by
  filter_upwards [hr.ae hk] with h hh
  cases e
  · exact hh.ub
  · have hd : 0 < -(b + js.sum) := hd
    show (psg r h true).data.bottom = -(b + js.sum)
    rw [hh.db, min_eq_left (by linarith)]

theorem ae_top (hk : ordinary k) {r : SideRun} (hr : Drn k s b js r) (hd : dsp e b js < 0) :
    ∀ᵐ h ∂r.law, (psg r h (!aw e)).data.top = -dsp e b js := by
  filter_upwards [hr.ae hk] with h hh
  cases e
  · have hd : b < 0 := hd
    show (psg r h true).data.top = -b
    rw [hh.dt, min_eq_left hd.le]
  · show (psg r h false).data.top = - -(b + js.sum)
    rw [hh.ut, neg_neg]

/-- **A piece that starts at the tested end.** -/
theorem core_aw (hk : ordinary k) (hd : 0 < dsp e b js) : Core k s e b js := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨K, hK, hlev⟩ := lev_const (Mv js)
  obtain ⟨C₁, c₁, hC₁, hc₁, H₁⟩ := state_le hk b js e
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

end IGBlueprint.Lib.N10_7Fin
