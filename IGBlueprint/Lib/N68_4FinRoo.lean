import IGBlueprint.Lib.N68_4FinBlk
import IGBlueprint.Lib.N68_4FinDefs
import IGBlueprint.Lib.N36_2FinPhy

/-!
# Node 68.4, step `RootStep`: the rooted fillings

`rootStep`: if the plain filling has no two intervals which wind around each other, then a rooted filling has no two such intervals apart from its two ends. By `nestedPlain`
(49.2) the rooted curve is, in the domains of the cuts at small times, a conformal image of a plain filling; these domains exhaust the half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (toRound ofRound)
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked)
open IGBlueprint.Lib.N49_2Fin
open IGBlueprint.Lib.N34_5Fin (Open34_2 Open34_3 Open34_4)

variable {A : Curve}

/-- A winding pair in one clock gives one in the other clock. -/
theorem quad_clk {w y : ℝ → ℂ} {φ : ℝ → ℝ} (h : Clk φ) (e : ∀ t ∈ Icc (0 : ℝ) 1, w (φ t) = y t) {a b c d : ℝ} (ha : 0 ≤ a) (hbc : b ≤ c) (hd : d ≤ 1) (g : Gd w a b w c d) :
    ∃ a' b' c' d', a' ∈ Icc (0 : ℝ) 1 ∧ d' ∈ Icc (0 : ℝ) 1 ∧ b' ≤ c' ∧ φ a' = a ∧ φ d' = d ∧ Gd y a' b' y c' d' ∧ box y a' b' y c' d' = box w a b w c d := by
  have hab := g.hab
  have hcd := g.hcd
  have next : ∀ x' ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, φ x' ≤ z → ∃ z' ∈ Icc (0 : ℝ) 1, x' ≤ z' ∧ φ z' = z := fun x' hx' z hz hle => by
    rcases hle.eq_or_lt with rfl | hlt
    · exact ⟨x', hx', le_rfl, rfl⟩
    · obtain ⟨z', hz', e'⟩ := h.surj hz
      refine ⟨z', hz', le_of_not_gt fun hn => ?_, e'⟩
      have := h.mono hz' hx' hn.le
      rw [e'] at this; exact absurd this (not_le.2 hlt)
  obtain ⟨a', ha', rfl⟩ := h.surj (show a ∈ Icc (0 : ℝ) 1 from ⟨ha, by linarith⟩)
  obtain ⟨b', hb', ab, rfl⟩ := next a' ha' b ⟨by linarith, by linarith⟩ hab
  obtain ⟨c', hc', bc, rfl⟩ := next b' hb' c ⟨by linarith, by linarith⟩ hbc
  obtain ⟨d', hd', cd, rfl⟩ := next c' hc' d ⟨by linarith, by linarith⟩ hcd
  have s1 : Icc a' b' ⊆ Icc 0 1 := Icc_subset_Icc ha'.1 hb'.2
  have s2 : Icc c' d' ⊆ Icc 0 1 := Icc_subset_Icc hc'.1 hd'.2
  obtain ⟨g1, b1⟩ := box_mono h.cont h.mono ab cd s1 s2 g
  obtain ⟨g2, b2⟩ := gd_congr g1 (P' := y) (Q' := y) (fun s hs => (e s (s1 hs)).symm) fun s hs => (e s (s2 hs)).symm
  exact ⟨a', b', c', d', ha', hd', bc, rfl, rfl, g2, b2.trans b1⟩

/-- **A curve which is without winding in domains that exhaust the half-plane.** -/
theorem nin_union (hd : unitInterval ⊆ closure {t | t ∈ unitInterval ∧ A.run t ∈ half}) {U : ℕ → Region}
    (hU : ∀ p ∈ half, ∀ᶠ n in atTop, p ∈ U n)
    (hn : ∀ n, ∀ a b c d, A.firstIn (U n) ≤ a → b ≤ c → d ≤ A.lastIn (U n) → Gd (crv A) a b (crv A) c d → box (crv A) a b (crv A) c d = 0) : Nin (crv A) := by
  intro a b c d ha hbc hd1 g
  have hab := g.hab
  have hcd := g.hcd
  have pick : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ t ∈ Ioo x y, t ∈ unitInterval ∧ A.run t ∈ half := fun x y hx hxy hy => by
    obtain ⟨t, h1, h2⟩ := mem_closure_iff.1 (hd (show (x + y) / 2 ∈ unitInterval from ⟨by linarith, by linarith⟩)) (Ioo x y) isOpen_Ioo ⟨by linarith, by linarith⟩
    exact ⟨t, h1, h2⟩
  obtain ⟨t, ht, ht1, ht2⟩ := pick 0 a le_rfl ha (by linarith)
  obtain ⟨u, hu, hu1, hu2⟩ := pick d 1 (by linarith) hd1 le_rfl
  obtain ⟨n, n1, n2⟩ := ((hU _ ht2).and (hU _ hu2)).exists
  have b1 : BddBelow (A.inRegion (U n)) := ⟨0, fun x hx => hx.1.1⟩
  have b2 : BddAbove (A.inRegion (U n)) := ⟨1, fun x hx => hx.1.2⟩
  exact hn n a b c d ((csInf_le b1 ⟨ht1, n1⟩).trans ht.2.le) hbc (hu.1.le.trans (le_csSup b2 ⟨hu1, n2⟩)) g

/-- The exchanged curve. -/
theorem nin_exchange (h : Nin (crv A)) : Nin (crv (A.map exchange)) := by
  obtain ⟨φ, hφ⟩ := exists_clocked (F := fun t => exchange (A.run t)) (N17_2Rev.continuous_exchange.comp (N59_2Fin.continuous_run A)).continuousOn
  intro a b c d ha hbc hd g
  obtain ⟨a', b', c', d', m1, m2, bc, e1, e2, g', hbx⟩ := quad_clk (y := fun t => -crv A t) hφ.toClk (fun t ht => (congrArg toRound (hφ.run t ht)).trans (N44_1Fin.Cod.cayley_exchange _))
    ha.le hbc hd.le g
  rw [← hbx]
  have a0 : 0 < a' := lt_of_le_of_ne m1.1 fun e => by rw [← e, hφ.zero] at e1; linarith
  have d1 : d' < 1 := lt_of_le_of_ne m2.2 fun e => by rw [e, hφ.one] at e2; linarith
  have g2 : Gd (crv A) a' b' (crv A) c' d' := ⟨g'.hab, g'.hcd, g'.cP.neg.congr fun t _ => (neg_neg _).symm, g'.cQ.neg.congr fun t _ => (neg_neg _).symm, fun t ht e => g'.p0 t ht (congrArg Neg.neg e),
    fun t ht e => g'.p1 t ht (congrArg Neg.neg e), fun t ht e => g'.q0 t ht (congrArg Neg.neg e), fun t ht e => g'.q1 t ht (congrArg Neg.neg e)⟩
  have r : ∀ u v : ℂ, -u - -v = -(u - v) := fun u v => by ring
  have k : box (fun t => -crv A t) a' b' (fun t => -crv A t) c' d' = box (crv A) a' b' (crv A) c' d' := by
    simp only [box, r]
    rw [inc_neg g2.n1 g2.hab, inc_neg g2.n2 g2.hcd, inc_neg g2.n3 g2.hab, inc_neg g2.n4 g2.hcd]
  rw [k]
  exact h a' b' c' d' a0 bc d1 g2

/-- The plain filling in the half-plane of the cut `n`. -/
abbrev pl (K : ℝ) (s : Side) (g : HField) (n : ℕ) : Curve :=
  N36_2Fin.plainFill K ((cr K s Complex.I g (tcut K s Complex.I ((n:ℝ)+1)⁻¹ g)).field K g)

theorem pl_ae (S : N49_2Fin.Steps) (hP : PlainStep) {K : ℝ} {s : Side} (hK : narrow K) (n : ℕ) :
    ∀ᵐ g ∂JR K s, N36_2Fin.Shape (pl K s g n) ∧ Nox (crv (pl K s g n)) := by
  have hF := S.sort K hK
  have hst := tcut_stop (s := s) S.h35 hK I_mem (lv_mem n)
  obtain ⟨hGv, -⟩ := S.markov K s hK _ I_mem _ hst
  have h1 : ∀ᵐ g ∂N36_2Fin.J K, N36_2Fin.Shape (N36_2Fin.plainFill K g) ∧ Nox (crv (N36_2Fin.plainFill K g)) := by
    filter_upwards [hF.1.2.2.1, hP K hK] with g a b using ⟨a, b⟩
  filter_upwards [ae_imp_of_ae_restrict (N49_1Fin.given_ac hGv h1), cutL_ae (s := s) S hK I_mem (lv_mem n)] with g a b
  exact a b.sep

/-- The deterministic end: a rooted curve whose blocks in small cuts are plain fillings without winding. -/
theorem loop_nin (S : N49_2Fin.Steps) {K : ℝ} {s : Side} {g : HField} {A : Curve} (hL : Loop A) {T : ℕ → ℝ≥0} (hT : Tendsto T atTop (𝓝 0))
    (hf : FineR s Complex.I (RR K s Complex.I g)) {B : ℕ → Curve} (hs : ∀ n, (cr K s Complex.I g (T n)).separated)
    (hb : ∀ n, A.singleBlock (cr K s Complex.I g (T n)).U ∧ A.inBlock (cr K s Complex.I g (T n)).U = (B n).map (cr K s Complex.I g (T n)).f)
    (hB : ∀ n, N36_2Fin.Shape (B n) ∧ Nox (crv (B n))) : Nin (crv A) := by
  have hch := fun n => S.chart s Complex.I (RR K s Complex.I g) (T n) I_mem hf (hs n)
  refine nin_union (hL.2.2.2.2.trans (closure_mono ?_)) (U := fun n => (cr K s Complex.I g (T n)).U) (fun p hp => ?_) fun n a' b' c' d' h1 h2 h3 g => ?_
  · rintro t ⟨v, hv, ht⟩
    have : t ∈ A.times (pt v) := by rw [ht]; rfl
    exact ⟨this.1, by rw [this.2]; exact ⟨v, hv, rfl⟩⟩
  · have hp0 : p ≠ pt 0 := fun e => by
      obtain ⟨v, hv, e'⟩ := hp
      rw [e] at e'
      have h4 := OnePoint.coe_injective e'
      have h5 : 0 < v.im := hv
      rw [h4] at h5; simp at h5
    filter_upwards [(S.small s _ _ I_mem hf T hT).1 {p}ᶜ (isOpen_compl_singleton.mem_nhds hp0.symm)] with n hn
    by_contra h'
    exact hn ⟨hp, h'⟩ rfl
  · have hne := (hb n).1.1
    exact nox_block (hch n).2.1 (hch n).2.2.2 hL.2.2.1.le (hB n).1.2.2.2.1.le (hb n).2 (le_csInf hne fun x hx => hx.1.1) (csSup_le hne fun x hx => hx.1.2) (hB n).2 h1 h2 h3 g

theorem map_exchange (A : Curve) : (A.map exchange).map exchange = A := by
  rw [N73_1Fin.map_map_univ _ N17_2Rev.continuous_exchange N17_2Rev.continuous_exchange, show exchange ∘ exchange = id from funext N3_2.exchange_exchange]
  exact N1_1.map_id _

/-- **Step `RootStep`**, from the steps of 49.2 and `PlainStep`. -/
theorem rootStep_of (S : N49_2Fin.Steps) (hP : PlainStep) : RootStep := by
  intro K s hK
  obtain ⟨G, hG⟩ := nested_of (s := s) S hK
  have hr : N49_2Fin.rooted K s (rootFillN K s) := Classical.epsilon_spec (p := N49_2Fin.rooted K s) ⟨G, hG.1⟩
  have hN : nestedPlain K s (rootFillN K s) := nested_of_rooted hr
  filter_upwards [chordy_of S hK hr, ae_all_iff.2 fun n : ℕ => hN Complex.I I_mem _ (lv_mem n), pull0 S hK (ae_all_iff.2 fun n => pl_ae (s := s) S hP hK n),
    pull0 S hK (S.fine K s hK _ I_mem), pull0 S hK (S.time K s hK _ I_mem).2] with h a b c d e
  obtain ⟨e1, _, e2⟩ := e
  have hL : Loop ((rootFillN K s h).map exchange) := by rw [← rootBack_zero]; exact loop_back a 0
  have hT : Tendsto (fun n : ℕ => tcut K s Complex.I ((n:ℝ)+1)⁻¹ (rootSigned K 0 h)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e2 (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [e1] with n hn
    exact csInf_le (OrderBot.bddBelow _) hn
  have := nin_exchange (loop_nin S hL hT d (fun n => (b n).1) (fun n => (b n).2.2.2.2.2.2) c)
  rwa [map_exchange] at this

/-- **Step `RootStep`** from `PlainStep`. Open inputs: 34.2, 34.3, 34.4, 35.3, as for 49.2. -/
theorem rootStep (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) (h35 : N36_2Fin.Open35_3) (hP : PlainStep) : RootStep :=
  rootStep_of (steps_of (N49_1Fin.steps36 h2 h3 h4 h35)) hP

end IGBlueprint.Lib.N68_4Fin
