import IGBlueprint.Lib.N78_MudGap
import IGBlueprint.Lib.N77_2FinRlf
import IGBlueprint.Lib.N77_5Glue
import IGBlueprint.Lib.N78_MhdTrn

/-!
# Node 78.1, `pair_agree_off`: the paths of the pair miss a fixed point

`Wid n A z`: on a lift of `A` two points over `z` are at most `n` turns apart. Given one path of the pair, if the other one visits `z` then its
width there is smaller (`N78_MudGap.step_line`); this holds in both directions, so by induction on the width neither path visits `z`
(`pair_miss`), and both have area zero (`pair_null`). Only the two conditional laws of `OrderedResampling` are used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N78_Mud

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5Tips

/-- On each lift of `A` two points over `z` are at most `n` turns apart. -/
def Wid (n : ℕ) (A : Curve) (z : ℂ) : Prop :=
  ∀ a : Passage, a.lifts A → ∀ w, Complex.exp w = z → w ∈ range a.pos → ∀ m : ℕ, deck m w ∈ range a.pos → m ≤ n

theorem deck_add (i j : ℤ) (w : ℂ) : deck i (deck j w) = deck (i + j) w := by
  unfold deck; push_cast; ring

theorem mem_translate {a : Passage} {w : ℂ} (h : w ∈ range (a.translate 1).pos) : ∃ y ∈ range a.pos, w = deck 1 y := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨a.pos t, ⟨t, rfl⟩, rfl⟩

/-- A point of a lift is over a point of the path. -/
theorem lift_mem {a : Passage} {A : Curve} (ha : a.lifts A) {w : ℂ} (hw : w ∈ range a.pos) : pt (Complex.exp w) ∈ A.trace := by
  have hl := properLine_of_line ha.1
  obtain ⟨t, rfl⟩ := hw
  obtain ⟨g, hg, hgv⟩ := lift_raw hl ha.2
  obtain ⟨u, hu, e⟩ := N34_3.logit_surj t
  rw [hg, N4_7Dim.trace_ofRaw]
  refine ⟨⟨u, Ioo_subset_Icc_self hu⟩, ?_⟩
  rw [hgv, N34_3.lineFun_mid a hu, N34_3.expPacked_packed_gap, e]

/-- If the path misses `z`, its width there is 0. -/
theorem wid_of_miss {A : Curve} {z : ℂ} (h : pt z ∉ A.trace) : Wid 0 A z := fun a ha w hw hwa _ _ =>
  absurd (hw ▸ lift_mem ha hwa) h

/-- The width is finite. -/
theorem wid_finite {A : Curve} {a : Passage} (ha : a.lifts A) (z : ℂ) : ∃ n, Wid n A z := by
  have hl := properLine_of_line ha.1
  obtain ⟨T₀, h0⟩ := (hl.bot.eventually (eventually_lt_atBot (Real.log ‖z‖))).exists_forall_of_atBot
  obtain ⟨T₁, h1⟩ := (hl.top.eventually (eventually_gt_atTop (Real.log ‖z‖))).exists_forall_of_atTop
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := T₀) (b := T₁)).exists_bound_of_continuousOn (f := a.pos) hl.cont.continuousOn
  have key : ∀ w, Complex.exp w = z → w ∈ range a.pos → ‖w‖ ≤ R := by
    rintro w hw ⟨t, rfl⟩
    have h2 : (a.pos t).re = Real.log ‖z‖ := by rw [← hw, Complex.norm_exp, Real.log_exp]
    refine hR t ⟨?_, ?_⟩
    · by_contra h; exact (h0 t (not_le.1 h).le).ne h2
    · by_contra h; exact (h1 t (not_le.1 h).le).ne' h2
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * R)
  refine ⟨n, fun b hb w hw hwb m hm => ?_⟩
  obtain ⟨k, o, hk⟩ := N77_2Fin.lift_unique ha hb
  have back : ∀ v ∈ range b.pos, deck (-k) v ∈ range a.pos := by
    rintro v ⟨t, rfl⟩
    refine ⟨o t, ?_⟩
    rw [hk]; show _ = deck (-k) (deck k _)
    rw [deck_add]; simp [deck]
  have h2 := key _ (by rw [exp_deck]; exact hw) (back w hwb)
  have h3 := key _ (by rw [exp_deck, exp_deck]; exact hw) (back _ hm)
  have h4 : deck (-k) (deck m w) - deck (-k) w = (fullTurn * m : ℝ) * Complex.I := by simp only [deck]; push_cast; ring
  have h5 : fullTurn * m ≤ 2 * R := by
    have h6 := norm_sub_le (deck (-k) (deck m w)) (deck (-k) w)
    rw [h4, norm_mul, Complex.norm_I, mul_one, Complex.norm_real] at h6
    linarith [le_abs_self (fullTurn * (m : ℝ)), Real.norm_eq_abs (fullTurn * (m : ℝ))]
  have h7 : (1 : ℝ) ≤ fullTurn := by unfold fullTurn; linarith [Real.pi_gt_three]
  have h8 : (0 : ℝ) ≤ m := m.cast_nonneg
  have h9 : (m : ℝ) ≤ n := by nlinarith
  exact_mod_cast h9

section Cond

variable {p : PairParameters} {A : Curve} {M : Measure Curve} {z : ℂ}

/-- Given the first path, the second one is over `z` only where the first one is, one turn apart. -/
theorem step_all (hp : p.good) (h : pairComponents p A M) (hz : z ≠ 0) :
    ∀ᵐ B ∂M, (relativeLift (heldLift A) B).lifts B ∧ ∀ w, Complex.exp w = z → w ∈ range (relativeLift (heldLift A) B).pos →
      w ∈ range (heldLift A).pos ∧ ∃ y ∈ range (heldLift A).pos, w = deck 1 y := by
  filter_upwards [(ae_ball_iff (countable_log hz)).2 fun w _ => step_line hp h w, h.2.2.2] with B h1 h2
  exact ⟨h2.1.2.1, fun w hw hwb => ⟨(h1 w hw hwb).1, mem_translate (h1 w hw hwb).2⟩⟩

theorem zero_miss [IsProbabilityMeasure M] (hp : p.good) (h : pairComponents p A M) (hz : z ≠ 0) (hA : Wid 0 A z) :
    ∀ᵐ B ∂M, pt z ∉ B.trace := by
  have ha : (heldLift A).lifts A := by obtain ⟨B, hB⟩ := h.2.2.2.exists; exact hB.1.1
  filter_upwards [step_all hp h hz] with B hB hmem
  obtain ⟨t, ht⟩ := mem_trace_lift (properLine_of_line hB.1.1) hB.1.2 hz hmem
  obtain ⟨h1, y, hy, e⟩ := hB.2 _ ht (mem_range_self t)
  have h2 : Complex.exp y = z := by rw [← exp_deck 1 y, ← e]; exact ht
  have := hA _ ha y h2 hy 1 (by rw [Nat.cast_one, ← e]; exact h1)
  omega

theorem succ_wid [IsProbabilityMeasure M] (hp : p.good) (h : pairComponents p A M) (hz : z ≠ 0) {n : ℕ} (hA : Wid (n + 1) A z) :
    ∀ᵐ B ∂M, Wid n B z := by
  have ha : (heldLift A).lifts A := by obtain ⟨B, hB⟩ := h.2.2.2.exists; exact hB.1.1
  filter_upwards [step_all hp h hz] with B hB b hb w hw hwb m hm
  obtain ⟨k, o, hk⟩ := N77_2Fin.lift_unique hB.1 hb
  have back : ∀ v ∈ range b.pos, deck (-k) v ∈ range (relativeLift (heldLift A) B).pos := by
    rintro v ⟨t, rfl⟩
    refine ⟨o t, ?_⟩
    rw [hk]; show _ = deck (-k) (deck k _)
    rw [deck_add]; simp [deck]
  obtain ⟨-, y, hy, e⟩ := hB.2 _ (by rw [exp_deck]; exact hw) (back w hwb)
  obtain ⟨h2, -⟩ := hB.2 _ (by rw [exp_deck, exp_deck]; exact hw) (back _ hm)
  have h3 : Complex.exp y = z := by rw [← exp_deck 1 y, ← e, exp_deck]; exact hw
  have h4 : deck (-k) (deck m w) = deck ((m + 1 : ℕ) : ℤ) y := by
    rw [deck_add, add_comm, ← deck_add, e, deck_add]; push_cast; rfl
  have := hA _ ha y h3 hy (m + 1) (h4 ▸ h2)
  omega

end Cond

section Law

variable {P : Measure DirectedPair} [IsProbabilityMeasure P] {F G : DirectedPair → Curve} {K : Curve → Measure Curve}

theorem sect (hF : Measurable F) (hG : Measurable G) (hK : Given P F G K) (R : Curve → Curve → Prop) (h : ∀ᵐ x ∂P, R (F x) (G x)) :
    ∀ᵐ A ∂P.map F, ∀ᵐ B ∂K A, R A B := by
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have : StandardBorelSpace DirectedPair := inferInstanceAs (StandardBorelSpace (Curve × Curve))
  obtain ⟨κ, hκ, he, hj⟩ := N77_5Glue.exists_kernel_of_given P hK
  have h1 := N78_Mhd.ae_map_of_ae P (hF.prodMk hG) (fun a : Curve × Curve => R a.1 a.2) h
  rw [hj] at h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h1, he] with A h2 h3
  rw [h3]; exact h2

theorem glue (hF : Measurable F) (hK : Given P F G K) (T : Curve → Prop) {S : Set Curve} (hS : MeasurableSet S)
    (h : ∀ᵐ A ∂P.map F, T A → ∀ᵐ B ∂K A, B ∉ S) : ∀ᵐ x ∂P, T (F x) → G x ∉ S := by
  obtain ⟨κ, hκ, he, -⟩ := N77_5Glue.exists_kernel_of_given P hK
  have hN : MeasurableSet {A | κ A S = 0} := (κ.measurable_coe hS) (measurableSet_singleton 0)
  have h1 := hK.2.2.2.2 _ _ hN hS
  have h2 : ∫⁻ x in F ⁻¹' {A | κ A S = 0}, K (F x) S ∂P = 0 := by
    refine (setLIntegral_congr_fun_ae (hF hN) ?_).trans (lintegral_zero)
    filter_upwards [ae_of_ae_map hF.aemeasurable he] with x h3 h4
    rw [h3]; exact h4
  rw [h2] at h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, ae_of_ae_map hF.aemeasurable h, ae_of_ae_map hF.aemeasurable he] with x h3 h4 h5 hT hx
  refine h3 ⟨?_, hx⟩
  show κ (F x) S = 0
  rw [← h5]; exact measure_eq_zero_iff_ae_notMem.2 (h4 hT)

/-- One step of the induction, in one direction. -/
theorem half_step {p : PairParameters} (hp : p.good) (hF : Measurable F) (hG : Measurable G) (hK : Given P F G K)
    (hc : ∀ᵐ A ∂P.map F, pairComponents p A (K A)) {z : ℂ} (hz : z ≠ 0) {n : ℕ} (h : ∀ᵐ x ∂P, Wid n (G x) z → pt z ∉ (F x).trace) :
    ∀ᵐ x ∂P, Wid (n + 1) (F x) z → pt z ∉ (G x).trace := by
  refine glue hF hK (fun A => Wid (n + 1) A z) (S := {c : Curve | pt z ∈ c.trace}) (N15_3.measurableSet_mem_trace' (pt z)) ?_
  filter_upwards [hc, hK.2.2.2.1, sect hF hG hK (fun A B => Wid n B z → pt z ∉ A.trace) h] with A h1 h2 h3 hA
  obtain ⟨B, h4, h5⟩ := (h3.and (succ_wid hp h1 hz hA)).exists
  exact zero_miss hp h1 hz (wid_of_miss (h4 h5))

theorem half_zero {p : PairParameters} (hp : p.good) (hF : Measurable F) (hK : Given P F G K)
    (hc : ∀ᵐ A ∂P.map F, pairComponents p A (K A)) {z : ℂ} (hz : z ≠ 0) : ∀ᵐ x ∂P, Wid 0 (F x) z → pt z ∉ (G x).trace := by
  refine glue hF hK (fun A => Wid 0 A z) (S := {c : Curve | pt z ∈ c.trace}) (N15_3.measurableSet_mem_trace' (pt z)) ?_
  filter_upwards [hc, hK.2.2.2.1] with A h1 h2 hA
  exact zero_miss hp h1 hz hA

end Law

/-- **Neither path of the pair visits a fixed point other than 0.** -/
theorem pair_miss {p : PairParameters} (hp : p.good) {P : Measure DirectedPair} (hP : OrderedResampling p P) {z : ℂ} (hz : z ≠ 0) :
    ∀ᵐ x ∂P, pt z ∉ x.1.trace ∧ pt z ∉ x.2.trace := by
  obtain ⟨hprob, -, ⟨K, hK, hKc⟩, ⟨K', hK', hKc'⟩⟩ := hP
  have hp' : p.swap.good := by
    obtain ⟨h1, h2, h3⟩ := hp
    exact ⟨h1, by show 0 < p.r - p.d; linarith, by show p.r - p.d < p.r; linarith⟩
  have key : ∀ n : ℕ, (∀ᵐ x ∂P, Wid n x.1 z → pt z ∉ x.2.trace) ∧ ∀ᵐ x ∂P, Wid n x.2 z → pt z ∉ x.1.trace := by
    intro n
    induction n with
    | zero => exact ⟨half_zero hp measurable_fst hK hKc hz, half_zero hp' measurable_snd hK' hKc' hz⟩
    | succ n ih => exact ⟨half_step hp measurable_fst measurable_snd hK hKc hz ih.2, half_step hp' measurable_snd measurable_fst hK' hKc' hz ih.1⟩
  have l1 : ∀ᵐ x ∂P, ∃ a : Passage, a.lifts x.1 := by
    have h : ∀ᵐ A ∂P.map Prod.fst, ∃ a : Passage, a.lifts A := by
      filter_upwards [hKc, hK.2.2.2.1] with A h1 h2
      obtain ⟨B, hB⟩ := h1.2.2.2.exists; exact ⟨_, hB.1.1⟩
    exact ae_of_ae_map hK.1 h
  have l2 : ∀ᵐ x ∂P, ∃ a : Passage, a.lifts x.2 := by
    have h : ∀ᵐ A ∂P.map Prod.snd, ∃ a : Passage, a.lifts A := by
      filter_upwards [hKc', hK'.2.2.2.1] with A h1 h2
      obtain ⟨B, hB⟩ := h1.2.2.2.exists; exact ⟨_, hB.1.1⟩
    exact ae_of_ae_map hK'.1 h
  filter_upwards [l1, l2, ae_all_iff.2 fun n => (key n).1, ae_all_iff.2 fun n => (key n).2] with x ⟨a, ha⟩ ⟨b, hb⟩ h1 h2
  obtain ⟨n, hn⟩ := wid_finite ha z
  obtain ⟨m, hm⟩ := wid_finite hb z
  exact ⟨h2 m hm, h1 n hn⟩

/-- **Both paths of the pair have area zero.** -/
theorem pair_null {p : PairParameters} (hp : p.good) {P : Measure DirectedPair} (hP : OrderedResampling p P) :
    ∀ᵐ x ∂P, volume x.1.finiteTrace = 0 ∧ volume x.2.finiteTrace = 0 := by
  have := hP.1
  have h0 : ∀ᵐ z : ℂ, z ≠ 0 := by simp [ae_iff]
  have m : ∀ z : ℂ, MeasurableSet {c : Curve | pt z ∉ c.trace} := fun z => (N15_3.measurableSet_mem_trace' (pt z)).compl
  have h1 := N35_4FinCho.ae_volume_of_miss (μ := P.map Prod.fst) (h0.mono fun z hz =>
    (ae_map_iff measurable_fst.aemeasurable (m z)).2 ((pair_miss hp hP hz).mono fun x hx => hx.1))
  have h2 := N35_4FinCho.ae_volume_of_miss (μ := P.map Prod.snd) (h0.mono fun z hz =>
    (ae_map_iff measurable_snd.aemeasurable (m z)).2 ((pair_miss hp hP hz).mono fun x hx => hx.2))
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1, ae_of_ae_map measurable_snd.aemeasurable h2] with x a b
  exact ⟨a, b⟩

end IGBlueprint.Lib.N78_Mud
