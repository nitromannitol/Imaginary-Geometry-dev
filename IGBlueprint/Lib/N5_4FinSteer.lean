import IGBlueprint.Lib.N5_4FinSample
import IGBlueprint.Lib.N5_4FinMark
import IGBlueprint.Lib.N4_6Ident
import IGBlueprint.Lib.N7_1Check
import InteractingSLE.Stochastic.BrownianSupport

/-!
# Node 5.4: steering the driver

* `Steer U ε s`: the driver stays within `ε` of `U` up to the time `s`, which is before the end.
* `steer_zero`: with zero weights the driver is a Brownian motion, so this has positive probability.
* **`steer_pos`**: the same for all weights, if the marks keep a distance from the driver on this
  event, by the change of weights.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_4Fin

open IGBlueprint InteractingSLE IGBlueprint.Lib.StageLaw

/-- Drives that follow `U` up to `s`. -/
def Steer (U : ℝ → ℝ) (ε : ℝ) (s : ℝ≥0) : Set Drive :=
  {a | (s : ℝ≥0∞) < a.life ∧ ∀ q : ℚ≥0, (q : ℝ≥0) ≤ s → |U (q : ℝ≥0) - a.W q| ≤ ε}

theorem steer_all {U : ℝ → ℝ} (hU : Continuous U) {ε : ℝ} {s : ℝ≥0} {a : Drive}
    (ha : Continuous a.W) (h : a ∈ Steer U ε s) : ∀ t ≤ s, |U t - a.W t| ≤ ε := by
  intro t ht
  have hf : Continuous fun u : ℝ≥0 => |U u - a.W u| :=
    ((hU.comp NNReal.continuous_coe).sub ha).abs
  refine le_of_forall_pos_le_add fun e he => ?_
  exact BrownianSupport.le_of_forall_nnrat_lt hf (fun q hq => (h.2 q hq).trans_lt
    (lt_add_of_pos_right ε he)) t ht

theorem steer_killed {U : ℝ → ℝ} {ε : ℝ} {s : ℝ≥0} (w : Word) (a : Drive) :
    a.killed w ∈ Steer U ε s ↔ a ∈ Steer U ε s := by
  refine and_congr_right fun hs => forall₂_congr fun q hq => ?_
  have : ((q : ℝ≥0) : ℝ≥0∞) < a.life := lt_of_le_of_lt (by exact_mod_cast hq) hs
  show |U (q : ℝ≥0) - if ((q : ℝ≥0) : ℝ≥0∞) < a.life then a.W q else 0| ≤ ε ↔ _
  rw [ite_eq_left this]

theorem measurableSet_steer (U : ℝ → ℝ) (ε : ℝ) (s : ℝ≥0) : MeasurableSet (Steer U ε s) := by
  have e : Steer U ε s = {a : Drive | (s : ℝ≥0∞) < a.life} ∩
      ⋂ q : ℚ≥0, {a : Drive | (q : ℝ≥0) ≤ s → |U (q : ℝ≥0) - a.W q| ≤ ε} := by
    ext a; simp [Steer]
  rw [e]
  refine (measurableSet_lt measurable_const N2_3.measurable_drive_life).inter
    (MeasurableSet.iInter fun q => ?_)
  by_cases hq : (q : ℝ≥0) ≤ s
  · simp only [hq, forall_const]
    exact measurableSet_le ((measurable_const.sub (N2_3.measurable_drive_W_at q)).abs)
      measurable_const
  · simp [hq]

variable {k : ℝ}

section

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Drive}
  {η : Ω → ℝ≥0 → ℂ}

theorem sum_filter_zero {n : ℕ} {ρ : Fin n → ℝ} (h : ∀ i, ρ i = 0) (s : Finset (Fin n)) :
    ∑ i ∈ s, ρ i = 0 := Finset.sum_eq_zero fun i _ => h i

/-- With zero weights the driver is a Brownian motion. -/
theorem steer_zero (hk : 0 < k) {w : Word} (hL : ∀ i, w.ρL i = 0) (hR : ∀ i, w.ρR i = 0)
    (S : Sample k w P X η) {U : ℝ → ℝ} (hU : Continuous U) (hU0 : U 0 = 0) (s : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) :
    0 < P {ω | (X ω).life = ⊤ ∧ ∀ t ≤ s, |U t - (X ω).W t| < ε} := by
  obtain ⟨F, B, hE⟩ := S.ev
  have hP : IsProbabilityMeasure P := hE.1
  have hB := hE.2.1
  have hBm : ∀ t, Measurable (B t) := fun t => fun A hA => F.le t _ (hB.2.1 t hA)
  have hk' : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have hpos   := BrownianSupport.measure_forall_abs_sub_lt_pos hB.1 hBm
    (f := fun t => (Real.sqrt k)⁻¹ * U t) (continuous_const.mul (hU.comp NNReal.continuous_coe))
    (by simp [hU0]) s (div_pos hε hk')
  refine pos_iff_ne_zero.2 fun h0 => hpos.ne' (measure_mono_null_ae ?_ h0)
  filter_upwards [hE.2.2.2.2.2] with ω hp hω
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hW, -, -, -, -, -, hz, hT⟩ := hp
  have hnot : ∀ (a : ℝ) (b : Fin w.left.length → ℝ) (c : Fin w.right.length → ℝ),
      ¬ ForceWord.ThresholdCondition w.ρL w.ρR a b c := by
    rintro a b c (h | h)
    · rw [sum_filter_zero hL] at h; norm_num at h
    · rw [sum_filter_zero hR] at h; norm_num at h
  have hlife : (X ω).life = ⊤ := by
    by_contra hne
    have h1 : (((X ω).life.toNNReal : ℝ≥0) : ℝ≥0∞) = (X ω).life := ENNReal.coe_toNNReal hne
    rcases eq_or_ne (X ω).life 0 with h2 | h2
    · exact hnot _ _ _ (hz h2)
    · refine hnot _ _ _ (hT (X ω).life.toNNReal (ENNReal.toNNReal_pos h2 hne) h1
        ((X ω).W (X ω).life.toNNReal) (fun i => (X ω).left w i (X ω).life.toNNReal)
        (fun i => (X ω).right w i (X ω).life.toNNReal) ?_)
      have hc : Continuous fun t => ((X ω).W t, (fun i => (X ω).left w i t),
          fun i => (X ω).right w i t) :=
        (S.cont ω).1.prodMk ((continuous_pi fun i => (S.cont ω).2 _ _).prodMk
          (continuous_pi fun i => (S.cont ω).2 _ _))
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨hlife, fun t ht => ?_⟩
  have h1 := hW t (by rw [Function.comp_apply, hlife]; exact ENNReal.coe_lt_top)
  simp only [hL, hR, zero_div, intervalIntegral.integral_zero, Finset.sum_const_zero,
    add_zero] at h1
  have h2 := hω t ht
  rw [show (X ω).W t = _ from h1, abs_sub_comm]
  have e : Real.sqrt k * B t ω - U t = Real.sqrt k * (B t ω - (Real.sqrt k)⁻¹ * U t) := by
    field_simp
  rw [e, abs_mul, abs_of_pos hk', mul_comm]
  exact (lt_div_iff₀ hk').1 h2

/-- The word with the marks of `w` and zero weights. -/
def zw (w : Word) : Word := ⟨w.left.map fun p => (p.1, 0), w.right.map fun p => (p.1, 0)⟩

theorem ordered_zw {w : Word} (hw : w.ordered) : (zw w).ordered := by
  obtain ⟨⟨a, b⟩, c, d⟩ := (N7_1K.ordered_iff w).1 hw
  refine (N7_1K.ordered_iff _).2 ⟨⟨List.pairwise_map.2 a, ?_⟩, List.pairwise_map.2 c, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact b q hq
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact d q hq

theorem zw_map {l : Marks} (i : Fin (l.map fun p : ℝ × ℝ => ((p.1, 0) : ℝ × ℝ)).length)
    (h : (l.map fun p : ℝ × ℝ => ((p.1, 0) : ℝ × ℝ)).length = l.length) :
    (l.map fun p : ℝ × ℝ => ((p.1, 0) : ℝ × ℝ)).get i = ((l.get (Fin.cast h i)).1, 0) := by
  simp

/-- **Steering.** If the marks stay at distance `m` from every driver that follows `U`, some sample
of the word follows `U` with positive probability. -/
theorem steer_sample (hk : 0 < k) {w : Word} (hw : w.ordered)
    (hne : ∀ s, ∀ p ∈ w.atSide s, p.1 ≠ 0) {U : ℝ → ℝ} (hU : Continuous U) (hU0 : U 0 = 0)
    {s : ℝ≥0} {ε m : ℝ} (hε : 0 < ε) (hm : 0 < m)
    (hlow : ∀ W : ℝ → ℝ, Continuous W → (∀ t ∈ Icc (0 : ℝ) s, |U t - W t| ≤ ε) →
      ∀ d, ∀ p ∈ w.atSide d, Alive W ((p.1 : ℝ) : ℂ) s ∧
        ∀ t ∈ Icc (0 : ℝ) s, m ≤ ‖QuantumZipper.fwdMap W t ((p.1 : ℝ) : ℂ)‖) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω) (X : Ω → Drive) (η : Ω → ℝ≥0 → ℂ),
      Sample k w Q X η ∧ 0 < Q {ω | X ω ∈ Steer U ε s} := by
  have hw₀ : (zw w).ready := (N4_6.ready_of_away (ordered_zw hw) fun d p hp => by
    cases d
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact hne .left q hq
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact hne .right q hq).1
  have hl : (zw w).left.length = w.left.length := by simp [zw]
  have hr : (zw w).right.length = w.right.length := by simp [zw]
  have hxL : ∀ i, w.xL (Fin.cast hl i) = (zw w).xL i := fun i =>
    (congrArg Prod.fst (zw_map (l := w.left) i hl)).symm
  have hxR : ∀ i, w.xR (Fin.cast hr i) = (zw w).xR i := fun i =>
    (congrArg Prod.fst (zw_map (l := w.right) i hr)).symm
  obtain ⟨Ω, mΩ, P, X, η, S⟩ := exists_sample hk hw₀.1
  have hpos := steer_zero hk (w := zw w) (fun i => congrArg Prod.snd (zw_map (l := w.left) i hl))
    (fun i => congrArg Prod.snd (zw_map (l := w.right) i hr)) S hU hU0 s hε
  obtain ⟨Q, X', η', hPQ, S', hag⟩ := S.reweight hk hw₀ hw hl hr hxL hxR
    (fun i _ => by rw [← hxL]; exact hne .left _ (List.get_mem _ _))
    (fun i _ => by rw [← hxR]; exact hne .right _ (List.get_mem _ _)) (half_pos hm) (s + 1)
  refine ⟨Ω, mΩ, Q, X', η', S', pos_iff_ne_zero.2 fun h0 => hpos.ne' ?_⟩
  refine measure_mono_null_ae ?_ (hPQ h0)
  obtain ⟨F, B, hE⟩ := S.ev
  filter_upwards [S.ae_path, hag, N2_1.ae_reciprocal_transports hE] with ω hω hagω htr hev
  obtain ⟨hlife, hUW⟩ := hev
  obtain ⟨hg, hW0, -⟩ := hω
  have hWc := (S.cont ω).1
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life := fun t => by
    rw [hlife]; exact ENNReal.coe_lt_top
  have hc : Continuous (X ω).realDriver := hWc.comp continuous_real_toNNReal
  have hfol : ∀ t ∈ Icc (0 : ℝ) s, |U t - (X ω).realDriver t| ≤ ε := fun t ht => by
    have := (hUW t.toNNReal (Real.toNNReal_le_iff_le_coe.2 ht.2)).le
    rwa [Real.coe_toNNReal t ht.1] at this
  have hlo := hlow _ hc hfol
  have hgap : ∀ t ≤ s, (∀ i, m ≤ |(X ω).W t - (X ω).left (zw w) i t|) ∧
      ∀ i, m ≤ |(X ω).W t - (X ω).right (zw w) i t| := by
    intro t ht
    have ht' : (t : ℝ) ∈ Icc (0 : ℝ) s := ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · obtain ⟨h1, h2⟩ := hlo .left _ (List.get_mem w.left (Fin.cast hl i))
      have h3 := left_eq (a := ⟨X ω, η ω⟩) htr.2 hWc hW0 (hlt t) i
        (by rw [← hxL i]; exact h1.mono t.coe_nonneg ht'.2)
      have h4 := h2 t ht'
      rw [← hxL i] at h3
      rw [abs_sub_comm, ← Real.norm_eq_abs, ← Complex.norm_real]
      exact h4.trans_eq (congrArg _ h3.symm)
    · obtain ⟨h1, h2⟩ := hlo .right _ (List.get_mem w.right (Fin.cast hr i))
      have h3 := right_eq (a := ⟨X ω, η ω⟩) htr.2 hWc hW0 (hlt t) i
        (by rw [← hxR i]; exact h1.mono t.coe_nonneg ht'.2)
      have h4 := h2 t ht'
      rw [← hxR i] at h3
      rw [abs_sub_comm, ← Real.norm_eq_abs, ← Complex.norm_real]
      exact h4.trans_eq (congrArg _ h3.symm)
  have hnear : ∀ᶠ t in 𝓝 s, (∀ i, m / 2 ≤ |(X ω).W t - (X ω).left (zw w) i t|) ∧
      ∀ i, m / 2 ≤ |(X ω).W t - (X ω).right (zw w) i t| := by
    refine (eventually_all.2 fun i => ?_).and (eventually_all.2 fun i => ?_)
    · exact ((((hWc.sub ((S.cont ω).2 .left i)).abs).tendsto s).eventually
        (lt_mem_nhds ((half_lt_self hm).trans_le ((hgap s le_rfl).1 i)))).mono fun t ht => ht.le
    · exact ((((hWc.sub ((S.cont ω).2 .right i)).abs).tendsto s).eventually
        (lt_mem_nhds ((half_lt_self hm).trans_le ((hgap s le_rfl).2 i)))).mono fun t ht => ht.le
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (nhdsWithin_le_nhds hnear)
  have hs1 : s < s + 1 := lt_add_of_pos_right s one_pos
  obtain ⟨h1, h2⟩ := hagω (min u (s + 1)) (min_le_right _ _) (by rw [hlife]; exact le_top)
    fun t ht => by
      rcases le_or_gt t s with hts | hts
      · obtain ⟨a, b⟩ := hgap t hts
        exact ⟨fun i _ => by linarith [a i], fun i _ => by linarith [b i]⟩
      · obtain ⟨a, b⟩ := hsub ⟨hts.le, ht.trans_le (min_le_left _ _)⟩
        exact ⟨fun i _ => a i, fun i _ => b i⟩
  have hs2 : s < min u (s + 1) := lt_min hu hs1
  refine ⟨lt_of_lt_of_le (by exact_mod_cast hs2) h1, fun q hq => ?_⟩
  rw [h2 _ (lt_of_le_of_lt hq hs2)]
  exact (hUW _ hq).le

/-- **Steering the stage law.** -/
theorem steer_pos (hk : 0 < k) {w : Word} (hw : w.ordered)
    (hne : ∀ s, ∀ p ∈ w.atSide s, p.1 ≠ 0) {U : ℝ → ℝ} (hU : Continuous U) (hU0 : U 0 = 0)
    {s : ℝ≥0} {ε m : ℝ} (hε : 0 < ε) (hm : 0 < m)
    (hlow : ∀ W : ℝ → ℝ, Continuous W → (∀ t ∈ Icc (0 : ℝ) s, |U t - W t| ≤ ε) →
      ∀ d, ∀ p ∈ w.atSide d, Alive W ((p.1 : ℝ) : ℂ) s ∧
        ∀ t ∈ Icc (0 : ℝ) s, m ≤ ‖QuantumZipper.fwdMap W t ((p.1 : ℝ) : ℂ)‖) :
    0 < stageLaw k w {a | a.toDrive ∈ Steer U ε s} := by
  obtain ⟨Ω, mΩ, Q, X, η, S, hpos⟩ := steer_sample hk hw hne hU hU0 hε hm hlow
  obtain ⟨F, B, hE⟩ := S.ev
  obtain ⟨e, Y, hR, hY, hlaw₀⟩ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (exists_isStageLaw hk hw)
  have hlaw : e.law.map Y = stageLaw k w := hlaw₀
  obtain ⟨hYm, ⟨F', B', hE'⟩, -⟩ := hR
  have hms := measurableSet_steer U ε s
  have hms' : MeasurableSet {a : Stage | a.toDrive ∈ Steer U ε s} := hms.preimage N2_3.measurable_toDrive
  have key := congrArg (fun μ => μ (Steer U ε s)) (N2_1.law_eq hk hw hE' hE)
  rw [Measure.map_apply_of_aemeasurable (N2_1.aemeasurable_killed hk hE') hms,
    Measure.map_apply_of_aemeasurable (N2_1.aemeasurable_killed hk hE) hms] at key
  rw [← hlaw, Measure.map_apply hYm hms']
  have e1 : Y ⁻¹' {a : Stage | a.toDrive ∈ Steer U ε s} =
      (fun ω => ((Stage.toDrive ∘ Y) ω).killed w) ⁻¹' Steer U ε s :=
    Set.ext fun ω => (steer_killed w _).symm
  have e2 : (fun ω => (X ω).killed w) ⁻¹' Steer U ε s = {ω | X ω ∈ Steer U ε s} :=
    Set.ext fun ω => steer_killed w _
  rw [e1, key, e2]
  exact hpos

end

end IGBlueprint.Lib.N5_4Fin
