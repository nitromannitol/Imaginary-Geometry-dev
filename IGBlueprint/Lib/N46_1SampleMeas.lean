import IGBlueprint.Lib.N46_1ReadoutArms
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N27_1CurveSplit
import IGBlueprint.Lib.N1_1Stop

/-!
# The clock samples of a random arm are measurable

`aemeasurable_sample`: for a random off ray whose path is a.s. continuous, the sample of given clock
size is a.e. measurable. The clock size is monotone and continuous in the time, so the first time of
a given size is read from the rational times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

section

attribute [-instance] curveTopology

private theorem measurable_ofRaw_arm {Ω : Type*} [MeasurableSpace Ω] {u : Ω → ℝ → ℂ}
    (hc : ∀ ω, Continuous (u ω)) (hu : Measurable (Function.uncurry fun (t : ℝ) (ω : Ω) => u ω t))
    {τ : Ω → ℝ} (hτ : Measurable τ) :
    Measurable fun ω => Curve.ofRaw (armRaw ⟨u ω⟩ (hc ω) (τ ω)) := by
  let _ := CurveBorel.sphMetric
  let _ : MeasurableSpace RawCurve := borel _
  have : BorelSpace RawCurve := ⟨rfl⟩
  have : BorelSpace Sph := ⟨rfl⟩
  refine CurveBorel.continuous_ofRaw.measurable.comp (ContinuousMap.measurable_iff_eval.2 fun v => ?_)
  show Measurable fun ω => pt (u ω (τ ω * v))
  exact OnePoint.continuous_coe.measurable.comp
    (hu.comp ((hτ.mul_const (v : ℝ)).prodMk measurable_id))

end

private theorem measurable_size {Ω : Type*} [MeasurableSpace Ω] {u : Ω → ℝ → ℂ}
    (hc : ∀ ω, Continuous (u ω)) (hu : ∀ t, Measurable fun ω => u ω t) (t : ℝ) :
    Measurable fun ω => (⟨u ω⟩ : OffRay).size t := by
  let _ : MeasurableSpace RawCurve := borel _
  have : BorelSpace RawCurve := ⟨rfl⟩
  have : BorelSpace Sph := ⟨rfl⟩
  have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have h : Measurable fun ω => armRaw ⟨u ω⟩ (hc ω) t :=
    ContinuousMap.measurable_iff_eval.2 fun v =>
      OnePoint.continuous_coe.measurable.comp (hu (t * v))
  have e : (fun ω => (⟨u ω⟩ : OffRay).size t)
      = fun ω => Curve.clock (armRaw ⟨u ω⟩ (hc ω) t) 1 := by
    funext ω
    exact size_eq _ (hc ω) t
  rw [e]
  exact (CurveRepMeasurable.measurable_clock 1).comp h

private theorem size_zero (a : OffRay) (ha : Continuous a.u) : a.size 0 = 0 := by
  have h := size_scale a ha one_pos (0 : I)
  rw [show ((0 : I) : ℝ) = 0 from rfl, mul_zero, clock_zero] at h
  exact h

private theorem size_on (a : OffRay) (ha : Continuous a.u) {T : ℝ} (hT : 0 < T) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    a.size t = Curve.clock (armRaw a ha T) (projIcc 0 1 zero_le_one (t / T)) := by
  have h1 : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
  rw [← size_scale a ha hT, projIcc_of_mem zero_le_one h1]
  show a.size t = a.size (T * (t / T))
  rw [mul_div_cancel₀ t hT.ne']

private theorem size_mono (a : OffRay) (ha : Continuous a.u) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    a.size s ≤ a.size t := by
  have hT : (0 : ℝ) < t + 1 := by linarith
  rw [size_on a ha hT ⟨hs, by linarith⟩, size_on a ha hT ⟨hs.trans hst, by linarith⟩]
  exact clock_mono _ (monotone_projIcc zero_le_one (div_le_div_of_nonneg_right hst hT.le))

private theorem size_cont (a : OffRay) (ha : Continuous a.u) {T : ℝ} (hT : 0 < T) :
    ContinuousOn a.size (Icc 0 T) := by
  refine ContinuousOn.congr (f := fun t => Curve.clock (armRaw a ha T)
    (projIcc 0 1 zero_le_one (t / T))) ?_ fun t ht => size_on a ha hT ht
  exact ((continuous_clock _).comp
    (continuous_projIcc.comp (continuous_id.div_const T))).continuousOn

private theorem size_hit (a : OffRay) (ha : Continuous a.u) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : q ≤ a.size r) : ∃ t ∈ Icc 0 r, a.size t = q := by
  rcases hr.lt_or_eq with hr' | hr'
  · exact intermediate_value_Icc hr (size_cont a ha hr') ⟨by rwa [size_zero a ha], h⟩
  · refine ⟨0, ⟨le_rfl, hr⟩, le_antisymm (by rwa [size_zero a ha]) ?_⟩
    rw [size_zero a ha, ← size_zero a ha, hr']
    exact h

/-- A measurable value on a measurable set, `none` off it. -/
theorem measurable_ite_some {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α] {E : Set Ω}
    [DecidablePred (· ∈ E)] (hE : MeasurableSet E) {L : Ω → α} (hL : Measurable L) :
    Measurable fun ω => if ω ∈ E then some (L ω) else none := by
  refine measurable_generateFrom fun B hB => ?_
  rcases hB with rfl | ⟨A, hA, rfl⟩
  · have e : (fun ω => if ω ∈ E then some (L ω) else none) ⁻¹' {none} = Eᶜ := by
      ext ω
      by_cases hω : ω ∈ E <;> simp [hω]
    rw [e]
    exact hE.compl
  · have e : (fun ω => if ω ∈ E then some (L ω) else none) ⁻¹' (some '' A) = E ∩ L ⁻¹' A := by
      ext ω
      by_cases hω : ω ∈ E <;> simp [hω]
    rw [e]
    exact hE.inter (hL hA)

theorem sample_form {Ω : Type} [MeasurableSpace Ω] {u : Ω → ℝ → ℂ}
    (hc : ∀ ω, Continuous (u ω)) (hu : ∀ t, Measurable fun ω => u ω t) (q : ℚ) :
    ∃ (E : Set Ω) (L : Ω → Curve), MeasurableSet E ∧ Measurable L ∧
      ∀ ω, (⟨u ω⟩ : OffRay).sample q = by classical exact if ω ∈ E then some (L ω) else none := by
  classical
  set a : Ω → OffRay := fun ω => ⟨u ω⟩ with ha
  have hca : ∀ ω, Continuous (a ω).u := hc
  set E : Set Ω := {ω | ∃ t : ℝ, 0 ≤ t ∧ (a ω).size t = q} with hE
  set τ : Ω → ℝ := fun ω => sInf {t | 0 ≤ t ∧ (a ω).size t = q} with hτ
  have hsize : ∀ t, Measurable fun ω => (a ω).size t := measurable_size hc hu
  have hEm : MeasurableSet E := by
    have e : E = {_ω | (0 : ℝ) ≤ q} ∩ ⋃ n : ℕ, {ω | (q : ℝ) ≤ (a ω).size n} := by
      ext ω
      simp only [hE, mem_inter_iff, mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨t, ht, h⟩
        obtain ⟨n, hn⟩ := exists_nat_ge t
        refine ⟨?_, n, h ▸ size_mono _ (hca ω) ht hn⟩
        rw [← h, ← size_zero _ (hca ω)]
        exact size_mono _ (hca ω) le_rfl ht
      · rintro ⟨h0, n, hn⟩
        obtain ⟨t, ht, h⟩ := size_hit _ (hca ω) h0 n.cast_nonneg hn
        exact ⟨t, ht.1, h⟩
    rw [e]
    exact (MeasurableSet.const _).inter
      (MeasurableSet.iUnion fun n => measurableSet_le measurable_const (hsize n))
  have hτm : Measurable τ := by
    refine measurable_of_Iio fun b => ?_
    have e : τ ⁻¹' Iio b = (E ∩ ⋃ r : {r : ℚ // 0 ≤ (r : ℝ) ∧ (r : ℝ) < b},
        {ω | (q : ℝ) ≤ (a ω).size (r.1 : ℝ)}) ∪ (Eᶜ ∩ {_ω | 0 < b}) := by
      ext ω
      simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_compl_iff, mem_iUnion,
        mem_ofPred_eq]
      have hbdd : BddBelow {t | 0 ≤ t ∧ (a ω).size t = q} := ⟨0, fun t ht => ht.1⟩
      by_cases hω : ω ∈ E
      · simp only [hω, true_and, not_true_eq_false, false_and, or_false]
        constructor
        · intro h
          obtain ⟨t, ht, htb⟩ := (csInf_lt_iff hbdd hω).1 h
          obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn htb
          refine ⟨⟨r, ht.1.trans hr1.le, hr2⟩, ?_⟩
          exact le_of_eq_of_le ht.2.symm (size_mono _ (hca ω) ht.1 hr1.le)
        · rintro ⟨⟨r, hr0, hrb⟩, hr⟩
          have h0 : (0 : ℝ) ≤ q := by
            obtain ⟨t, ht, h⟩ := hω
            rw [← h, ← size_zero _ (hca ω)]
            exact size_mono _ (hca ω) le_rfl ht
          obtain ⟨t, ht, h⟩ := size_hit _ (hca ω) h0 hr0 hr
          exact (csInf_le hbdd ⟨ht.1, h⟩).trans_lt (ht.2.trans_lt hrb)
      · have h0 : {t | 0 ≤ t ∧ (a ω).size t = q} = ∅ :=
          eq_empty_of_forall_notMem fun t ht => hω ⟨t, ht⟩
        simp only [hω, false_and, not_false_eq_true, true_and, false_or, hτ, h0, Real.sInf_empty]
    rw [e]
    exact (hEm.inter (MeasurableSet.iUnion fun r => measurableSet_le measurable_const (hsize _))).union
      (hEm.compl.inter (MeasurableSet.const _))
  have huu : Measurable (Function.uncurry fun (t : ℝ) (ω : Ω) => u ω t) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => hc ω) fun t => hu t
  have hL : Measurable fun ω => (a ω).liftedPart (τ ω) := by
    have e : (fun ω => (a ω).liftedPart (τ ω))
        = fun ω => Curve.ofRaw (armRaw (a ω) (hca ω) (τ ω)) := by
      funext ω
      exact N17_2Chart.ofFun_eq (p := armRaw (a ω) (hca ω) (τ ω)) fun _ => rfl
    rw [e]
    exact measurable_ofRaw_arm hc huu hτm
  refine ⟨E, fun ω => (a ω).liftedPart (τ ω), hEm, hL, fun ω => ?_⟩
  rfl

private theorem sample_some (a : OffRay) (ha : Continuous a.u) {q : ℚ} {c : Curve}
    (h : a.sample q = some c) :
    ∃ t : ℝ, 0 ≤ t ∧ a.size t = q ∧ c = a.liftedPart t := by
  unfold OffRay.sample at h
  split_ifs at h with hex
  set S : Set ℝ := {t | 0 ≤ t ∧ a.size t = q} with hS
  have hne : S.Nonempty := hex
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  obtain ⟨t₀, ht₀⟩ := hne
  have hcl : IsClosed (S ∩ Icc 0 (t₀ + 1)) := by
    have hT : (0 : ℝ) < t₀ + 1 := by linarith [ht₀.1]
    have e : S ∩ Icc 0 (t₀ + 1) = Icc 0 (t₀ + 1) ∩ a.size ⁻¹' {(q : ℝ)} := by
      ext t
      simp only [hS, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, mem_Icc]
      tauto
    rw [e]
    exact (size_cont a ha hT).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hmem : sInf S ∈ S := by
    have h1 : sInf (S ∩ Icc 0 (t₀ + 1)) ∈ S ∩ Icc 0 (t₀ + 1) :=
      hcl.csInf_mem ⟨t₀, ht₀, ht₀.1, by linarith⟩ (hbdd.mono inter_subset_left)
    have h2 : sInf S = sInf (S ∩ Icc 0 (t₀ + 1)) := by
      refine le_antisymm (csInf_le_csInf hbdd ⟨_, h1⟩ inter_subset_left)
        (le_csInf ⟨t₀, ht₀⟩ fun t ht => ?_)
      rcases le_or_gt t (t₀ + 1) with htt | htt
      · exact csInf_le (hbdd.mono inter_subset_left) ⟨ht, ht.1, htt⟩
      · have h3 : t₀ ∈ S ∩ Icc 0 (t₀ + 1) := ⟨ht₀, ht₀.1, by linarith⟩
        exact (csInf_le (hbdd.mono inter_subset_left) h3).trans (by linarith)
    rw [h2]
    exact h1.1
  exact ⟨sInf S, hmem.1, hmem.2, (Option.some.inj h).symm⟩

/-- **The later of two samples, after the earlier one, is a part of the later one.** -/
theorem after_sample (a : OffRay) (ha : Continuous a.u) {u v : ℚ} (huv : u < v) {c d : Curve}
    (hc : a.sample u = some c) (hd : a.sample v = some d) :
    d.after c = d.part ((u : ℝ) / v) 1 := by
  obtain ⟨s, hs0, hsu, rfl⟩ := sample_some a ha hc
  obtain ⟨t, ht0, htv, rfl⟩ := sample_some a ha hd
  have huv' : (u : ℝ) < v := by exact_mod_cast huv
  have hu0 : (0 : ℝ) ≤ u := by
    rw [← hsu, ← size_zero a ha]
    exact size_mono a ha le_rfl hs0
  have hv0 : (0 : ℝ) < v := hu0.trans_lt huv'
  have ht : 0 < t := by
    refine lt_of_le_of_ne ht0 fun h => ?_
    rw [← h, size_zero a ha] at htv
    exact hv0.ne htv
  have hst : s ≤ t := by
    refine le_of_not_gt fun h => ?_
    have := size_mono a ha ht0 h.le
    rw [hsu, htv] at this
    exact absurd this (not_le.2 huv')
  have hL : ∀ r, a.liftedPart r = Curve.ofRaw (armRaw a ha r) := fun r =>
    N17_2Chart.ofFun_eq (p := armRaw a ha r) fun _ => rfl
  set p := armRaw a ha t with hp
  have hp1 : Curve.clock p 1 = v := by rw [hp, ← size_eq a ha, htv]
  have hp0 : 0 < Curve.clock p 1 := hp1 ▸ hv0
  have hsI : s / t ∈ unitInterval := ⟨div_nonneg hs0 ht.le, (div_le_one ht).2 hst⟩
  have hsc : armRaw a ha s = N1_1.scaleRaw p ⟨s / t, hsI⟩ := by
    refine ContinuousMap.ext fun w => ?_
    show pt (a.u (s * w)) = pt (a.u (t * (s / t * w)))
    rw [← mul_assoc, mul_div_cancel₀ s ht.ne']
  have hex : ∃ w ∈ unitInterval, (a.liftedPart t).part 0 w = a.liftedPart s := by
    rcases hu0.lt_or_eq with hu | hu
    · have hw : 0 < Curve.clock p ⟨s / t, hsI⟩ := by
        have e : Curve.clock p ⟨s / t, hsI⟩ = u := by
          rw [hp, ← size_scale a ha ht, ← hsu]
          show a.size (t * (s / t)) = a.size s
          rw [mul_div_cancel₀ s ht.ne']
        rw [e]
        exact hu
      refine ⟨_, (N4_3Rep.Phi p ⟨s / t, hsI⟩).2, ?_⟩
      rw [hL t, hL s, hsc]
      exact N27_1.CurveSplit.part_ofRaw_Phi hp0 hw
    · have hs : s = 0 ∨ 0 < s := hs0.eq_or_lt.imp Eq.symm id
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have h0I : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
      rw [N1_1.part_eq_scale _ h0I, hL s]
      -- both are constant at the start
      have hsconst : ∀ w : I, armRaw a ha s w = p 0 := by
        have h0 : Curve.clock (armRaw a ha s) 1 = 0 := by rw [← size_eq a ha, hsu, ← hu]
        intro w
        have h1 := clock_mono (armRaw a ha s) (show (0 : I) ≤ w from w.2.1)
        have h2 := clock_mono (armRaw a ha s) (show w ≤ (1 : I) from w.2.2)
        rw [h0] at h2
        have h3 := eq_of_clock_eq (armRaw a ha s) (show (0 : I) ≤ w from w.2.1)
          (le_antisymm h1 (h2.trans (by rw [clock_zero])))
        rw [← h3]
        show pt (a.u (s * ((0 : I) : ℝ))) = pt (a.u (t * ((0 : I) : ℝ)))
        rw [show ((0 : I) : ℝ) = 0 from rfl, mul_zero, mul_zero]
      have hd0 : (a.liftedPart t).rep 0 = p 0 := by
        rw [hL t, ← hp]
        have h := N1_1.rep_ofRaw_Phi hp0 0
        rwa [Phi_zero p hp0] at h
      refine congrArg Curve.ofRaw (ContinuousMap.ext fun w => ?_)
      rw [hsconst w]
      show (a.liftedPart t).rep (N1_1.scaleI ⟨0, h0I⟩ w) = p 0
      rw [show N1_1.scaleI ⟨0, h0I⟩ w = 0 from Subtype.ext (zero_mul _), hd0]
  have huniq : ∀ w ∈ unitInterval, (a.liftedPart t).part 0 w = a.liftedPart s → w = (u : ℝ) / v := by
    intro w hw h
    have h1 := N1_1.Lc_part (a.liftedPart t) hw
    rw [h] at h1
    have h2 : N1_1.Lc (a.liftedPart s) = u := hsu
    have h3 : N1_1.Lc (a.liftedPart t) = v := htv
    rw [h2, h3] at h1
    rw [eq_div_iff hv0.ne', ← h1]
  obtain ⟨w, hw, h⟩ := hex
  have hP : ∃ e : Curve, ∃ w ∈ unitInterval, (a.liftedPart t).part 0 w = a.liftedPart s ∧
      (a.liftedPart t).part w 1 = e := ⟨_, w, hw, h, rfl⟩
  obtain ⟨w', hw', h1, h2⟩ := Classical.epsilon_spec hP
  show Classical.epsilon (fun e : Curve => ∃ w ∈ unitInterval,
    (a.liftedPart t).part 0 w = a.liftedPart s ∧ (a.liftedPart t).part w 1 = e) = _
  rw [← h2, huniq w' hw' h1]

/-- **The clock samples of a random arm with a.s. continuous path are measurable.** -/
theorem aemeasurable_sample {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → OffRay}
    (hA : Measurable A) (hc : ∀ᵐ ω ∂μ, Continuous (A ω).u) (q : ℚ) :
    AEMeasurable (fun ω => (A ω).sample q) μ := by
  classical
  have hpair : Measurable fun ω => ((A ω).u, decide (Continuous (A ω).u)) :=
    (comap_measurable fun a : OffRay => (a.u, decide (Continuous a.u))).comp hA
  have hC : MeasurableSet {ω | Continuous (A ω).u} := by
    have e : {ω | Continuous (A ω).u}
        = (fun ω => decide (Continuous (A ω).u)) ⁻¹' {true} := by
      ext ω
      simp
    rw [e]
    exact hpair.snd (measurableSet_singleton true)
  set u : Ω → ℝ → ℂ := fun ω => if Continuous (A ω).u then (A ω).u else fun _ => 0 with hu
  have hcu : ∀ ω, Continuous (u ω) := by
    intro ω
    simp only [hu]
    split_ifs with h
    exacts [h, continuous_const]
  have hum : ∀ t, Measurable fun ω => u ω t := by
    intro t
    have e : (fun ω => u ω t) = fun ω => if Continuous (A ω).u then (A ω).u t else 0 := by
      funext ω
      simp only [hu]
      split_ifs <;> rfl
    rw [e]
    exact Measurable.ite hC ((measurable_pi_apply t).comp hpair.fst) measurable_const
  obtain ⟨E, L, hE, hL, hs⟩ := sample_form hcu hum q
  have hm : Measurable fun ω => (⟨u ω⟩ : OffRay).sample q := by
    have e : (fun ω => (⟨u ω⟩ : OffRay).sample q) = fun ω => if ω ∈ E then some (L ω) else none := by
      funext ω
      exact hs ω
    rw [e]
    exact measurable_ite_some hE hL
  refine ⟨_, hm, ?_⟩
  filter_upwards [hc] with ω hω
  have e : A ω = ⟨u ω⟩ := by
    simp only [hu, if_pos hω]
  exact congrArg (fun a : OffRay => a.sample q) e

end IGBlueprint.Lib.N46_1
