import IGBlueprint.Lib.N21_3FinPassive

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

/-! # Node 22.1: a ray with martingale moments up to a bounded stop

`Stp p P F e S T θ` collects the data of `passive_to_stop`: the ray `e`, frozen at the time
`S + min t θ`, is read from `F t`, and its leading coefficient has the first two moments of
node 21.3. This file proves the adaptedness of the frozen coefficients. -/

namespace IGBlueprint.Lib.N22_1Pas

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.Semimart

/-- A ray whose leading coefficient has the martingale moments up to the stop `θ`. -/
structure Stp (p : Seed) {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (e : Ω → PlaneRay) (S : ℝ) (T : ℝ≥0) (θ : Ω → ℝ≥0) : Prop where
  meas : Measurable e
  le : ∀ ω, θ ω ≤ T
  stop : ∀ t : ℝ≥0, MeasurableSet[F t] {ω | θ ω ≤ t}
  read : ∀ t : ℝ≥0, Measurable[F t] fun ω =>
      (cis (rU (S + min (t : ℝ) (θ ω)) (e ω)), rX (S + min (t : ℝ) (θ ω)) (e ω))
  mom : ∀ (α β : ℝ) (s t : ℝ≥0), s ≤ t → ∀ A : Set Ω, MeasurableSet[F s] A →
      ∫ ω in A, (leadL p α β S (S + min (t : ℝ) (θ ω)) (e ω) -
        leadL p α β S (S + min (s : ℝ) (θ ω)) (e ω)) ∂P = 0 ∧
      ∫ ω in A, (leadL p α β S (S + min (t : ℝ) (θ ω)) (e ω) ^ 2 -
        leadL p α β S (S + min (s : ℝ) (θ ω)) (e ω) ^ 2 -
        ∫ v in (S + min (s : ℝ) (θ ω))..(S + min (t : ℝ) (θ ω)), leadD α β v (e ω)) ∂P = 0

/-- The integral of an adapted continuous process up to a measurable time. -/
theorem measurable_varInt {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {G : ℝ → Ω → E} (hGm : ∀ r, Measurable (G r))
    (hGc : ∀ ω, Continuous fun r => G r ω) {m : Ω → ℝ} (hm : Measurable m) (h0 : ∀ ω, 0 ≤ m ω)
    {T : ℝ} (hT : ∀ ω, m ω ≤ T) : Measurable fun ω => ∫ r in (0 : ℝ)..m ω, G r ω := by
  have h3 : StronglyMeasurable (Function.uncurry G) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hGc
      fun v => (hGm v).stronglyMeasurable
  have hE : MeasurableSet {z : ℝ × Ω | z.1 ≤ m z.2} :=
    measurableSet_le measurable_fst (hm.comp measurable_snd)
  have h4 := ((h3.indicator hE).integral_prod_left' (μ := volume.restrict (Ioc 0 T))).measurable
  refine (congrArg (fun f => Measurable f) (funext fun x => ?_)).mp h4
  have e : (fun v => {z : ℝ × Ω | z.1 ≤ m z.2}.indicator (Function.uncurry G) (v, x)) =
      (Iic (m x)).indicator fun v => G v x := by
    funext v
    by_cases hv : v ≤ m x
    · rw [indicator_of_mem (show (v, x) ∈ {z : ℝ × Ω | z.1 ≤ m z.2} from hv),
        indicator_of_mem (mem_Iic.2 hv)]; rfl
    · rw [indicator_of_notMem (show (v, x) ∉ {z : ℝ × Ω | z.1 ≤ m z.2} from hv),
        indicator_of_notMem (by simpa using hv)]
  rw [e, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
    intervalIntegral.integral_of_le (h0 x), min_eq_right (hT x)]

theorem measurable_real_Iic {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (h : ∀ c, MeasurableSet (f ⁻¹' Iic c)) : Measurable f := measurable_of_Iic h

namespace Stp

variable {p : Seed} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {e : Ω → PlaneRay} {S : ℝ} {T : ℝ≥0} {θ : Ω → ℝ≥0}
  (h : Stp p P F e S T θ)

omit mΩ in
theorem le_time (t : ℝ≥0) (ω : Ω) : S ≤ S + min (t : ℝ) (θ ω) :=
  le_add_of_nonneg_right (le_min t.2 (θ ω).2)

omit mΩ in
theorem time_mono {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    S + min (s : ℝ) (θ ω) ≤ S + min (t : ℝ) (θ ω) := by
  linarith [min_le_min_right (θ ω : ℝ) (NNReal.coe_le_coe.2 hst)]

include h

theorem time_le (t : ℝ≥0) (ω : Ω) : S + min (t : ℝ) (θ ω) ≤ S + T := by
  have h1 : (θ ω : ℝ) ≤ T := NNReal.coe_le_coe.2 (h.le ω)
  linarith [min_le_right (t : ℝ) (θ ω)]

theorem isStopping : IsStoppingTime F fun ω => ((θ ω : ℝ≥0) : WithTop ℝ≥0) := fun t => by
  refine (congrArg (fun A => MeasurableSet[F t] A) (Set.ext fun x => ?_)).mp (h.stop t)
  show θ x ≤ t ↔ ((θ x : ℝ≥0) : WithTop ℝ≥0) ≤ t
  exact WithTop.coe_le_coe.symm

theorem measurable_theta : Measurable θ :=
  measurable_of_Iic fun t => F.le t _ (h.stop t)

/-- The frozen clock is adapted. -/
theorem measurable_min (t : ℝ≥0) : Measurable[F t] fun ω => min (t : ℝ) (θ ω) := by
  refine @measurable_real_Iic Ω (F t) _ fun c => ?_
  by_cases hc : (t : ℝ) ≤ c
  · have e1 : (fun ω => min (t : ℝ) (θ ω)) ⁻¹' Iic c = univ := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (min_le_left _ _).trans hc
    rw [e1]; exact @MeasurableSet.univ _ (F t)
  · push Not at hc
    by_cases h0 : 0 ≤ c
    · have e1 : (fun ω => min (t : ℝ) (θ ω)) ⁻¹' Iic c = {ω | θ ω ≤ (⟨c, h0⟩ : ℝ≥0)} := by
        ext ω
        simp only [mem_preimage, mem_Iic, mem_ofPred_eq, min_le_iff, not_le.2 hc, false_or]
        exact Iff.rfl
      rw [e1]
      exact F.mono (show (⟨c, h0⟩ : ℝ≥0) ≤ t from hc.le) _ (h.stop _)
    · have e1 : (fun ω => min (t : ℝ) (θ ω)) ⁻¹' Iic c = ∅ := by
        ext ω
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact (not_le.1 h0).trans_le (le_min t.2 (θ ω).2)
      rw [e1]; exact @MeasurableSet.empty _ (F t)

/-- Time integrals of continuous functions of the driver phase, up to the frozen clock. -/
theorem measurable_timeInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {g : ℝ × ℂ × ℝ → E} (hg : Continuous g) (t : ℝ≥0) :
    Measurable[F t] fun ω =>
      ∫ v in S..(S + min (t : ℝ) (θ ω)), g (v, cis (rU v (e ω)), rX v (e ω)) := by
  let G : ℝ → Ω → E := fun r ω => g (S + r,
    cis (rU (S + min ((min r.toNNReal t : ℝ≥0) : ℝ) (θ ω)) (e ω)),
    rX (S + min ((min r.toNNReal t : ℝ≥0) : ℝ) (θ ω)) (e ω))
  have h1 : ∀ r, Measurable[F t] (G r) := fun r =>
    hg.measurable.comp ((@measurable_const _ _ _ (F t) _).prodMk
      ((h.read (min r.toNNReal t)).mono (F.mono (min_le_right _ _)) le_rfl))
  have h2 : ∀ ω, Continuous fun r => G r ω := fun ω => by
    have hm : Continuous fun r : ℝ => S + min ((min r.toNNReal t : ℝ≥0) : ℝ) (θ ω) := by fun_prop
    exact hg.comp ((continuous_const.add continuous_id).prodMk ((continuous_cis.comp
      ((continuous_rU (e ω)).comp hm)).prodMk ((continuous_rX (e ω)).comp hm)))
  have key := @measurable_varInt Ω (F t) E _ _ _ _ _ _ G h1 h2 _ (h.measurable_min t)
    (fun ω => le_min t.2 (θ ω).2) (t : ℝ) (fun ω => min_le_left _ _)
  refine (congrArg (fun f => Measurable[F t] f) (funext fun ω => ?_)).mp key
  have h4 := intervalIntegral.integral_comp_add_left (a := 0) (b := min (t : ℝ) (θ ω))
    (fun v => g (v, cis (rU v (e ω)), rX v (e ω))) S
  rw [add_zero] at h4
  rw [← h4]
  have hm0 : (0 : ℝ) ≤ min (t : ℝ) (θ ω) := le_min t.2 (θ ω).2
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hm0] at hr
  have e1 : min ((min r.toNNReal t : ℝ≥0) : ℝ) (θ ω) = r := by
    rw [NNReal.coe_min, Real.coe_toNNReal _ hr.1, min_eq_left (hr.2.trans (min_le_left _ _)),
      min_eq_left (hr.2.trans (min_le_right _ _))]
  simp only [G, e1]

theorem measurable_sg (t : ℝ≥0) :
    Measurable[F t] fun ω => sg p (S + min (t : ℝ) (θ ω)) (e ω) := by
  have hc : Continuous fun y : ℂ × ℝ => (cco p : ℂ) * y.1 + (uco p : ℂ) * (y.1 * cis y.2) := by
    have := continuous_cis
    fun_prop
  have h2 := hc.measurable.comp (h.read t)
  refine (congrArg (fun f => Measurable[F t] f) (funext fun x => ?_)).mp h2
  simp only [Function.comp, sg, cis_mul_cis]

theorem measurable_expSg (t : ℝ≥0) : Measurable[F t] fun ω =>
    2 * (Real.exp (S + min (t : ℝ) (θ ω)) : ℂ) * sg p (S + min (t : ℝ) (θ ω)) (e ω) := by
  have hc : Continuous fun y : ℝ × ℂ => 2 * (Real.exp (S + y.1) : ℂ) * y.2 := by fun_prop
  have h1 := (h.measurable_min t).prodMk (h.measurable_sg t)
  have h2 := hc.measurable.comp h1
  exact h2

theorem measurable_lead (t : ℝ≥0) :
    Measurable[F t] fun ω => lead p S (S + min (t : ℝ) (θ ω)) (e ω) := by
  have hc : Continuous fun y : ℝ × ℂ × ℝ => 2 * (Real.exp y.1 : ℂ) * y.2.1 := by fun_prop
  have hd : Continuous fun y : ℂ × ℂ => y.1 + Kco p * y.2 := by fun_prop
  have h1 := (h.measurable_expSg t).prodMk (h.measurable_timeInt
    (g := fun y => 2 * (Real.exp y.1 : ℂ) * y.2.1) hc t)
  exact hd.measurable.comp h1

theorem measurable_leadL (α β : ℝ) (t : ℝ≥0) :
    Measurable[F t] fun ω => leadL p α β S (S + min (t : ℝ) (θ ω)) (e ω) := by
  have h1 := h.measurable_lead t
  have hc : Continuous fun z : ℂ => α * z.im + β * z.re := by fun_prop
  exact hc.measurable.comp h1

theorem measurable_Lv (t : ℝ≥0) (i : Fin 3) :
    Measurable[F t] fun ω => Lv p S (S + min (t : ℝ) (θ ω)) (e ω) i := by
  have h1 := h.measurable_lead t
  fin_cases i
  · exact Complex.measurable_re.comp h1
  · exact Complex.measurable_im.comp h1
  · exact @measurable_const _ _ _ (F t) _

theorem measurable_Zv (t : ℝ≥0) (i : Fin 3) :
    Measurable[F t] fun ω => Zv p S (S + min (t : ℝ) (θ ω)) (e ω) i := by
  have h1 := h.measurable_expSg t
  fin_cases i
  · exact Complex.measurable_re.comp h1
  · exact Complex.measurable_im.comp h1
  · have hc : Continuous fun y : ℝ => S + y - S := by fun_prop
    exact hc.measurable.comp (h.measurable_min t)

theorem measurable_wwInt (t : ℝ≥0) (i j : Fin 3) : Measurable[F t] fun ω =>
    ∫ v in S..(S + min (t : ℝ) (θ ω)), wv v (e ω) i * wv v (e ω) j := by
  have hr : ∀ w : ℝ, (cis w).re = Real.cos w ∧ (cis w).im = Real.sin w := fun w => by
    unfold cis; exact ⟨Complex.exp_ofReal_mul_I_re w, Complex.exp_ofReal_mul_I_im w⟩
  let g : ℝ × ℂ × ℝ → Fin 3 → ℝ := fun y =>
    ![-(2 * Real.exp y.1 * y.2.1.im), 2 * Real.exp y.1 * y.2.1.re, 0]
  have hg : ∀ i, Continuous fun y => g y i := fun i => by
    fin_cases i <;> simp [g] <;> fun_prop
  have h1 := h.measurable_timeInt ((hg i).mul (hg j)) t
  simpa only [g, hr, wv, Pi.mul_apply] using h1

theorem measurable_leadD_int (α β : ℝ) (t : ℝ≥0) : Measurable[F t] fun ω =>
    ∫ v in S..(S + min (t : ℝ) (θ ω)), leadD α β v (e ω) := by
  have hc : Continuous fun y : ℝ × ℂ × ℝ =>
      (2 * Real.exp y.1 * (α * y.2.1.re - β * y.2.1.im)) ^ 2 := by fun_prop
  have h1 := h.measurable_timeInt hc t
  have hr : ∀ w : ℝ, (cis w).re = Real.cos w ∧ (cis w).im = Real.sin w := fun w => by
    unfold cis; exact ⟨Complex.exp_ofReal_mul_I_re w, Complex.exp_ofReal_mul_I_im w⟩
  simpa only [hr, leadD] using h1

end Stp

end IGBlueprint.Lib.N22_1Pas
