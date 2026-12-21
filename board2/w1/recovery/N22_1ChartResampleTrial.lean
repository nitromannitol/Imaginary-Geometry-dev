import IGBlueprint.Lib.N21_3AppendChart
import IGBlueprint.Lib.N21_3ItoFVAppend
import IGBlueprint.Lib.N21_3JointItoStop
import IGBlueprint.Lib.N21_3KRead
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N22_1GivenIntensity
import IGBlueprint.Lib.N22_1ResampleKernel
import IGBlueprint.Lib.N22_1SeamDensity
import IGBlueprint.Lib.N22_1TiltMarginal
import Mathlib.MeasureTheory.Integral.Prod

/- Trial section StoppedItoData -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib Semimart N21_3

/-- Simultaneous localization of continuous martingales with their
mixed brackets. This is the bounded Itô input for the stopped
constant and two first modes. -/
theorem stopped_ItoData {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {M : ι→ℝ≥0→Ω→ℝ} {a : ι→ι→ℝ→Ω→ℝ} {K : ℝ} (hK : 0≤K)
    (hM : ∀ i,Martingale (M i) ℱ P) (hMc : ∀ i x,Continuous (M i · x))
    (hA : ∀ i j,Martingale (fun t x=>M i t x*M j t x-Ab a i j t x) ℱ P)
    (ha : ∀ i j u x,|a i j u x|≤K) (han : ∀ i u x,0≤a i i u x)
    (ham : ∀ i j x,Measurable (a i j · x))
    {τ : Ω→ℝ≥0} (hτ : IsStoppingTime ℱ (fun x=>(τ x:WithTop ℝ≥0)))
    {S : Set Ω} (hS : MeasurableSet[ℱ 0] S)
    (hb : ∀ i t x,x∈S→|M i (min t (τ x)) x|≤K) :
    let N (i : ι) (t : ℝ≥0) := S.indicator (fun x=>M i (min t (τ x)) x)
    let A (i j : ι) (u : ℝ) := S.indicator (fun x=>trunc (τ x) (a i j · x) u)
    ItoData P ℱ (Mv N) N (fun _ _ _=>0) A K := by
  intro N A
  have hN (i : ι) : Martingale (N i) ℱ P :=
    martingale_indicator_of_zero (martingale_stopE (hM i) (hMc i) hτ) hS
  refine ⟨hK,hN,?_,?_,?_,?_,?_,?_,fun _ _ _=>by simp [hK],fun _ _=>measurable_const,?_,?_⟩
  · intro i t x
    by_cases hx:x∈S
    · simpa [N,hx] using hb i t x hx
    · simp [N,hx,hK]
  · intro i x
    by_cases hx:x∈S
    · simpa [N,hx] using (hMc i x).comp (continuous_id.min continuous_const)
    · simp [N,hx]
  · intro i j
    have hc (x : Ω) : Continuous (fun t : ℝ≥0=>Ab a i j t x) :=
      (intervalIntegral.continuous_primitive (fun p q=>intervalIntegrable_of_bdd (ham i j x)
        (ha i j · x) p q) 0).comp NNReal.continuous_coe
    have hs := martingale_stopE (hA i j) (fun x=>((hMc i x).mul (hMc j x)).sub (hc x)) hτ
    have hh := martingale_indicator_of_zero hs hS
    convert hh using 1
    funext t x
    by_cases hx:x∈S
    · simp only [N,A,indicator_of_mem hx,Ab]
      rw [integral_trunc (τ x) (ham i j x) hK (ha i j · x) t]
    · simp [N,A,Ab,hx]
  · intro i j u x
    by_cases hx:x∈S
    · simpa [A,hx] using abs_trunc_le (τ x) hK (ha i j · x) u
    · simp [A,hx,hK]
  · intro i u x
    by_cases hx:x∈S
    · simp only [A,indicator_of_mem hx,trunc]
      split_ifs
      · exact han i u x
      · exact le_rfl
    · simp [A,hx]
  · intro i j x
    by_cases hx:x∈S
    · simpa [A,hx] using measurable_trunc (τ x) (ham i j x)
    · simp [A,hx]
  · intro t x
    ext i
    simp [Mv,Dv]
  · intro t
    letI := ℱ t
    exact (measurable_pi_iff.2 (fun i=>((hN i).1 t).measurable)).stronglyMeasurable

end IGBlueprint.Lib.N22_1

/- Trial section InitialChart -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory Complex
open scoped NNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3
variable {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]

theorem measurable_hullMapG_local (P : Measure Ω) {R : Ω → PlaneRay} (F : Ω → H) (hR : Measurable R)
    (hGood : ∀ᵐ x∂P,GoodCond (R x)) (s : ℝ)
    (hη : ∀ u ≤ s, Measurable[readSigma P F] fun x => (R x).η u) :
    Measurable[readSigma P F] (hullMapG R s) := by
  have hG : MeasurableSet[readSigma P F] {x | GoodCond (R x)} :=
    measurableSet_readSigma_of_ae P F (measurableSet_goodCond hR)
      hGood
  set f : ℕ → Ω → NonemptyCompacts ℂ := fun n x =>
    if GoodCond (R x) then gridNC (R x) s n else finNC (m := 0) Fin.elim0 with hf
  have hfm : ∀ n, Measurable[readSigma P F] (f n) := by
    intro n
    refine Measurable.ite hG ?_ measurable_const
    have hpi : Measurable[readSigma P F] fun x => fun i : Fin (n + 1) => (R x).η (tq s i) :=
      (@measurable_pi_iff Ω (Fin (n + 1)) (fun _ => ℂ) (readSigma P F) _ _).2
        fun i => hη _ (tq_le s i)
    exact @Measurable.comp _ _ _ (readSigma P F) _ _ _ _ (continuous_finNC _).measurable hpi
  refine @measurable_of_tendsto_metrizable Ω (NonemptyCompacts ℂ) (readSigma P F) _ _ _ _ f
    (hullMapG R s) hfm ?_
  refine tendsto_pi_nhds.2 fun x => ?_
  by_cases hx : GoodCond (R x)
  · simp only [hf, hullMapG, if_pos hx]
    exact tendsto_gridNC (goodRay_of_goodCond hx) s
  · simp only [hf, hullMapG, if_neg hx]
    exact tendsto_const_nhds

theorem hullMapG_local_eq {R : Ω → PlaneRay} {x : Ω} (hx : GoodCond (R x)) (s : ℝ) :
    (hullMapG R s x : Set ℂ) = (R x).trace s := by
  rw [hullMapG, if_pos hx, coe_hullNC (goodRay_of_goodCond hx),
    (isClosed_trace (R x) s (goodRay_of_goodCond hx).2 (goodRay_of_goodCond hx).1.continuousOn).closure_eq]

/-- **The chart value is read by any observation that reads the ray up to the cut.** -/
theorem exists_measurable_recipChartG_local (P : Measure Ω) {R : Ω → PlaneRay} (F : Ω → H)
    (hR : Measurable R) (hGood : ∀ᵐ x∂P,GoodCond (R x)) (s : ℝ)
    (hf : ∀ᵐ x∂P,reciprocalDisk ((R x).trace s) s ((R x).inv s))
    (hη : ∀ u ≤ s, Measurable[readSigma P F] fun x => (R x).η u) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ g : Ω → ℂ, Measurable[readSigma P F] g ∧ ∀ᵐ x ∂P, g x = recipChart ((R x).inv s) z := by
  obtain ⟨ψ, hψ, hψe⟩ := exists_measurable_chartFn s hz
  refine ⟨ψ ∘ hullMapG R s, hψ.comp (measurable_hullMapG_local P F hR hGood s hη), ?_⟩
  filter_upwards [hGood,hf] with x hx hfx
  have he := hullMapG_local_eq hx s
  have hmem : hullMapG R s x ∈ chartSet s :=
    ⟨by rw [he]; exact mem_insert _ _, by rw [he]; exact hfx⟩
  rw [Function.comp_apply, hψe _ hmem, chartFn, he]
  rfl

theorem exists_kCoef_read_local (P : Measure Ω) {R : Ω→PlaneRay} (F : Ω→H)
    (hR : Measurable R) (hGood : ∀ᵐ x∂P,GoodCond (R x)) (s : ℝ)
    (hf : ∀ᵐ x∂P,reciprocalDisk ((R x).trace s) s ((R x).inv s))
    (hη : ∀ u≤s,Measurable[readSigma P F] fun x=>(R x).η u) :
    ∃ k : Ω→ℂ,Measurable[readSigma P F] k ∧ k=ᵐ[P] fun x=>kCoef (R x) s := by
  let z (n : ℕ) : ℂ := ((1 / ((n:ℝ)+2):ℝ):ℂ)
  have hz0 (n : ℕ) : z n≠0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hz1 (n : ℕ) : z n∈ball (0:ℂ) 1 := by
    rw [mem_ball,dist_zero_right]
    unfold z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    apply (div_lt_iff₀ (by positivity)).2
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  choose g hgm hge using (fun n : ℕ=>exists_measurable_recipChartG_local P F hR hGood s hf hη (hz1 n))
  let f (n : ℕ) (x : Ω) : ℂ := -(Real.exp s:ℂ)*((Real.exp s:ℂ)*(g n x/z n)-1)/z n
  have hfm (n : ℕ) : Measurable[readSigma P F] (f n) := by
    letI := readSigma P F
    exact (measurable_const.mul ((measurable_const.mul ((hgm n).div_const _)).sub measurable_const)).div_const _
  obtain ⟨k,hkm,hk⟩ := @exists_measurable_seq_limit (Ω) (readSigma P F) f hfm
  refine ⟨k,hkm,?_⟩
  have hge' := ae_all_iff.2 hge
  filter_upwards [hf,hge'] with x hx hgx
  apply hk
  have hf := hx
  have hd := ((denQ_props hf).1.differentiableAt (ball_mem_nhds (0:ℂ) one_pos)).hasDerivAt
  have hzn : Tendsto z atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_,Eventually.of_forall hz0⟩
    have h := Complex.continuous_ofReal.continuousAt (x:=0)
    have hseq := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
    have hz : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+2)) atTop (𝓝 0) := by
      convert hseq using 1
      funext n
      simp [Function.comp_def]
      ring
    have hh := h.tendsto.comp hz
    rw [ofReal_zero] at hh
    exact hh.congr (fun n=>rfl)
  have ht := (hasDerivAt_iff_tendsto_slope_zero.1 hd).comp hzn
  have hh := tendsto_const_nhds.mul ht (a:=-(Real.exp s:ℂ))
  apply hh.congr
  intro n
  simp only [Function.comp_apply,zero_add,smul_eq_mul]
  change -(Real.exp s:ℂ)*((z n)⁻¹*(denQ (R x) s (z n)-denQ (R x) s 0))=f n x
  unfold f
  rw [(denQ_props hf).2.2,denQ,dslope_of_ne _ (hz0 n),slope_def_field,recipChart_zero hf,hgx n]
  simp [div_eq_mul_inv]
  ring

end IGBlueprint.Lib.N22_1

/- Trial section RelativeChartAppend -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib Semimart N21_3

/-- Append the stopped actual capacity and complex Loewner coefficient
to the constant and first modes, at an arbitrary real base cut. The
coefficient is read at the base and evolves by its known local primitive. -/
theorem relative_append_chart {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {S : Set Ω} (hS : MeasurableSet[ℱ 0] S) (e : Ω→PlaneRay) (s : ℝ)
    {τ : Ω→ℝ≥0} {T : ℝ≥0} (hτT : ∀ x,τ x≤T)
    (hτ : IsStoppingTime ℱ (fun x=>(τ x:WithTop ℝ≥0)))
    (hgeo : ∀ x∈S,(e x).geometricTo (s+τ x))
    (hU : ∀ x∈S,Continuous (e x).U)
    {K₀ : Ω→ℂ} (hK₀ : StronglyMeasurable[ℱ 0] K₀)
    (hK₀eq : ∀ x∈S,K₀ x=kCoef (e x) s)
    {R : ℝ} (hR : 0≤R) (hRs : |s|≤R) (hR1 : 1≤R) (hRT : 2*Real.exp (s+T)≤R)
    (hK₀b : ∀ x∈S,‖K₀ x‖≤R)
    (hread : ∀ (t : ℝ≥0),StronglyMeasurable[ℱ t] (S.indicator (fun x=>kCoef (e x) (s+min t (τ x)))))
    {X : ℝ≥0→Ω→ModeIndex→ℝ} {M : ModeIndex→ℝ≥0→Ω→ℝ}
    {a : ModeIndex→ModeIndex→ℝ→Ω→ℝ} {K : ℝ}
    (hData : ItoData P ℱ X M (fun _ _ _=>0) a K) :
    let g (j : Option (Fin 2)) := j.elim (S.indicator (fun _ : Ω=>s))
      (fun j=>S.indicator (fun x=>chartCLM j (K₀ x)))
    let d (j : Option (Fin 2)) (u : ℝ) (x : Ω) :=
      if x∈S ∧ u∈Icc 0 (τ x:ℝ) then chartDrift (e x) (s+u) (.inr j) else 0
    let H (t : ℝ≥0) (x : Ω) (j : Option (Fin 2)) :=
      S.indicator (fun x=>j.elim (s+(min t (τ x):ℝ)) (fun j=>chartCLM j (kCoef (e x) (s+min t (τ x))))) x
    ItoData P ℱ (fun t x=>Sum.elim (X t x) (H t x))
      (Sum.elim M (fun j _=>g j)) (Sum.elim (fun _ _ _=>0) d)
      (fun i j=>match i,j with | .inl i,.inl j=>a i j | _,_=>fun _ _=>0) (max K R) := by
  intro g d H
  have hg (j : Option (Fin 2)) : StronglyMeasurable[ℱ 0] (g j) := by
    cases j with
    | none=>exact stronglyMeasurable_const.indicator hS
    | some j=>exact ((chartCLM j).continuous.comp_stronglyMeasurable hK₀).indicator hS
  have hgb (j : Option (Fin 2)) (x : Ω) : |g j x|≤R := by
    by_cases hx:x∈S
    · cases j with
      | none=>simpa [g,hx] using hRs
      | some j=>
        simp only [g,Option.elim_some,indicator_of_mem hx]
        calc |chartCLM j (K₀ x)|≤‖chartCLM j‖*‖K₀ x‖ := (chartCLM j).le_opNorm _
           _≤R := by nlinarith [chartCLM_norm_le j,hK₀b x hx,norm_nonneg (chartCLM j),norm_nonneg (K₀ x)]
    · cases j <;> simp [g,hx,hR]
  have hdb (j : Option (Fin 2)) (u : ℝ) (x : Ω) : |d j u x|≤R := by
    by_cases hx:x∈S ∧ u∈Icc 0 (τ x:ℝ)
    · cases j with
      | none=>simp [d,hx,chartDrift,hR1]
      | some j=>
        simp only [d,hx,if_true,chartDrift,Sum.elim_inr,Option.elim_some]
        calc |chartCLM j (kVel (e x) (s+u))|≤‖chartCLM j‖*‖kVel (e x) (s+u)‖ :=
              (chartCLM j).le_opNorm _
           _≤R := by
             rw [norm_kVel]
             have hE : Real.exp (s+u)≤Real.exp (s+T) := Real.exp_le_exp.2 (add_le_add_left (hx.2.2.trans (NNReal.coe_le_coe.2 (hτT x))) _)
             nlinarith [chartCLM_norm_le j,norm_nonneg (chartCLM j),Real.exp_pos (s+u)]
    · simp [d,hx,hR]
  have hdm (j : Option (Fin 2)) (x : Ω) : Measurable fun u=>d j u x := by
    by_cases hx:x∈S
    · cases j with
      | none=>simpa [d,hx,chartDrift,Set.indicator] using (measurable_const.indicator measurableSet_Icc : Measurable ((Icc 0 (τ x:ℝ)).indicator fun _=>(1:ℝ)))
      | some j=>
        have hc : Continuous (fun u : ℝ=>chartCLM j (kVel (e x) (s+u))) := by
          have hUc := hU x hx
          unfold kVel cis
          fun_prop
        simpa [d,hx,chartDrift,Set.indicator] using hc.measurable.indicator (s:=Icc 0 (τ x:ℝ)) measurableSet_Icc
    · simp [d,hx]
  have he (j : Option (Fin 2)) (t : ℝ≥0) (x : Ω) : g j x+(∫ u in (0:ℝ)..t,d j u x)=H t x j := by
    by_cases hx:x∈S
    · have hI (f : ℝ→ℝ) (hi : ∀ a b,IntervalIntegrable f volume a b) :
          (∫ u in (0:ℝ)..t,(Icc 0 (τ x:ℝ)).indicator f u)=∫ u in (0:ℝ)..(min t (τ x):ℝ≥0),f u := by
        rw [integral_indicator_Icc (T:=(τ x:ℝ)) (τ x).2 t.2 hi,NNReal.coe_min]
      cases j with
      | none=>
        have hi := hI (fun _=>1) (fun _ _=>intervalIntegrable_const)
        simp only [d,g,H,hx,indicator_of_mem,chartDrift,Sum.elim_inr,Option.elim_none,true_and,←Set.indicator] 
        rw [hi]
        simp
      | some j=>
        have hc : Continuous (fun u : ℝ=>kVel (e x) (s+u)) := by
          have hUc := hU x hx
          unfold kVel cis
          fun_prop
        have hi := hI (fun u=>chartCLM j (kVel (e x) (s+u))) (fun a b=>((chartCLM j).continuous.comp hc).intervalIntegrable a b)
        have hk := kCoef_sub_eq_integral (hgeo x hx) (s:=s) (t:=s+(min t (τ x):ℝ≥0)) (by positivity) (add_le_add_left (NNReal.coe_le_coe.2 (min_le_right _ _)) _)
        change kCoef (e x) (s+(min t (τ x):ℝ≥0))=kCoef (e x) s+∫ v in s..(s+(min t (τ x):ℝ≥0)),kVel (e x) v at hk
        simp only [d,g,H,hx,indicator_of_mem,chartDrift,Sum.elim_inr,Option.elim_some,true_and,←Set.indicator]
        rw [hi,hK₀eq x hx,hk,map_add,←(chartCLM j).intervalIntegral_comp_comm (hc.intervalIntegrable 0 (min t (τ x):ℝ≥0))]
        congr 1
        simpa [add_comm] using intervalIntegral.integral_comp_add_right (kVel (e x)) s (a:=0) (b:=(min t (τ x):ℝ≥0))
    · cases j <;> simp [g,d,H,hx]
  have had (j : Option (Fin 2)) (t : ℝ≥0) :
      StronglyMeasurable[ℱ t] (fun x=>g j x+∫ u in (0:ℝ)..t,d j u x) := by
    rw [show (fun x=>g j x+∫ u in (0:ℝ)..t,d j u x)=fun x=>H t x j from funext (he j t)]
    cases j with
    | none=>
      have hc := stronglyAdapted_stop (𝓕:=ℱ) (f:=fun t _=>s+(t:ℝ))
        (fun _=>stronglyMeasurable_const) (fun _=>continuous_const.add NNReal.continuous_coe) hτ t
      simpa [H] using hc.indicator (ℱ.mono bot_le _ hS)
    | some j=>
      have hh := (chartCLM j).continuous.comp_stronglyMeasurable (hread t)
      have hEq : (fun x=>H t x (some j))=chartCLM j ∘ S.indicator (fun x=>kCoef (e x) (s+min t (τ x))) := by
        funext x
        by_cases hx:x∈S <;> simp [H,hx]
      rw [hEq]
      exact hh
  have hh := ItoData_append_fv hData hR hg hgb hdb hdm had
  dsimp only at hh
  have hEq : (fun t x=>Sum.elim (X t x) (fun j=>g j x+∫ u in (0:ℝ)..t,d j u x))=
      (fun t x=>Sum.elim (X t x) (H t x)) := by
    funext t x i
    cases i with
    | inl i=>rfl
    | inr j=>exact he j t x
  rw [hEq] at hh
  convert hh using 1
  funext i j
  cases i <;> cases j <;> rfl

end IGBlueprint.Lib.N22_1

/- Trial section RelativeChartRead -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3

/-- Read the stopped Loewner coefficient from the initial coefficient
and the observed driver path, using a fixed integration interval. -/
theorem relative_chart_read {Ω : Type} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {S : Set Ω} (hS : MeasurableSet[ℱ 0] S)
    (e : Ω→PlaneRay) (base : ℝ) {τ : Ω→ℝ≥0}
    (hgeo : ∀ x∈S,(e x).geometricTo (base+τ x))
    (hUc₀ : ∀ x∈S,Continuous (e x).U)
    (U : ℝ≥0→Ω→ℝ) (hU : StronglyAdapted ℱ U) (hUc : ∀ x,Continuous (U · x))
    (hUeq : ∀ x∈S,∀ t : ℝ≥0,t≤τ x→U t x=(e x).U (base+t))
    (hτ : ∀ t,Measurable[ℱ t] (fun x=>min t (τ x)))
    {k₀ : Ω→ℂ} (h₀ : StronglyMeasurable[ℱ 0] k₀) (h₀eq : ∀ x∈S,k₀ x=kCoef (e x) base)
    (t : ℝ≥0) :
    StronglyMeasurable[ℱ t] (S.indicator (fun x=>kCoef (e x) (base+min t (τ x)))) := by
  let f (x : Ω) (u : ℝ) : ℂ := if u∈Icc 0 ((min t (τ x):ℝ≥0):ℝ)
    then 2*(Real.exp (base+u):ℂ)*cis (U (min u.toNNReal t) x) else 0
  have hFm : @Measurable (Ω×ℝ) ℂ (@Prod.instMeasurableSpace Ω ℝ (ℱ t) inferInstance) _ (Function.uncurry f) := by
    have hUm : @Measurable (Ω×ℝ) ℝ (@Prod.instMeasurableSpace Ω ℝ (ℱ t) inferInstance) _
        (fun z=>U (min z.2.toNNReal t) z.1) := by
      exact (measurable_uncurry_of_continuous_of_measurable
        (fun x=>(hUc x).comp (continuous_real_toNNReal.min continuous_const))
        (fun u=>((hU (min u.toNNReal t)).measurable.mono (ℱ.mono (min_le_right _ _)) le_rfl))).comp measurable_swap
    have hτm := (NNReal.continuous_coe.measurable.comp (hτ t)).comp (@measurable_fst Ω ℝ (ℱ t) _)
    have hEm : @Measurable (Ω×ℝ) ℂ (@Prod.instMeasurableSpace Ω ℝ (ℱ t) inferInstance) _
        (fun z=>2*(Real.exp (base+z.2):ℂ)*cis (U (min z.2.toNNReal t) z.1)) :=
      (measurable_const.mul (Complex.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.add measurable_snd)))).mul
        (N21_2.continuous_cis.measurable.comp hUm)
    exact Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd hτm)) hEm measurable_const
  have hFint : Measurable[ℱ t] (fun x=>∫ u in (0:ℝ)..t,f x u) := by
    simp_rw [intervalIntegral.integral_of_le t.2]
    exact (hFm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 (t:ℝ)))).measurable
  have he (x : Ω) (hx : x∈S) : k₀ x+∫ u in (0:ℝ)..t,f x u=kCoef (e x) (base+min t (τ x)) := by
    let z : ℝ≥0 := min t (τ x)
    let g (u : ℝ) := 2*(Real.exp (base+u):ℂ)*cis ((e x).U (base+u))
    have hg (a b : ℝ) : IntervalIntegrable g volume a b := by
      have hc : Continuous g := by
        have h := hUc₀ x hx
        unfold g cis
        fun_prop
      exact hc.intervalIntegrable a b
    have hEq : f x=(Icc 0 (z:ℝ)).indicator g := by
      funext u
      by_cases hu:u∈Icc 0 (z:ℝ)
      · have h₁ : u.toNNReal≤τ x := Real.toNNReal_le_iff_le_coe.2 (hu.2.trans (NNReal.coe_le_coe.2 (min_le_right _ _)))
        have h₂ : u.toNNReal≤t := Real.toNNReal_le_iff_le_coe.2 (hu.2.trans (NNReal.coe_le_coe.2 (min_le_left _ _)))
        simp [f,g,z,hu,min_eq_left h₂,hUeq x hx _ h₁,Real.coe_toNNReal _ hu.1]
      · simp [f,g,z,hu]
    have hzt : (z:ℝ)≤t := NNReal.coe_le_coe.2 (min_le_left _ _)
    have hInt : (∫ u in (0:ℝ)..t,(Icc 0 (z:ℝ)).indicator g u)=∫ u in (0:ℝ)..z,g u := by
      rw [intervalIntegral.integral_of_le t.2,intervalIntegral.integral_of_le z.2,
        integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc]
      congr 1
      ext u
      simp only [mem_inter_iff,mem_Ioc,mem_Icc]
      constructor
      · rintro ⟨⟨_,h₁⟩,h₂,_⟩
        exact ⟨h₂,h₁⟩
      · rintro ⟨h₁,h₂⟩
        exact ⟨⟨h₁.le,h₂⟩,h₁,h₂.trans hzt⟩
    rw [hEq,hInt,h₀eq x hx]
    have hk := kCoef_sub_eq_integral (hgeo x hx) (s:=base) (t:=base+z) (by positivity) (add_le_add_left (NNReal.coe_le_coe.2 (min_le_right _ _)) _)
    rw [hk]
    congr 1
    simpa [g,kVel,add_comm] using intervalIntegral.integral_comp_add_right (kVel (e x)) base (a:=0) (b:=(z:ℝ))
  have hEq : S.indicator (fun x=>kCoef (e x) (base+min t (τ x)))=
      S.indicator (fun x=>k₀ x+∫ u in (0:ℝ)..t,f x u) := by
    funext x
    by_cases hx:x∈S <;> simp [hx,he]
  rw [hEq]
  exact (((h₀.mono (ℱ.mono bot_le)).measurable.add hFint).stronglyMeasurable).indicator (ℱ.mono bot_le _ hS)

end IGBlueprint.Lib.N22_1

/- Trial section SeamDensityRead -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- If the two retained-field laws have the same conditional interior
given the outer collar, their actual Radon--Nikodym density is the
collar density. Thus the candidate's retained-field weight is the
one used in the deterministic seam computation. -/
theorem retained_rnDeriv_of_shared_collar {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {W P : Measure X} [SigmaFinite W] [SigmaFinite P]
    {H : X→Y} (hH : Measurable H)
    [SigmaFinite (W.map H)] [SigmaFinite (P.map H)]
    (K : Kernel Y X) [IsMarkovKernel K]
    (hW : Given W H id K) (hP : Given P H id K) (hEq : Equivalent P W) :
    P.rnDeriv W=ᵐ[W] (P.map H).rnDeriv (W.map H)∘H := by
  have he := density_of_shared_collar hH K hW hP (hEq.1.map hH)
  have hRN := Measure.withDensity_rnDeriv_eq _ _ hEq.1
  exact (withDensity_eq_iff_of_sigmaFinite (Measure.measurable_rnDeriv P W).aemeasurable
    ((Measure.measurable_rnDeriv (P.map H) (W.map H)).comp hH).aemeasurable).1
      (hRN.trans he)

end IGBlueprint.Lib.N22_1

/- Trial section IntensityResample -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Resampling a sigma-finite stopped intensity with a specified
conditional kernel preserves the entire retained marked law and
produces the exact target field marginal. -/
theorem intensity_resample_retained {R X Y Z : Type} [MeasurableSpace R] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableEq Y]
    {Q : Measure (R×X)} [SigmaFinite Q] {P : Measure Z}
    {H : X→Y} {G : Z→Y} (hH : Measurable H) (hG : Measurable G)
    [SigmaFinite (P.map G)] (hLaw : Q.map (H ∘ Prod.snd)=P.map G)
    (κ : Kernel Y Z) [IsMarkovKernel κ] (hκ : Given P G id κ) :
    let C := Q ⊗ₘ κ.comap (H∘Prod.snd) (hH.comp measurable_snd)
    let J := C.map (fun z : (R×X)×Z=>(z.1.1,z.2))
    J.map Prod.snd=P ∧ J.map (fun z=>(z.1,G z.2))=Q.map (fun z=>(z.1,H z.2)) := by
  intro C J
  let η : Kernel (R×X) Z := κ.comap (H∘Prod.snd) (hH.comp measurable_snd)
  let I (z : (R×X)×Z) := (z.1.1,z.2)
  have hI : Measurable I := measurable_fst.fst.prodMk measurable_snd
  have hκpair : P.map G ⊗ₘ κ=P.map (fun z=>(G z,z)) :=
    (given_sigmaFinite_pair hG measurable_id hκ).symm
  have hS : ∀ᵐ z∂P.map G,∀ᵐ w∂κ z,G w=z := by
    let S : Set (Y×Z) := {z|G z.2=z.1}
    have hSm : MeasurableSet S := measurableSet_eq_fun (hG.comp measurable_snd) measurable_fst
    apply (Measure.ae_compProd_iff hSm).1
    rw [hκpair]
    exact (ae_map_iff (hG.prodMk measurable_id).aemeasurable hSm).2 (ae_of_all _ fun _=>rfl)
  have hM : ∀ᵐ z∂C,G z.2=H z.1.2 := by
    apply Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun (hG.comp measurable_snd) (hH.comp measurable_fst.snd))
    have hAE := ae_of_ae_map (hH.comp measurable_snd).aemeasurable (hLaw.symm ▸ hS)
    filter_upwards [hAE] with z hz
    exact hz
  constructor
  · change (C.map I).map Prod.snd=P
    rw [Measure.map_map measurable_snd hI]
    change C.map Prod.snd=P
    ext B hB
    rw [Measure.map_apply measurable_snd hB,Measure.compProd_apply (measurable_snd hB)]
    have he (z : R×X) : η z (Prod.mk z ⁻¹' (Prod.snd ⁻¹' B))=κ (H z.2) B := by rw [Kernel.comap_apply];rfl
    simp_rw [he]
    change (∫⁻ z,κ ((H∘Prod.snd) z) B∂Q)=P B
    rw [←lintegral_map (κ.measurable_coe hB) (hH.comp (measurable_snd : Measurable (Prod.snd : R×X→X))),hLaw]
    have hh := congrArg (fun ν : Measure (Y×Z)=>ν (Prod.snd ⁻¹' B)) hκpair
    have hm : Measurable (fun z : Z=>(G z,z)) := hG.prodMk measurable_id
    rw [Measure.compProd_apply (measurable_snd hB),Measure.map_apply hm (measurable_snd hB)] at hh
    exact hh
  · change (C.map I).map _=_
    have hG' : Measurable (fun z : R×Z=>(z.1,G z.2)) := measurable_fst.prodMk (hG.comp measurable_snd)
    rw [Measure.map_map hG' hI]
    have he : (fun z : (R×X)×Z=>(z.1.1,G z.2))=ᵐ[C] fun z=>(z.1.1,H z.1.2) := hM.mono fun z hz=>Prod.ext rfl hz
    change C.map (fun z=>(z.1.1,G z.2))=_
    rw [Measure.map_congr he]
    change C.map ((fun z : R×X=>(z.1,H z.2)) ∘ Prod.fst)=_
    have hH' : Measurable (fun z : R×X=>(z.1,H z.2)) := measurable_fst.prodMk (hH.comp measurable_snd)
    rw [←Measure.map_map hH' measurable_fst]
    rw [show C.map Prod.fst=Q from Measure.fst_compProd Q η]

end IGBlueprint.Lib.N22_1

/- Trial section ResampleRecovery -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- A field law whose exterior given the retained field is unchanged
by the marked history is recovered exactly by resampling that
exterior. This accommodates any sigma-finite marked history law. -/
theorem resample_recovers_joint {R X Y : Type} [MeasurableSpace R] [MeasurableSpace X]
    [MeasurableSpace Y] {J : Measure (R×X)} [SigmaFinite J]
    {H : X→Y} (hH : Measurable H)
    [SigmaFinite (J.map Prod.fst)]
    (K : Kernel R X) [IsMarkovKernel K] (hK : Given J Prod.fst Prod.snd K)
    (L : Kernel Y X) [IsMarkovKernel L]
    (hL : ∀ᵐ r∂J.map Prod.fst,Given (K r) H id L) :
    (J ⊗ₘ L.comap (H∘Prod.snd) (hH.comp measurable_snd)).map
      (fun z : (R×X)×X=>(z.1.1,z.2))=J := by
  let M := K.map H
  haveI : IsMarkovKernel M := Kernel.IsMarkovKernel.map _ hH
  have hPair := given_sigmaFinite_pair measurable_fst measurable_snd hK
  have hObs : J.map (fun z=>(z.1,H z.2))=J.map Prod.fst ⊗ₘ M := by
    have hGiven : Given J Prod.fst (H∘Prod.snd) M :=
      N20_0.given_kernel_congr (N29_2.given_comp_output hK hH)
        (ae_of_all _ fun r=>(Kernel.map_apply K hH r).symm)
    exact given_sigmaFinite_pair measurable_fst (hH.comp measurable_snd) hGiven
  rw [resample_kernel_pair measurable_fst (hH.comp measurable_snd) L hObs,
    show J=(J.map Prod.fst) ⊗ₘ K by simpa using hPair]
  apply Measure.compProd_congr
  filter_upwards [hL] with r hr
  ext B hB
  rw [Kernel.comp_apply]
  have he := hr.2.2.2.2 univ B MeasurableSet.univ hB
  simp only [mem_univ,true_and,id_eq,preimage_univ,Measure.restrict_univ] at he
  rw [show M r=(K r).map H from Kernel.map_apply _ hH _,Measure.bind_apply hB L.measurable.aemeasurable,
    lintegral_map (L.measurable_coe hB) hH]
  exact he.symm

end IGBlueprint.Lib.N22_1
