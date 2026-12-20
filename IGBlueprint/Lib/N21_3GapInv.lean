import IGBlueprint.Lib.N21_3GapOccupation
import IGBlueprint.Lib.N21_3SqrtBound
import IGBlueprint.Lib.N21_3SqrtRegSize
import IGBlueprint.Lib.N21_1PairReciprocalLimit

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib Semimart

theorem measurable_chartActive {p : Seed} {S : Set (PlanePair p)} (hS : MeasurableSet S)
    {τ : PlanePair p → ℝ≥0} (hτ : Measurable τ) :
    MeasurableSet {z : ℝ × PlanePair p| chartActive S τ z.1 z.2} := by
  exact (measurable_snd hS).inter ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst (NNReal.continuous_coe.measurable.comp (hτ.comp measurable_snd))))

/-- On an entire surviving localization the inverse square root of the
cosine gap is integrable. The square-root generator supplies a uniform
first-moment bound on its regularized reciprocal. -/
theorem ae_gap_sqrt_inv_integrable {p : Seed} (hp : p.good) (hu : uu p≠0)
    {J : Measure (PlanePair p)} [IsProbabilityMeasure J] {S : Set (PlanePair p)} (hS : MeasurableSet S)
    {τ : PlanePair p → ℝ≥0} (hτm : Measurable τ) {T : ℝ≥0} (hτT : ∀ x,τ x≤T)
    {L : ℝ → PlanePair p → ℝ} (hSa : ∀ x∈S,x.1.admissible)
    {M : Fin 2 → ℝ≥0 → PlanePair p → ℝ} {K : ℝ}
    (hData : ItoData J (recFiltNN J p.ρ) (fun t x i=>gapTransform p i (slopeProcess S τ L t x)) M
      (fun i u x=>if chartActive S τ u x then gapDriftVec p x.1 u i else 0)
      (fun i j u x=>if chartActive S τ u x then gapNoiseVec p x.1 u i*gapNoiseVec p x.1 u j else 0) K) :
    ∀ᵐ x∂J,x∈S→τ x=T→IntervalIntegrable (fun u : ℝ=>(Real.sqrt (1-Real.cos (x.1.X u)))⁻¹) volume 0 T := by
  let c := cc p
  let d := cc p+uu p
  let A := d/c+1/(2*c^2)+|p.b|/c
  have hc : 0<c := cc_pos p hp.1
  have hd : 0<d := dd_pos p hp
  have hA : 0≤A := by unfold A;positivity
  let X (t : ℝ≥0) (x : PlanePair p) (i : Fin 2) := gapTransform p i (slopeProcess S τ L t x)
  let b (i : Fin 2) (u : ℝ) (x : PlanePair p) := if chartActive S τ u x then gapDriftVec p x.1 u i else 0
  let a (i j : Fin 2) (u : ℝ) (x : PlanePair p) := if chartActive S τ u x then gapNoiseVec p x.1 u i*gapNoiseVec p x.1 u j else 0
  have hD : ItoData J (recFiltNN J p.ρ) X M b a K := hData
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hε (n : ℕ) : 0<ε n := by unfold ε;positivity
  have hε1 (n : ℕ) : ε n≤1 := by unfold ε;apply (div_le_iff₀ (by positivity)).2;norm_num
  have hεmono : Antitone ε := by intro n m hnm;unfold ε;apply div_le_div_of_nonneg_left zero_le_one (by positivity);gcongr
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let r (n : ℕ) (u : ℝ) (x : PlanePair p) := if chartActive S τ u x then (Real.sqrt (max 0 (X u.toNNReal x 1)+ε n))⁻¹ else 0
  have hYmeas : Measurable (Function.uncurry (fun (u : ℝ) (x : PlanePair p)=>X u.toNNReal x 1)) :=
    measurable_uncurry_of_continuous_of_measurable (fun x=>(continuous_apply 1).comp ((hD.continuous_X x).comp continuous_real_toNNReal))
      (fun u=>(measurable_pi_apply 1).comp (hD.measurable_X u.toNNReal))
  have hrm (n : ℕ) : Measurable (Function.uncurry (r n)) := by
    exact Measurable.ite (measurable_chartActive hS hτm)
      (((measurable_const.max hYmeas).add_const (ε n)).sqrt.inv) measurable_const
  have hrnon (n : ℕ) (u : ℝ) (x : PlanePair p) : 0≤r n u x := by unfold r;split_ifs <;> positivity
  have hrb (n : ℕ) (u : ℝ) (x : PlanePair p) : |r n u x|≤(Real.sqrt (ε n))⁻¹ := by
    rw [abs_of_nonneg (hrnon n u x)]
    by_cases hx:chartActive S τ u x
    · simp only [r,hx,if_true]
      apply (inv_le_inv₀ (Real.sqrt_pos.2 (by have := hε n;positivity)) (Real.sqrt_pos.2 (hε n))).2
      apply Real.sqrt_le_sqrt
      linarith [le_max_left 0 (X u.toNNReal x 1)]
    · simp [r,hx,Real.sqrt_nonneg]
  have hri (n : ℕ) (x : PlanePair p) : IntervalIntegrable (fun u=>r n u x) volume 0 T :=
    intervalIntegrable_of_bdd ((hrm n).comp (measurable_id.prodMk measurable_const)) (fun u=>hrb n u x) 0 T
  let Z (n : ℕ) (x : PlanePair p) := ∫ u in (0:ℝ)..T,r n u x
  have hZm (n : ℕ) : Measurable (Z n) := by
    change Measurable (fun x=>∫ u in (0:ℝ)..T,r n u x)
    have he : (fun x=>∫ u in (0:ℝ)..T,r n u x)=(fun x=>∫ u in Ioc 0 (T:ℝ),r n u x ∂volume) := funext fun x=>intervalIntegral.integral_of_le (μ:=volume) T.2
    rw [he]
    exact ((hrm n).stronglyMeasurable.integral_prod_left' (μ:=volume.restrict (Ioc 0 (T:ℝ)))).measurable
  have hZi (n : ℕ) : Integrable (Z n) J := Integrable.of_bound (hZm n).aestronglyMeasurable ((Real.sqrt (ε n))⁻¹*T)
    (ae_of_all _ fun x=>by simpa [Z,Real.norm_eq_abs] using abs_integral_le_of_bdd (fun u=>hrb n u x) (p:=(0:ℝ)) (q:=(T:ℝ)))
  have hZn (n : ℕ) : 0≤ᵐ[J] Z n := ae_of_all _ fun x=>intervalIntegral.integral_nonneg T.2 fun u _=>hrnon n u x
  have hZmon : ∀ᵐ x∂J,Monotone fun n=>Z n x := ae_of_all _ fun x n m hnm=>
    intervalIntegral.integral_mono_on T.2 (hri n x) (hri m x) fun u _=>by
      by_cases hx:chartActive S τ u x
      · simp only [r,hx,if_true]
        apply (inv_le_inv₀ (Real.sqrt_pos.2 (by have := hε n;positivity)) (Real.sqrt_pos.2 (by have := hε m;positivity))).2
        exact Real.sqrt_le_sqrt (add_le_add_right (hεmono hnm) _)
      · simp [r,hx]
  have hX (t : ℝ≥0) (x : PlanePair p) : ‖X t x‖≤K+K*T := by
    have he : X t x=X (min t (τ x)) x := by funext i;unfold X;congr 1;funext j;simp [slopeProcess,min_assoc]
    rw [he]
    exact hD.norm_X_le_of_le ((min_le_right _ _).trans (hτT x)) x
  have hvan (u : ℝ) (x : PlanePair p) (hu : (T:ℝ)<u) : ¬chartActive S τ u x := fun hx=>(not_le.2 hu) (hx.2.2.trans (NNReal.coe_le_coe.2 (hτT x)))
  have hpsd (u : ℝ) (x : PlanePair p) (v : Fin 2→ℝ) : 0≤∑ i,∑ j,a i j u x*(v i*v j) := by
    by_cases hx:chartActive S τ u x
    · simpa [a,hx] using rank_one_psd (gapNoiseVec p x.1 u) v
    · simp [a,hx]
  have hZbound (n : ℕ) : (∫ x,Z n x∂J)≤(2+A*T)/(d/c) := by
    let g := sqrtReg (ε n) (hε n)
    let F : (Fin 2→ℝ) → ℝ := fun y=>g (y 1)
    have hg := contDiff_sqrtReg (ε n) (hε n)
    have hF : ContDiff ℝ 3 F := hg.comp (contDiff_apply ℝ ℝ 1)
    let G (u : ℝ) (x : PlanePair p) := itoGen F (X u.toNNReal x) (fun i=>b i u x) (fun i j=>a i j u x)
    obtain ⟨K',hComp⟩ := ItoData_comp_smooth_bdd (T:=T) hD (fun i u x hu=>by simp [b,hvan u x hu])
      (fun i j u x hu=>by simp [a,hvan u x hu]) hpsd (R:=K+K*T) (by have := hD.K_nonneg;positivity) hX (κ:=Fin 1) (f:=fun _=>F) (fun _=>hF)
    have hGi (x : PlanePair p) : IntervalIntegrable (fun u=>G u x) volume 0 T :=
      intervalIntegrable_of_bdd (hComp.b_meas 0 x) (fun u=>hComp.b_bdd 0 u x) 0 T
    have hGm : Measurable (fun x=>∫ u in (0:ℝ)..T,G u x) := hD.measurable_genInt hF (bot_le : (0:ℝ≥0)≤T)
    have hGint : Integrable (fun x=>∫ u in (0:ℝ)..T,G u x) J := Integrable.of_bound hGm.aestronglyMeasurable (K'*T)
      (ae_of_all _ fun x=>by simpa [Real.norm_eq_abs] using abs_integral_le_of_bdd (fun u=>hComp.b_bdd 0 u x) (p:=(0:ℝ)) (q:=(T:ℝ)))
    have hFlo (y : Fin 2→ℝ) : 0≤F y ∧ F y≤2 := sqrtReg_size (hε n) (hε1 n) (y 1)
    have hFi (t : ℝ≥0) : Integrable (fun x=>F (X t x)) J := Integrable.of_bound (hF.continuous.measurable.comp (hD.measurable_X t)).aestronglyMeasurable 2
      (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (hFlo _).1];exact (hFlo _).2)
    have hKey := hD.integral_mul_ito_eq_zero_smooth hF (bot_le : (0:ℝ≥0)≤T) (ξ:=fun _=>(1:ℝ)) stronglyMeasurable_const (by simp)
    have hKey' : ∫ x,F (X T x)-F (X 0 x)-(∫ u in (0:ℝ)..T,G u x)∂J=0 := by simpa [G] using hKey
    have hFi' : Integrable (fun x=>F (X T x)-F (X 0 x)) J := (hFi T).sub (hFi 0)
    rw [integral_sub hFi' hGint,sub_eq_zero] at hKey' 
    have hGup : (∫ x,(∫ u in (0:ℝ)..T,G u x)∂J)≤2 := by
      rw [← hKey']
      have h := integral_mono hFi' (integrable_const (2:ℝ)) (fun x=>by linarith [(hFlo (X T x)).2,(hFlo (X 0 x)).1])
      simpa using h
    have hLower (u : ℝ) (x : PlanePair p) : d/c*r n u x-A≤G u x := by
      by_cases hx:chartActive S τ u x
      · have hval : X u.toNNReal x 1=1-Real.cos (x.1.X u) := gap_value_active (L:=L) hp hu u x hx
        have hy : 1-Real.cos (x.1.X u)∈Icc 0 2 := ⟨sub_nonneg.2 (Real.cos_le_one _),by linarith [Real.neg_one_le_cos (x.1.X u)]⟩
        have hder := sqrtReg_eval_derivs (ε n) (hε n) hy
        have he := sqrt_gap_generator_lower hc hd p.b (x.1.X u) (ε n) (hε n)
        have hG : G u x=1/(2*Real.sqrt (1-Real.cos (x.1.X u)+ε n))*gapDrift p x.1 u-
            (gapNoise p x.1 u)^2/(8*(Real.sqrt (1-Real.cos (x.1.X u)+ε n))^3) := by
          unfold G F
          have hgd : ContDiff ℝ 2 (deriv g) := hg.deriv'
          rw [itoGen_coord (hg.differentiable (by norm_num)) (hgd.differentiable (by norm_num))]
          simp [b,a,hx,gapDriftVec,gapNoiseVec,hval,g,hder.2.1,hder.2.2]
          ring
        rw [hG]
        simpa only [r,hx,if_pos,hval,max_eq_right hy.1,A,gapDrift,gapNoise,c,d,div_eq_mul_inv] using he
      · simp [G,itoGen,b,a,r,hx,hA]
        have hzero : (fderiv ℝ F (X u.toNNReal x)) (fun _=>0)=0 := map_zero _
        linarith
    have hLowInt (x : PlanePair p) : d/c*Z n x-A*T≤∫ u in (0:ℝ)..T,G u x := by
      have hi : IntervalIntegrable (fun u=>d/c*r n u x) volume 0 T := (hri n x).const_mul _
      have hj : IntervalIntegrable (fun _ : ℝ=>A) volume 0 T := intervalIntegrable_const
      have h := intervalIntegral.integral_mono_on T.2 (hi.sub hj) (hGi x) (fun u _=>hLower u x)
      have he : (∫ u in (0:ℝ)..T,d/c*r n u x-A)=d/c*Z n x-A*T := by
        rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const_mul]
        simp [Z,mul_comm]
      exact he ▸ h
    have hi : Integrable (fun x=>d/c*Z n x) J := (hZi n).const_mul _
    have hj : Integrable (fun _ : PlanePair p=>A*T) J := integrable_const _
    have hLow := integral_mono (hi.sub hj) hGint hLowInt
    have he : (∫ x,d/c*Z n x-A*T∂J)=d/c*(∫ x,Z n x∂J)-A*T := by
      rw [integral_sub hi hj,integral_const_mul]
      simp
    change (∫ x,d/c*Z n x-A*T∂J)≤_ at hLow
    rw [he] at hLow
    apply (le_div_iff₀ (div_pos hd hc)).2
    linarith
  have hbounded := N21_1Pair.ae_bounded_of_monotone_expectation hZi hZn hZmon hZbound
  have hocc := ae_gap_zero_occupation (T:=T) hp hu hData
  filter_upwards [hbounded,hocc] with x hxB hxO hxS hxτ
  obtain ⟨D,hD⟩ := hxB
  let μ := volume.restrict (Ioc 0 (T:ℝ))
  let f (u : ℝ) := (Real.sqrt (1-Real.cos (x.1.X u)))⁻¹
  have hfm : Measurable f := (Real.continuous_sqrt.comp (continuous_const.sub (Real.continuous_cos.comp (continuous_X_of_admissible (hSa x hxS))))).measurable.inv
  have hlim : ∀ᵐ u∂μ,Tendsto (fun n=>ENNReal.ofReal (r n u x)) atTop (𝓝 (ENNReal.ofReal (f u))) := by
    have hO := hxO hxS hxτ
    rw [← restrict_Ioc_eq_restrict_Icc] at hO
    filter_upwards [hO,ae_restrict_mem measurableSet_Ioc] with u hne huu
    have hact : chartActive S τ u x := ⟨hxS,huu.1.le,by simpa [hxτ] using huu.2⟩
    have hval : X u.toNNReal x 1=1-Real.cos (x.1.X u) := gap_value_active (L:=L) hp hu u x hact
    have hpos : 0<1-Real.cos (x.1.X u) := sub_pos.2 (lt_of_le_of_ne (Real.cos_le_one _) hne)
    simp only [r,hact,if_true,hval,max_eq_right hpos.le]
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    have hs : Tendsto (fun n=>Real.sqrt (1-Real.cos (x.1.X u)+ε n)) atTop (𝓝 (Real.sqrt (1-Real.cos (x.1.X u)))) := by
      have hh : Tendsto (fun n=>1-Real.cos (x.1.X u)+ε n) atTop (𝓝 (1-Real.cos (x.1.X u)+0)) := tendsto_const_nhds.add hεlim
      have h' := Real.continuous_sqrt.continuousAt.tendsto.comp hh
      rw [add_zero] at h'
      exact h'.congr (fun _=>rfl)
    exact hs.inv₀ (Real.sqrt_pos.2 hpos).ne' 
  have hbound : (∫⁻ u,ENNReal.ofReal (f u)∂μ)≤ENNReal.ofReal D := by
    have he : ∀ᵐ u∂μ, liminf (fun n=>ENNReal.ofReal (r n u x)) atTop=ENNReal.ofReal (f u) := hlim.mono fun u hu=>hu.liminf_eq
    rw [← lintegral_congr_ae he]
    refine (lintegral_liminf_le' (fun n=>((hrm n).comp (measurable_id.prodMk measurable_const)).aemeasurable.ennreal_ofReal)).trans ?_
    apply Filter.liminf_le_of_frequently_le
    apply Eventually.frequently
    apply Eventually.of_forall
    intro n
    have hi := (hri n x).1
    have hh := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun u=>hrnon n u x)
    change (∫⁻ u,ENNReal.ofReal (r n u x)∂(volume.restrict (Ioc 0 (T:ℝ))))≤ENNReal.ofReal D
    have hZeq : Z n x=(∫ u in Ioc 0 (T:ℝ),r n u x ∂volume) := intervalIntegral.integral_of_le (μ:=volume) T.2
    rw [← hh,← hZeq]
    exact ENNReal.ofReal_le_ofReal (hD n)
    exact ⟨0,Eventually.of_forall fun _=>bot_le⟩
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.2).2 ((lintegral_ofReal_ne_top_iff_integrable hfm.aestronglyMeasurable (ae_of_all _ fun _=>by unfold f;positivity)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound))

end IGBlueprint.Lib.N21_3
