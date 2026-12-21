import IGBlueprint.Lib.N22_1RelativeSlope
import IGBlueprint.Lib.N21_3EndpointEquation

set_option autoImplicit false
noncomputable section
open Set Complex Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib Semimart N21_3

theorem measurable_relativeActive {Ω : Type} [MeasurableSpace Ω] {S : Set Ω} (hS : MeasurableSet S)
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    MeasurableSet {z : ℝ × Ω| relativeActive S τ z.1 z.2} := by
  exact (measurable_snd hS).inter ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst (NNReal.continuous_coe.measurable.comp (hτ.comp measurable_snd))))

theorem relative_gap_zero_occupation {p : Seed} (hp : p.good) (hu : uu p≠0) {Ω : Type} [MeasurableSpace Ω] {J : Measure Ω} [IsProbabilityMeasure J]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} (e : Ω → PlaneRay) (s : ℝ)
    {S : Set (Ω)} {τ : Ω → ℝ≥0} {T : ℝ≥0} {Z₀ : ℝ≥0 → Ω → Fin 2 → ℝ}
    (hval₀ : ∀ u x,relativeActive S τ u x→Z₀ u.toNNReal x 1=1-Real.cos ((e x).X (s+u)))
    {M : Fin 2 → ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hData : ItoData J ℱ Z₀ M
      (fun i u x=>if relativeActive S τ u x then gapDriftVec p (e x) (s+u) i else 0)
      (fun i j u x=>if relativeActive S τ u x then gapNoiseVec p (e x) (s+u) i*gapNoiseVec p (e x) (s+u) j else 0) K) :
    ∀ᵐ x∂J,x∈S→τ x=T→∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)),Real.cos ((e x).X (s+u))≠1 := by
  let c := cc p
  let d := cc p+uu p
  let β := 2*d/c+1/(2*c^2)
  have hc : 0<c := cc_pos p hp.1
  have hd : 0<d := dd_pos p hp
  have hβ : 0<β := Y_drift_at_zero hc hd
  let X (t : ℝ≥0) (x : Ω) (i : Fin 2) := Z₀ t x i
  let b (i : Fin 2) (u : ℝ) (x : Ω) := if relativeActive S τ u x then gapDriftVec p (e x) (s+u) i else 0
  let a (i j : Fin 2) (u : ℝ) (x : Ω) := if relativeActive S τ u x then gapNoiseVec p (e x) (s+u) i*gapNoiseVec p (e x) (s+u) j else 0
  have hD : ItoData J ℱ X M b a K := hData
  have ha (u : ℝ) (_ : u∈Icc 0 (T:ℝ)) (x : Ω) : a 1 1 u x≤(2/c^2)*|X u.toNNReal x 1| := by
    by_cases hx:relativeActive S τ u x
    · simp only [a,hx,if_true,gapNoiseVec,Matrix.cons_val_one,Matrix.cons_val_zero]
      change gapNoise p (e x) (s+u)*gapNoise p (e x) (s+u)≤2/c^2*|Z₀ u.toNNReal x 1|
      rw [hval₀ u x hx]
      have hY : 0≤1-Real.cos ((e x).X (s+u)) := sub_nonneg.2 (Real.cos_le_one _)
      rw [abs_of_nonneg hY,gapNoise]
      have he := Y_bracket ((e x).X (s+u))
      change (-Real.sin ((e x).X (s+u))/c)*(-Real.sin ((e x).X (s+u))/c)≤_
      have hs : Real.sin ((e x).X (s+u))^2≤2*(1-Real.cos ((e x).X (s+u))) := by
        nlinarith [he,sq_nonneg (1-Real.cos ((e x).X (s+u)))]
      calc (-Real.sin ((e x).X (s+u))/c)*(-Real.sin ((e x).X (s+u))/c)=Real.sin ((e x).X (s+u))^2/c^2 := by ring
        _ ≤ (2*(1-Real.cos ((e x).X (s+u))))/c^2 := div_le_div_of_nonneg_right hs (sq_nonneg _)
        _ = _ := by ring
    · simp [a,hx];positivity
  have hb (u : ℝ) (_ : u∈Icc 0 (T:ℝ)) (x : Ω) (h0 : X u.toNNReal x 1=0) : 0≤b 1 u x := by
    by_cases hx:relativeActive S τ u x
    · have h' := hval₀ u x hx
      change Z₀ u.toNNReal x 1=0 at h0
      rw [h0] at h'
      have hcos : Real.cos ((e x).X (s+u))=1 := by linarith
      simpa [b,hx,gapDriftVec,gapDrift_at_collision (e x) (s+u) hcos,β,c,d] using hβ.le
    · simp [b,hx]
  have hocc := hD.ae_occ_eq_zero (i:=1) (C:=2/c^2) (t:=T) ha hb
  filter_upwards [hocc] with x hocc hx ht
  let f (u : ℝ) := if X u.toNNReal x 1=0 then b 1 u x else 0
  have hfm : Measurable f := by
    exact Measurable.ite (measurableSet_eq_fun ((continuous_apply 1).comp ((hD.continuous_X x).comp continuous_real_toNNReal)).measurable measurable_const) (hD.b_meas 1 x) measurable_const
  have hfb (u : ℝ) : |f u|≤K := by unfold f; split_ifs; exact hD.b_bdd 1 u x; simpa using hD.K_nonneg
  have hfi := intervalIntegrable_of_bdd hfm hfb 0 (T:ℝ)
  have hfi' : Integrable f (volume.restrict (Icc 0 (T:ℝ))) := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact hfi.1
  have hzero : ∫ u,f u∂(volume.restrict (Icc 0 (T:ℝ)))=0 := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact (intervalIntegral.integral_of_le (f:=f) (μ:=volume) T.2).symm.trans hocc
  have hnn : ∀ᵐ u∂volume.restrict (Icc 0 (T:ℝ)),0≤f u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    unfold f
    split_ifs with hg
    · exact hb u hu x hg
    · exact le_rfl
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hfi').1 hzero,ae_restrict_mem measurableSet_Icc] with u hf hu
  intro hc'
  have hact : relativeActive S τ u x := ⟨hx,by simpa [ht] using hu⟩
  have hval := hval₀ u x hact
  rw [hc',sub_self] at hval
  have hf' : f u=β := by
    simp [f,X,hval,b,hact,gapDriftVec,gapDrift_at_collision (e x) (s+u) hc',β,c,d]
  exact hβ.ne' (hf'.symm.trans hf)

theorem relative_gap_sqrt_inv_integrable {p : Seed} (hp : p.good) (hu : uu p≠0)
    {Ω : Type} [MeasurableSpace Ω] {J : Measure Ω} [IsProbabilityMeasure J]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} (e : Ω → PlaneRay) (s : ℝ) {S : Set (Ω)} (hS : MeasurableSet S)
    {τ : Ω → ℝ≥0} (hτm : Measurable τ) {T : ℝ≥0} (hτT : ∀ x,τ x≤T)
    {Z₀ : ℝ≥0 → Ω → Fin 2 → ℝ}
    (hval₀ : ∀ u x,relativeActive S τ u x→Z₀ u.toNNReal x 1=1-Real.cos ((e x).X (s+u))) (hfreeze : ∀ t x,Z₀ t x=Z₀ (min t (τ x)) x)
    (hcont : ∀ x∈S,Continuous fun u : ℝ => (e x).X (s+u))
    {M : Fin 2 → ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hData : ItoData J ℱ Z₀ M
      (fun i u x=>if relativeActive S τ u x then gapDriftVec p (e x) (s+u) i else 0)
      (fun i j u x=>if relativeActive S τ u x then gapNoiseVec p (e x) (s+u) i*gapNoiseVec p (e x) (s+u) j else 0) K) :
    ∀ᵐ x∂J,x∈S→τ x=T→IntervalIntegrable (fun u : ℝ=>(Real.sqrt (1-Real.cos ((e x).X (s+u))))⁻¹) volume 0 T := by
  let c := cc p
  let d := cc p+uu p
  let A := d/c+1/(2*c^2)+|p.b|/c
  have hc : 0<c := cc_pos p hp.1
  have hd : 0<d := dd_pos p hp
  have hA : 0≤A := by unfold A;positivity
  let X (t : ℝ≥0) (x : Ω) (i : Fin 2) := Z₀ t x i
  let b (i : Fin 2) (u : ℝ) (x : Ω) := if relativeActive S τ u x then gapDriftVec p (e x) (s+u) i else 0
  let a (i j : Fin 2) (u : ℝ) (x : Ω) := if relativeActive S τ u x then gapNoiseVec p (e x) (s+u) i*gapNoiseVec p (e x) (s+u) j else 0
  have hD : ItoData J ℱ X M b a K := hData
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hε (n : ℕ) : 0<ε n := by unfold ε;positivity
  have hε1 (n : ℕ) : ε n≤1 := by unfold ε;apply (div_le_iff₀ (by positivity)).2;norm_num
  have hεmono : Antitone ε := by intro n m hnm;unfold ε;apply div_le_div_of_nonneg_left zero_le_one (by positivity);gcongr
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let r (n : ℕ) (u : ℝ) (x : Ω) := if relativeActive S τ u x then (Real.sqrt (max 0 (X u.toNNReal x 1)+ε n))⁻¹ else 0
  have hYmeas : Measurable (Function.uncurry (fun (u : ℝ) (x : Ω)=>X u.toNNReal x 1)) :=
    measurable_uncurry_of_continuous_of_measurable (fun x=>(continuous_apply 1).comp ((hD.continuous_X x).comp continuous_real_toNNReal))
      (fun u=>(measurable_pi_apply 1).comp (hD.measurable_X u.toNNReal))
  have hrm (n : ℕ) : Measurable (Function.uncurry (r n)) := by
    exact Measurable.ite (measurable_relativeActive hS hτm)
      (((measurable_const.max hYmeas).add_const (ε n)).sqrt.inv) measurable_const
  have hrnon (n : ℕ) (u : ℝ) (x : Ω) : 0≤r n u x := by unfold r;split_ifs <;> positivity
  have hrb (n : ℕ) (u : ℝ) (x : Ω) : |r n u x|≤(Real.sqrt (ε n))⁻¹ := by
    rw [abs_of_nonneg (hrnon n u x)]
    by_cases hx:relativeActive S τ u x
    · simp only [r,hx,if_true]
      apply (inv_le_inv₀ (Real.sqrt_pos.2 (by have := hε n;positivity)) (Real.sqrt_pos.2 (hε n))).2
      apply Real.sqrt_le_sqrt
      linarith [le_max_left 0 (X u.toNNReal x 1)]
    · simp [r,hx,Real.sqrt_nonneg]
  have hri (n : ℕ) (x : Ω) : IntervalIntegrable (fun u=>r n u x) volume 0 T :=
    intervalIntegrable_of_bdd ((hrm n).comp (measurable_id.prodMk measurable_const)) (fun u=>hrb n u x) 0 T
  let Z (n : ℕ) (x : Ω) := ∫ u in (0:ℝ)..T,r n u x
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
      by_cases hx:relativeActive S τ u x
      · simp only [r,hx,if_true]
        apply (inv_le_inv₀ (Real.sqrt_pos.2 (by have := hε n;positivity)) (Real.sqrt_pos.2 (by have := hε m;positivity))).2
        exact Real.sqrt_le_sqrt (add_le_add_right (hεmono hnm) _)
      · simp [r,hx]
  have hX (t : ℝ≥0) (x : Ω) : ‖X t x‖≤K+K*T := by
    have he : X t x=X (min t (τ x)) x := hfreeze t x
    rw [he]
    exact hD.norm_X_le_of_le ((min_le_right _ _).trans (hτT x)) x
  have hvan (u : ℝ) (x : Ω) (hu : (T:ℝ)<u) : ¬relativeActive S τ u x := fun hx=>(not_le.2 hu) (hx.2.2.trans (NNReal.coe_le_coe.2 (hτT x)))
  have hpsd (u : ℝ) (x : Ω) (v : Fin 2→ℝ) : 0≤∑ i,∑ j,a i j u x*(v i*v j) := by
    by_cases hx:relativeActive S τ u x
    · simpa [a,hx] using rank_one_psd (gapNoiseVec p (e x) (s+u)) v
    · simp [a,hx]
  have hZbound (n : ℕ) : (∫ x,Z n x∂J)≤(2+A*T)/(d/c) := by
    let g := sqrtReg (ε n) (hε n)
    let F : (Fin 2→ℝ) → ℝ := fun y=>g (y 1)
    have hg := contDiff_sqrtReg (ε n) (hε n)
    have hF : ContDiff ℝ 3 F := hg.comp (contDiff_apply ℝ ℝ 1)
    let G (u : ℝ) (x : Ω) := itoGen F (X u.toNNReal x) (fun i=>b i u x) (fun i j=>a i j u x)
    obtain ⟨K',hComp⟩ := ItoData_comp_smooth_bdd (T:=T) hD (fun i u x hu=>by simp [b,hvan u x hu])
      (fun i j u x hu=>by simp [a,hvan u x hu]) hpsd (R:=K+K*T) (by have := hD.K_nonneg;positivity) hX (κ:=Fin 1) (f:=fun _=>F) (fun _=>hF)
    have hGi (x : Ω) : IntervalIntegrable (fun u=>G u x) volume 0 T :=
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
    have hLower (u : ℝ) (x : Ω) : d/c*r n u x-A≤G u x := by
      by_cases hx:relativeActive S τ u x
      · have hval : X u.toNNReal x 1=1-Real.cos ((e x).X (s+u)) := hval₀ u x hx
        have hy : 1-Real.cos ((e x).X (s+u))∈Icc 0 2 := ⟨sub_nonneg.2 (Real.cos_le_one _),by linarith [Real.neg_one_le_cos ((e x).X (s+u))]⟩
        have hder := sqrtReg_eval_derivs (ε n) (hε n) hy
        have he := sqrt_gap_generator_lower hc hd p.b ((e x).X (s+u)) (ε n) (hε n)
        have hG : G u x=1/(2*Real.sqrt (1-Real.cos ((e x).X (s+u))+ε n))*gapDrift p (e x) (s+u)-
            (gapNoise p (e x) (s+u))^2/(8*(Real.sqrt (1-Real.cos ((e x).X (s+u))+ε n))^3) := by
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
    have hLowInt (x : Ω) : d/c*Z n x-A*T≤∫ u in (0:ℝ)..T,G u x := by
      have hi : IntervalIntegrable (fun u=>d/c*r n u x) volume 0 T := (hri n x).const_mul _
      have hj : IntervalIntegrable (fun _ : ℝ=>A) volume 0 T := intervalIntegrable_const
      have h := intervalIntegral.integral_mono_on T.2 (hi.sub hj) (hGi x) (fun u _=>hLower u x)
      have he : (∫ u in (0:ℝ)..T,d/c*r n u x-A)=d/c*Z n x-A*T := by
        rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const_mul]
        simp [Z,mul_comm]
      exact he ▸ h
    have hi : Integrable (fun x=>d/c*Z n x) J := (hZi n).const_mul _
    have hj : Integrable (fun _ : Ω=>A*T) J := integrable_const _
    have hLow := integral_mono (hi.sub hj) hGint hLowInt
    have he : (∫ x,d/c*Z n x-A*T∂J)=d/c*(∫ x,Z n x∂J)-A*T := by
      rw [integral_sub hi hj,integral_const_mul]
      simp
    change (∫ x,d/c*Z n x-A*T∂J)≤_ at hLow
    rw [he] at hLow
    apply (le_div_iff₀ (div_pos hd hc)).2
    linarith
  have hbounded := N21_1Pair.ae_bounded_of_monotone_expectation hZi hZn hZmon hZbound
  have hocc := relative_gap_zero_occupation (T:=T) hp hu e s hval₀ hData
  filter_upwards [hbounded,hocc] with x hxB hxO hxS hxτ
  obtain ⟨D,hD⟩ := hxB
  let μ := volume.restrict (Ioc 0 (T:ℝ))
  let f (u : ℝ) := (Real.sqrt (1-Real.cos ((e x).X (s+u))))⁻¹
  have hfm : Measurable f := (Real.continuous_sqrt.comp (continuous_const.sub (Real.continuous_cos.comp (hcont x hxS)))).measurable.inv
  have hlim : ∀ᵐ u∂μ,Tendsto (fun n=>ENNReal.ofReal (r n u x)) atTop (𝓝 (ENNReal.ofReal (f u))) := by
    have hO := hxO hxS hxτ
    rw [← restrict_Ioc_eq_restrict_Icc] at hO
    filter_upwards [hO,ae_restrict_mem measurableSet_Ioc] with u hne huu
    have hact : relativeActive S τ u x := ⟨hxS,huu.1.le,by simpa [hxτ] using huu.2⟩
    have hval : X u.toNNReal x 1=1-Real.cos ((e x).X (s+u)) := hval₀ u x hact
    have hpos : 0<1-Real.cos ((e x).X (s+u)) := sub_pos.2 (lt_of_le_of_ne (Real.cos_le_one _) hne)
    simp only [r,hact,if_true,hval,max_eq_right hpos.le]
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    have hs : Tendsto (fun n=>Real.sqrt (1-Real.cos ((e x).X (s+u))+ε n)) atTop (𝓝 (Real.sqrt (1-Real.cos ((e x).X (s+u))))) := by
      have hh : Tendsto (fun n=>1-Real.cos ((e x).X (s+u))+ε n) atTop (𝓝 (1-Real.cos ((e x).X (s+u))+0)) := tendsto_const_nhds.add hεlim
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

theorem relative_endpoint_equation_offset {p : Seed} (hp : p.good) (hu : uu p≠0)
    {Ω : Type} [MeasurableSpace Ω] {J : Measure Ω} [IsProbabilityMeasure J]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} (e : Ω → PlaneRay) (base : ℝ) {S : Set (Ω)} (hS : MeasurableSet S)
    {τ : Ω → ℝ≥0} (hτm : Measurable τ) {T : ℝ≥0} (hτT : ∀ x,τ x≤T)
    {L : ℝ → Ω → ℝ} {Z₀ : ℝ≥0 → Ω → Fin 2 → ℝ}
    (hval₀ : ∀ u x,relativeActive S τ u x→Z₀ u.toNNReal x 1=1-Real.cos ((e x).X (base+u)))
    (hfreeze : ∀ t x,Z₀ t x=Z₀ (min t (τ x)) x)
    (hcont : ∀ x∈S,Continuous fun u : ℝ => (e x).X (base+u))
    (hrange : ∀ x∈S,∀ u∈Icc 0 (T:ℝ),(e x).X (base+u)∈Icc 0 (2*π))
    (offset : Ω→ℝ) (hcenter : ∀ (v : ℝ≥0) x,relativeActive S τ v x→Z₀ v x 0=L v x+offset x)
    {M : Fin 2 → ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hData : ItoData J ℱ Z₀ M
      (fun i u x=>if relativeActive S τ u x then gapDriftVec p (e x) (base+u) i else 0)
      (fun i j u x=>if relativeActive S τ u x then gapNoiseVec p (e x) (base+u) i*gapNoiseVec p (e x) (base+u) j else 0) K)
    {ζ : ℝ} (hζsq : ζ^2=1) {s t : ℝ≥0} (hst : s≤t) (htT : t≤T) :
    ∀ᵐ x∂J,x∈S→τ x=T→
      (∀ u∈Icc (s:ℝ) (t:ℝ),1-Real.cos ((e x).X (base+u))≤1 ∧ Real.sin ((e x).X (base+u))=ζ*|Real.sin ((e x).X (base+u))|)→
      Real.arccos (Real.cos ((e x).X (base+t)))-Real.arccos (Real.cos ((e x).X (base+s))) + ζ/cc p*(L t x-L s x) =
        ζ*((cc p+uu p)/cc p*(∫ u in (s:ℝ)..t,Real.cot ((e x).X (base+u)/2))+p.b/cc p*((t:ℝ)-s)) := by
  let c := cc p
  let d := cc p+uu p
  have hc : 0<c := cc_pos p hp.1
  have hd : 0<d := dd_pos p hp
  let X (t : ℝ≥0) (x : Ω) (i : Fin 2) := Z₀ t x i
  let b (i : Fin 2) (u : ℝ) (x : Ω) := if relativeActive S τ u x then gapDriftVec p (e x) (base+u) i else 0
  let a (i j : Fin 2) (u : ℝ) (x : Ω) := if relativeActive S τ u x then gapNoiseVec p (e x) (base+u) i*gapNoiseVec p (e x) (base+u) j else 0
  have hD : ItoData J ℱ X M b a K := hData
  let ε (n : ℕ) : ℝ := (1/((n:ℝ)+1))/4
  have hε (n : ℕ) : 0<ε n := by unfold ε;positivity
  have hε1 (n : ℕ) : ε n≤1/4 := by unfold ε;apply div_le_div_of_nonneg_right _ (by norm_num);apply (div_le_iff₀ (by positivity)).2;norm_num
  have hεlim : Tendsto ε atTop (𝓝 0) := by have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).div_const 4;simpa [ε] using hh
  let F (n : ℕ) := angleCenterMap (angleReg (ε n) (hε n)) (ζ/c)
  have hF (n : ℕ) : ContDiff ℝ 3 (F n) := (contDiff_angleReg (hε n) (hε1 n)).comp (contDiff_apply ℝ ℝ 1) |>.add (contDiff_const.mul (contDiff_apply ℝ ℝ 0))
  let G (n : ℕ) (u : ℝ) (x : Ω) := itoGen (F n) (X u.toNNReal x) (fun i=>b i u x) (fun i j=>a i j u x)
  let α (n : ℕ) (u : ℝ) (x : Ω) := brGen (F n) (F n) (X u.toNNReal x) (fun i j=>a i j u x)
  let N (n : ℕ) := itoProc (F n) X b a
  let A (n : ℕ) (v : ℝ≥0) (x : Ω) := ∫ u in (0:ℝ)..v,α n u x
  have hX (t : ℝ≥0) (x : Ω) : ‖X t x‖≤K+K*T := by
    have he : X t x=X (min t (τ x)) x := hfreeze t x
    rw [he]
    exact hD.norm_X_le_of_le ((min_le_right _ _).trans (hτT x)) x
  have hvan (u : ℝ) (x : Ω) (hu : (T:ℝ)<u) : ¬relativeActive S τ u x := fun hx=>(not_le.2 hu) (hx.2.2.trans (NNReal.coe_le_coe.2 (hτT x)))
  have hpsd (u : ℝ) (x : Ω) (v : Fin 2→ℝ) : 0≤∑ i,∑ j,a i j u x*(v i*v j) := by
    by_cases hx:relativeActive S τ u x
    · simpa [a,hx] using rank_one_psd (gapNoiseVec p (e x) (base+u)) v
    · simp [a,hx]
  have hR : 0≤K+K*T := by have := hD.K_nonneg;positivity
  have hIntN (n : ℕ) (x : Ω) (s t : ℝ) : IntervalIntegrable (fun u=>G n u x) volume s t ∧ IntervalIntegrable (fun u=>α n u x) volume s t := by
    obtain ⟨K',h'⟩ := ItoData_comp_smooth_bdd (T:=T) hD (fun i u x hu=>by simp [b,hvan u x hu]) (fun i j u x hu=>by simp [a,hvan u x hu]) hpsd hR hX (κ:=Fin 1) (f:=fun _=>F n) (fun _=>hF n)
    exact ⟨intervalIntegrable_of_bdd (h'.b_meas 0 x) (fun u=>h'.b_bdd 0 u x) s t,intervalIntegrable_of_bdd (h'.a_meas 0 0 x) (fun u=>h'.a_bdd 0 0 u x) s t⟩
  have hN (n : ℕ) := scalar_ItoData_bounds (T:=T) hD (fun i u x hu=>by simp [b,hvan u x hu]) (fun i j u x hu=>by simp [a,hvan u x hu]) hpsd hR hX (hF n)
  choose C D hC hD' using (fun n=>(hN n).2.2.2.2.2)
  have hzero := ae_zero_of_small_bracket_limit (M:=N) (A:=A) (fun n=>(hN n).1) (fun n=>(hN n).2.1)
    (fun n=>(hN n).2.2.1) (fun n=>(hN n).2.2.2.1) (fun n=>(hN n).2.2.2.2.1) hC hD' hst
  have hInv := relative_gap_sqrt_inv_integrable hp hu e base hS hτm hτT hval₀ hfreeze hcont hData
  have hOcc := relative_gap_zero_occupation (T:=T) hp hu e base hval₀ hData
  filter_upwards [hzero,hInv,hOcc] with x hzero hInv hOcc hx ht hbranch
  have hnc := hOcc hx ht
  have hInt := hInv hx ht
  have hXc := hcont x hx
  have hval (u : ℝ) (hu : u∈Icc (s:ℝ) (t:ℝ)) : X u.toNNReal x 1=1-Real.cos ((e x).X (base+u)) := by
    apply hval₀ u x
    exact ⟨hx,s.2.trans hu.1,hu.2.trans (by rw [ht];exact NNReal.coe_le_coe.2 htT)⟩
  have hBval (v : ℝ≥0) (hv : v≤T) : X v x 0=L v x+offset x := by
    have hv' : v≤τ x := by rw [ht];exact hv
    exact hcenter v x ⟨hx,v.2,NNReal.coe_le_coe.2 hv'⟩
  have hactive (u : ℝ) (hu : u∈Icc (s:ℝ) (t:ℝ)) : relativeActive S τ u x := ⟨hx,s.2.trans hu.1,hu.2.trans (by rw [ht];exact NNReal.coe_le_coe.2 htT)⟩
  have hgen (n : ℕ) (u : ℝ) (hu : u∈Icc (s:ℝ) (t:ℝ)) : G n u x=angleGen c d p.b ((e x).X (base+u)) (ε n) := by
    have hY : X u.toNNReal x 1∈Icc 0 1 := by rw [hval u hu];exact ⟨sub_nonneg.2 (Real.cos_le_one _),(hbranch u hu).1⟩
    simpa [G,F,b,a,c,d,hactive u hu] using (angleCenter_active_gen_noise p (hε n) (hε1 n) (e x) (base+u) (ζ/c) (X u.toNNReal x) (hval u hu) hY).1
  have halpha (n : ℕ) (u : ℝ) (hu : u∈Icc (s:ℝ) (t:ℝ)) : α n u x=(angleNoise c ((e x).X (base+u)) (ε n)+ζ/c)^2 := by
    have hY : X u.toNNReal x 1∈Icc 0 1 := by rw [hval u hu];exact ⟨sub_nonneg.2 (Real.cos_le_one _),(hbranch u hu).1⟩
    simp only [α,a,hactive u hu,if_true,brGen_rank_one,F]
    rw [(angleCenter_active_gen_noise p (hε n) (hε1 n) (e x) (base+u) (ζ/c) (X u.toNNReal x) (hval u hu) hY).2]
    ring
  have hsub : uIoc (s:ℝ) (t:ℝ)⊆Icc 0 (T:ℝ) := by rw [uIoc_of_le (NNReal.coe_le_coe.2 hst)];exact Ioc_subset_Icc_self.trans (Icc_subset_Icc s.2 (NNReal.coe_le_coe.2 htT))
  have hsub' : uIcc (s:ℝ) (t:ℝ)⊆uIcc 0 (T:ℝ) := by
    have heq : uIcc (0:ℝ) (T:ℝ)=Icc 0 (T:ℝ) := uIcc_of_le T.2
    rw [uIcc_of_le (NNReal.coe_le_coe.2 hst),heq]
    exact Icc_subset_Icc s.2 (NNReal.coe_le_coe.2 htT)
  have hinc : ∀ᵐ u ∂volume,u∈uIoc (s:ℝ) (t:ℝ)→(e x).X (base+u)∈Ioo 0 (2*π) := by
    apply (ae_restrict_iff' measurableSet_uIoc).1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hnc,ae_restrict_mem measurableSet_uIoc] with u hu hu'
    exact cos_ne_one_interior (hrange x hx u (hsub hu')) hu
  have htime (u : ℝ) (hu : u∈uIoc (s:ℝ) (t:ℝ)) : u∈Icc (s:ℝ) (t:ℝ) := by rw [uIoc_of_le (NNReal.coe_le_coe.2 hst)] at hu;exact Ioc_subset_Icc_self hu
  have htrig (u : ℝ) (hθ : (e x).X (base+u)∈Ioo 0 (2*π)) (hum : u∈Icc (s:ℝ) (t:ℝ)) :
      0<1-Real.cos ((e x).X (base+u)) ∧ Real.sin ((e x).X (base+u))≠0 ∧ Real.sin ((e x).X (base+u)/2)≠0 := by
    have hhalf : 0<Real.sin ((e x).X (base+u)/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    have heq : 1-Real.cos ((e x).X (base+u))=2*Real.sin ((e x).X (base+u)/2)^2 := by
      nth_rw 1 [show (e x).X (base+u)=2*((e x).X (base+u)/2) by ring]
      rw [Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq ((e x).X (base+u)/2)]
    have hy : 0<1-Real.cos ((e x).X (base+u)) := by rw [heq];positivity
    refine ⟨hy,?_,hhalf.ne'⟩
    have hs := Y_bracket ((e x).X (base+u))
    have hprod : 0<(1-Real.cos ((e x).X (base+u)))*(2-(1-Real.cos ((e x).X (base+u)))) := mul_pos hy (by linarith [(hbranch u hum).1])
    rw [hs] at hprod
    exact fun hh=>by rw [hh,zero_pow (by norm_num)] at hprod;linarith
  let Bnd := 2*(2*d/c+1/(2*c^2)+|p.b|/c)+8/c^2
  have hGenLim : Tendsto (fun n=>∫ u in (s:ℝ)..t,G n u x) atTop
      (𝓝 (∫ u in (s:ℝ)..t,ζ*(d/c*Real.cot ((e x).X (base+u)/2)+p.b/c))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun u=>Bnd*(Real.sqrt (1-Real.cos ((e x).X (base+u))))⁻¹)
    · exact Eventually.of_forall fun n=>(hD.measurable_itoGen_path (hF n) x).aestronglyMeasurable
    · apply Eventually.of_forall
      intro n
      filter_upwards [hinc] with u hu hum
      have hm := htime u hum
      rw [Real.norm_eq_abs,hgen n u hm]
      exact (angle_bound hc hd p.b ((e x).X (base+u)) (ε n) (hε n) (hε1 n) (htrig u (hu hum) hm).1 (hbranch u hm).1).1
    · exact (hInt.mono_set hsub').const_mul _
    · filter_upwards [hinc] with u hu hum
      have hm := htime u hum
      have hh := angleGen_limit (d:=d) (b:=p.b) hc (htrig u (hu hum) hm).2.1 (hbranch u hm).2 hζsq (htrig u (hu hum) hm).2.2 hεlim
      exact hh.congr (fun n=>(hgen n u hm).symm)
  have hαLim : Tendsto (fun n=>∫ u in (s:ℝ)..t,α n u x) atTop (𝓝 0) := by
    have hζabs : |ζ|=1 := by apply le_antisymm <;> nlinarith [sq_abs ζ,abs_nonneg ζ]
    have hh := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F:=fun n u=>α n u x) (f:=fun _=>(0:ℝ)) (fun _=>(5/c)^2)
      (Eventually.of_forall fun n=>(hD.measurable_brGen_path (hF n) (hF n) x).aestronglyMeasurable) (μ:=volume) (a:=(s:ℝ)) (b:=(t:ℝ)) (l:=atTop)
    have hh' := hh (Eventually.of_forall fun n=>by
      filter_upwards [hinc] with u hu hum
      have hm := htime u hum
      rw [halpha n u hm,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _) _ 2
      refine (abs_add_le _ _).trans ?_
      have h := (angle_bound hc hd p.b ((e x).X (base+u)) (ε n) (hε n) (hε1 n) (htrig u (hu hum) hm).1 (hbranch u hm).1).2
      rw [abs_div,hζabs,abs_of_pos hc]
      calc
        _ ≤ 4/c+1/c := add_le_add_left h _
        _ = 5/c := by ring) intervalIntegrable_const (by
        filter_upwards [hinc] with u hu hum
        have hm := htime u hum
        have hh := (angleNoise_limit hc (htrig u (hu hum) hm).2.1 (hbranch u hm).2 hεlim).add_const (ζ/c)
        rw [show -ζ/c+ζ/c=(0:ℝ) by ring] at hh
        have ht' := hh.pow 2
        have ht'' : Tendsto (fun n=>(angleNoise c ((e x).X (base+u)) (ε n)+ζ/c)^2) atTop (𝓝 0) := by
          simpa only [zero_pow (by norm_num : (2:ℕ)≠0)] using ht'
        exact ht''.congr (fun n=>(halpha n u hm).symm))
    simpa using hh'
  have hAL : Tendsto (fun n=>A n t x-A n s x) atTop (𝓝 0) := by
    apply hαLim.congr
    intro n
    have hh := intervalIntegral.integral_add_adjacent_intervals (hIntN n x 0 s).2 (hIntN n x s t).2
    unfold A
    linarith
  -- regularized angle endpoint values and compensated martingale increments
  have hFval (v : ℝ≥0) (hv : v∈Icc s t) : Tendsto (fun n=>F n (X v x)) atTop
      (𝓝 (Real.arccos (Real.cos ((e x).X (base+v)))+ζ/c*(L v x+offset x))) := by
    have hm : (v:ℝ)∈Icc (s:ℝ) (t:ℝ) := ⟨NNReal.coe_le_coe.2 hv.1,NNReal.coe_le_coe.2 hv.2⟩
    have hY := hval v hm
    rw [Real.toNNReal_coe] at hY
    have hy : X v x 1∈Icc 0 1 := by rw [hY];exact ⟨sub_nonneg.2 (Real.cos_le_one _),(hbranch _ hm).1⟩
    have hh : Tendsto (fun n=>Real.cos ((e x).X (base+v))-ε n) atTop (𝓝 (Real.cos ((e x).X (base+v)))) := by simpa using tendsto_const_nhds.sub hεlim
    have he' := Real.continuous_arccos.continuousAt.tendsto.comp hh
    have ht' := he'.add_const (ζ/c*(L v x+offset x))
    apply ht'.congr
    intro n
    have hr := (angleReg_near (ε n) (hε n) hy).eq_of_nhds
    change (Real.arccos (Real.cos ((e x).X (base+v))-ε n)+_)=angleReg (ε n) (hε n) (X v x 1)+ζ/c*X v x 0
    rw [hr,hY,hBval v (hv.2.trans htT)]
    congr 2 <;> ring
  have hNL : Tendsto (fun n=>N n t x-N n s x) atTop (𝓝 (
      Real.arccos (Real.cos ((e x).X (base+t)))-Real.arccos (Real.cos ((e x).X (base+s)))+ζ/c*(L t x-L s x)-
      (∫ u in (s:ℝ)..t,ζ*(d/c*Real.cot ((e x).X (base+u)/2)+p.b/c)))) := by
    have hh := ((hFval t ⟨hst,le_rfl⟩).sub (hFval s ⟨le_rfl,hst⟩)).sub hGenLim
    convert hh using 1
    · funext n
      unfold N itoProc genInt
      rw [NNReal.coe_zero]
      have hh := intervalIntegral.integral_add_adjacent_intervals (hIntN n x 0 s).1 (hIntN n x s t).1
      change (F n (X t x)-(∫ u in (0:ℝ)..t,G n u x))-(F n (X s x)-(∫ u in (0:ℝ)..s,G n u x))=_
      linarith only [hh]
    · congr 1;ring
  have hf := hzero hAL _ hNL
  have hcot : IntervalIntegrable (fun u : ℝ=>Real.cot ((e x).X (base+u)/2)) volume s t := by
    have h := ((hInt.mono_set hsub').const_mul 4).add (intervalIntegrable_const (c:=5))
    refine h.mono_fun (N21_1Pair.measurable_cot_fun.comp (hXc.measurable.div_const 2)).aestronglyMeasurable ?_
    filter_upwards [(ae_restrict_iff' measurableSet_uIoc).2 hinc,ae_restrict_mem measurableSet_uIoc] with u hu hm
    have hh := hu
    have hrec := reciprocal_angle_le_sqrtGap hh
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact (N21_1Pair.abs_cot_half_gap_le hh).trans ((by linarith [hrec.1,hrec.2] : 2*((e x).X (base+u))⁻¹+2*(2*π-(e x).X (base+u))⁻¹+5≤4*(Real.sqrt (1-Real.cos ((e x).X (base+u))))⁻¹+5).trans (le_abs_self _))
  have hI : (∫ u in (s:ℝ)..t,ζ*(d/c*Real.cot ((e x).X (base+u)/2)+p.b/c))=
      ζ*(d/c*(∫ u in (s:ℝ)..t,Real.cot ((e x).X (base+u)/2))+p.b/c*((t:ℝ)-s)) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hcot.const_mul _) intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [hI] at hf
  exact sub_eq_zero.1 hf

theorem relative_endpoint_equation {p : Seed} (hp : p.good) (hu : uu p≠0)
    {Ω : Type} [MeasurableSpace Ω] {J : Measure Ω} [IsProbabilityMeasure J]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} (e : Ω → PlaneRay) (base : ℝ) {S : Set (Ω)} (hS : MeasurableSet S)
    {τ : Ω → ℝ≥0} (hτm : Measurable τ) {T : ℝ≥0} (hτT : ∀ x,τ x≤T)
    {L : ℝ → Ω → ℝ} {Z₀ : ℝ≥0 → Ω → Fin 2 → ℝ}
    (hval₀ : ∀ u x,relativeActive S τ u x→Z₀ u.toNNReal x 1=1-Real.cos ((e x).X (base+u)))
    (hfreeze : ∀ t x,Z₀ t x=Z₀ (min t (τ x)) x)
    (hcont : ∀ x∈S,Continuous fun u : ℝ => (e x).X (base+u))
    (hrange : ∀ x∈S,∀ u∈Icc 0 (T:ℝ),(e x).X (base+u)∈Icc 0 (2*π))
    (hcenter : ∀ (v : ℝ≥0) x,relativeActive S τ v x→Z₀ v x 0=L v x+offset x)
    {M : Fin 2 → ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hData : ItoData J ℱ Z₀ M
      (fun i u x=>if relativeActive S τ u x then gapDriftVec p (e x) (base+u) i else 0)
      (fun i j u x=>if relativeActive S τ u x then gapNoiseVec p (e x) (base+u) i*gapNoiseVec p (e x) (base+u) j else 0) K)
    {ζ : ℝ} (hζsq : ζ^2=1) {s t : ℝ≥0} (hst : s≤t) (htT : t≤T) :
    ∀ᵐ x∂J,x∈S→τ x=T→
      (∀ u∈Icc (s:ℝ) (t:ℝ),1-Real.cos ((e x).X (base+u))≤1 ∧ Real.sin ((e x).X (base+u))=ζ*|Real.sin ((e x).X (base+u))|)→
      Real.arccos (Real.cos ((e x).X (base+t)))-Real.arccos (Real.cos ((e x).X (base+s))) + ζ/cc p*(L t x-L s x) =
        ζ*((cc p+uu p)/cc p*(∫ u in (s:ℝ)..t,Real.cot ((e x).X (base+u)/2))+p.b/cc p*((t:ℝ)-s)) := by
  exact relative_endpoint_equation_offset hp hu e base hS hτm hτT hval₀ hfreeze hcont hrange
    (fun x=> -L 0 x) (fun v x hx=>by simpa [sub_eq_add_neg] using hcenter v x hx) hData hζsq hst htT

end IGBlueprint.Lib.N22_1
