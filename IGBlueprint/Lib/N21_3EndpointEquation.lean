import IGBlueprint.Lib.N21_3AngleCalc
import IGBlueprint.Lib.N21_3AngleBound
import IGBlueprint.Lib.N21_3ScalarIto
import IGBlueprint.Lib.N21_3SmallBracketLimit
import IGBlueprint.Lib.N21_3NoCollision
import IGBlueprint.Lib.N21_1PairEq

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib Semimart

/-- The separated lift of the angle at either endpoint satisfies its
integral equation even across collisions in the endpoint window. -/
theorem ae_endpoint_equation {p : Seed} (hp : p.good) (hu : uu p≠0)
    {J : Measure (PlanePair p)} [IsProbabilityMeasure J] {S : Set (PlanePair p)} (hS : MeasurableSet S)
    {τ : PlanePair p → ℝ≥0} (hτm : Measurable τ) {T : ℝ≥0} (hτT : ∀ x,τ x≤T)
    {L : ℝ → PlanePair p → ℝ} (hSa : ∀ x∈S,x.1.admissible)
    {M : Fin 2 → ℝ≥0 → PlanePair p → ℝ} {K : ℝ}
    (hData : ItoData J (recFiltNN J p.ρ) (fun t x i=>gapTransform p i (slopeProcess S τ L t x)) M
      (fun i u x=>if chartActive S τ u x then gapDriftVec p x.1 u i else 0)
      (fun i j u x=>if chartActive S τ u x then gapNoiseVec p x.1 u i*gapNoiseVec p x.1 u j else 0) K)
    {ζ : ℝ} (hζsq : ζ^2=1) {s t : ℝ≥0} (hst : s≤t) (htT : t≤T) :
    ∀ᵐ x∂J,x∈S→τ x=T→
      (∀ u∈Icc (s:ℝ) (t:ℝ),1-Real.cos (x.1.X u)≤1 ∧ Real.sin (x.1.X u)=ζ*|Real.sin (x.1.X u)|)→
      Real.arccos (Real.cos (x.1.X t))-Real.arccos (Real.cos (x.1.X s)) + ζ/cc p*(L t x-L s x) =
        ζ*((cc p+uu p)/cc p*(∫ u in (s:ℝ)..t,Real.cot (x.1.X u/2))+p.b/cc p*((t:ℝ)-s)) := by
  let c := cc p
  let d := cc p+uu p
  have hc : 0<c := cc_pos p hp.1
  have hd : 0<d := dd_pos p hp
  let X (t : ℝ≥0) (x : PlanePair p) (i : Fin 2) := gapTransform p i (slopeProcess S τ L t x)
  let b (i : Fin 2) (u : ℝ) (x : PlanePair p) := if chartActive S τ u x then gapDriftVec p x.1 u i else 0
  let a (i j : Fin 2) (u : ℝ) (x : PlanePair p) := if chartActive S τ u x then gapNoiseVec p x.1 u i*gapNoiseVec p x.1 u j else 0
  have hD : ItoData J (recFiltNN J p.ρ) X M b a K := hData
  let ε (n : ℕ) : ℝ := (1/((n:ℝ)+1))/4
  have hε (n : ℕ) : 0<ε n := by unfold ε;positivity
  have hε1 (n : ℕ) : ε n≤1/4 := by unfold ε;apply div_le_div_of_nonneg_right _ (by norm_num);apply (div_le_iff₀ (by positivity)).2;norm_num
  have hεlim : Tendsto ε atTop (𝓝 0) := by have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).div_const 4;simpa [ε] using hh
  let F (n : ℕ) := angleCenterMap (angleReg (ε n) (hε n)) (ζ/c)
  have hF (n : ℕ) : ContDiff ℝ 3 (F n) := (contDiff_angleReg (hε n) (hε1 n)).comp (contDiff_apply ℝ ℝ 1) |>.add (contDiff_const.mul (contDiff_apply ℝ ℝ 0))
  let G (n : ℕ) (u : ℝ) (x : PlanePair p) := itoGen (F n) (X u.toNNReal x) (fun i=>b i u x) (fun i j=>a i j u x)
  let α (n : ℕ) (u : ℝ) (x : PlanePair p) := brGen (F n) (F n) (X u.toNNReal x) (fun i j=>a i j u x)
  let N (n : ℕ) := itoProc (F n) X b a
  let A (n : ℕ) (v : ℝ≥0) (x : PlanePair p) := ∫ u in (0:ℝ)..v,α n u x
  have hX (t : ℝ≥0) (x : PlanePair p) : ‖X t x‖≤K+K*T := by
    have he : X t x=X (min t (τ x)) x := by funext i;unfold X;congr 1;funext j;simp [slopeProcess,min_assoc]
    rw [he]
    exact hD.norm_X_le_of_le ((min_le_right _ _).trans (hτT x)) x
  have hvan (u : ℝ) (x : PlanePair p) (hu : (T:ℝ)<u) : ¬chartActive S τ u x := fun hx=>(not_le.2 hu) (hx.2.2.trans (NNReal.coe_le_coe.2 (hτT x)))
  have hpsd (u : ℝ) (x : PlanePair p) (v : Fin 2→ℝ) : 0≤∑ i,∑ j,a i j u x*(v i*v j) := by
    by_cases hx:chartActive S τ u x
    · simpa [a,hx] using rank_one_psd (gapNoiseVec p x.1 u) v
    · simp [a,hx]
  have hR : 0≤K+K*T := by have := hD.K_nonneg;positivity
  have hIntN (n : ℕ) (x : PlanePair p) (s t : ℝ) : IntervalIntegrable (fun u=>G n u x) volume s t ∧ IntervalIntegrable (fun u=>α n u x) volume s t := by
    obtain ⟨K',h'⟩ := ItoData_comp_smooth_bdd (T:=T) hD (fun i u x hu=>by simp [b,hvan u x hu]) (fun i j u x hu=>by simp [a,hvan u x hu]) hpsd hR hX (κ:=Fin 1) (f:=fun _=>F n) (fun _=>hF n)
    exact ⟨intervalIntegrable_of_bdd (h'.b_meas 0 x) (fun u=>h'.b_bdd 0 u x) s t,intervalIntegrable_of_bdd (h'.a_meas 0 0 x) (fun u=>h'.a_bdd 0 0 u x) s t⟩
  have hN (n : ℕ) := scalar_ItoData_bounds (T:=T) hD (fun i u x hu=>by simp [b,hvan u x hu]) (fun i j u x hu=>by simp [a,hvan u x hu]) hpsd hR hX (hF n)
  choose C D hC hD' using (fun n=>(hN n).2.2.2.2.2)
  have hzero := ae_zero_of_small_bracket_limit (M:=N) (A:=A) (fun n=>(hN n).1) (fun n=>(hN n).2.1)
    (fun n=>(hN n).2.2.1) (fun n=>(hN n).2.2.2.1) (fun n=>(hN n).2.2.2.2.1) hC hD' hst
  have hInv := ae_gap_sqrt_inv_integrable hp hu hS hτm hτT hSa hData
  have hOcc := ae_noCollision_of_gapData hp hu hS hτm hτT hSa hData
  filter_upwards [hzero,hInv,hOcc] with x hzero hInv hOcc hx ht hbranch
  have hnc := hOcc hx ht
  have hInt := hInv hx ht
  have he := hSa x hx
  have hXc := continuous_X_of_admissible he
  have hval (u : ℝ) (hu : u∈Icc (s:ℝ) (t:ℝ)) : X u.toNNReal x 1=1-Real.cos (x.1.X u) := by
    apply gap_value_active (L:=L) hp ‹uu p≠0› u x
    exact ⟨hx,s.2.trans hu.1,hu.2.trans (by rw [ht];exact NNReal.coe_le_coe.2 htT)⟩
  have hBval (v : ℝ≥0) (hv : v≤T) : X v x 0=L v x-L 0 x := by
    have hv' : v≤τ x := by rw [ht];exact hv
    simp [X,gapTransform,slopeProcess,hx,min_eq_left (NNReal.coe_le_coe.2 hv')]
  have hactive (u : ℝ) (hu : u∈Icc (s:ℝ) (t:ℝ)) : chartActive S τ u x := ⟨hx,s.2.trans hu.1,hu.2.trans (by rw [ht];exact NNReal.coe_le_coe.2 htT)⟩
  have hgen (n : ℕ) (u : ℝ) (hu : u∈Icc (s:ℝ) (t:ℝ)) : G n u x=angleGen c d p.b (x.1.X u) (ε n) := by
    have hY : X u.toNNReal x 1∈Icc 0 1 := by rw [hval u hu];exact ⟨sub_nonneg.2 (Real.cos_le_one _),(hbranch u hu).1⟩
    simpa [G,F,b,a,c,d,hactive u hu] using (angleCenter_active_gen_noise p (hε n) (hε1 n) x.1 u (ζ/c) (X u.toNNReal x) (hval u hu) hY).1
  have halpha (n : ℕ) (u : ℝ) (hu : u∈Icc (s:ℝ) (t:ℝ)) : α n u x=(angleNoise c (x.1.X u) (ε n)+ζ/c)^2 := by
    have hY : X u.toNNReal x 1∈Icc 0 1 := by rw [hval u hu];exact ⟨sub_nonneg.2 (Real.cos_le_one _),(hbranch u hu).1⟩
    simp only [α,a,hactive u hu,if_true,brGen_rank_one,F]
    rw [(angleCenter_active_gen_noise p (hε n) (hε1 n) x.1 u (ζ/c) (X u.toNNReal x) (hval u hu) hY).2]
    ring
  have hsub : uIoc (s:ℝ) (t:ℝ)⊆Icc 0 (T:ℝ) := by rw [uIoc_of_le (NNReal.coe_le_coe.2 hst)];exact Ioc_subset_Icc_self.trans (Icc_subset_Icc s.2 (NNReal.coe_le_coe.2 htT))
  have hsub' : uIcc (s:ℝ) (t:ℝ)⊆uIcc 0 (T:ℝ) := by
    have heq : uIcc (0:ℝ) (T:ℝ)=Icc 0 (T:ℝ) := uIcc_of_le T.2
    rw [uIcc_of_le (NNReal.coe_le_coe.2 hst),heq]
    exact Icc_subset_Icc s.2 (NNReal.coe_le_coe.2 htT)
  have hinc : ∀ᵐ u ∂volume,u∈uIoc (s:ℝ) (t:ℝ)→x.1.X u∈Ioo 0 (2*π) := by
    apply (ae_restrict_iff' measurableSet_uIoc).1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hnc.1,ae_restrict_mem measurableSet_uIoc] with u hu hu'
    have h0 := (hsub hu').1
    simpa [Real.coe_toNNReal _ h0] using hu
  have htime (u : ℝ) (hu : u∈uIoc (s:ℝ) (t:ℝ)) : u∈Icc (s:ℝ) (t:ℝ) := by rw [uIoc_of_le (NNReal.coe_le_coe.2 hst)] at hu;exact Ioc_subset_Icc_self hu
  have htrig (u : ℝ) (hθ : x.1.X u∈Ioo 0 (2*π)) (hum : u∈Icc (s:ℝ) (t:ℝ)) :
      0<1-Real.cos (x.1.X u) ∧ Real.sin (x.1.X u)≠0 ∧ Real.sin (x.1.X u/2)≠0 := by
    have hhalf : 0<Real.sin (x.1.X u/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    have heq : 1-Real.cos (x.1.X u)=2*Real.sin (x.1.X u/2)^2 := by
      nth_rw 1 [show x.1.X u=2*(x.1.X u/2) by ring]
      rw [Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq (x.1.X u/2)]
    have hy : 0<1-Real.cos (x.1.X u) := by rw [heq];positivity
    refine ⟨hy,?_,hhalf.ne'⟩
    have hs := Y_bracket (x.1.X u)
    have hprod : 0<(1-Real.cos (x.1.X u))*(2-(1-Real.cos (x.1.X u))) := mul_pos hy (by linarith [(hbranch u hum).1])
    rw [hs] at hprod
    exact fun hh=>by rw [hh,zero_pow (by norm_num)] at hprod;linarith
  let Bnd := 2*(2*d/c+1/(2*c^2)+|p.b|/c)+8/c^2
  have hGenLim : Tendsto (fun n=>∫ u in (s:ℝ)..t,G n u x) atTop
      (𝓝 (∫ u in (s:ℝ)..t,ζ*(d/c*Real.cot (x.1.X u/2)+p.b/c))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun u=>Bnd*(Real.sqrt (1-Real.cos (x.1.X u)))⁻¹)
    · exact Eventually.of_forall fun n=>(hD.measurable_itoGen_path (hF n) x).aestronglyMeasurable
    · apply Eventually.of_forall
      intro n
      filter_upwards [hinc] with u hu hum
      have hm := htime u hum
      rw [Real.norm_eq_abs,hgen n u hm]
      exact (angle_bound hc hd p.b (x.1.X u) (ε n) (hε n) (hε1 n) (htrig u (hu hum) hm).1 (hbranch u hm).1).1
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
      have h := (angle_bound hc hd p.b (x.1.X u) (ε n) (hε n) (hε1 n) (htrig u (hu hum) hm).1 (hbranch u hm).1).2
      rw [abs_div,hζabs,abs_of_pos hc]
      calc
        _ ≤ 4/c+1/c := add_le_add_left h _
        _ = 5/c := by ring) intervalIntegrable_const (by
        filter_upwards [hinc] with u hu hum
        have hm := htime u hum
        have hh := (angleNoise_limit hc (htrig u (hu hum) hm).2.1 (hbranch u hm).2 hεlim).add_const (ζ/c)
        rw [show -ζ/c+ζ/c=(0:ℝ) by ring] at hh
        have ht' := hh.pow 2
        have ht'' : Tendsto (fun n=>(angleNoise c (x.1.X u) (ε n)+ζ/c)^2) atTop (𝓝 0) := by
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
      (𝓝 (Real.arccos (Real.cos (x.1.X v))+ζ/c*(L v x-L 0 x))) := by
    have hm : (v:ℝ)∈Icc (s:ℝ) (t:ℝ) := ⟨NNReal.coe_le_coe.2 hv.1,NNReal.coe_le_coe.2 hv.2⟩
    have hY := hval v hm
    rw [Real.toNNReal_coe] at hY
    have hy : X v x 1∈Icc 0 1 := by rw [hY];exact ⟨sub_nonneg.2 (Real.cos_le_one _),(hbranch _ hm).1⟩
    have hh : Tendsto (fun n=>Real.cos (x.1.X v)-ε n) atTop (𝓝 (Real.cos (x.1.X v))) := by simpa using tendsto_const_nhds.sub hεlim
    have he' := Real.continuous_arccos.continuousAt.tendsto.comp hh
    have ht' := he'.add_const (ζ/c*(L v x-L 0 x))
    apply ht'.congr
    intro n
    have hr := (angleReg_near (ε n) (hε n) hy).eq_of_nhds
    change (Real.arccos (Real.cos (x.1.X v)-ε n)+_)=angleReg (ε n) (hε n) (X v x 1)+ζ/c*X v x 0
    rw [hr,hY,hBval v (hv.2.trans htT)]
    congr 2
    ring
  have hNL : Tendsto (fun n=>N n t x-N n s x) atTop (𝓝 (
      Real.arccos (Real.cos (x.1.X t))-Real.arccos (Real.cos (x.1.X s))+ζ/c*(L t x-L s x)-
      (∫ u in (s:ℝ)..t,ζ*(d/c*Real.cot (x.1.X u/2)+p.b/c)))) := by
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
  have hcot : IntervalIntegrable (fun u : ℝ=>Real.cot (x.1.X u/2)) volume s t := by
    have h := N21_1Pair.intervalIntegrable_cot_gap (X:=fun v=>x.1.X v) (hXc.comp NNReal.continuous_coe) hnc
    refine (h.mono_set hsub').congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hm
    simp [Real.coe_toNNReal _ (hsub hm).1]
  have hI : (∫ u in (s:ℝ)..t,ζ*(d/c*Real.cot (x.1.X u/2)+p.b/c))=
      ζ*(d/c*(∫ u in (s:ℝ)..t,Real.cot (x.1.X u/2))+p.b/c*((t:ℝ)-s)) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hcot.const_mul _) intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [hI] at hf
  exact sub_eq_zero.1 hf

end IGBlueprint.Lib.N21_3
