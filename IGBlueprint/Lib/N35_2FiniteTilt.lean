import IGBlueprint.Lib.N35_2ClampedReference
import IGBlueprint.Lib.N35_2TiltBound
import IGBlueprint.Lib.N21_1PairGlobalRadial
import IGBlueprint.Lib.N6_1Prog

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.GapPath IGBlueprint.Lib.GapEst
open InteractingSLE.Girsanov IGBlueprint.Lib.GapTest
open IGBlueprint.Lib.N6_1 IGBlueprint.Lib.N20_2 IGBlueprint.Lib.OneRad

/-- Compare a clustered radial word with its single-force reference
on a finite horizon by a continuous, energy-cut drift. On any
reference event of probability at least one half where the reference
gap has a controlled collar, the original word has probability at
least one quarter of the corresponding driver-prefix event. -/
theorem finite_reference_tilt {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {R : Ω → Radial}
    {q μ : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.legal) (hρ : -2<a.total)
    (hRS : RadialSDE q μ (.one a.w (a.w+π) a.total) P F R B)
    (hBc : ∀ x, Continuous (B · x)) (hB0 : ∀ x,B 0 x=0)
    (hRc : ∀ x, Continuous (R x).W ∧ ∀ i,Continuous ((R x).V i))
    {T : ℝ≥0} {ε c δ : ℝ} (hε : 0<ε) (hεπ : ε<π) (hc : 0<c) (hδ : 0<δ) (hδc : δ<c)
    (hgap : ∀ i : a.Idx, a.gap i∈Icc (π-δ) π)
    (henergy : 8*((∑ i : a.Idx, |a.ρ i|)*δ/(2*Real.sqrt q*c^2))^2 ≤ Real.log (17/16))
    {E : Set Ω} (hE : MeasurableSet E) (hEP : (1/2:ℝ≥0∞)≤P E)
    (hband : ∀ x∈E, ∀ t≤T, (R x).oneGap t∈Icc (4*ε) (2*π-4*ε))
    (hcol : ∀ x∈E, ∀ t≤T, c≤Real.sin ((R x).oneGap t/2)*Real.exp (atr (R x).oneGap t/16))
    {M : Set Radial} (hM : MeasurableSet M) (hEM : ∀ x∈E, R x∈M)
    (hpre : ∀ r s : Radial, Continuous r.W → Continuous s.W → (∀ t≤T, r.W t=s.W t) → r∈M → s∈M) :
    (1/4:ℝ≥0∞)≤radial q μ a M := by
  let W := fun t x => (R x).W t-(R x).W 0
  have hWc (x : Ω) : Continuous (W · x) := (hRc x).1.sub continuous_const
  have hWm (t : ℝ≥0) : Measurable[F t] (W t) := by
    have h := hRS.2.2.2.1 t
    have ht := (measurable_pi_apply t).comp h.fst
    have h0 := (measurable_pi_apply (0:ℝ≥0)).comp h.fst
    change Measurable[F t] (fun x => (R x).W (min t t)) at ht
    change Measurable[F t] (fun x => (R x).W (min t 0)) at h0
    rw [min_self] at ht
    rw [_root_.min_zero] at h0
    exact ht.sub h0
  let X (i : a.Idx) := gProc 1 0 (2*ε) (-1) (a.gap i) W
  -- The reference band implies the clamp parameter lies below pi.
  have hε2 : 2*ε < π := by
    have hne : E.Nonempty := nonempty_of_measure_ne_zero (ne_of_gt ((by norm_num : (0:ℝ≥0∞)<1/2).trans_le hEP))
    obtain ⟨x,hx⟩ := hne
    have hh := hband x hx 0 zero_le
    linarith [hh.1,hh.2,Real.pi_pos]
  have hXc (i) (x) : Continuous (X i · x) :=
    continuous_gProc hWc (by norm_num) (by positivity) hε2 x
  have hXm (i) (t) : Measurable[F t] (X i t) :=
    gProc_measurable F hWm hWc (by norm_num) (by positivity) hε2 t
  let S := fun t x => (R x).oneGap t
  have hSc (x) : Continuous (S · x) := ((hRc x).2 0).sub (hRc x).1
  have hSm (t) : Measurable[F t] (S t) := by
    have h := hRS.2.2.2.1 t
    have hw := (measurable_pi_apply t).comp h.fst
    have hv := (measurable_pi_apply t).comp ((measurable_pi_apply 0).comp h.snd.fst)
    change Measurable[F t] (fun x => (R x).W (min t t)) at hw
    change Measurable[F t] (fun x => (R x).V 0 (min t t)) at hv
    rw [min_self] at hw hv
    exact hv.sub hw
  let f := gDrift 1 0 (2*ε)
  let θ (t : ℝ≥0) (x : Ω) := (∑ i : a.Idx, a.ρ i*(f (X i t x)-f (S t x)))/(2*Real.sqrt q)
  have hfc := continuous_gDrift (a:=1) (m:=0) (by norm_num) (by positivity : 0<2*ε) hε2
  have hθc (x) : Continuous (θ · x) := (continuous_finset_sum _ fun i _ =>
    continuous_const.mul ((hfc.comp (hXc i x)).sub (hfc.comp (hSc x)))).div_const _
  have hθm (t) : Measurable[F t] (θ t) :=
    (Finset.measurable_sum _ fun i _ => measurable_const.mul ((hfc.measurable.comp (hXm i t)).sub
      (hfc.measurable.comp (hSm t)))).div_const _
  have hθp : IsStronglyProgressive F θ :=
    (show StronglyAdapted F θ from fun t => (hθm t).stronglyMeasurable).isStronglyProgressive_of_continuous hθc
  let b := Real.log (17/16)
  have hb : 0≤b := Real.log_nonneg (by norm_num)
  let θ' := eCut b univ θ
  have hθ'p := isStronglyProgressive_eCut b (G := (univ : Set Ω)) MeasurableSet.univ hθp
  have hθ'r : IsRiemannRegular P θ' := isRiemannRegular_eCut (e := b) (G := univ)
    (ae_of_all _ fun x => ae_of_all _ fun _ _ => (hθc x).continuousAt)
  have hθ'm (x) : Measurable (fun u : ℝ => θ u.toNNReal x) := ((hθc x).comp continuous_real_toNNReal).measurable
  have hθ'i := intervalIntegrable_eCut (G := (univ : Set Ω)) (e := b) hθ'm
  obtain ⟨Z,hZm,hZ0,hZi,hZ1,hZ2,hZ2b,hZpos,hBQ⟩ := girsanov_energy hRS.2.2.1
    (ae_of_all _ hBc) hθ'p hθ'r hθ'i (quadInt_eCut_le (G := (univ : Set Ω)) hθ'm hb)
  let Q := weight P Z
  let B' := girsanovProcess B θ'
  have hQ : IsProbabilityMeasure Q := hBQ.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  letI := hQ
  have hQac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hZ2b' : ∫ x,Z x^2 ∂P≤17/16 := by simpa [b,Real.exp_log (by norm_num : (0:ℝ)<17/16)] using hZ2b
  have hQE : (1/4:ℝ≥0∞)≤Q E := tilted_event_quarter hZ0 hZi hZ1 hZ2 hZ2b' hE hEP
  have hB'c (x) : Continuous (B' · x) := (hBc x).add (continuous_drift hθ'p hθ'i x)
  have hB'0 (x) : B' 0 x=0 := by
    unfold B' girsanovProcess drift
    simp [hB0]
  let F' := usualAugmentation F Q
  letI : F'.IsRightContinuous := Ito.isRightContinuous_usualAugmentation _ _
  obtain ⟨Y,hY⟩ := exists_radialSDE_live (μ := μ) hq ha.1 (legal_not_killed ha)
    (Ito.isFilteredBrownianReal_usualAugmentation hBQ) hB'c hB'0
    (fun S hm hnull => Ito.measurableSet_usualAugmentation_of_null hm hnull 0)
  have hLaw : Q.map Y=radial q μ a :=
    radialLaw_unique hq ⟨⟨Ω,mΩ,Q⟩,F',Y,B',hY,hY.2.1.aemeasurable,rfl⟩
      (Classical.epsilon_spec (existsUnique_radialLaw_all (μ := μ) hq ha.1).exists)
  rw [←hLaw,Measure.map_apply hY.2.1 hM]
  refine hQE.trans (measure_mono_ae ?_)
  filter_upwards [hQac.ae_le hRS.2.2.2.2,hY.2.2.2.2] with x hr hy hx
  have hlr := life_eq_top_of_solves hρ hr
  have hly := life_top_of_legal ha hy
  have hXspec (i : a.Idx) (t : ℝ≥0) (ht : t≤T) :
      X i t x∈Icc (2*ε) (2*π-2*ε) ∧
      0≤Real.cot (X i t x/2)-Real.cot (S t x/2) ∧
      Real.cot (X i t x/2)-Real.cot (S t x/2) ≤ δ/c^2*Real.exp (-(t:ℝ)/16) := by
    have h := reference_passive_bound (T := T) (ε := 2*ε) (z := a.gap i) hr (hB0 x) hlr
      (by positivity) hε2 hc (by linarith [(hgap i).2]) (by linarith [(hgap i).1])
      (fun t ht=>by convert hband x hx t ht using 1 <;> ring) (hcol x hx)
    have he : (fun t : ℝ≥0 => X i t x) = fun t : ℝ≥0 => pathSol (gDrift 1 0 (2*ε)) (a.gap i)
        (fun u : ℝ=>-((R x).W u.toNNReal-(R x).W 0)) (t:ℝ) := by
      funext t
      unfold X gProc
      congr 1
      funext u
      simp [W,Bessel.realPath]
    rw [show X i t x=(fun t : ℝ≥0=>pathSol (gDrift 1 0 (2*ε)) (a.gap i)
      (fun u : ℝ=>-((R x).W u.toNNReal-(R x).W 0)) (t:ℝ)) t from congrFun he t]
    have hh := h t ht
    exact ⟨hh.1,hh.2.2.1,hh.2.2.2.trans (by gcongr; linarith [(hgap i).1])⟩
  have hfX i t (ht : t≤T) : f (X i t x)=Real.cot (X i t x/2) := by
    exact (gDrift_of_mem (hXspec i t ht).1).trans (by ring)
  have hfS t (ht : t≤T) : f (S t x)=Real.cot (S t x/2) := by
    have hh := hband x hx t ht
    exact (gDrift_of_mem (show S t x∈Icc (2*ε) (2*π-2*ε) from ⟨by linarith [hh.1],by linarith [hh.2]⟩)).trans (by ring)
  let D := (∑ i : a.Idx, |a.ρ i|)*δ/(2*Real.sqrt q*c^2)
  have hD : 0≤D := by dsimp [D]; positivity
  have hθbound (t : ℝ≥0) (ht : t≤T) : |θ t x|≤D*Real.exp (-(t:ℝ)/16) := by
    unfold θ
    rw [abs_div,abs_of_pos (by positivity : 0<2*Real.sqrt q)]
    have hs := Finset.abs_sum_le_sum_abs (fun i : a.Idx=>a.ρ i*(f (X i t x)-f (S t x))) univ
    simp only [abs_mul,hfX _ _ ht,hfS _ ht,abs_of_nonneg (hXspec _ _ ht).2.1] at hs
    simp only [hfX _ _ ht,hfS _ ht]
    calc _ ≤ (∑ i : a.Idx, |a.ρ i| *(δ/c^2*Real.exp (-(t:ℝ)/16)))/(2*Real.sqrt q) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact hs.trans (Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hXspec i t ht).2.2 (abs_nonneg _))
      _ = _ := by rw [←Finset.sum_mul]; dsimp [D]; ring
  have hθsq : (∫ u in (0:ℝ)..(T:ℝ), θ u.toNNReal x^2) ≤ b := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) T.coe_nonneg ((hθc x).comp continuous_real_toNNReal |>.pow 2 |>.intervalIntegrable _ _)
      ((show Continuous (fun u : ℝ=>D^2*Real.exp (-(u/8))) from by fun_prop).intervalIntegrable _ _)
      (fun u hu => by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hθbound u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)) 2
        rw [sq_abs,mul_pow,←Real.exp_nat_mul,Real.coe_toNNReal _ hu.1] at h
        have he : ((2:ℕ):ℝ) * (-u/16) = -(u/8) := by norm_num <;> ring
        change θ u.toNNReal x^2 ≤ D^2*Real.exp (-(u/8))
        rw [he] at h
        exact h)
    rw [intervalIntegral.integral_const_mul] at hh
    have he := integral_exp_le (ν := 1/4) (by norm_num) T
    have hEq : (fun u : ℝ=>Real.exp (-(u/8)))=fun u => Real.exp (-((1/4:ℝ)*u/2)) := by funext u; congr 1; ring
    rw [←hEq] at he
    have hbound := hh.trans (mul_le_mul_of_nonneg_left he (sq_nonneg D))
    norm_num at hbound
    exact hbound.trans (by dsimp [D,b] at *; linarith [henergy])
  have hacc : eAcc θ T x≤ENNReal.ofReal b := by
    unfold eAcc
    have hi : IntervalIntegrable (fun u : ℝ => θ u.toNNReal x^2) volume 0 T := ((hθc x).comp continuous_real_toNNReal).pow 2 |>.intervalIntegrable _ _
    rw [←ofReal_integral_eq_lintegral_ofReal hi.1 (ae_of_all _ fun _=>sq_nonneg _),←intervalIntegral.integral_of_le T.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hθsq
  have hθ'eq (t : ℝ≥0) (ht : t≤T) : θ' t x=θ t x := eCut_eq (Set.mem_univ _) hacc ht
  have hSref (t : ℝ≥0) : (R x).W t=a.w+Real.sqrt q*B t x+q*μ*t-
      a.total*cotInt (S · x) t/2 := by
    have hh := (hr.2 t (by simp [hlr])).2.2.2
    simp only [one_ρ,radial_gap_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_length,one_smul] at hh
    exact hh
  have hθint (t : ℝ≥0) (ht : t≤T) :
      Real.sqrt q*(∫ u in (0:ℝ)..(t:ℝ), θ' u.toNNReal x)=
      ((∑ i : a.Idx,a.ρ i*cotInt (X i · x) t)-a.total*cotInt (S · x) t)/2 := by
    have hE : (∫ u in (0:ℝ)..(t:ℝ), θ' u.toNNReal x)=∫ u in (0:ℝ)..(t:ℝ), θ u.toNNReal x := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le t.coe_nonneg] at hu
      exact hθ'eq _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht)
    rw [hE]
    have hEq : (∫ u in (0:ℝ)..(t:ℝ), θ u.toNNReal x) =
        (∫ u in (0:ℝ)..(t:ℝ), ∑ i : a.Idx,a.ρ i*(f (X i u.toNNReal x)-f (S u.toNNReal x)))/(2*Real.sqrt q) := by
      rw [←intervalIntegral.integral_div]
    have hI (i : a.Idx) : IntervalIntegrable (fun u : ℝ => a.ρ i*(f (X i u.toNNReal x)-f (S u.toNNReal x))) volume 0 t :=
      (continuous_const.mul (((hfc.comp (hXc i x)).sub (hfc.comp (hSc x))).comp continuous_real_toNNReal)).intervalIntegrable _ _
    rw [hEq,intervalIntegral.integral_finsetSum (fun i _=>hI i)]
    simp only [intervalIntegral.integral_const_mul]
    have hsub (i : a.Idx) : (∫ u in (0:ℝ)..(t:ℝ), f (X i u.toNNReal x)-f (S u.toNNReal x)) =
        cotInt (X i · x) t-cotInt (S · x) t := by
      have hi : IntervalIntegrable (fun u : ℝ=>f (X i u.toNNReal x)) volume 0 t := ((hfc.comp (hXc i x)).comp continuous_real_toNNReal).intervalIntegrable _ _
      have hs : IntervalIntegrable (fun u : ℝ=>f (S u.toNNReal x)) volume 0 t := ((hfc.comp (hSc x)).comp continuous_real_toNNReal).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hi hs]
      congr 1 <;> apply intervalIntegral.integral_congr <;> intro u hu <;> rw [uIcc_of_le t.coe_nonneg] at hu
      · exact hfX i _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht)
      · exact hfS _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht)
    simp_rw [hsub,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,CircleWord.total]
    field_simp [Real.sqrt_ne_zero'.2 hq]
  have hWnew (t : ℝ≥0) (ht : t≤T) : (R x).W t=a.w+Real.sqrt q*B' t x+q*μ*t-
      (∑ j,a.ρ j*cotInt (X j · x) t)/2 := by
    rw [hSref]
    have hh := hθint t ht
    change a.w+Real.sqrt q*B t x+q*μ*t-a.total*cotInt (S · x) t/2 =
      a.w+Real.sqrt q*(B t x+(∫ u in (0:ℝ)..(t:ℝ), θ' u.toNNReal x))+q*μ*t-
        (∑ j,a.ρ j*cotInt (X j · x) t)/2
    linarith
  have hXnew (i : a.Idx) (t : ℝ≥0) (ht : t≤T) : X i t x=a.gap i-Real.sqrt q*B' t x+
      ∫ u in (0:ℝ)..(t:ℝ), Real.cot (X i u.toNNReal x/2)-q*μ+
        (∑ j,a.ρ j*Real.cot (X j u.toNNReal x/2))/2 := by
    have he := gProc_integralEq (a := 1) (m := 0) (ε := 2*ε) (e := -1) (x := a.gap i) hWc (by norm_num) (by positivity) hε2 x t
    change X i t x=a.gap i+(∫ u in (0:ℝ)..(t:ℝ),f (X i u.toNNReal x)) + W t x • (-1:ℝ) at he
    have hi : (∫ u in (0:ℝ)..(t:ℝ),f (X i u.toNNReal x))=cotInt (X i · x) t := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le t.coe_nonneg] at hu
      exact hfX i _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht)
    rw [hi] at he
    have hw0 : (R x).W 0=a.w := (radial_initial_state hr (hB0 x)).1
    simp only [W,smul_eq_mul,hw0] at he
    rw [hWnew t ht] at he
    have hint (j : a.Idx) : IntervalIntegrable (fun u=>Real.cot (X j u.toNNReal x/2)) volume 0 t := by
      refine ((hfc.comp (hXc j x)).comp continuous_real_toNNReal |>.intervalIntegrable 0 t).congr ?_
      intro u hu
      rw [uIoc_of_le t.coe_nonneg] at hu
      exact hfX j _ ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht)
    have hsumi : IntervalIntegrable (fun u=>∑ j,a.ρ j*Real.cot (X j u.toNNReal x/2)) volume 0 t := by
      simpa only [Finset.sum_fn] using IntervalIntegrable.sum univ (fun j _=> (hint j).const_mul (a.ρ j))
    rw [intervalIntegral.integral_add ((hint i).sub intervalIntegrable_const) (hsumi.div_const 2),
      intervalIntegral.integral_sub (hint i) intervalIntegrable_const,intervalIntegral.integral_const,
      intervalIntegral.integral_div,intervalIntegral.integral_finsetSum (fun j _=>(hint j).const_mul (a.ρ j))]
    simp only [intervalIntegral.integral_const_mul,sub_zero,smul_eq_mul]
    change _ = a.gap i-Real.sqrt q*B' t x+(cotInt (X i · x) t-(t:ℝ)*(q*μ)+(∑ j,a.ρ j*cotInt (X j · x) t)/2)
    linarith
  exact hpre (R x) (Y x) (hRc x).1 hy.1.1 (fun t ht=>
    (reference_prefix_driver hy hly (hRc x).1 (fun i=>hXc i x) (hB'0 x) hε hεπ
      (fun i t ht=>(hXspec i t ht).1) hXnew hWnew t ht).symm) (hEM x hx)

end IGBlueprint.Lib.N35_2
