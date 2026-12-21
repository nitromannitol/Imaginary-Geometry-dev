import IGBlueprint.Lib.N3_2IntermediateCapacityPath
import IGBlueprint.Lib.N3_2ColumnFixedParameters
import IGBlueprint.Lib.N3_2ActualExtendedCorrection

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
namespace IGBlueprint.Lib.N3_2
open QuantumZipper InteractingSLE.ZhanGT4 InteractingSLE.Zhan.Retarget

/-- Literal retargeted marks of the actual frozen column have the
composed Loewner velocity. The protected first derivative and original
seed slopes will provide the entrance-integrability bound. -/
theorem actual_retarget_mark_rates {H₁ H₂ : Set ℂ} {δ p q dd Tm S T : ℝ}
    {W₁ W₂ V₁ V₂ : ℝ→ℝ} (h : OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T)
    (h0 : ((0:ℝ):ℂ)∈closure H₁)
    (hV₁ : IsSeedCoordinate W₁ V₁ S) (hV₂ : IsSeedCoordinate W₂ V₂ T)
    (hord₁ : ∀ x∈Icc 0 S,W₁ x≤V₁ x) (hord₂ : ∀ y∈Icc 0 T,V₂ y≤W₂ y)
    (hsep₁ : ∀ x∈Ioc 0 S,W₁ x<V₁ x) (hsep₂ : ∀ y∈Ioc 0 T,V₂ y<W₂ y)
    {y : ℝ} (hy : y∈Ioc 0 T) :
    let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let c t := intermediateCornerAt W₁ U a V₁ (frzChart W₂ y) (V₂ y) (W₂ y) t
    let A t := (c t).A
    let B t := (c t).B
    let C t := (c t).C
    let O t := (c t).O
    let J t := (c t).A1
    let α := combinedRetargetAlpha A J O
    let β := combinedRetargetBeta A J O
    let A' t := β t+α t/(O t-A t)
    let B' t := β t+α t/(O t-B t)
    let C' t := β t+α t/(O t-C t)
    let J' t := α t*J t/(O t-A t)^2
    let v t := (J' t)^2
    IsRate v S ∧ ContinuousOn A' (Icc 0 S) ∧ ContinuousOn B' (Icc 0 S) ∧ ContinuousOn C' (Icc 0 S) ∧
      (∀ t∈Ioc 0 S,A' t<B' t ∧ B' t<C' t) ∧
      (∀ t∈Ioc 0 S,HasDerivWithinAt B' (v t*(2/(B' t-A' t))) (Icc 0 S) t ∧
        HasDerivWithinAt C' (v t*(2/(C' t-A' t))) (Icc 0 S) t) := by
  intro U a c A B C O J α β A' B' C' J' v
  obtain ⟨hs,v₀,hv₀⟩ := h.sOwn (Ioc_subset_Icc_self hy)
  obtain ⟨hmc,hmd⟩ := column_fixed_parameters_regular h h0 hV₁ hV₂ hord₁ hord₂ hsep₁ hsep₂ hy
  obtain ⟨γ,hγ,hGap⟩ := exists_actual_corner_gap (Tm:=Tm) h.pp
  obtain ⟨m,M,hm,hM,hD⟩ := exists_corner_derivative_bounds (Tm:=Tm) h.pp
  have hOrder (t : ℝ) (ht : t∈Icc 0 S) : A t≤B t ∧ B t<C t ∧ C t<O t := by
    obtain ⟨hAB,hBC,-,-,hCO⟩ := hGap h hV₁ hV₂ hord₁ hord₂ t ht y (Ioc_subset_Icc_self hy)
    exact ⟨hAB,sub_pos.1 (hγ.trans_le hBC),hCO (hsep₂ y hy)⟩
  have hA : ContinuousOn A (Icc 0 S) := hs.continuousOn_frzA 0
  have hJ : ContinuousOn J (Icc 0 S) := hs.continuousOn_frzA 1
  have hB : ContinuousOn B (Icc 0 S) := by
    simpa [B,c,intermediateCornerAt,intermediateFixedParameter] using (continuousOn_pi.1 hmc (8:Fin 10))
  have hC : ContinuousOn C (Icc 0 S) := by
    simpa [C,c,intermediateCornerAt,intermediateFixedParameter] using (continuousOn_pi.1 hmc (7:Fin 10))
  have hO : ContinuousOn O (Icc 0 S) := by
    simpa [O,c,intermediateCornerAt,intermediateFixedParameter] using (continuousOn_pi.1 hmc (5:Fin 10))
  have hAO (t : ℝ) (ht : t∈Icc 0 S) : A t<O t := (hOrder t ht).1.trans_lt ((hOrder t ht).2.1.trans (hOrder t ht).2.2)
  obtain ⟨hαp,hαc,hβc,_,_,hαd,hβd⟩ := combined_retarget_coefficients h.pos₁.le hA hJ hO hAO
  have hJp (t : ℝ) (ht : t∈Icc 0 S) : 0<J t := hm.trans_le (hD h hV₁ hV₂ t ht y (Ioc_subset_Icc_self hy)).1.1
  have hGapA (t : ℝ) (ht : t∈Icc 0 S) : 0<O t-A t := sub_pos.2 (hAO t ht)
  have hGapB (t : ℝ) (ht : t∈Icc 0 S) : 0<O t-B t := sub_pos.2 ((hOrder t ht).2.1.trans (hOrder t ht).2.2)
  have hGapC (t : ℝ) (ht : t∈Icc 0 S) : 0<O t-C t := sub_pos.2 (hOrder t ht).2.2
  have hJ' : ContinuousOn J' (Icc 0 S) := (hαc.mul hJ).div ((hO.sub hA).pow 2)
    fun t ht=>pow_ne_zero 2 (hGapA t ht).ne'
  have hJ'p (t : ℝ) (ht : t∈Icc 0 S) : 0<J' t := div_pos (mul_pos (hαp t) (hJp t ht)) (pow_pos (hGapA t ht) 2)
  have hAc : ContinuousOn A' (Icc 0 S) := hβc.add (hαc.div (hO.sub hA) fun t ht=>(hGapA t ht).ne')
  have hBc : ContinuousOn B' (Icc 0 S) := hβc.add (hαc.div (hO.sub hB) fun t ht=>(hGapB t ht).ne')
  have hCc : ContinuousOn C' (Icc 0 S) := hβc.add (hαc.div (hO.sub hC) fun t ht=>(hGapC t ht).ne')
  refine ⟨⟨h.pos₁.le,hJ'.pow 2,fun t ht=>pow_pos (hJ'p t ht) 2⟩,hAc,hBc,hCc,?_,?_⟩
  · intro t ht
    have hi := Ioc_subset_Icc_self ht
    obtain ⟨-, -, -, hAB,-⟩:=hGap h hV₁ hV₂ hord₁ hord₂ t hi y (Ioc_subset_Icc_self hy)
    have hab : O t-B t<O t-A t := by linarith [hAB (hsep₁ t ht)]
    have hbc : O t-C t<O t-B t := by linarith [(hOrder t hi).2.1]
    exact ⟨add_lt_add_left (div_lt_div_of_pos_left (hαp t) (hGapB t hi) hab) _,
      add_lt_add_left (div_lt_div_of_pos_left (hαp t) (hGapC t hi) hbc) _⟩
  · intro t ht
    have hi := Ioc_subset_Icc_self ht
    have hBd := hasDerivWithinAt_pi.1 (hmd t ht).1 (8:Fin 10)
    have hCd := hasDerivWithinAt_pi.1 (hmd t ht).1 (7:Fin 10)
    have hOd := hasDerivWithinAt_pi.1 (hmd t ht).1 (5:Fin 10)
    have hBd' : HasDerivWithinAt B (2*J t^2/(B t-A t)) (Icc 0 S) t := by
      simpa [B,A,J,c,intermediateCornerAt,intermediateFixedParameter,intermediateFixedParameterTime] using hBd
    have hCd' : HasDerivWithinAt C (2*J t^2/(C t-A t)) (Icc 0 S) t := by
      simpa [C,A,J,c,intermediateCornerAt,intermediateFixedParameter,intermediateFixedParameterTime] using hCd
    have hOd' : HasDerivWithinAt O (2*J t^2/(O t-A t)) (Icc 0 S) t := by
      simpa [O,A,J,c,intermediateCornerAt,intermediateFixedParameter,intermediateFixedParameterTime] using hOd
    have hBd'' := (hβd t hi).add ((hαd t hi).div (hOd'.sub hBd') (hGapB t hi).ne')
    have hCd'' := (hβd t hi).add ((hαd t hi).div (hOd'.sub hCd') (hGapC t hi).ne')
    obtain ⟨-, -, -, hAB,-⟩:=hGap h hV₁ hV₂ hord₁ hord₂ t hi y (Ioc_subset_Icc_self hy)
    have hab : A t<B t := hAB (hsep₁ t ht)
    have hbco := hOrder t hi
    refine ⟨hBd''.congr_deriv ?_,hCd''.congr_deriv ?_⟩
    · have hh := combined_mark_derivative (A:=A t) (O:=O t) (V:=B t) (α:=α t) (J:=J t)
        hab.ne (hAO t hi).ne ((hbco.2.1.trans hbco.2.2).ne) (hαp t).ne'
      dsimp [v,J',A',B']
      rw [show β t+α t/(O t-B t)-(β t+α t/(O t-A t))=
        (α t/(O t-B t)-1)-(α t/(O t-A t)-1) by ring]
      convert hh using 1 <;> field_simp [(hGapB t hi).ne',(hGapC t hi).ne',(hGapA t hi).ne'] <;> ring
    · have hh := combined_mark_derivative (A:=A t) (O:=O t) (V:=C t) (α:=α t) (J:=J t)
        (hab.trans hbco.2.1).ne (hAO t hi).ne hbco.2.2.ne (hαp t).ne'
      dsimp [v,J',A',C']
      rw [show β t+α t/(O t-C t)-(β t+α t/(O t-A t))=
        (α t/(O t-C t)-1)-(α t/(O t-A t)-1) by ring]
      convert hh using 1 <;> field_simp [(hGapB t hi).ne',(hGapC t hi).ne',(hGapA t hi).ne'] <;> ring

end IGBlueprint.Lib.N3_2
