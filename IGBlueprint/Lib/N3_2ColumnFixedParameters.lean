import IGBlueprint.Lib.N3_2AdaptedFrozenJets

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4 QuantumZipper

/-- The actual fixed-coordinate parameter paths of a positive frozen
column possess the exact continuous time derivatives needed by the
raw log field, including one-sided derivatives at the protected
terminal cutoff. -/
theorem column_fixed_parameters_regular {H₁ H₂ : Set ℂ} {δ p q dd Tm S T : ℝ}
    {W₁ W₂ V₁ V₂ : ℝ→ℝ} (h : OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T)
    (h0 : ((0:ℝ):ℂ)∈closure H₁)
    (hV₁ : IsSeedCoordinate W₁ V₁ S) (hV₂ : IsSeedCoordinate W₂ V₂ T)
    (hord₁ : ∀ x∈Icc 0 S,W₁ x≤V₁ x) (hord₂ : ∀ y∈Icc 0 T,V₂ y≤W₂ y)
    (hsep₁ : ∀ x∈Ioc 0 S,W₁ x<V₁ x) (hsep₂ : ∀ y∈Ioc 0 T,V₂ y<W₂ y)
    {y : ℝ} (hy : y∈Ioc 0 T) :
    let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
    let Q := originalTargetRead W₁ p
    let J (t : ℝ) := (deriv (fwdMap W₁ t) p).re
    let m := intermediateFixedParameter W₁ U a V₁ Q J (frzChart W₂ y) (V₂ y) (W₂ y)
    let mt := intermediateFixedParameterTime W₁ U a V₁ Q J (frzChart W₂ y) (V₂ y) (W₂ y)
    ContinuousOn m (Icc 0 S) ∧
      ∀ t∈Ioc 0 S,HasDerivWithinAt m (mt t) (Icc 0 S) t ∧
        HasDerivWithinAt V₁ (2/(V₁ t-W₁ t)) (Icc 0 S) t ∧
        HasDerivWithinAt Q (2/(Q t-W₁ t)) (Icc 0 S) t ∧
        HasDerivWithinAt J (-2*J t/(Q t-W₁ t)^2) (Icc 0 S) t ∧
        ∃ R η : ℝ,0<R ∧ 0<η ∧
          ∀ s∈Icc (max 0 (t-η)) (min S (t+η)),
            Disjoint (ball (V₁ t:ℂ) R) ((fun z=>fwdMap W₁ s z+W₁ s) '' fwdHull W₂ y) := by
  intro U a Q J m mt
  obtain ⟨hs,v₀,hv₀⟩ := h.sOwn (Ioc_subset_Icc_self hy)
  obtain ⟨r,r',hr,hr',hcl,hcl'⟩ := h.both_seed_clearances hV₁ hV₂
  obtain ⟨v,hv,-⟩ := second_seed_access_value_deriv hs (fun x hx=>(h.tOwn hx).1)
    (Ioc_subset_Icc_self hy) hr'
    (fun x hx=>hcl' x hx y (Ioc_subset_Icc_self hy) (V₂ y-W₂ 0) right_mem_uIcc)
  have hpp := disjoint_ball_of_enclosure_source h.pp.sep_pos h.pp.sep h.pp.src
  obtain ⟨u,hu⟩ := exists_isForwardSol_of_disjoint_ball_gen h.cont₁
    (by rw [h.zero₁];exact (h.pp.prot_pos.trans h.pp.prot_lt).ne') h.pos₁.le h.pp.sep_pos
    (hpp.mono_right h.K₁)
  obtain ⟨γ,hγ,hGap⟩ := exists_actual_corner_gap (Tm:=Tm) h.pp
  let d (t : ℝ) := intermediateCornerAt W₁ U a V₁ (frzChart W₂ y) (V₂ y) (W₂ y) t
  have hQ : ContinuousOn Q (Icc 0 S) := fun t ht=>(source_gmap_rates h.cont₁ hu ht).1.continuousWithinAt
  have hJ : ContinuousOn J (Icc 0 S) := fun t ht=>(source_gmap_rates h.cont₁ hu ht).2.continuousWithinAt
  have hB : ContinuousOn (fun t=>(d t).B) (Icc 0 S) :=
    Complex.continuous_re.comp_continuousOn (hs.continuousOn_iterDeriv_moving hr hV₁.cont
      (fun t ht=>hcl t ht y (Ioc_subset_Icc_self hy) (V₁ t) right_mem_uIcc) 0)
  have hB1 : ContinuousOn (fun t=>(d t).B1) (Icc 0 S) :=
    Complex.continuous_re.comp_continuousOn (hs.continuousOn_iterDeriv_moving hr hV₁.cont
      (fun t ht=>hcl t ht y (Ioc_subset_Icc_self hy) (V₁ t) right_mem_uIcc) 1)
  have hC : ContinuousOn (fun t=>(d t).C) (Icc 0 S) :=
    fun t ht=>(hs.hasDerivWithinAt_frzImg hv ht).continuousWithinAt
  have hC1 : ContinuousOn (fun t=>(d t).C1) (Icc 0 S) :=
    fun t ht=>(hs.hasDerivWithinAt_frzImgD hv ht).continuousWithinAt
  have hO : ContinuousOn (fun t=>(d t).O) (Icc 0 S) :=
    fun t ht=>(hs.hasDerivWithinAt_frzImg hv₀ ht).continuousWithinAt
  have hO1 : ContinuousOn (fun t=>(d t).O1) (Icc 0 S) :=
    fun t ht=>(hs.hasDerivWithinAt_frzImgD hv₀ ht).continuousWithinAt
  have hF : ContinuousOn (fun t=>(d t).logF) (Icc 0 S) :=
    fun t ht=>(hs.hasDerivWithinAt_frzLogF ht).continuousWithinAt
  have hBC (t : ℝ) (ht : t∈Icc 0 S) : (d t).B≠(d t).C := by
    have hh := (hGap h hV₁ hV₂ hord₁ hord₂ t ht y (Ioc_subset_Icc_self hy)).2.1
    linarith
  have hD : ContinuousOn (fun t=>(d t).det) (Icc 0 S) :=
    (hB1.mul hC1).div ((hB.sub hC).pow 2) (fun t ht=>pow_ne_zero _ (sub_ne_zero.2 (hBC t ht)))
  refine ⟨?_,?_⟩
  · apply continuousOn_pi.2
    intro i
    fin_cases i <;> simp only [m,intermediateFixedParameter,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
    · exact hV₁.cont
    · exact hQ
    · exact hV₁.cont.sub hQ
    · exact hJ
    · exact hD
    · exact hO
    · exact hO1
    · exact hC
    · exact hB
    · exact hF
  · intro t ht
    have ht' := Ioc_subset_Icc_self ht
    have hV := hV₁.hasDerivWithinAt_pos h.cont₁ ht
    have hV' : HasDerivWithinAt V₁ (2/(V₁ t-W₁ t)) (Icc 0 S) t := by
      apply hV.congr_set
      filter_upwards [Ioi_mem_nhds ht.1] with s hs
      simp [hs,hs.le]
    have hQJ := source_gmap_rates h.cont₁ hu ht'
    have hQW : Q t≠W₁ t := by
      have hh := hu.2 t ht' |>.1
      intro he
      have hmap := fwdMap_eq_of_isForwardSol h.cont₁ hu ht'
      have him := im_eq_zero_of_isForwardSol_real h.cont₁ hu ht'
      apply hh
      apply Complex.ext
      · change (u t).re=0
        rw [←hmap]
        dsimp [Q,originalTargetRead] at he
        linarith
      · exact him
    obtain ⟨η,hη,hnear⟩ := Metric.mem_nhdsWithin_iff.1
      ((hV₁.cont t ht').preimage_mem_nhdsWithin (ball_mem_nhds (V₁ t) (half_pos hr)))
    let η' := η/2
    have hη' : 0<η' := by dsimp [η'];positivity
    have hclear (s : ℝ) (hs : s∈Icc (max 0 (t-η')) (min S (t+η'))) :
        Disjoint (ball (V₁ t:ℂ) (r/2)) ((fun z=>fwdMap W₁ s z+W₁ s) '' fwdHull W₂ y) := by
      have hs' : s∈Icc 0 S := ⟨(le_max_left _ _).trans hs.1,hs.2.trans (min_le_left _ _)⟩
      have hdist : dist (V₁ s) (V₁ t)<r/2 := by
        apply hnear
        refine ⟨?_,hs'⟩
        rw [mem_ball,Real.dist_eq,abs_lt]
        have hl := (le_max_right (0:ℝ) (t-η')).trans hs.1
        have hu := hs.2.trans (min_le_right S (t+η'))
        dsimp [η'] at hl hu
        constructor <;> linarith
      refine (hcl s hs' y (Ioc_subset_Icc_self hy) (V₁ s) right_mem_uIcc).mono_left ?_
      intro z hz
      rw [mem_ball] at hz ⊢
      have hd : dist (V₁ t:ℂ) (V₁ s:ℂ)<r/2 := by
        rw [dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
        exact hdist
      linarith [dist_triangle z (V₁ t:ℂ) (V₁ s:ℂ)]
    have hVF : (ownExt W₁ U a (frzChart W₂ y) t (V₁ t)).re≠U (a t) := by
      rw [←hs.frzA_zero ht']
      exact ((hGap h hV₁ hV₂ hord₁ hord₂ t ht' y (Ioc_subset_Icc_self hy)).2.2.2.1 (hsep₁ t ht)).ne'
    refine ⟨?_,hV',hQJ.1,hQJ.2,r/2,η',half_pos hr,hη',hclear⟩
    exact intermediateFixedParameter_hasDerivWithinAt hs ht' hV' hQJ.1 hQJ.2 (half_pos hr) hη'
      hclear (hsep₁ t ht).ne' hQW.symm hVF hv hv₀ (hBC t ht')

end IGBlueprint.Lib.N3_2
