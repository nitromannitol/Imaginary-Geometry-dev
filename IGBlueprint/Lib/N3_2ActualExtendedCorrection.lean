import IGBlueprint.Lib.N3_2CorrectionCompactBound
import IGBlueprint.Lib.N3_2ProtectedColumnContinuity

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open QuantumZipper InteractingSLE.ZhanGT4

/-- Explicit regularized correction of the actual frozen column.
The only cancelled singular term is the own seed gap. -/
def frozenExtendedCorrection (k ρ : ℝ) (W U a V Q : ℝ→ℝ) (φ : ℂ→ℂ) (ζ ζ₀ t : ℝ) : ℝ :=
  let c := intermediateCornerAt W U a V φ ζ ζ₀ t
  let F (z : ℝ) := (ownExt W U a φ t z).re
  let L₁ := dslope F (W t) (V t)
  let L₂ := dslope (dslope F (W t)) (W t) (V t)
  intermediateCorrectionExt k ρ c.cross c.A1 (frzA W U a φ 2 t)
    (c.A-c.O) (c.A-c.C) (c.O-c.B) (c.O-c.C) (W t-Q t) L₁ L₂

/-- The regularized correction agrees with the original positive
logarithmic derivative correction because the two actual divided
differences realize precisely the cancelled numerator. -/
theorem frozenExtendedCorrection_eq {k ρ : ℝ} {W U a V Q : ℝ→ℝ}
    {K : Set ℂ} {φ : ℂ→ℂ} {T t ζ ζ₀ r : ℝ}
    (h : OwnData W K φ T a U) (ht : t∈Icc 0 T) (hr : 0<r)
    (hclear : Disjoint (ball (W t:ℂ) r) ((fun z=>fwdMap W t z+W t) '' K))
    (hWV : W t≠V t)
    (hD1 : dslope (fun z : ℝ=>(ownExt W U a φ t z).re) (W t) (V t)≠0)
    (hAC : frzA W U a φ 0 t≠frzImg U a ζ t)
    (hOB : frzImg U a ζ₀ t≠(ownExt W U a φ t (V t)).re)
    (hU : intermediateU k ρ (intermediateCornerAt W U a V φ ζ ζ₀ t).cross≠0) :
    let c := intermediateCornerAt W U a V φ ζ ζ₀ t
    frozenExtendedCorrection k ρ W U a V Q φ ζ ζ₀ t =
      intermediateCorrection k ρ c.cross c.A1 (frzA W U a φ 2 t)
        (c.A-c.O) (c.A-c.B) (c.A-c.C) (W t-V t) (W t-Q t) := by
  intro c
  let F (z : ℝ) := (ownExt W U a φ t z).re
  have hgap : c.A-c.B=(W t-V t)*dslope F (W t) (V t) := by
    have hh := sub_smul_dslope F (W t) (V t)
    change (V t-W t)*dslope F (W t) (V t)=c.B-c.A at hh
    linarith only [hh]
  have hD2 : c.A1-dslope F (W t) (V t)=(W t-V t)*dslope (dslope F (W t)) (W t) (V t) := by
    rw [←(own_interval_real_derivative h ht hr hclear).2]
    exact second_dslope_seed_gap hWV
  have hR : c.cross=(c.A-c.B)*(c.O-c.C)/((c.A-c.C)*(c.O-c.B)) := rfl
  exact (intermediateCorrection_eq_ext (sub_ne_zero.2 hWV) hD1
    (sub_ne_zero.2 hAC) (sub_ne_zero.2 hOB) hU hgap hD2 hR).symm

/-- For a fixed strictly positive frozen height, all parameters of
the actual extended correction are continuous through own time
zero. The bound needs no positive lower bound for the own seed gap. -/
theorem protected_column_correction_regular {H₁ H₂ : Set ℂ} {δ p q dd Tm k ρ : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hp : A1SeedField.IsProtectedPair H₁ H₂ δ p q dd)
    (h0 : ((0:ℝ):ℂ)∈closure H₁) :
    ∃ C≥0,∀ {S T : ℝ} {W₁ W₂ V₁ V₂ : ℝ→ℝ},
      OneSeedViewSetup H₁ H₂ δ p q dd Tm W₁ W₂ S T→
      IsSeedCoordinate W₁ V₁ S→IsSeedCoordinate W₂ V₂ T→
      (∀ x∈Icc 0 S,W₁ x≤V₁ x)→(∀ y∈Icc 0 T,V₂ y≤W₂ y)→
      ∀ y∈Ioc 0 T,
        let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
        let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
        let f := frozenExtendedCorrection k ρ W₁ U a V₁ (originalTargetRead W₁ p)
          (frzChart W₂ y) (V₂ y) (W₂ y)
        ContinuousOn f (Icc 0 S) ∧ ∀ x∈Icc 0 S,|f x|≤C := by
  obtain ⟨m,M₀,hm,hM₀,hD⟩ := exists_corner_derivative_bounds (Tm:=Tm) hp
  obtain ⟨M₁,hM₁,hSize⟩ := exists_actual_corner_size (Tm:=Tm) hp
  obtain ⟨γ,hγ,hGap⟩ := exists_actual_corner_gap (Tm:=Tm) hp
  obtain ⟨r,r',L,L',hr,hr',hL,hL',hIntervals⟩ :=
    OneSeedViewSetup.uniform_both_seed_interval_bounds (Tm:=Tm) hp
  obtain ⟨l,L₀,hl,hL₀,hRemote⟩ := exists_original_factor_parameters hp.hull₁ hp.sep_pos
    (show 0<2*dd by positivity) (disjoint_ball_of_enclosure_source hp.sep_pos hp.sep hp.src)
    (hp.prot.mono_right subset_union_left) hp.prot_lt.ne' Tm
  let M := max γ (max M₁ (max M₀ (max L₀ (384/r))))
  let μ := min m (min γ l)
  have hμ : 0<μ := lt_min hm (lt_min hγ hl)
  have hM : 0<M := hγ.trans_le (le_max_left _ _)
  have hM₁M : M₁≤M := (le_max_left _ _).trans (le_max_right _ _)
  have hM₀M : M₀≤M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hL₀M : L₀≤M := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hderM : 384/r≤M := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hγM : γ≤M := le_max_left _ _
  let R := 1-γ^2/(2*M)^2
  have hR0 : 0≤R := by
    dsimp [R]
    have h := (div_le_one (sq_pos_of_pos (show 0<2*M by positivity))).2 (pow_le_pow_left₀ hγ.le (by linarith : γ≤2*M) 2)
    linarith
  have hR1 : R<1 := by dsimp [R];have : 0<γ^2/(2*M)^2 := by positivity;linarith
  obtain ⟨C,hC,hbound⟩ := intermediate_correction_compact_bound hk hk4 hρ hμ hR0 hR1 (M:=2*M)
  refine ⟨C,hC,?_⟩
  intro S T W₁ W₂ V₁ V₂ h hV₁ hV₂ hord₁ hord₂ y hy a U f
  obtain ⟨hs,v₀,hv₀⟩ := h.sOwn (Ioc_subset_Icc_self hy)
  obtain ⟨hInt,hInt'⟩ := hIntervals h hV₁ hV₂
  have hclear (x : ℝ) (hx : x∈Icc 0 S) (z : ℝ) (hz : z∈uIcc (W₁ x) (V₁ x)) :=
    (hInt x hx y (Ioc_subset_Icc_self hy) z hz).1
  obtain ⟨v,hv,-⟩ := second_seed_access_value_deriv hs (fun x hx=>(h.tOwn hx).1)
    (Ioc_subset_Icc_self hy) hr'
    (fun x hx=>(hInt' x hx y (Ioc_subset_Icc_self hy) (V₂ y-W₂ 0) right_mem_uIcc).1)
  obtain ⟨u,hu,hPar⟩ := hRemote h.cont₁ h.pos₁.le h.le₁
    (by rw [h.zero₁];exact h0) h.K₁ hV₁ (Or.inl ⟨by rw [h.zero₁];exact hp.prot_pos,hp.prot_lt⟩)
  let d (x : ℝ) := intermediateCornerAt W₁ U a V₁ (frzChart W₂ y) (V₂ y) (W₂ y) x
  let F (t z : ℝ) := (ownExt W₁ U a (frzChart W₂ y) t z).re
  let D₁ (x : ℝ) := dslope (F x) (W₁ x) (V₁ x)
  let D₂ (x : ℝ) := dslope (dslope (F x) (W₁ x)) (W₁ x) (V₁ x)
  have hA : ContinuousOn (fun x=>(d x).A) (Icc 0 S) := hs.continuousOn_frzA 0
  have hA1 : ContinuousOn (fun x=>(d x).A1) (Icc 0 S) := hs.continuousOn_frzA 1
  have hA2 := hs.continuousOn_frzA 2
  have hB : ContinuousOn (fun x=>(d x).B) (Icc 0 S) :=
    Complex.continuous_re.comp_continuousOn (hs.continuousOn_iterDeriv_moving hr hV₁.cont
      (fun x hx=>hclear x hx _ right_mem_uIcc) 0)
  have hC' : ContinuousOn (fun x=>(d x).C) (Icc 0 S) :=
    fun x hx=>(hs.hasDerivWithinAt_frzImg hv hx).continuousWithinAt
  have hO : ContinuousOn (fun x=>(d x).O) (Icc 0 S) :=
    fun x hx=>(hs.hasDerivWithinAt_frzImg hv₀ hx).continuousWithinAt
  have hY : ContinuousOn (fun x=>W₁ x-originalTargetRead W₁ p x) (Icc 0 S) :=
    h.cont₁.continuousOn.sub (fun x hx=>(source_gmap_rates h.cont₁ hu hx).1.continuousWithinAt)
  have hD₁ := hs.continuousOn_dslope_moving hr h.cont₁.continuousOn hV₁.cont
    (fun x hx=>hclear x hx _ left_mem_uIcc) (fun x hx=>hclear x hx _ right_mem_uIcc)
  have hD₂ := continuousOn_second_seed_slope hs hr hV₁.cont hclear
  have hGaps (x : ℝ) (hx : x∈Icc 0 S) := hGap h hV₁ hV₂ hord₁ hord₂ x hx y (Ioc_subset_Icc_self hy)
  have hAC (x : ℝ) (hx : x∈Icc 0 S) : (d x).A-(d x).C≠0 := by
    have hh := hGaps x hx;exact sub_ne_zero.2 (by linarith [hh.1,hh.2.1])
  have hOB (x : ℝ) (hx : x∈Icc 0 S) : (d x).O-(d x).B≠0 := by
    have hh := hGaps x hx;exact sub_ne_zero.2 (by linarith [hh.2.1,hh.2.2.1])
  have hAO (x : ℝ) (hx : x∈Icc 0 S) : (d x).A-(d x).O≠0 := by
    have hh := hGaps x hx;exact sub_ne_zero.2 (by linarith [hh.1,hh.2.1,hh.2.2.1])
  have hR : ContinuousOn (fun x=>(d x).cross) (Icc 0 S) :=
    ((hA.sub hB).mul (hO.sub hC')).div ((hA.sub hC').mul (hO.sub hB))
      (fun x hx=>mul_ne_zero (hAC x hx) (hOB x hx))
  have hData (x : ℝ) (hx : x∈Icc 0 S) := hD h hV₁ hV₂ x hx y (Ioc_subset_Icc_self hy)
  have hRrange (x : ℝ) (hx : x∈Icc 0 S) : (d x).cross∈Icc 0 R := by
    obtain ⟨hA,hB,hC,hO,hF⟩ := hSize h hV₁ hV₂ hord₁ hord₂ x hx y hy
    obtain ⟨hAB,hBC,hCO,-⟩ := hGaps x hx
    obtain ⟨hA1,hB1,hC1,hO1,-,-⟩ := hData x hx
    have hIn {v : ℝ} (hv : v∈Icc m M₀) : v∈Icc m M := ⟨hv.1,hv.2.trans hM₀M⟩
    exact (protected_corner_scalar_bounds hm hM hγ hAB hBC hCO (hA.trans hM₁M) (hB.trans hM₁M)
      (hC.trans hM₁M) (hO.trans hM₁M) (hIn hA1) (hIn hB1) (hIn hC1) (hIn hO1) (hF.trans hM₁M)).2.2.2.1
  have hYpos (x : ℝ) (hx : x∈Icc 0 S) :
      |W₁ x-originalTargetRead W₁ p x|∈Icc l L₀ := by
    have hh := hPar x hx
    rw [←fwdMap_eq_of_isForwardSol h.cont₁ hu hx] at hh
    exact hh.1
  have hcont : ContinuousOn f (Icc 0 S) := by
    unfold f frozenExtendedCorrection
    exact intermediateCorrectionExt_continuousOn hk hk4 hρ hR hA1 hA2 (hA.sub hO) (hA.sub hC') (hO.sub hB)
      (hO.sub hC') hY hD₁ hD₂ (fun x hx=>⟨(hRrange x hx).1,(hRrange x hx).2.trans_lt hR1⟩)
      (fun x hx=>(hm.trans_le (hData x hx).1.1).ne') hAO hAC hOB
      (fun x hx=>abs_pos.1 (hl.trans_le (hYpos x hx).1))
      (fun x hx=>(hm.trans_le (hData x hx).2.2.2.2.1.1).ne')
  refine ⟨hcont,?_⟩
  intro x hx
  obtain ⟨hA,hB,hC,hO,hF⟩ := hSize h hV₁ hV₂ hord₁ hord₂ x hx y hy
  obtain ⟨hAB,hBC,hCO,-⟩ := hGaps x hx
  obtain ⟨hA1,hB1,hC1,hO1,hλ₁,-⟩ := hData x hx
  have hA2b := (Complex.abs_re_le_norm _).trans (hs.norm_deriv2_ownExt_le hx
    (hclear x hx _ left_mem_uIcc) (mem_ball_self (by positivity)))
  have hD2b := second_seed_slope_bound hs hr hx (hclear x hx)
  have hμm : μ≤m := min_le_left _ _
  have hμγ : μ≤γ := (min_le_right _ _).trans (min_le_left _ _)
  have hμl : μ≤l := (min_le_right _ _).trans (min_le_right _ _)
  have hD (u v : ℝ) (hu : |u|≤M₁) (hv : |v|≤M₁) : |u-v|≤2*M := by
    have hh := abs_add_le u (-v)
    rw [←sub_eq_add_neg,abs_neg] at hh
    linarith [hu.trans hM₁M,hv.trans hM₁M]
  unfold f frozenExtendedCorrection
  apply hbound _ _ _ _ _ _ _ _ _ _ (hRrange x hx)
  · rw [abs_of_pos (hm.trans_le hA1.1)];linarith [hA1.2.trans hM₀M]
  · exact hA2b.trans (hderM.trans (by linarith))
  · exact hD _ _ hA hO
  · exact hD _ _ hA hC
  · exact hD _ _ hO hB
  · exact hD _ _ hO hC
  · exact (hYpos x hx).2.trans (hL₀M.trans (by linarith))
  · rw [abs_of_pos (hm.trans_le hλ₁.1)];linarith [hλ₁.2.trans hM₀M]
  · exact hD2b.trans (hderM.trans (by linarith))
  · rw [abs_of_pos (hm.trans_le hA1.1)];exact hμm.trans hA1.1
  · rw [abs_of_nonpos (sub_nonpos.2 (hAB.trans ((by linarith : (d x).B≤(d x).C).trans hCO)))]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.2 (hAB.trans (by linarith : (d x).B≤(d x).C)))]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.2 ((by linarith : (d x).B≤(d x).C).trans hCO))]
    linarith
  · exact hμl.trans (hYpos x hx).1
  · rw [abs_of_pos (hm.trans_le hλ₁.1)];exact hμm.trans hλ₁.1

end IGBlueprint.Lib.N3_2
