import IGBlueprint.Lib.N23_1PoissonBarrier
import IGBlueprint.Lib.N23_1DiskTransition

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib.SphereTopology
attribute [local instance] CurveBorel.sphMetric

/-- Compact boundary subsets angular-null in one extended outer disk
chart are also angular-null in every extended chart of a nested
domain. The Poisson barrier argument uses the actual continuous
boundary values and never assumes an extension of the inner-to-outer
holomorphic transition. -/
theorem volume_null_nested {f g : SphereMap} {U V A : Region}
    (hf : Extended f disc U) (hg : Extended g disc V) (hVU : V ⊆ U)
    (hA : IsCompact A) (hAU : A ⊆ Uᶜ) {q : Sph} (hq : q ∉ U)
    (hnull : volume {θ ∈ Icc (0 : ℝ) fullTurn | f (cpt θ) ∈ A} = 0) :
    volume {θ ∈ Icc (0 : ℝ) fullTurn | g (cpt θ) ∈ A} = 0 := by
  let I := Icc (0 : ℝ) fullTurn
  let E := {θ ∈ I | g (cpt θ) ∈ A}
  have hturn : 0 < fullTurn := by unfold fullTurn; positivity
  have hIfin : volume I ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hEI : E ⊆ I := fun _ h => h.1
  have hEfin : volume E ≠ ⊤ := ne_top_of_le_ne_top hIfin (measure_mono hEI)
  have hc : Continuous cis := by unfold cis; fun_prop
  have hcis (θ : ℝ) : cis θ ∈ closure D := N20_2.mem_closure_D (by rw [cis,Complex.norm_exp_ofReal_mul_I])
  have hDcompact : IsCompact (closure D) := by rw [D,closure_ball _ one_ne_zero]; exact isCompact_closedBall _ _
  have hfc : ContinuousOn (f ∘ pt) (closure D) := hf.2.comp OnePoint.continuous_coe.continuousOn
    (fun z hz => image_closure_subset_closure_image OnePoint.continuous_coe ⟨z,hz,rfl⟩)
  have hgc : ContinuousOn (g ∘ pt) (closure D) := hg.2.comp OnePoint.continuous_coe.continuousOn
    (fun z hz => image_closure_subset_closure_image OnePoint.continuous_coe ⟨z,hz,rfl⟩)
  have hgcirc : Continuous (fun θ : ℝ => g (cpt θ)) :=
    continuousOn_univ.1 (hgc.comp hc.continuousOn (fun t _ => hcis t))
  have hEm : MeasurableSet E := measurableSet_Icc.inter (hA.isClosed.preimage hgcirc).measurableSet
  obtain ⟨h,hhd,hhD,hhe⟩ := exists_disk_transition hf hg hVU hq
  let B := closure D ∩ (f ∘ pt) ⁻¹' A
  have hB : IsCompact B := hDcompact.of_isClosed_subset
    (hfc.preimage_isClosed_of_isClosed isClosed_closure hA.isClosed) inter_subset_left
  have hBc (z : ℂ) (hz : z ∈ B) : ‖z‖ = 1 := by
    have hle : ‖z‖ ≤ 1 := by have hh := hz.1; rwa [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at hh
    have hge : 1 ≤ ‖z‖ := le_of_not_gt fun hlt => hAU hz.2
      (hf.1.2.2.1.mapsTo (mem_image_of_mem pt (mem_ball_zero_iff.2 hlt)))
    exact le_antisymm hle hge
  have hBnull : volume {θ ∈ I | cis θ ∈ B} = 0 := by
    refine le_antisymm ?_ bot_le
    rw [← hnull]
    exact measure_mono fun θ ht => ⟨ht.1,ht.2.2⟩
  change volume E = 0
  by_contra hE0
  have hEn : E.Nonempty := nonempty_iff_ne_empty.2 fun he => hE0 (by rw [he,measure_empty])
  obtain ⟨θ₀,hθ₀⟩ := hEn
  have hBn : B.Nonempty := by
    have hclosed : IsClosed ((f ∘ pt) '' closure D) := (hDcompact.image_of_continuousOn hfc).isClosed
    have hsub : U ⊆ (f ∘ pt) '' closure D := by
      intro y hy
      obtain ⟨u,hu,he⟩ := hf.1.2.2.1.surjOn hy
      obtain ⟨z,hz,rfl⟩ := hu
      exact ⟨z,subset_closure hz,he⟩
    have hcl : closure V ⊆ (f ∘ pt) '' closure D :=
      closure_minimal (hVU.trans hsub) hclosed
    have hmem : g (cpt θ₀) ∈ closure V :=
      (ArcNonconstancy.mapsTo_frontier hg (SectorSeparation.cpt_mem_unitCircle θ₀)).1
    obtain ⟨z,hz,hze⟩ := hcl hmem
    refine ⟨z,hz,?_⟩
    change (f ∘ pt) z ∈ A
    rw [hze]
    exact hθ₀.2
  have hmeasure : 0 < (volume E).toReal := ENNReal.toReal_pos hE0 hEfin
  let ε := (volume E).toReal/(2*fullTurn)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨H,hHd,hHpos,hHsmall,δ,hδ,hHlarge⟩ :=
    exists_poisson_barrier hB hBn hBnull (hhD (mem_ball_self one_pos)) hε
  let O := {z : ℂ | infDist z B < δ ∧ 1-δ < ‖z‖}
  have hO : IsOpen O := (isOpen_lt (continuous_infDist_pt B) continuous_const).inter
    (isOpen_lt continuous_const continuous_norm)
  have hBO : B ⊆ O := fun z hz => ⟨by rw [infDist_zero_of_mem hz]; exact hδ,
    by rw [hBc z hz]; linarith⟩
  let K := closure D \ O
  have hK : IsCompact K := hDcompact.diff hO
  have hKf : IsCompact ((f ∘ pt) '' K) := hK.image_of_continuousOn (hfc.mono diff_subset)
  have hAK : A ⊆ ((f ∘ pt) '' K)ᶜ := by
    intro y hy
    rintro ⟨z,hz,rfl⟩
    exact hz.2 (hBO ⟨hz.1,hy⟩)
  obtain ⟨η,hη,hηK⟩ := hA.exists_thickening_subset_open hKf.isClosed.isOpen_compl hAK
  obtain ⟨κ,hκ,hκg⟩ := Metric.uniformContinuousOn_iff.1
    (hDcompact.uniformContinuousOn_of_continuous hgc) η hη
  let r : ℝ := 1-min (1/2) (κ/2)
  have hr : 0 < r := by dsimp [r]; linarith [min_le_left (1/2 : ℝ) (κ/2)]
  have hr1 : r < 1 := by
    dsimp [r]
    have := lt_min (show (0 : ℝ) < 1/2 by norm_num) (show 0 < κ/2 by positivity)
    linarith
  have hrκ : 1-r < κ := by dsimp [r]; linarith [min_le_right (1/2 : ℝ) (κ/2)]
  let Z (θ : ℝ) := (r : ℂ)*cis θ
  have hZD (θ : ℝ) : Z θ ∈ D := by
    apply mem_ball_zero_iff.2
    dsimp [Z]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,cis,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact hr1
  have hZC : Continuous Z := continuous_const.mul hc
  have hdist (θ : ℝ) : dist (Z θ) (cis θ) < κ := by
    rw [dist_eq_norm]
    dsimp [Z]
    rw [show (r : ℂ)*cis θ-cis θ = ((r : ℂ)-1)*cis θ by ring,norm_mul,
      show ‖cis θ‖ = 1 by rw [cis,Complex.norm_exp_ofReal_mul_I],mul_one,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.2 hr1)]
    linarith
  have hhO (θ : ℝ) (hθ : θ ∈ E) : h (Z θ) ∈ O := by
    have hd := hκg _ (subset_closure (hZD θ)) _ (hcis θ) (hdist θ)
    have htarget : g (pt (Z θ)) ∈ thickening η A := mem_thickening_iff.2 ⟨g (cpt θ),hθ.2,hd⟩
    have hout := hηK htarget
    by_contra hn
    exact hout ⟨h (Z θ),⟨subset_closure (hhD (hZD θ)),hn⟩,hhe _ (hZD θ)⟩
  let U0 : ℂ → ℂ := H ∘ h
  have hU0d : DifferentiableOn ℂ U0 D := hHd.comp hhd hhD
  let P : ℝ → ℝ := fun θ => (U0 (Z θ)).re
  have hPc : Continuous P := Complex.continuous_re.comp
    (continuousOn_univ.1 (hU0d.continuousOn.comp hZC.continuousOn fun θ _ => hZD θ))
  have hPi : IntegrableOn P I := hPc.continuousOn.integrableOn_compact isCompact_Icc
  have hPpos (θ : ℝ) : 0 ≤ P θ := hHpos _ (hhD (hZD θ))
  have hPlarge (θ : ℝ) (hθ : θ ∈ E) : 1/2 ≤ P θ :=
    hHlarge _ (hhD (hZD θ)) (hhO θ hθ).1 (hhO θ hθ).2
  have hsub : closedBall (0 : ℂ) |r| ⊆ D := fun a ha => mem_ball_zero_iff.2
    ((mem_closedBall_zero_iff.1 ha).trans_lt (by rwa [abs_of_pos hr]))
  have hU0closed : DiffContOnCl ℂ U0 (ball 0 |r|) :=
    (hU0d.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
  have hmean := hU0closed.circleAverage
  have hU0int : CircleIntegrable U0 0 r :=
    (hU0d.continuousOn.mono (sphere_subset_closedBall.trans hsub)).circleIntegrable'
  have hmeanRe : Real.circleAverage (fun z => (U0 z).re) 0 r = (U0 0).re := by
    change Real.circleAverage (Complex.reCLM ∘ U0) 0 r = _
    rw [Complex.reCLM.circleAverage_comp_comm hU0int,hmean]
    rfl
  have hmeanI : (∫ θ in I, P θ) = fullTurn*(H (h 0)).re := by
    rw [Real.circleAverage_def,smul_eq_mul] at hmeanRe
    have he : ∫ θ in (0 : ℝ)..2*π, (U0 (circleMap 0 r θ)).re = ∫ θ in I, P θ := by
      rw [show I = Icc 0 (2*π) from rfl,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
        (by positivity : (0 : ℝ) ≤ 2*π)]
      apply intervalIntegral.integral_congr
      intro θ _
      change (U0 (circleMap 0 r θ)).re = P θ
      rw [circleMap_zero]
      rfl
    rw [he] at hmeanRe
    change fullTurn⁻¹ * (∫ θ in I, P θ) = (H (h 0)).re at hmeanRe
    calc
      _ = fullTurn*(fullTurn⁻¹*(∫ θ in I, P θ)) := by rw [← mul_assoc,mul_inv_cancel₀ hturn.ne',one_mul]
      _ = _ := by rw [hmeanRe]
  have hlow := setIntegral_mono_on (integrableOn_const hEfin (C := (1/2 : ℝ)))
    (hPi.mono_set hEI) hEm hPlarge
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,measureReal_def] at hlow
  have hle := hlow.trans (setIntegral_mono_set hPi (ae_of_all _ hPpos) (ae_of_all _ hEI))
  rw [hmeanI] at hle
  have hbad := mul_lt_mul_of_pos_left hHsmall hturn
  dsimp [ε] at hbad
  nlinarith [(div_mul_cancel₀ (volume E).toReal (show 2*fullTurn ≠ 0 by positivity))]

end IGBlueprint.Lib.N23_1
