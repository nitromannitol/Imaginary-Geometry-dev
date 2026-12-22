import IGBlueprint.Lib.N35_3TurnGreen
import IGBlueprint.Lib.N35_2ExpandedJoint
import IGBlueprint.Lib.N35_2Legal
import IGBlueprint.Lib.N27_5BankProper
import IGBlueprint.Lib.N27_5BankValue
/-!
# Node 35.3: the disk kernel of a turned word
`kernel_turn35`: if the word `a` is the word `a'` turned through `c` and the harmonic means agree up
to the rotation and the constant `κ`, then the disk kernel of `a` is the image of the kernel of
`a'`.  Both kernels are put on one space over the radial path of `a'`; at each deterministic time
the two conditional Gaussian laws agree, hence so do the joint laws of the stopped path and the
field, and these determine the kernel.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N35_3
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N21_2
  IGBlueprint.Lib.N35_2 IGBlueprint.Lib.OneRad LQGMetric
open SupercriticalConformalCovariance ZBConformal

variable {a a' : CircleWord} {c : ℝ} {σ : a.Idx → a'.Idx}

/-- The predictable sums depend only on the integrand, the integrator and the horizon. -/
theorem predictableSum_congr {Ω Ω' : Type} {p : Ω → ℝ≥0 → ℝ} {p' : Ω' → ℝ≥0 → ℝ}
    {X : ℝ≥0 → Ω → ℝ} {X' : ℝ≥0 → Ω' → ℝ} {τ : Ω → ℝ≥0∞} {τ' : Ω' → ℝ≥0∞} {ω : Ω} {ω' : Ω'}
    (hp : ∀ u, p ω u = p' ω' u) (hX : ∀ u, X u ω = X' u ω') (hτ : τ ω = τ' ω') (n : ℕ) :
    predictableSum p X τ n ω = predictableSum p' X' τ' n ω' := by
  unfold predictableSum
  simp only [hp, hX, hτ]

theorem turn_against (m : ℂ → ℝ) (φ : DiskTest) :
    against m (confPushTest (rot_conf c) φ) = ∫ z, m (cis (-c)*z)*φ z :=
  integral_mul_confPushTest (rot_conf c) φ m

/-- The mean of the word against a test function, moved to the turned word. -/
theorem turn_harmonic {K C C' κ : ℝ}
    (hm : ∀ z, a.harmonic K C z = a'.harmonic K C' (cis (-c)*z) + κ) (φ : DiskTest) :
    against (a.harmonic K C) φ =
      against (a'.harmonic K C') (confPushTest (rot_conf c) φ) + ∫ z, κ*φ z := by
  rw [turn_against]
  have h1 : ContinuousOn (fun z => a'.harmonic K C' (cis (-c)*z)) (points dWin) := by
    intro z hz
    have hz' : ‖cis (-c)*z‖ < 1 := mem_ball_zero_iff.1 (rot_mem (mem_dWin.1 hz))
    have hne (x : ℝ) : cis (-c)*z ≠ cis x := by
      intro h
      rw [h, norm_cis] at hz'
      exact lt_irrefl _ hz'
    have h2 : ContinuousAt (a'.harmonic K C') (cis (-c)*z) :=
      N27_5.harmonic_continuousAt a' K C' hz'.le (hne _) fun i => hne _
    exact (h2.comp (f := fun w : ℂ => cis (-c)*w)
      (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
  rw [← integral_add (N4_6FieldCompose.integrable_mul_test h1 φ)
    (N4_6FieldCompose.integrable_mul_test continuousOn_const φ)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change a.harmonic K C z*φ z = a'.harmonic K C' (cis (-c)*z)*φ z + κ*φ z
  rw [hm z, add_mul]

/-- On a common space the two conditional means correspond to each other. -/
theorem turn_mean {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {P₁ P₂ : Measure DiskPair}
    {f₁ f₂ : Ω → DiskPair} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hQ₁ : Q.map f₁ = P₁) (hQ₂ : Q.map f₂ = P₂) {K C C' κ : ℝ} (hs : Splits a a' c σ)
    (hm : ∀ z, a.harmonic K C z = a'.harmonic K C' (cis (-c)*z) + κ) (t : ℝ≥0)
    (hc₁ : ∀ᵐ x ∂P₁, x.1 ∈ RadTransfer.Cont) (hc₂ : ∀ᵐ x ∂P₂, x.1 ∈ RadTransfer.Cont)
    (he : ∀ᵐ x ∂Q, (f₁ x).1 = turnCore a a' c σ (f₂ x).1)
    {M₁ M₂ : DiskPair → DiskField} (hM₁ : AEMeasurable M₁ P₁) (hM₂ : AEMeasurable M₂ P₂)
    (h₁ : FieldMartAt P₁ (fun u x => x.1.innovation a K 0 u) (fun _ => (t:ℝ≥0∞))
      (fun x u => x.1.poisson u) (a.harmonic K C) (fun x => x.1.residual t) M₁)
    (h₂ : FieldMartAt P₂ (fun u x => x.1.innovation a' K 0 u) (fun _ => (t:ℝ≥0∞))
      (fun x u => x.1.poisson u) (a'.harmonic K C') (fun x => x.1.residual t) M₂) :
    M₁ ∘ f₁ =ᵐ[Q] fun x => rotField c κ (M₂ (f₂ x)) := by
  have hEq (φ : DiskTest) : ∀ᵐ x ∂Q, M₁ (f₁ x) φ = rotField c κ (M₂ (f₂ x)) φ := by
    let ψ : DiskTest := confPushTest (rot_conf c) φ
    let F (w : CircleWord) (θ : DiskTest) n :=
      predictableSum (fun x : DiskPair => fun u => against (x.1.poisson u) θ)
        (fun u x => x.1.innovation w K 0 u) (fun _ => (t:ℝ≥0∞)) n
    let g₁ (x : DiskPair) := against (a.harmonic K C) φ-M₁ x φ
    let g₂ (x : DiskPair) := against (a'.harmonic K C') ψ-M₂ x ψ
    have hm₁ : AEMeasurable g₁ P₁ :=
      aemeasurable_const.sub ((measurable_distOn_apply φ).comp_aemeasurable hM₁)
    have hm₂ : AEMeasurable g₂ P₂ :=
      aemeasurable_const.sub ((measurable_distOn_apply ψ).comp_aemeasurable hM₂)
    have hl₁ : TendstoInMeasure Q (fun n => F a φ n ∘ f₁) atTop (g₁ ∘ f₁) :=
      (tendstoInMeasure_map_iff_ae hf₁
        (fun n => hQ₁.symm ▸ fusion_raw_sum_aemeasurable (q := K) (b := 0) hc₁ t φ n)
        (hQ₁.symm ▸ hm₁)).1 (hQ₁.symm ▸ h₁.1 φ)
    have hl₂ : TendstoInMeasure Q (fun n => F a' ψ n ∘ f₂) atTop (g₂ ∘ f₂) :=
      (tendstoInMeasure_map_iff_ae hf₂
        (fun n => hQ₂.symm ▸ fusion_raw_sum_aemeasurable (q := K) (b := 0) hc₂ t ψ n)
        (hQ₂.symm ▸ hm₂)).1 (hQ₂.symm ▸ h₂.1 ψ)
    have hsum (n : ℕ) : F a' ψ n ∘ f₂ =ᵐ[Q] F a φ n ∘ f₁ := by
      filter_upwards [he] with x hx
      change F a' ψ n (f₂ x) = F a φ n (f₁ x)
      refine predictableSum_congr (ω := f₂ x) (ω' := f₁ x) (fun u => ?_) (fun u => ?_) (by rfl) n
      · change against ((f₂ x).1.poisson u) ψ = against ((f₁ x).1.poisson u) φ
        rw [hx, turn_against]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        change _ = (turnCore a a' c σ (f₂ x).1).poisson u z*φ z
        rw [turn_poisson]
      · change (f₂ x).1.innovation a' K 0 u = (f₁ x).1.innovation a K 0 u
        rw [hx, turn_innovation hs]
    have hl₂' := hl₂.congr hsum (Filter.EventuallyEq.rfl)
    filter_upwards [tendstoInMeasure_ae_unique hl₁ hl₂'] with x hx
    change against (a.harmonic K C) φ-M₁ (f₁ x) φ =
      against (a'.harmonic K C') ψ-M₂ (f₂ x) ψ at hx
    rw [turn_harmonic hm φ] at hx
    rw [rotField_apply]
    change M₁ (f₁ x) φ = M₂ (f₂ x) ψ + ∫ z, κ*φ z
    change against (a'.harmonic K C') ψ + (∫ z, κ*φ z) - M₁ (f₁ x) φ = _ at hx
    linarith
  filter_upwards [ae_all_iff.2 (fun d : CoordJ => hEq (comb dWin d))] with x hx
  apply injective_pairJ dWin
  funext d
  exact hx d

/-- The field moved back and forth. -/
def turnBack (c κ : ℝ) (x : DiskPair) : DiskPair := (x.1, rotField c κ x.2)

theorem measurable_turnBack (c κ : ℝ) : Measurable (turnBack c κ) :=
  measurable_fst.prodMk ((measurable_rotField c κ).comp measurable_snd)

theorem turnBack_back (c κ : ℝ) (x : DiskPair) : turnBack (-c) (-κ) (turnBack c κ x) = x := by
  refine Prod.ext rfl ?_
  have h := rotField_back (-c) (-κ) x.2
  rwa [neg_neg, neg_neg] at h

/-- The kernel of `a` is the image of the kernel of `a'` under the rotation. -/
theorem kernel_turn35 {K C C' κ : ℝ} (hK : 0 < K) (ha : a.legal) (ha' : a'.legal)
    (hs : Splits a a' c σ)
    (hm : ∀ z, a.harmonic K C z = a'.harmonic K C' (cis (-c)*z) + κ)
    (hr : radial K (0/Real.sqrt K) a =
      (radial K (0/Real.sqrt K) a').map (turnRadial a a' c σ)) :
    diskK K 0 C a =
      (diskK K 0 C' a').map fun x => (turnRadial a a' c σ x.1,rotField c κ x.2) := by
  let P₁ := diskK K 0 C a
  let P₂ := diskK K 0 C' a'
  let T : DiskPair → DiskPair := fun x => (turnRadial a a' c σ x.1,rotField c κ x.2)
  have hTr := measurable_turnRadial a a' c σ
  have hT : Measurable T :=
    (hTr.comp measurable_fst).prodMk ((measurable_rotField c κ).comp measurable_snd)
  obtain ⟨hP₁,hpath₁,hcont₁,M₁,hM₁⟩ := diskK_live_stops (b := 0) (C := C) hK ha
  obtain ⟨hP₂,hpath₂,hcont₂,M₂,hM₂⟩ := diskK_live_stops (b := 0) (C := C') hK ha'
  letI : IsProbabilityMeasure P₁ := hP₁
  letI : IsProbabilityMeasure P₂ := hP₂
  have hMap : P₁.map Prod.fst = P₂.map (turnRadial a a' c σ ∘ Prod.fst) := by
    rw [← Measure.map_map hTr measurable_fst, hpath₁, hpath₂, hr]
  -- validity of the two paths
  have hval : ∀ᵐ x ∂P₂, x.1.valid ∧ (turnRadial a a' c σ x.1).valid := by
    have h1 : ∀ᵐ r ∂P₂.map Prod.fst, r.life = ⊤ ∧ r.valid := by
      rw [show P₂.map Prod.fst = _ from hpath₂]
      exact legal_radial_global hK ha'
    have h2 : ∀ᵐ r ∂P₂.map (turnRadial a a' c σ ∘ Prod.fst), r.life = ⊤ ∧ r.valid := by
      rw [← hMap, show P₁.map Prod.fst = _ from hpath₁]
      exact legal_radial_global hK ha
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1,
      ae_of_ae_map (hTr.comp measurable_fst).aemeasurable h2] with x hx hy
    exact ⟨hx.2, hy.2⟩
  -- the field of the second kernel, turned
  let P₂' := P₂.map (turnBack c κ)
  have hS := measurable_turnBack c κ
  have hS' := measurable_turnBack (-c) (-κ)
  haveI : IsProbabilityMeasure P₂' :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
  have hback : P₂'.map (turnBack (-c) (-κ)) = P₂ := by
    change (P₂.map (turnBack c κ)).map (turnBack (-c) (-κ)) = P₂
    rw [Measure.map_map hS' hS,
      show turnBack (-c) (-κ) ∘ turnBack c κ = id from funext (turnBack_back c κ), Measure.map_id]
  have hgood : ∀ᵐ x ∂P₂', (x.1 ∈ RadTransfer.Cont ∧ x.1.life = ⊤) ∧ x.1.valid ∧
      (turnRadial a a' c σ x.1).valid := by
    have h : ∀ᵐ x ∂P₂'.map (turnBack (-c) (-κ)), (x.1 ∈ RadTransfer.Cont ∧ x.1.life = ⊤) ∧
        x.1.valid ∧ (turnRadial a a' c σ x.1).valid := by
      rw [hback]
      exact hcont₂.and hval
    exact ae_of_ae_map hS'.aemeasurable h
  have hG (t : ℝ≥0) : GreenGiven P₂' (readSigma P₂' fun x => x.1.record a' t) Prod.snd
      (fun x => rotField c κ (M₂ x.1 t)) (fun x => (turnRadial a a' c σ x.1).residual t) := by
    have h1 : GreenGiven (P₂'.map (turnBack (-c) (-κ)))
        (readSigma (P₂'.map (turnBack (-c) (-κ))) fun x : DiskPair => x.1.record a' t) Prod.snd
        (fun x => M₂ x.1 t) (fun x => x.1.residual t) := by
      rw [hback]
      exact (hM₂ t).1
    have h2 := N27_5.greenGiven_pull_law hS' ((measurable_fixed_record a' t).comp measurable_fst)
      measurable_snd h1
    have h3 := rot_greenGiven c κ (A' := fun x => (turnRadial a a' c σ x.1).residual t) h2 ?_
    · have e : (fun x : DiskPair => rotField c κ (turnBack (-c) (-κ) x).2) = Prod.snd :=
        funext fun x => rotField_back c κ x.2
      rw [e] at h3
      exact h3
    · filter_upwards [hgood] with x hx
      have hx3 := hx.2.2
      change IsOpen (x.1.residual t) ∧ _ ∧ _ ∧ _ = x.1.residual t
      rw [turnRadial_eq a a' c σ hx.1.1] at hx3 ⊢
      exact turn_valid hx.1.1.1 hx.1.2 hx.2.1 hx3 t
  -- one space for both kernels
  obtain ⟨Q,hQ,hQ₂,hQ₁⟩ := lift_coupling (P:=P₂) (T:=P₁)
    (hTr.comp measurable_fst).aemeasurable hMap
  letI := hQ
  let f₁ (x : DiskPair × DiskField) : DiskPair := (turnRadial a a' c σ x.1.1,x.2)
  let f₂ : DiskPair × DiskField → DiskPair := Prod.fst
  let f₂' : DiskPair × DiskField → DiskPair := turnBack c κ ∘ f₂
  have hf₁ : Measurable f₁ := (hTr.comp measurable_fst.fst).prodMk measurable_snd
  have hf₂ : Measurable f₂ := measurable_fst
  have hf₂' : Measurable f₂' := hS.comp hf₂
  have hQ₂' : Q.map f₂' = P₂' := by
    rw [← Measure.map_map hS hf₂, show Q.map f₂ = P₂ from hQ₂]
  have he : ∀ᵐ x ∂Q, (f₁ x).1 = turnCore a a' c σ (f₂ x).1 := by
    have hh : ∀ᵐ x ∂Q.map f₂, x.1 ∈ RadTransfer.Cont ∧ x.1.life = ⊤ := by
      rw [show Q.map f₂ = P₂ from hQ₂]
      exact hcont₂
    exact (ae_of_ae_map hf₂.aemeasurable hh).mono fun x hx => turnRadial_eq a a' c σ hx.1
  let P₃ := P₂.map T
  haveI : IsProbabilityMeasure P₃ :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hc₃ : ∀ᵐ x ∂P₃, x.1 ∈ RadTransfer.Cont ∧ x.1.life = ⊤ := by
    apply (ae_map_iff hT.aemeasurable ((RadTransfer.measurableSet_cont.inter
      (measurableSet_eq_fun OneUnique.measurable_life measurable_const)).preimage
        measurable_fst)).2
    filter_upwards [hcont₂] with x hx
    change turnRadial a a' c σ x.1 ∈ _ ∧ (turnRadial a a' c σ x.1).life = ⊤
    rw [turnRadial_eq a a' c σ hx.1]
    exact ⟨turnCore_cont a a' c σ hx.1,hx.2⟩
  change P₁ = P₃
  apply jointRead_eq_of_record _ hcont₁ hc₃
  intro t
  have hmean := turn_mean hf₁ hf₂ hQ₁ hQ₂ hs hm t
    (hcont₁.mono fun _ h => h.1) (hcont₂.mono fun _ h => h.1) he
    (hM₁ t).1.1 (hM₂ t).1.1 (hM₁ t).2 (hM₂ t).2
  have hrec : (fun x : DiskPair => x.1.record a t) ∘ f₁ =ᵐ[Q]
      turnRecord a a' c σ t ∘ (fun x : DiskPair => x.1.record a' t) ∘ f₂' :=
    he.mono fun x hx => by
      change (f₁ x).1.record a t = turnRecord a a' c σ t ((f₂ x).1.record a' t)
      rw [hx, record_turn]
  have hcmp := common_record_field_eq (Q := Q) hf₁ hf₂' hQ₁ hQ₂'
    ((measurable_fixed_record a t).comp measurable_fst)
    ((measurable_fixed_record a' t).comp measurable_fst)
    (measurable_turnRecord t) hrec (M₂ := fun x => rotField c κ (M₂ x.1 t)) hmean
    (A₂ := fun x => (turnRadial a a' c σ x.1).residual t) (Filter.EventuallyEq.rfl)
    (hM₁ t).1 (hG t)
  let G (x : RMk.Rec × DiskField) := (x.1.2.1,x.2)
  have hGm : Measurable G := measurable_fst.snd.fst.prodMk measurable_snd
  have h' := congrArg (fun μ : Measure (RMk.Rec × DiskField) => μ.map G) hcmp
  have hR₁ : Measurable (fun x : DiskPair => (x.1.record a t,x.2)) :=
    ((measurable_fixed_record a t).comp measurable_fst).prodMk measurable_snd
  have hR₂ : Measurable (fun x : DiskPair => (turnRecord a a' c σ t (x.1.record a' t),x.2)) :=
    ((measurable_turnRecord t).comp
      ((measurable_fixed_record a' t).comp measurable_fst)).prodMk measurable_snd
  change (P₁.map (fun x : DiskPair => (x.1.record a t,x.2))).map G =
    (P₂'.map (fun x : DiskPair => (turnRecord a a' c σ t (x.1.record a' t),x.2))).map G at h'
  rw [Measure.map_map hGm hR₁,Measure.map_map hGm hR₂] at h'
  change P₁.map (fun x => (x.1.past t,x.2)) =
    (P₂.map (turnBack c κ)).map
      (fun x => ((turnRecord a a' c σ t (x.1.record a' t)).2.1,x.2)) at h'
  have hR₃ : Measurable (fun x : DiskPair =>
      ((turnRecord a a' c σ t (x.1.record a' t)).2.1,x.2)) := hGm.comp hR₂
  rw [h', Measure.map_map hR₃ hS]
  have hpast : Measurable (fun x : DiskPair => (x.1.past t,x.2)) :=
    ((measurable_radial_past t).comp measurable_fst).prodMk measurable_snd
  change _ = (P₂.map T).map (fun x : DiskPair => (x.1.past t,x.2))
  rw [Measure.map_map hpast hT]
  apply Measure.map_congr
  filter_upwards [hcont₂] with x hx
  change ((turnRecord a a' c σ t (x.1.record a' t)).2.1,rotField c κ x.2) =
    ((turnRadial a a' c σ x.1).past t,rotField c κ x.2)
  rw [turnRadial_eq a a' c σ hx.1,← record_turn]
  rfl

end IGBlueprint.Lib.N35_3
