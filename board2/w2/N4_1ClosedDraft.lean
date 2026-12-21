import IGBlueprint.Lib.N4_1ConditionalTerminalCovRead
import IGBlueprint.Lib.N4_5ZO
import IGBlueprint.Lib.N4_1ConditionalTerminalMean
import IGBlueprint.Lib.N4_1ConditionalActual

/-! Actual covariance of the complement of the closed stopped trace,
including thresholds at the original lifetime. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand N4_5ZO N4_5L
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
  {N : Nest} {A : Launch}

/-- The trace covariance is left continuous also when the limiting
capacity is the finite lifetime. -/
theorem greenCov_closed_left {a : Stage} (ha : a.generated) {t₀ : ℝ≥0∞}
    (hfin : t₀ ≠ ⊤) (ht : t₀ ≤ a.life) {t : ℕ → ℝ≥0∞}
    (hmono : Monotone t) (hle : ∀ n, t n ≤ t₀)
    (hlim : Tendsto t atTop (𝓝 t₀)) (φ : HTest) :
    Tendsto (fun n => greenCov (offAt a (t n)) φ φ) atTop
      (𝓝 (greenCov (offAt a t₀) φ φ)) := by
  by_cases hex : ∃ n, t n = t₀
  · obtain ⟨n,hn⟩ := hex
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n,fun m hm => ?_⟩)
    change greenCov (offAt a t₀) φ φ = greenCov (offAt a (t m)) φ φ
    rw [le_antisymm (hle m) (hn ▸ hmono hm)]
  · push Not at hex
    let s := t₀.toNNReal
    have hs : (s:ℝ≥0∞) = t₀ := ENNReal.coe_toNNReal hfin
    have hsle : (s:ℝ≥0∞) ≤ a.life := by rw [hs]; exact ht
    have hlt (n : ℕ) : t n < (s:ℝ≥0∞) := by rw [hs]; exact lt_of_le_of_ne (hle n) (hex n)
    have hlim' : Tendsto t atTop (𝓝 (s:ℝ≥0∞)) := by rw [hs]; exact hlim
    have h := N4_5Q.traceCov (kill a s) (generated_kill ha hsle) t hmono hlt hlim' φ
    have e1 : ∀ n, offAt (kill a s) (t n) = offAt a (t n) :=
      fun n => offAt_kill a s (hlt n).le
    have e2 : QuantumZipper.zeroGFFTestCov (N4_5K.offTr (kill a s).path) φ φ =
        greenCov (offAt a t₀) φ φ := by
      show QuantumZipper.zeroGFFTestCov _ φ φ = QuantumZipper.zeroGFFTestCov _ φ φ
      rw [offTr_kill ha hsle,hs]
    simp only [e1] at h
    rw [e2] at h
    exact h

/-- The actual terminal bracket is the Green covariance on the entire
open complement of the closed stopped trace. -/
theorem vcov_eq_terminal_greenCov (hC : SignedCoupling q A.word P F X B h)
    (hgen : ∀ᵐ ω ∂P, (X ω).generated)
    {τ : ℕ → Ω → ℝ≥0∞} {σ : Ω → ℝ≥0∞}
    (hτζ : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life)
    (hσ : ∀ᵐ ω ∂P, σ ω ≠ ⊤ ∧ σ ω ≤ (X ω).life)
    (hmono : Monotone τ) (hle : ∀ n, τ n ≤ σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω))) (φ ψ : HTest) :
    ∀ᵐ ω ∂P, vcov P X σ φ ψ ω = greenCov (offAt (X ω) (σ ω)) φ ψ := by
  have hself (ξ : HTest) : ∀ᵐ ω ∂P, vcov P X σ ξ ξ ω = greenCov (offAt (X ω) (σ ω)) ξ ξ := by
    filter_upwards [hgen,hσ,hlim,ae_all_iff.2 (fun n => vcov_eq_greenCov hC (hτζ n) ξ ξ)]
      with ω hg hs hl he
    have hV := vcov_tendsto_stop hC (fun n m hnm => hmono hnm ω) (fun n => hle n ω) hl ξ ξ
    have hG := greenCov_closed_left hg hs.1 hs.2 (fun n m hnm => hmono hnm ω) (fun n => hle n ω) hl ξ
    exact tendsto_nhds_unique (hV.congr fun n => he n) hG
  filter_upwards [hself φ,hself ψ,hself (φ+ψ),hgen,hσ] with ω hφ hψ hsum hg hs
  let W := offAt (X ω) (σ ω)
  have hW : IsOpen W := by
    let s := (σ ω).toNNReal
    have es : (s:ℝ≥0∞) = σ ω := ENNReal.coe_toNNReal hs.1
    have hle' : (s:ℝ≥0∞) ≤ (X ω).life := by rw [es]; exact hs.2
    have e := offTr_kill hg hle'
    rw [es] at e
    change IsOpen (offAt (X ω) (σ ω))
    rw [← e]
    exact (N4_5K.offTr (kill (X ω) s).path).isOpen
  have hWH : W ⊆ H := sdiff_subset
  have hv : vcov P X σ (φ+ψ) (φ+ψ) ω =
      vcov P X σ φ φ ω + vcov P X σ ψ ψ ω + 2*vcov P X σ φ ψ ω := by
    rw [vcov_add_left hC,vcov_add_right hC,vcov_add_right hC]
    rw [vcov_comm σ ψ φ]
    ring
  have hgreen : greenCov W (φ+ψ) (φ+ψ) = greenCov W φ φ + greenCov W ψ ψ+2*greenCov W φ ψ := by
    change QuantumZipper.zeroGFFTestCov W (⇑(φ+ψ : HTest)) (⇑(φ+ψ : HTest)) =
      QuantumZipper.zeroGFFTestCov W φ φ+QuantumZipper.zeroGFFTestCov W ψ ψ+
        2*QuantumZipper.zeroGFFTestCov W φ ψ
    rw [InteractingSLE.LocalExt.zeroGFFTestCov_add_left hW hWH (φ+ψ) φ ψ,
      InteractingSLE.LocalExt.zeroGFFTestCov_add_right hW hWH φ φ ψ,
      InteractingSLE.LocalExt.zeroGFFTestCov_add_right hW hWH ψ φ ψ,
      InteractingSLE.LocalExt.zeroGFFTestCov_comm hW hWH ψ φ]
    ring
  change vcov P X σ φ φ ω = greenCov W φ φ at hφ
  change vcov P X σ ψ ψ ω = greenCov W ψ ψ at hψ
  change vcov P X σ (φ+ψ) (φ+ψ) ω = greenCov W (φ+ψ) (φ+ψ) at hsum
  rw [hv,hgreen,hφ,hψ] at hsum
  linarith

end IGBlueprint.Lib.N4_1

/-! The actual full closed launch record, including a force threshold
at death, has the terminal Gaussian conditional field law. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex LQGMetric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
  {N : Nest} {A : Launch}

/-- The actual terminal predictable sum and exact Green bracket are those
of the same stopped conditional mean. -/
theorem terminal_fieldMartAt (hC : SignedCoupling q A.word P F X B h)
    (r : RecordedDrive A.word X) {σ : Ω → ℝ≥0∞}
    (hσ : IsStoppingTime (driveInfo P A.word X r) σ) (hfin : ∀ᵐ ω ∂P, σ ω ≠ ⊤)
    {M : Ω → HField}
    (hmean : ∀ φ : HTest, (fun ω => M ω φ) =ᵐ[P]
      fun ω => meanD A.word q φ-ilimF hC (isStoppingTime_filt hC r hσ) φ ω)
    (hcov : ∀ φ ψ : HTest, ∀ᵐ ω ∂P, vcov P X σ φ ψ ω =
      greenCov (H \ (H ∩ (X ω).track (σ ω).toNNReal)) φ ψ) :
    FieldMartAt P B σ (fun ω => chordPoisson (X ω).toDrive) (A.word.mean q)
      (fun ω => H \ (H ∩ (X ω).track (σ ω).toNNReal)) M := by
  refine ⟨fun φ => ?_,fun φ ψ => ?_⟩
  · have hσF := isStoppingTime_filt hC r hσ
    have hl := (ilim_spec hC r hσ φ).2.2
    have hII : ilim hC r hσ φ =ᵐ[P] ilimF hC hσF φ :=
      ae_eq_of_tendsto_eLpNorm (ilim_spec hC r hσ φ).1 (ilimF_spec hC hσF φ).1
        (memLp_predSum hC hσF φ) (ilim_spec hC r hσ φ).2.1 (ilimF_spec hC hσF φ).2.1
    refine hl.congr_right ?_
    filter_upwards [hII,hmean φ] with ω h1 h2
    rw [h1,h2,against,← meanD_apply]
    ring
  · filter_upwards [vcov_eq_actual_bracket hC hfin φ ψ,hcov φ ψ] with ω h1 h2
    linarith

/-- Exact joint Gaussian conditional law of the original closed launch
experiment, read from its full directed middle/inner cap record. -/
theorem launch_conditional_closed (hq : 0 < q) (hN : N.valid) (hA : A.valid N)
    (hC : SignedCoupling q A.word P F X B h) [IsProbabilityMeasure P]
    (hgen : ∀ᵐ ω ∂P, (X ω).generated)
    (r : RecordedDrive A.word X) {τ : ℕ → Ω → ℝ≥0∞}
    (hτ : ∀ n, IsStoppingTime (driveInfo P A.word X r) (τ n))
    (hτζ : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life)
    (hmono : Monotone τ) {σ : Ω → ℝ≥0∞}
    (hσ : IsStoppingTime (driveInfo P A.word X r) σ)
    (hσζ : ∀ᵐ ω ∂P, σ ω ≠ ⊤ ∧ σ ω ≤ (X ω).life)
    (hle : ∀ n, τ n ≤ σ) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω))) :
    ∃ push : Test N.middle.inside →ₗ[ℝ] HTest,
      (∀ φ, tsupport (push φ : ℂ → ℝ) ⊆ localCoord A.embed '' points N.middle.inside) ∧
      (∀ u φ, against u (push φ) = against (u ∘ localCoord A.embed) φ) ∧
      (∀ T φ, A.localField N q T φ = T (push φ) + against (fun z => -chi q * A.arg z) φ) ∧
      ∀ (Z : Ω → Curve), Measurable[⨆ n, (hτ n).measurableSpace] Z →
        ∀ (hLaw : letI := mΩ; P.map (fun ω => (Z ω,A.localField N q (h ω))) = A.experiment N q),
        ∀ (T : Curve → ℝ≥0), Measurable T → (∀ᵐ ω ∂P, (T (Z ω):ℝ) = (σ ω).toReal) →
        ∀ (a : CoordJ → Curve → ℝ → ℝ), (∀ j, Measurable (fun p : Curve × ℝ => a j p.1 p.2)) →
          (∀ j, ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (Ioc 0 (σ ω).toReal)),
            a j (Z ω) u = against (chordPoisson (X ω).toDrive u.toNNReal) (push (comb N.middle.inside j))) →
        ∀ (b : Curve → ℝ≥0 → ℝ), (∀ t, Measurable (fun c => b c t)) →
          (∀ t : ℝ≥0, ∀ᵐ ω ∂P, b (Z ω) t = B (min (σ ω) (t : ℝ≥0∞)).toNNReal ω) →
        letI := mΩ
        letI : IsFiniteMeasure (A.experiment N q) := by rw [← hLaw]; infer_instance
        ∃ (M₀ : Curve → Fld N.middle.inside) (C : Curve → CoordJ → CoordJ → ℝ),
          Measurable M₀ ∧ (∀ i j, Measurable fun c => C c i j) ∧
          (∀ φ : Test N.middle.inside, TendstoInMeasure P
            (predictableSum (fun ω t => against (chordPoisson (X ω).toDrive t) (push φ)) B σ) atTop
            (fun ω => against (A.word.mean q) (push φ)+against (fun z => -chi q * A.arg z) φ-M₀ (Z ω) φ)) ∧
          (∀ i j, ∀ᵐ ω ∂P, C (Z ω) i j = greenCov (H \ (H ∩ (X ω).track (σ ω).toNNReal))
            (push (comb N.middle.inside i)) (push (comb N.middle.inside j))) ∧
          ∀ᵐ c ∂(A.experiment N q).fst, ∀ (J : Finset CoordJ) (v : J → ℝ),
            (∫ T', cexp (I * ((∑ j : J, v j * T' (comb N.middle.inside j) : ℝ) : ℂ))
              ∂(A.experiment N q).condKernel c) =
              charGaussian (∑ j : J, v j * M₀ c (comb N.middle.inside j))
                (∑ i : J, ∑ j : J, v i * v j * C c i j) := by
  let G := ⨆ n, (hτ n).measurableSpace
  letI := mΩ
  have hG : G ≤ mΩ := iSup_le fun n => stop_le (hτ n)
  obtain ⟨M,hM,hMmean,hχ⟩ := terminal_conditional_mean hq hA hC r hτ hτζ hmono hσ hle hlim
  have hcov (φ ψ : HTest) := vcov_eq_terminal_greenCov hC hgen hτζ hσζ hmono hle hlim φ ψ
  have hfin := hσζ.mono fun _ hp => hp.1
  have hMart := terminal_fieldMartAt hC r hσ hfin hMmean hcov
  obtain ⟨push,hp,hchange,hlocal,-⟩ := launch_linear_test_read q hN hA
  refine ⟨push,hp,hchange,hlocal,?_⟩
  intro Z hZ hLaw T hT hTread a ha haread b hb hbread
  letI := mΩ
  letI : IsFiniteMeasure (A.experiment N q) := by rw [← hLaw]; infer_instance
  obtain ⟨M₀,hM₀,hMread⟩ := exists_launch_mean_reader hMart push hlocal (Z := Z)
    (fun j n => exists_predictable_sum_reader (push (comb N.middle.inside j)) (ha j) (haread j) hfin hb hbread n)
  obtain ⟨C,hCm,hCread⟩ := exists_launch_terminal_cov_reader hC hfin push hT hTread ha haread
  have hχlocal (φ : Test N.middle.inside) :
      P[fun ω => cis (A.localField N q (h ω) φ) | G] =ᵐ[P]
        fun ω => charGaussian (A.localField N q (M ω) φ) (vcov P X σ (push φ) (push φ) ω) := by
    let c := against (fun z => -chi q * A.arg z) φ
    have he : (fun ω => cis (A.localField N q (h ω) φ)) = fun ω => cis c*cis (h ω (push φ)) := by
      funext ω
      rw [hlocal]
      change cis (h ω (push φ)+c) = _
      unfold cis
      push_cast
      rw [add_mul,Complex.exp_add,mul_comm]
    rw [he]
    have hconst : P[fun ω => cis c*cis (h ω (push φ)) | G] =ᵐ[P]
        fun ω => cis c*P[fun ω => cis (h ω (push φ)) | G] ω :=
      condExp_smul (cis c) (fun ω => cis (h ω (push φ))) G
    have hχ' : P[fun ω => cis (h ω (push φ)) | G] =ᵐ[P]
        fun ω => charGaussian (M ω (push φ)) (vcov P X σ (push φ) (push φ) ω) := by
      simpa only [cis,mul_comm I] using hχ (push φ)
    filter_upwards [hconst,hχ'] with ω h1 h2
    rw [h1,h2,hlocal]
    unfold charGaussian cis c
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  refine ⟨M₀,C,hM₀,hCm,fun φ => ?_,fun i j => ?_,
    launch_kernel_gaussian_record_general hq hN hA hC hG hZ hLaw hχlocal hM₀ hMread hCm hCread⟩
  · refine (hMart.1 (push φ)).congr_right ?_
    filter_upwards [hMread] with ω hω
    change A.localField N q (M ω) = M₀ (Z ω) at hω
    rw [← hω,hlocal]
    ring
  · exact (hCread i j).symm.trans (hcov (push (comb N.middle.inside i)) (push (comb N.middle.inside j)))

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.launch_conditional_closed
