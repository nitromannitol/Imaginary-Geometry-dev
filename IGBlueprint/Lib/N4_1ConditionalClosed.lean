import IGBlueprint.Lib.N4_1ConditionalTerminalMean
import IGBlueprint.Lib.N4_1ConditionalTerminalGreen
import IGBlueprint.Lib.N4_1ConditionalActual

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
