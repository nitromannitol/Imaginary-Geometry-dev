import IGBlueprint.Lib.PrintedP5Phase
import IGBlueprint.Lib.PrintedP5Stop
import IGBlueprint.Lib.PrintedP5B8Steps
import IGBlueprint.Lib.PrintedP5B8Var
import IGBlueprint.Lib.PrintedP5B10
import IGBlueprint.Lib.N25_1FinPin
import IGBlueprint.Lib.N46_1SampleMeas

/-!
# IG IV, Theorem 1.7, whole plane: two lines at a general stopping time

`offPair_plane` derives the statement on two lines for the field modulo `r = 2π(χ+α)` with a random
phase from the core `OffPairCore` for the field modulo `P = 2πχ`. Given the constant `c` with the
invariant law of the phases and the integer `k` of the core, the constants on the lines are
`(kP + c, c)` and the mean is the mean of the core plus `c`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.PrintedP5.PhaseCommon
open IGBlueprint.Lib.N46_2Fin (Arcy arcy_of_cont)

/-- **Two lines in the whole plane**: `η₁` stopped at a stopping time given `η₂`, and all of `η₂`, from the core
modulo `2πχ`. The two lines have the same phase. -/
theorem offPair_plane (b : Background) (p : Seed) (u₁ u₂ : ℂ) (v₁ v₂ : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (hU : b.U = ⊤)
    (μ : Measure ℝ) (hμ : HaarPhases (period p.q) p.r μ)
    (hc : OffPairCore (Background.plane (period p.q)) p u₁ u₂ v₁ v₂) :
    ∃ F₁ F₂ : Fld b.U × ℝ → OffRay, Measurable F₁ ∧ Measurable F₂ ∧
      (∀ v' : ℝ, OffGraph b p u₁ v' (fun h => F₁ (h, v'))) ∧
      (∀ v' : ℝ, OffGraph b p u₂ v' (fun h => F₂ (h, v'))) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U) (ζ : Ω → ℝ),
        IsProbabilityMeasure P → HasLawOn P h b.law → HasLawOn P ζ μ → IndepFun h ζ P →
        let a₁ := fun x => F₁ (h x, v₁ + ζ x)
        let a₂ := fun x => F₂ (h x, v₂ + ζ x)
        ∀ τ : Ω → ℝ, RecordStop P (fun x s => ((a₂ x).sample, offPast (a₁ x) s)) τ →
          (∀ᵐ x ∂P, ∃ t : ℝ, 0 ≤ t ∧ (a₁ x).size t = τ x) →
          let H := fun x => ((a₂ x).sample, offStopped (a₁ x) (τ x))
          let K := fun D : (ℚ → Option Curve) × Curve => offWhole D.1 ∪ offHit D.2
          AEMeasurable H P ∧
          ∃ (ν : (ℚ → Option Curve) × Curve → Measure (ℝ × ℝ))
            (M : ((ℚ → Option Curve) × Curve) × ℝ × ℝ → Fld b.U),
            Measurable ν ∧ Measurable M ∧
            (∀ᵐ x ∂P, IsProbabilityMeasure (ν (H x)) ∧
              (b.U ≠ ⊤ → ∀ᵐ c ∂ν (H x),
                (∃ n : ℤ, c.1 = n * period p.q) ∧ ∃ n : ℤ, c.2 = n * period p.q) ∧
              (b.U = ⊤ → ∀ᵐ c ∂ν (H x),
                c.1 ∈ offPhases p ∧ ∃ n : ℤ, c.1 - c.2 = n * period p.q)) ∧
            (∀ᵐ x ∂P, ∀ᵐ c ∂ν (H x),
              offOuter b.U b.m (K (H x)) (M (H x, c)) ∧
              offLine p (a₁ x) (Icc 0 (offTime (a₁ x) (τ x))) v₁ c.1 (K (H x)) (M (H x, c)) ∧
              offLine p (a₂ x) (Ici 0) v₂ c.2 (K (H x)) (M (H x, c))) ∧
            ∀ φ : Test b.U, (b.U = ⊤ → resonant p.r φ) →
              condExp (readSigma P H) P (fun x => cis (h x φ)) =ᵐ[P]
                fun x => ∫ c, charGaussian (M (H x, c) φ)
                  (greenCov (points b.U \ K (H x)) φ φ) ∂ν (H x) := by
  obtain rfl : b = Background.plane p.r := plane_of_top hb hU
  have hf := Lib.N29_12Fin.flowing_of hp hk
  have hQ : 0 < period p.q := Lib.N29_16Fin.period_pos hf
  set b0 := Background.plane (period p.q) with hb0
  set Fc₁ : Fld b0.U → OffRay := offGraph b0 p u₁ v₁ with hFc₁d
  set Fc₂ : Fld b0.U → OffRay := offGraph b0 p u₂ v₂ with hFc₂d
  have hFc₁ : OffGraph b0 p u₁ v₁ Fc₁ := offGraph_planeP p u₁ v₁ hp hk
  have hFc₂ : OffGraph b0 p u₂ v₂ Fc₂ := offGraph_planeP p u₂ v₂ hp hk
  obtain ⟨F₁, hF₁, hG₁, hl₁⟩ := exists_phase_line hp hk hμ hFc₁
  obtain ⟨F₂, hF₂, hG₂, hl₂⟩ := exists_phase_line hp hk hμ hFc₂
  obtain ⟨κ, hκp, hκ, hκchar⟩ := exists_constants hp
  refine ⟨F₁, F₂, hF₁, hF₂, hG₁, hG₂, ?_⟩
  intro Ω _ P h ζ hP hh hζ hi a₁ a₂ τ hτ hpos H K
  set g : Ω → Fld b0.U := fun x => modField (period p.q) (h x) (ζ x) with hg
  have hglaw : HasLawOn P g b0.law := modField_law (P := P) hp hk hμ hh hζ hi
  have e₁ : ∀ᵐ x ∂P, a₁ x = Fc₁ (g x) := hl₁ P h ζ hP hh hζ hi
  have e₂ : ∀ᵐ x ∂P, a₂ x = Fc₂ (g x) := hl₂ P h ζ hP hh hζ hi
  have hτ' : RecordStop P (fun x s => ((Fc₂ (g x)).sample, offPast (Fc₁ (g x)) s)) τ := by
    refine recordStop_congr ?_ hτ
    filter_upwards [e₁, e₂] with x h1 h2
    rw [h1, h2]
  have hpos' : ∀ᵐ x ∂P, ∃ t : ℝ, 0 ≤ t ∧ (Fc₁ (g x)).size t = τ x := by
    filter_upwards [e₁, hpos] with x hx h1
    rwa [hx] at h1
  obtain ⟨hH', ν₀, M₀, hνm, hM₀, hν, hval, hlaw⟩ :=
    hc Fc₁ Fc₂ hFc₁ hFc₂ P g hP hglaw τ hτ' hpos'
  set H' : Ω → (ℚ → Option Curve) × Curve :=
    fun x => ((Fc₂ (g x)).sample, offStopped (Fc₁ (g x)) (τ x)) with hH'd
  have eH : ∀ᵐ x ∂P, H x = H' x := by
    filter_upwards [e₁, e₂] with x h1 h2
    show ((a₂ x).sample, offStopped (a₁ x) (τ x)) = _
    rw [h1, h2]
  refine ⟨hH'.congr (eH.mono fun x hx => hx.symm), ?_⟩
  -- the record is a function of the field modulo the period
  have hA₁ : ∀ᵐ f ∂b0.law, Arcy (Fc₁ f) := hFc₁.2.mono fun f h' => arcy_of_cont h'.1
  have hA₂ : ∀ᵐ f ∂b0.law, Arcy (Fc₂ f) := hFc₂.2.mono fun f h' => arcy_of_cont h'.1
  obtain ⟨T, hT, -, hTr, hTx⟩ := offPair_on_field (b := b0) (p := p) (Or.inr rfl) hp hk trivial
    (u₁ := u₁) (u₂ := u₂) trivial trivial hFc₁ hFc₂ hglaw hτ' hpos'
  have hD : AEMeasurable (fun f => ((Fc₂ f).sample, offStopped (Fc₁ f) (T f))) b0.law := by
    refine AEMeasurable.prodMk (aemeasurable_pi_lambda fun q => ?_) ?_
    · exact Lib.N46_1.aemeasurable_sample hFc₂.1 (hA₂.mono fun _ h' => h'.1) q
    · refine PrintedP5B8Steps.aemeasurable_offStopped hFc₁.1 hT.aemeasurable ?_
      filter_upwards [hA₁, hTr] with f h1 h2
      exact ⟨h1, h2⟩
  have hsig : readSigma P H' ≤ readSigma P g := by
    refine readSigma_le_of_law hglaw hD ?_
    filter_upwards [hTx] with x hx
    show ((Fc₂ (g x)).sample, offStopped (Fc₁ (g x)) (τ x))
      = ((Fc₂ (g x)).sample, offStopped (Fc₁ (g x)) (T (g x)))
    rw [hx]
  have hcont : ∀ᵐ x ∂P, Continuous (Fc₁ (g x)).u := by
    have h1 : ∀ᵐ f ∂P.map g, Arcy (Fc₁ f) := by rw [hglaw.2]; exact hA₁
    exact (ae_of_ae_map hglaw.1 h1).mono fun _ h' => h'.1
  -- the constants and the mean
  set P0 := period p.q with hP0
  set e : (ℤ × ℤ) × ℝ → ℝ × ℝ := fun q => ((q.1.1 : ℝ) * P0 + q.2, q.2) with he
  have hem : Measurable e := by
    have h1 : Measurable fun q : (ℤ × ℤ) × ℝ => (q.1.1 : ℝ) :=
      (measurable_of_countable fun k : ℤ × ℤ => (k.1 : ℝ)).comp measurable_fst
    exact ((h1.mul_const P0).add measurable_snd).prodMk measurable_snd
  have hpm : Measurable fun m : Measure (ℤ × ℤ) => m.prod κ := by
    simp only [Measure.prod_def]
    exact Measure.measurable_bind' (measurable_of_countable _)
  set ν : (ℚ → Option Curve) × Curve → Measure (ℝ × ℝ) := fun D => ((ν₀ D).prod κ).map e with hνd
  set M : ((ℚ → Option Curve) × Curve) × ℝ × ℝ → Fld (⊤ : Window) :=
    fun y => shift (M₀ (y.1, (⌊(y.2.1 - y.2.2) / P0⌋, 0))) y.2.2 with hMd
  have hfloor : ∀ (k : ℤ) (c : ℝ), ⌊((k : ℝ) * P0 + c - c) / P0⌋ = k := fun k c => by
    rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hQ.ne', Int.floor_intCast]
  have hνmeas : Measurable ν := (Measure.measurable_map _ hem).comp (hpm.comp hνm)
  have hMm : Measurable M := by
    have h1 : Measurable fun y : ((ℚ → Option Curve) × Curve) × ℝ × ℝ => ⌊(y.2.1 - y.2.2) / P0⌋ :=
      Int.measurable_floor.comp
        (((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)).div_const _)
    exact Lib.N25_1Fin.measurable_shift.comp
      ((hM₀.comp (measurable_fst.prodMk (h1.prodMk measurable_const))).prodMk
        (measurable_snd.comp measurable_snd))
  refine ⟨ν, M, hνmeas, hMm, ?_, ?_, ?_⟩
  · filter_upwards [eH, hν] with x hx h1
    rw [hx]
    have := h1.1
    refine ⟨(Measure.isProbabilityMeasure_map_iff hem.aemeasurable).2 inferInstance,
      fun h' => absurd rfl h', fun _ => ?_⟩
    have hS : MeasurableSet {c : ℝ × ℝ | c.1 ∈ offPhases p ∧ ∃ n : ℤ, c.1 - c.2 = n * P0} := by
      refine (isClosed_closure.measurableSet.preimage measurable_fst).inter ?_
      have e' : {c : ℝ × ℝ | ∃ n : ℤ, c.1 - c.2 = n * P0} = ⋃ n : ℤ, {c | c.1 - c.2 = n * P0} := by
        ext c; simp
      show MeasurableSet {c : ℝ × ℝ | ∃ n : ℤ, c.1 - c.2 = n * P0}
      rw [e']
      exact MeasurableSet.iUnion fun n =>
        (isClosed_eq (continuous_fst.sub continuous_snd) continuous_const).measurableSet
    refine (ae_map_iff hem.aemeasurable hS).2 ?_
    have h2 : ∀ᵐ q ∂(ν₀ (H' x)).prod κ, q.2 ∈ offPhases p := Measure.quasiMeasurePreserving_snd.ae hκ
    filter_upwards [h2] with q hq
    refine ⟨?_, q.1.1, by simp [he]⟩
    unfold offPhases at hq ⊢
    show (q.1.1 : ℝ) * P0 + q.2 ∈ closure _
    refine map_mem_closure (f := fun y : ℝ => (q.1.1 : ℝ) * P0 + y)
      (continuous_const.add continuous_id) hq ?_
    rintro _ ⟨j, k, rfl⟩
    exact ⟨q.1.1 + j, k, by simp only [hP0]; push_cast; ring⟩
  · filter_upwards [e₁, e₂, eH, hν, hval, hcont] with x h1 h2 hx h3 h4 h5
    rw [h1, h2, hx]
    have := h3.1
    have hK : IsClosed (K (H' x)) := isClosed_closure.union (PrintedP5B8Steps.isClosed_offHit h5 _)
    set S : Set (ℝ × ℝ) := ⋃ k ∈ {k : ℤ × ℤ | ν₀ (H' x) {k} ≠ 0},
      {c : ℝ × ℝ | c.1 = (k.1 : ℝ) * P0 + c.2} with hSd
    have hS : MeasurableSet S :=
      MeasurableSet.biUnion (Set.to_countable _) fun k _ =>
        (isClosed_eq continuous_fst (continuous_const.add continuous_snd)).measurableSet
    have hae : ∀ᵐ c ∂ν (H' x), c ∈ S := by
      refine (ae_map_iff hem.aemeasurable hS).2 ?_
      have h6 : ∀ᵐ q ∂(ν₀ (H' x)).prod κ, ν₀ (H' x) {q.1} ≠ 0 :=
        Measure.quasiMeasurePreserving_fst.ae
          ((ae_iff_of_countable (p := fun k => ν₀ (H' x) {k} ≠ 0)).2 fun _ hk' => hk')
      filter_upwards [h6] with q hq
      exact mem_biUnion (x := q.1) hq rfl
    filter_upwards [hae] with c hc'
    obtain ⟨k, hk0, hkc⟩ := mem_iUnion₂.1 hc'
    have hk2 : k.2 = 0 := (ae_iff_of_countable.1 (h3.2 rfl)) k hk0
    obtain ⟨ho, hl1, hl2⟩ := (ae_iff_of_countable.1 h4) k hk0
    have hMc : M (H' x, c) = shift (M₀ (H' x, k)) c.2 := by
      have hfl : ⌊(c.1 - c.2) / P0⌋ = k.1 := by
        rw [show c.1 = (k.1 : ℝ) * P0 + c.2 from hkc, hfloor]
      show shift (M₀ (H' x, (⌊(c.1 - c.2) / P0⌋, 0))) c.2 = _
      rw [hfl, ← hk2]
    rw [hMc]
    refine ⟨offOuter_shift ho c.2, ?_, ?_⟩
    · rw [show c.1 = (k.1 : ℝ) * P0 + c.2 from hkc]
      exact offLine_const hK ho.1 hl1 c.2
    · have h7 := offLine_const hK ho.1 hl2 c.2
      rwa [hk2, Int.cast_zero, zero_mul, zero_add] at h7
  · intro φ hφ
    have hr : resonant p.r φ := hφ rfl
    rw [Lib.N25_1Fin.readSigma_congr (P := P) (F := H) (F' := H') eH]
    have hcm := condExp_modField (P := P) hp hk hμ hh hζ hi (m := readSigma P H') hsig hr
    have key : ∀ᵐ x ∂P, ∫ c, charGaussian (M (H x, c) φ)
          (greenCov (points (⊤ : Window) \ K (H x)) φ φ) ∂ν (H x)
        = (∫ k, charGaussian (M₀ (H' x, k) φ) (greenCov (points (⊤ : Window) \ K (H' x)) φ φ) ∂ν₀ (H' x))
          * ∫ c, cis (c * mass φ) ∂κ := by
      filter_upwards [eH, hν] with x hx h1
      rw [hx]
      have := h1.1
      have hg1 : Measurable fun c : ℝ × ℝ => charGaussian (M (H' x, c) φ)
          (greenCov (points (⊤ : Window) \ K (H' x)) φ φ) := by
        have h2 : Measurable fun c : ℝ × ℝ => M (H' x, c) φ :=
          (LQGMetric.GFFInv.measurable_pair φ).comp (hMm.comp (measurable_const.prodMk measurable_id))
        have h3 : Measurable fun t : ℝ => charGaussian t
            (greenCov (points (⊤ : Window) \ K (H' x)) φ φ) := by
          unfold charGaussian
          fun_prop
        exact h3.comp h2
      show ∫ c, _ ∂((ν₀ (H' x)).prod κ).map e = _
      rw [integral_map hem.aemeasurable hg1.aestronglyMeasurable]
      have h4 : ∀ q : (ℤ × ℤ) × ℝ, charGaussian (M (H' x, e q) φ)
            (greenCov (points (⊤ : Window) \ K (H' x)) φ φ)
          = charGaussian (M₀ (H' x, (q.1.1, 0)) φ) (greenCov (points (⊤ : Window) \ K (H' x)) φ φ)
            * cis (q.2 * mass φ) := by
        intro q
        have h5 : M (H' x, e q) = shift (M₀ (H' x, (q.1.1, 0))) q.2 := by
          show shift (M₀ (H' x, (⌊((q.1.1 : ℝ) * P0 + q.2 - q.2) / P0⌋, 0))) q.2 = _
          rw [hfloor]
        rw [h5]
        exact charGaussian_const _ _ _ _
      simp only [h4]
      rw [integral_prod_mul (fun k : ℤ × ℤ => charGaussian (M₀ (H' x, (k.1, 0)) φ)
        (greenCov (points (⊤ : Window) \ K (H' x)) φ φ)) (fun c : ℝ => cis (c * mass φ))]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [h1.2 rfl] with k hk2
      rw [show (k.1, (0 : ℤ)) = k from Prod.ext rfl hk2.symm]
    by_cases hres : resonant P0 φ
    · refine (hcm.1 hres).trans ((hlaw φ fun _ => hres).trans ?_)
      filter_upwards [key] with x hx
      have e : (∫ c, cis (c * mass φ) ∂κ) = 1 := (hκchar φ hr).trans (ite_eq_left hres)
      refine (hx.trans ?_).symm
      exact (congrArg (fun z : ℂ => _ * z) e).trans (mul_one _)
    · refine (hcm.2 hres).trans ?_
      filter_upwards [key] with x hx
      have e : (∫ c, cis (c * mass φ) ∂κ) = 0 := (hκchar φ hr).trans (ite_eq_right hres)
      refine (hx.trans ?_).symm
      exact (congrArg (fun z : ℂ => _ * z) e).trans (mul_zero _)

end IGBlueprint.PrintedP5
