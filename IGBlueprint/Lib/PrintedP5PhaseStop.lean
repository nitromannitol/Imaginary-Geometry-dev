import IGBlueprint.Lib.PrintedP5Phase
import IGBlueprint.Lib.PrintedP5PlaneGraph
import IGBlueprint.Lib.PrintedP5Read
import IGBlueprint.Lib.PrintedP5PassStop
import IGBlueprint.Lib.PrintedP5Stop
import IGBlueprint.Lib.N21_2FinStopJt

/-!
# IG IV, Theorem 1.7, whole plane: one line at a general stopping time

`offStop_plane` leads from the core modulo `2πχ` to the field modulo `r` with a random phase. The line at the angle
`v + ζ` is the line of the core for the field `h + ζ` modulo `2πχ`; the constant on the line is an independent one with the
invariant law of the multiples of `2πχ` modulo `r`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

/-- **One line in the whole plane**, stopped at a positive stopping time, from the core modulo `2πχ`. -/
theorem offStop_plane (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p) (hU : b.U = ⊤)
    (μ : Measure ℝ) (hμ : HaarPhases (period p.q) p.r μ)
    (hc : OffStopCore (Background.plane (period p.q)) p u v) :
    ∃ F : Fld b.U × ℝ → OffRay, Measurable F ∧
      (∀ v' : ℝ, OffGraph b p u v' (fun h => F (h, v'))) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U) (ζ : Ω → ℝ),
        IsProbabilityMeasure P → HasLawOn P h b.law → HasLawOn P ζ μ → IndepFun h ζ P →
        let a := fun x => F (h x, v + ζ x)
        ∀ τ : Ω → ℝ, RecordStop P (fun x => offPast (a x)) τ →
          (∀ᵐ x ∂P, 0 < τ x ∧ ∃ t : ℝ, 0 ≤ t ∧ (a x).size t = τ x) →
          let H := fun x => offStopped (a x) (τ x)
          AEMeasurable H P ∧
          ∃ (ν : Curve → Measure ℝ) (M : Curve × ℝ → Fld b.U),
            Measurable ν ∧ Measurable M ∧
            (∀ᵐ x ∂P, IsProbabilityMeasure (ν (H x)) ∧
              (b.U ≠ ⊤ → ∀ᵐ c ∂ν (H x), ∃ n : ℤ, c = n * period p.q) ∧
              (b.U = ⊤ → ∀ᵐ c ∂ν (H x), c ∈ offPhases p)) ∧
            (∀ᵐ x ∂P, ∀ᵐ c ∂ν (H x),
              offOuter b.U b.m (offSet (H x)) (M (H x, c)) ∧
              offLine p (a x) (Icc 0 (offTime (a x) (τ x))) v c (offSet (H x)) (M (H x, c))) ∧
            ∀ φ : Test b.U, (b.U = ⊤ → resonant p.r φ) →
              condExp (readSigma P H) P (fun x => cis (h x φ)) =ᵐ[P]
                fun x => ∫ c, charGaussian (M (H x, c) φ)
                  (greenCov (points b.U \ offSet (H x)) φ φ) ∂ν (H x) := by
  obtain rfl := PhaseCommon.plane_of_top hb hU
  obtain ⟨Fc, hFc⟩ : ∃ Fc, OffGraph (Background.plane (period p.q)) p u v Fc :=
    ⟨_, offGraph_planeP p u v hp hk⟩
  obtain ⟨F, hFm, hFg, hFa⟩ := PhaseCommon.exists_phase_line hp hk hμ hFc
  refine ⟨F, hFm, hFg, ?_⟩
  intro Ω _ P h ζ hP hh hζ hi a τ hτ hpos H
  set g : Ω → Fld (Background.plane (period p.q)).U :=
    fun x => PhaseCommon.modField (period p.q) (h x) (ζ x) with hgdef
  have hg : HasLawOn P g (Background.plane (period p.q)).law := PhaseCommon.modField_law hp hk hμ hh hζ hi
  set a0 : Ω → OffRay := fun x => Fc (g x) with ha0
  have ha : ∀ᵐ x ∂P, a x = a0 x := hFa P h ζ hP hh hζ hi
  have hτ0 : RecordStop P (fun x => offPast (a0 x)) τ :=
    recordStop_congr (ha.mono fun x hx => by rw [hx]) hτ
  have hpos0 : ∀ᵐ x ∂P, 0 < τ x ∧ ∃ t : ℝ, 0 ≤ t ∧ (a0 x).size t = τ x := by
    filter_upwards [ha, hpos] with x hx h1
    rwa [hx] at h1
  obtain ⟨hH0, M0, hM0, hval, hlaw⟩ := planeP_one_of_core p u v hc Fc hFc P g hP hg τ hτ0 hpos0
  set H0 : Ω → Curve := fun x => offStopped (a0 x) (τ x) with hH0def
  have eH : ∀ᵐ x ∂P, H x = H0 x := by
    filter_upwards [ha] with x hx
    show offStopped (a x) (τ x) = offStopped (a0 x) (τ x)
    rw [hx]
  -- the stopped line is a function of the field `g`
  obtain ⟨T, -, hTs, hTp, hTe⟩ :=
    offStop_on_field (b := Background.plane (period p.q)) (p := p) (Or.inr rfl) hp hk
      (show (0 : ℂ) ∈ points (Background.plane (period p.q)).U from trivial)
      (show Complex.exp u ∈ points (Background.plane (period p.q)).U from trivial)
      hFc hg hτ0 hpos0
  have hD : AEMeasurable (fun f => offStopped (Fc f) (T f)) (Background.plane (period p.q)).law :=
    (planeP_one_of_core p u v hc Fc hFc (Background.plane (period p.q)).law id
      (isProb_planeP (Lib.N29_12Fin.flowing_of hp hk)) ⟨aemeasurable_id, Measure.map_id⟩ T hTs hTp).1
  have eD : ∀ᵐ x ∂P, H0 x = offStopped (Fc (g x)) (T (g x)) := by
    filter_upwards [hTe] with x hx
    show offStopped (Fc (g x)) (τ x) = offStopped (Fc (g x)) (T (g x))
    rw [hx]
  have hle : readSigma P H0 ≤ readSigma P g :=
    PhaseCommon.readSigma_le_of_law (D := fun f => offStopped (Fc f) (T f)) hg hD eD
  -- the constant on the line
  obtain ⟨κ, hκ1, hκ2, hκ3⟩ := PhaseCommon.exists_constants hp
  have hcont : ∀ᵐ x ∂P, Continuous (a0 x).u := by
    have h1 : ∀ᵐ f ∂(Background.plane (period p.q)).law, Continuous (Fc f).u :=
      hFc.2.mono fun f hf => hf.1.1.1
    exact ae_of_ae_map hg.1 (by rw [hg.2]; exact h1)
  have : Fact (points (⊤ : Window)).Nonempty := ⟨⟨0, trivial⟩⟩
  refine ⟨hH0.congr (eH.mono fun x hx => hx.symm), fun _ => κ, fun y => shift (M0 y.1) y.2,
    measurable_const,
    (Lib.N21_2Fin.measurable_shift_joint (V := (⊤ : Window))).comp ((hM0.comp measurable_fst).prodMk measurable_snd), ?_, ?_, ?_⟩
  · exact ae_of_all _ fun x => ⟨hκ1, fun hne => (hne rfl).elim, fun _ => hκ2⟩
  · filter_upwards [ha, eH, hcont, hval] with x hx hx' hco h2
    refine ae_of_all _ fun c => ?_
    have h3 := PhaseCommon.offLine_const (isClosed_offSet hco (τ x)) h2.1.1 h2.2 c
    rw [zero_add] at h3
    rw [hx, hx']
    exact ⟨PhaseCommon.offOuter_shift h2.1 c, h3⟩
  · intro φ hφ'
    have hφ : resonant p.r φ := hφ' rfl
    have eS : readSigma P H = readSigma P H0 := Lib.N25_1Fin.readSigma_congr (P := P) (F := H) (F' := H0) eH
    obtain ⟨h1, h2⟩ := PhaseCommon.condExp_modField hp hk hμ hh hζ hi (eS.le.trans hle) hφ
    have hR : ∀ x, (∫ c, charGaussian (shift (M0 (H x)) c φ)
          (greenCov (points (Background.plane p.r).U \ offSet (H x)) φ φ) ∂κ) =
        charGaussian (M0 (H x) φ) (greenCov (points (Background.plane p.r).U \ offSet (H x)) φ φ) *
          (if resonant (period p.q) φ then 1 else 0) := by
      intro x
      refine (integral_congr_ae (g := fun c => charGaussian (M0 (H x) φ)
          (greenCov (points (Background.plane p.r).U \ offSet (H x)) φ φ) * cis (c * mass φ))
        (ae_of_all _ fun c => PhaseCommon.charGaussian_const _ _ _ _)).trans ?_
      exact (integral_const_mul _ _).trans (congrArg _ (hκ3 φ hφ))
    by_cases hres : resonant (period p.q) φ
    · refine (h1 hres).trans ?_
      rw [eS]
      refine (hlaw φ hres).trans ?_
      filter_upwards [eH] with x hx
      refine Eq.trans ?_ (hR x).symm
      rw [if_pos hres, mul_one, hx]
      try rfl
    · refine (h2 hres).trans (ae_of_all _ fun x => ?_)
      refine Eq.trans ?_ (hR x).symm
      rw [if_neg hres, mul_zero]
      try rfl

end IGBlueprint.PrintedP5
