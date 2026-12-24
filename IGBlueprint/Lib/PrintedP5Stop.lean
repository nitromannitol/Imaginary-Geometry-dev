import IGBlueprint.Lib.PrintedP5Core
import IGBlueprint.Lib.N29_16Fin
import IGBlueprint.Lib.N25_1FinAsm

/-!
# IG IV, Theorem 1.7, last part: one line at a general stopping time, proper domain

`offStop_proper` derives the statement on one line in a proper domain from the core `OffStopCore`.
The phase is zero almost surely, so the line is the line of the field itself. The unknown multiple of
`2πχ` is recorded as a real number.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

/-- A stopping time of a history is one of every history which agrees with it almost surely. -/
theorem recordStop_congr {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H] {P : Measure Ω}
    {past past' : Ω → ℝ → H} {τ : Ω → ℝ} (e : ∀ᵐ x ∂P, past x = past' x)
    (hτ : RecordStop P past τ) : RecordStop P past' τ :=
  ⟨hτ.1, fun t => Lib.N25_1Fin.known_observed_congr
    (F := fun x => past x t) (F' := fun x => past' x t)
    (e.mono fun _ hx => congrFun hx t) (hτ.2 t)⟩

/-- The statement on one line stopped at a stopping time, in a proper domain, from the core. -/
theorem offStop_proper (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (hu : Complex.exp u ∈ points b.U) (hU : b.U ≠ ⊤)
    (hc : OffStopCore b p u v) :
    ∃ F : Fld b.U × ℝ → OffRay, Measurable F ∧
      (∀ v' : ℝ, OffGraph b p u v' (fun h => F (h, v'))) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U) (ζ : Ω → ℝ),
        IsProbabilityMeasure P → HasLawOn P h b.law → HasLawOn P ζ (Measure.dirac 0) →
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
  have hQ : 0 < period p.q := Lib.N26_1.period_pos (Lib.N29_12Fin.flowing_of hp hk)
  obtain ⟨F, hF, hG, -⟩ := Lib.N29_16Fin.exists_joint (p := p) (b := b) (u := u) hp hk hb hu
  refine ⟨F, hF, hG, ?_⟩
  intro Ω _ P h ζ hP hh hζ a τ hτ hpos H
  have hζ0 : ∀ᵐ x ∂P, ζ x = 0 := by
    refine (ae_map_iff (p := fun y : ℝ => y = 0) hζ.1 (measurableSet_singleton 0)).1 ?_
    rw [hζ.2]
    exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
  set a0 : Ω → OffRay := fun x => F (h x, v) with ha0
  have e : ∀ᵐ x ∂P, a x = a0 x := by
    filter_upwards [hζ0] with x hx
    show F (h x, v + ζ x) = F (h x, v)
    rw [hx, add_zero]
  have hτ0 : RecordStop P (fun x => offPast (a0 x)) τ :=
    recordStop_congr (e.mono fun x hx => by rw [hx]) hτ
  have hpos0 : ∀ᵐ x ∂P, 0 < τ x ∧ ∃ t : ℝ, 0 ≤ t ∧ (a0 x).size t = τ x := by
    filter_upwards [e, hpos] with x hx h1
    rwa [hx] at h1
  obtain ⟨hH0, ν, M, hνm, hM, hν, hval, hlaw⟩ :=
    hc (fun h => F (h, v)) (hG v) P h hP hh τ hτ0 hpos0
  set H0 : Ω → Curve := fun x => offStopped (a0 x) (τ x) with hH0def
  have eH : ∀ᵐ x ∂P, H x = H0 x := by
    filter_upwards [e] with x hx
    show offStopped (a x) (τ x) = offStopped (a0 x) (τ x)
    rw [hx]
  set f : ℤ → ℝ := fun k => (k : ℝ) * period p.q with hf
  set g : ℝ → ℤ := fun c => ⌊c / period p.q + 1 / 2⌋ with hg
  have hgf : ∀ k, g (f k) = k := fun k => by
    show ⌊(k : ℝ) * period p.q / period p.q + 1 / 2⌋ = k
    rw [mul_div_cancel_right₀ _ hQ.ne', Int.floor_intCast_add]
    norm_num
  have hfm : Measurable f := measurable_of_countable _
  have hgm : Measurable g :=
    Int.measurable_floor.comp ((measurable_id.div_const _).add_const _)
  have hemb : MeasurableEmbedding f :=
    ⟨Function.LeftInverse.injective hgf, hfm,
      fun s _ => ((Set.to_countable s).image f).measurableSet⟩
  refine ⟨hH0.congr (eH.mono fun x hx => hx.symm), fun D => (ν D).map f,
    fun y => M (y.1, g y.2), (Measure.measurable_map _ hfm).comp hνm,
    hM.comp (measurable_fst.prodMk (hgm.comp measurable_snd)), ?_, ?_, ?_⟩
  · filter_upwards [eH, hν] with x hx h1
    rw [hx]
    have := h1.1
    refine ⟨(Measure.isProbabilityMeasure_map_iff hfm.aemeasurable).2 inferInstance,
      fun _ => ?_, fun h => absurd h hU⟩
    exact hemb.ae_map_iff.2 (ae_of_all _ fun k => ⟨k, rfl⟩)
  · filter_upwards [e, eH, hval] with x hx hx' h2
    rw [hx, hx']
    refine hemb.ae_map_iff.2 ?_
    filter_upwards [h2] with k h3
    rw [hgf]
    exact h3
  · intro φ hφ
    rw [Lib.N25_1Fin.readSigma_congr (P := P) (F := H) (F' := H0) eH]
    refine (hlaw φ fun h => absurd h hU).trans ?_
    filter_upwards [eH] with x hx
    rw [hx, hemb.integral_map]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp only [hgf]

end IGBlueprint.PrintedP5
