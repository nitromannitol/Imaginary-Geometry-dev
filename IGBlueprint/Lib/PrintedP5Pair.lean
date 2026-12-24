import IGBlueprint.Lib.PrintedP5Stop

/-!
# IG IV, Theorem 1.7, last part: two lines at a general stopping time, proper domain

`offPair_proper` derives the statement on two lines in a proper domain from the core `OffPairCore`.
The phase is zero almost surely, so both lines are lines of the field itself. The two unknown
multiples of `2πχ` are recorded as real numbers.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

/-- The statement on one line stopped given another line, in a proper domain, from the core. -/
theorem offPair_proper (b : Background) (p : Seed) (u₁ u₂ : ℂ) (v₁ v₂ : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U) (hU : b.U ≠ ⊤)
    (hc : OffPairCore b p u₁ u₂ v₁ v₂) :
    ∃ F₁ F₂ : Fld b.U × ℝ → OffRay, Measurable F₁ ∧ Measurable F₂ ∧
      (∀ v' : ℝ, OffGraph b p u₁ v' (fun h => F₁ (h, v'))) ∧
      (∀ v' : ℝ, OffGraph b p u₂ v' (fun h => F₂ (h, v'))) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U) (ζ : Ω → ℝ),
        IsProbabilityMeasure P → HasLawOn P h b.law → HasLawOn P ζ (Measure.dirac 0) →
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
  have hQ : 0 < period p.q := Lib.N26_1.period_pos (Lib.N29_12Fin.flowing_of hp hk)
  obtain ⟨F₁, hF₁, hG₁, -⟩ :=
    Lib.N29_16Fin.exists_joint (p := p) (b := b) (u := u₁) hp hk hb hu₁
  obtain ⟨F₂, hF₂, hG₂, -⟩ :=
    Lib.N29_16Fin.exists_joint (p := p) (b := b) (u := u₂) hp hk hb hu₂
  refine ⟨F₁, F₂, hF₁, hF₂, hG₁, hG₂, ?_⟩
  intro Ω _ P h ζ hP hh hζ a₁ a₂ τ hτ hpos H K
  have hζ0 : ∀ᵐ x ∂P, ζ x = 0 := by
    refine (ae_map_iff (p := fun y : ℝ => y = 0) hζ.1 (measurableSet_singleton 0)).1 ?_
    rw [hζ.2]
    exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
  set b₁ : Ω → OffRay := fun x => F₁ (h x, v₁) with hb₁
  set b₂ : Ω → OffRay := fun x => F₂ (h x, v₂) with hb₂
  have e₁ : ∀ᵐ x ∂P, a₁ x = b₁ x := by
    filter_upwards [hζ0] with x hx
    show F₁ (h x, v₁ + ζ x) = F₁ (h x, v₁)
    rw [hx, add_zero]
  have e₂ : ∀ᵐ x ∂P, a₂ x = b₂ x := by
    filter_upwards [hζ0] with x hx
    show F₂ (h x, v₂ + ζ x) = F₂ (h x, v₂)
    rw [hx, add_zero]
  have hτ0 : RecordStop P (fun x s => ((b₂ x).sample, offPast (b₁ x) s)) τ := by
    refine recordStop_congr ?_ hτ
    filter_upwards [e₁, e₂] with x h1 h2
    rw [h1, h2]
  have hpos0 : ∀ᵐ x ∂P, ∃ t : ℝ, 0 ≤ t ∧ (b₁ x).size t = τ x := by
    filter_upwards [e₁, hpos] with x hx h1
    rwa [hx] at h1
  obtain ⟨hH0, ν, M, hνm, hM, hν, hval, hlaw⟩ :=
    hc (fun h => F₁ (h, v₁)) (fun h => F₂ (h, v₂)) (hG₁ v₁) (hG₂ v₂) P h hP hh τ hτ0 hpos0
  set H0 : Ω → (ℚ → Option Curve) × Curve :=
    fun x => ((b₂ x).sample, offStopped (b₁ x) (τ x)) with hH0def
  have eH : ∀ᵐ x ∂P, H x = H0 x := by
    filter_upwards [e₁, e₂] with x h1 h2
    show ((a₂ x).sample, offStopped (a₁ x) (τ x)) = ((b₂ x).sample, offStopped (b₁ x) (τ x))
    rw [h1, h2]
  set f : ℤ → ℝ := fun k => (k : ℝ) * period p.q with hf
  set g : ℝ → ℤ := fun c => ⌊c / period p.q + 1 / 2⌋ with hg
  set f2 : ℤ × ℤ → ℝ × ℝ := fun k => (f k.1, f k.2) with hf2
  set g2 : ℝ × ℝ → ℤ × ℤ := fun c => (g c.1, g c.2) with hg2
  have hgf : ∀ k, g (f k) = k := fun k => by
    show ⌊(k : ℝ) * period p.q / period p.q + 1 / 2⌋ = k
    rw [mul_div_cancel_right₀ _ hQ.ne', Int.floor_intCast_add]
    norm_num
  have hgf2 : ∀ k, g2 (f2 k) = k := fun k => by
    show (g (f k.1), g (f k.2)) = k
    rw [hgf, hgf]
  have hfm : Measurable f2 := measurable_of_countable _
  have hgm : Measurable g :=
    Int.measurable_floor.comp ((measurable_id.div_const _).add_const _)
  have hg2m : Measurable g2 := (hgm.comp measurable_fst).prodMk (hgm.comp measurable_snd)
  have hemb : MeasurableEmbedding f2 :=
    ⟨Function.LeftInverse.injective hgf2, hfm,
      fun s _ => ((Set.to_countable s).image f2).measurableSet⟩
  refine ⟨hH0.congr (eH.mono fun x hx => hx.symm), fun D => (ν D).map f2,
    fun y => M (y.1, g2 y.2), (Measure.measurable_map _ hfm).comp hνm,
    hM.comp (measurable_fst.prodMk (hg2m.comp measurable_snd)), ?_, ?_, ?_⟩
  · filter_upwards [eH, hν] with x hx h1
    rw [hx]
    have := h1.1
    refine ⟨(Measure.isProbabilityMeasure_map_iff hfm.aemeasurable).2 inferInstance,
      fun _ => ?_, fun h => absurd h hU⟩
    exact hemb.ae_map_iff.2 (ae_of_all _ fun k => ⟨⟨k.1, rfl⟩, k.2, rfl⟩)
  · filter_upwards [e₁, e₂, eH, hval] with x h1 h2 hx' h3
    rw [h1, h2, hx']
    refine hemb.ae_map_iff.2 ?_
    filter_upwards [h3] with k h4
    rw [hgf2]
    exact h4
  · intro φ hφ
    rw [Lib.N25_1Fin.readSigma_congr (P := P) (F := H) (F' := H0) eH]
    refine (hlaw φ fun h => absurd h hU).trans ?_
    filter_upwards [eH] with x hx
    rw [hx, hemb.integral_map]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp only [hgf2]
    rfl

end IGBlueprint.PrintedP5
