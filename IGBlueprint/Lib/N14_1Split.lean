import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Bichords

/-!
# Node 14.1: two different `Bichord` laws split into two with singular left marginals

This is the last paragraph of the uniqueness proof of 14.1 (IG.tex 6918-6925). Both conditionals of
two laws pass to their average `m`; the density of either law against `m` is a function of the
first curve and also of the second, so conditioning `m` on a level set of it keeps both
conditionals and gives singular first marginals.

* `given_smul_restrict`, `given_add`: conditional laws pass to scaled restrictions to events of
  the conditioning variable, and to sums.
* `density_of_given`: the density of a law against a dominating law with the same conditional.
* `split_of_ne`: the general statement on a product space.
* **`bichord_split`**, **`bichord_unique_of_not_singular`**: the form for `Bichord`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

section General

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- A conditional law passes to a scaled restriction to an event of the conditioning variable. -/
theorem given_smul_restrict {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hG : Given P F G K) (hF : Measurable F) {A0 : Set X} (hA0 : MeasurableSet A0)
    (c : ℝ≥0∞) : Given (c • P.restrict (F ⁻¹' A0)) F G K := by
  obtain ⟨-, hGm, hK, hp, hrect⟩ := hG
  have hac : c • P.restrict (F ⁻¹' A0) ≪ P :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left c
  have hacF := hac.map hF
  refine ⟨hF.aemeasurable, hGm.mono_ac hac, hK.mono_ac hacF, hacF.ae_le hp, fun A B hA hB => ?_⟩
  rw [Measure.smul_apply, Measure.restrict_apply' (hF hA0), Measure.restrict_smul,
    lintegral_smul_measure, Measure.restrict_restrict (hF hA), ← preimage_inter, smul_eq_mul,
    ← hrect _ B (hA.inter hA0) hB]
  congr 1
  congr 1
  ext ω
  simp only [mem_inter_iff, mem_setOf_eq, mem_preimage]
  tauto

/-- A conditional law passes to a scaled law. -/
theorem given_smul {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hG : Given P F G K) (hF : Measurable F) (c : ℝ≥0∞) : Given (c • P) F G K := by
  simpa only [preimage_univ, Measure.restrict_univ] using
    given_smul_restrict hG hF MeasurableSet.univ c

/-- A conditional law passes to sums. -/
theorem given_add {P Q : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hP : Given P F G K) (hQ : Given Q F G K) (hF : Measurable F) : Given (P + Q) F G K := by
  obtain ⟨-, hGP, hKP, hpP, hrP⟩ := hP
  obtain ⟨-, hGQ, hKQ, hpQ, hrQ⟩ := hQ
  refine ⟨hF.aemeasurable, hGP.add_measure hGQ, ?_, ?_, fun A B hA hB => ?_⟩
  · rw [Measure.map_add _ _ hF]; exact hKP.add_measure hKQ
  · rw [Measure.map_add _ _ hF, ae_add_measure_iff]; exact ⟨hpP, hpQ⟩
  · rw [Measure.add_apply, hrP A B hA hB, hrQ A B hA hB, Measure.restrict_add,
      lintegral_add_measure]

/-- **The density against a dominating law with the same conditional** depends only on the
conditioning variable. -/
theorem density_of_given [Nonempty Y] {ν m : Measure Ω} [IsFiniteMeasure ν] [IsFiniteMeasure m]
    {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (hν : Given ν F G K) (hm : Given m F G K)
    (hF : Measurable F) (hGm : Measurable G) (hac : ν ≪ m) {E : Set (X × Y)}
    (hE : MeasurableSet E) :
    ν ((fun ω => (F ω, G ω)) ⁻¹' E) =
      ∫⁻ ω in (fun ω => (F ω, G ω)) ⁻¹' E, (ν.map F).rnDeriv (m.map F) (F ω) ∂m := by
  obtain ⟨κ, hκ, hκK, hνe⟩ := N1_1.map_pair_eq_compProd hν
  obtain ⟨κ', hκ', hκK', hme⟩ := N1_1.map_pair_eq_compProd hm
  have := hκ
  have := hκ'
  have hFG : Measurable (fun ω => (F ω, G ω)) := hF.prodMk hGm
  have hacF : ν.map F ≪ m.map F := hac.map hF
  have hκe : κ =ᵐ[ν.map F] κ' := by
    filter_upwards [hκK, hacF.ae_le hκK'] with x h1 h2 using h1.trans h2.symm
  set a := (ν.map F).rnDeriv (m.map F) with ha_def
  have ha : Measurable a := Measure.measurable_rnDeriv _ _
  have hd : (m.map F).withDensity a = ν.map F := Measure.withDensity_rnDeriv_eq _ _ hacF
  rw [← Measure.map_apply hFG hE, hνe, Measure.compProd_congr hκe, ← hd,
    Measure.withDensity_compProd ha, ← hme, withDensity_apply _ hE,
    setLIntegral_map (f := fun z : X × Y => a z.1) hE (ha.comp measurable_fst) hFG]

end General

section Prod

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem eq_withDensity_fst [Nonempty Y] {ν m : Measure (X × Y)} [IsFiniteMeasure ν] [IsFiniteMeasure m]
    {M : X → Measure Y} (hν : Given ν Prod.fst Prod.snd M) (hm : Given m Prod.fst Prod.snd M)
    (hac : ν ≪ m) :
    ν = m.withDensity (fun z => (ν.map Prod.fst).rnDeriv (m.map Prod.fst) z.1) := by
  ext E hE
  rw [withDensity_apply _ hE]
  exact density_of_given hν hm measurable_fst measurable_snd hac hE

theorem eq_withDensity_snd [Nonempty X] {ν m : Measure (X × Y)} [IsFiniteMeasure ν] [IsFiniteMeasure m]
    {K : Y → Measure X} (hν : Given ν Prod.snd Prod.fst K) (hm : Given m Prod.snd Prod.fst K)
    (hac : ν ≪ m) :
    ν = m.withDensity (fun z => (ν.map Prod.snd).rnDeriv (m.map Prod.snd) z.2) := by
  ext E hE
  rw [withDensity_apply _ hE]
  exact density_of_given hν hm measurable_snd measurable_fst hac (measurable_swap hE)

/-- **Splitting two different laws with both conditionals.** -/
theorem split_of_ne [Nonempty X] [Nonempty Y] {K : Y → Measure X} {M : X → Measure Y} {ν π : Measure (X × Y)}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    (hνK : Given ν Prod.snd Prod.fst K) (hνM : Given ν Prod.fst Prod.snd M)
    (hπK : Given π Prod.snd Prod.fst K) (hπM : Given π Prod.fst Prod.snd M) (hne : ν ≠ π) :
    ∃ ρ ρ' : Measure (X × Y), ρ ≪ ν + π ∧ ρ' ≪ ν + π ∧
      (IsProbabilityMeasure ρ ∧ Given ρ Prod.snd Prod.fst K ∧ Given ρ Prod.fst Prod.snd M) ∧
      (IsProbabilityMeasure ρ' ∧ Given ρ' Prod.snd Prod.fst K ∧ Given ρ' Prod.fst Prod.snd M) ∧
      ρ.map Prod.fst ⟂ₘ ρ'.map Prod.fst := by
  set m : Measure (X × Y) := (2 : ℝ≥0∞)⁻¹ • (ν + π) with hm
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2' : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hmu : m univ = 1 := by
    rw [hm, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
      one_add_one_eq_two, ENNReal.inv_mul_cancel h2 h2']
  haveI hm1 : IsProbabilityMeasure m := ⟨hmu⟩
  have hmK : Given m Prod.snd Prod.fst K := given_smul (given_add hνK hπK measurable_snd)
    measurable_snd _
  have hmM : Given m Prod.fst Prod.snd M := given_smul (given_add hνM hπM measurable_fst)
    measurable_fst _
  have hmac : m ≪ ν + π := Measure.smul_absolutelyContinuous
  have hac : ν ≪ m := (Measure.AbsolutelyContinuous.rfl.add_right π).smul_right
    (ENNReal.inv_ne_zero.2 h2')
  set a := (ν.map Prod.fst).rnDeriv (m.map Prod.fst) with ha_def
  set b := (ν.map Prod.snd).rnDeriv (m.map Prod.snd) with hb_def
  have ha : Measurable a := Measure.measurable_rnDeriv _ _
  have hb : Measurable b := Measure.measurable_rnDeriv _ _
  have hfa : Measurable fun z : X × Y => a z.1 := ha.comp measurable_fst
  have hf := eq_withDensity_fst hνM hmM hac
  have hg := eq_withDensity_snd hνK hmK hac
  have hfg : (fun z : X × Y => a z.1) =ᵐ[m] fun z => b z.2 :=
    (withDensity_eq_iff_of_sigmaFinite hfa.aemeasurable
      (hb.comp measurable_snd).aemeasurable).1 (hf.symm.trans hg)
  set A0 : Set X := {x | a x < 1} with hA0_def
  set B0 : Set Y := {y | b y < 1} with hB0_def
  have hA0 : MeasurableSet A0 := measurableSet_lt ha measurable_const
  have hB0 : MeasurableSet B0 := measurableSet_lt hb measurable_const
  set S : Set (X × Y) := Prod.fst ⁻¹' A0 with hS_def
  have hS : S =ᵐ[m] (Prod.snd ⁻¹' B0 : Set (X × Y)) := by
    filter_upwards [hfg] with z hz
    have hz' : a z.1 = b z.2 := hz
    show (a z.1 < 1) = (b z.2 < 1)
    rw [hz']
  have hSc : (Prod.fst ⁻¹' A0ᶜ : Set (X × Y)) =ᵐ[m] (Prod.snd ⁻¹' B0ᶜ : Set (X × Y)) := hS.compl
  -- the total integral of the density
  have hint : ∫⁻ z, a z.1 ∂m = 1 := by
    have := congrArg (fun μ : Measure (X × Y) => μ univ) hf
    simp only [measure_univ] at this
    rw [this, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hone : (∀ᵐ z ∂m, (fun z : X × Y => a z.1) z = (1 : X × Y → ℝ≥0∞) z) → ν = π := by
    intro h1
    have hνm : ν = m := by
      rw [hf, withDensity_congr_ae h1, withDensity_one]
    ext s hs
    have e := congrArg (fun μ : Measure (X × Y) => μ s) hνm
    simp only [hm, Measure.smul_apply, Measure.add_apply, smul_eq_mul] at e
    have e2 : (2 : ℝ≥0∞) * ν s = ν s + π s := by
      rw [e, ← mul_assoc, ENNReal.mul_inv_cancel h2 h2', one_mul, ← e]
    rw [two_mul] at e2
    exact (ENNReal.add_right_inj (measure_ne_top ν s)).1 e2
  have hpos : 0 < m S := by
    refine pos_iff_ne_zero.2 fun h0 => hne (hone ?_)
    have hge : (1 : X × Y → ℝ≥0∞) ≤ᵐ[m] fun z => a z.1 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz
      exact not_lt.1 hz
    refine (ae_eq_of_ae_le_of_lintegral_le hge (by simp) hfa.aemeasurable ?_).symm
    simp only [hint, Pi.one_apply, lintegral_one, measure_univ, le_refl]
  have hposc : 0 < m Sᶜ := by
    refine pos_iff_ne_zero.2 fun h0 => hne (hone ?_)
    have hle : (fun z : X × Y => a z.1) ≤ᵐ[m] 1 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz
      exact (not_not.1 hz).le
    refine ae_eq_of_ae_le_of_lintegral_le hle (by rw [hint]; simp) aemeasurable_const ?_
    simp only [hint, Pi.one_apply, lintegral_one, measure_univ, le_refl]
  have hprob : ∀ T : Set (X × Y), 0 < m T → IsProbabilityMeasure ((m T)⁻¹ • m.restrict T) :=
    fun T hT => ⟨by rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hT.ne' (measure_ne_top m T)]⟩
  have hacT : ∀ T : Set (X × Y), (m T)⁻¹ • m.restrict T ≪ ν + π := fun T =>
    ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _).trans hmac
  refine ⟨(m S)⁻¹ • m.restrict S, (m Sᶜ)⁻¹ • m.restrict Sᶜ, hacT S, hacT Sᶜ,
    ⟨hprob S hpos, ?_, given_smul_restrict hmM measurable_fst hA0 _⟩,
    ⟨hprob Sᶜ hposc, ?_, given_smul_restrict hmM measurable_fst hA0.compl _⟩, ?_⟩
  · rw [Measure.restrict_congr_set hS]
    exact given_smul_restrict hmK measurable_snd hB0 _
  · rw [show Sᶜ = Prod.fst ⁻¹' A0ᶜ from rfl, Measure.restrict_congr_set hSc]
    exact given_smul_restrict hmK measurable_snd hB0.compl _
  · refine ⟨A0ᶜ, hA0.compl, ?_, ?_⟩
    · rw [Measure.map_apply measurable_fst hA0.compl, Measure.smul_apply,
        Measure.restrict_apply (measurable_fst hA0.compl),
        show Prod.fst ⁻¹' A0ᶜ ∩ S = ∅ from by rw [preimage_compl]; exact compl_inter_self _,
        measure_empty, smul_zero]
    · rw [compl_compl, Measure.map_apply measurable_fst hA0, Measure.smul_apply,
        Measure.restrict_apply (measurable_fst hA0),
        show Prod.fst ⁻¹' A0 ∩ Sᶜ = ∅ from inter_compl_self _, measure_empty, smul_zero]

end Prod

/-- **Two different `Bichord` laws give two `Bichord` laws with singular left marginals.** -/
theorem bichord_split {k : ℝ} {w : Word} {ν π : Measure (Curve × Curve)} (hν : Bichord k w ν)
    (hπ : Bichord k w π) (hne : ν ≠ π) :
    ∃ ρ ρ', Bichord k w ρ ∧ Bichord k w ρ' ∧ ρ.map Prod.fst ⟂ₘ ρ'.map Prod.fst := by
  haveI := hν.1
  haveI := hπ.1
  obtain ⟨ρ, ρ', hρ, hρ', ⟨p, gK, gM⟩, ⟨p', gK', gM'⟩, hs⟩ :=
    split_of_ne hν.2.2.1 hν.2.2.2 hπ.2.2.1 hπ.2.2.2 hne
  have hord : ∀ᵐ z ∂(ν + π), OrderedPair z.1 z.2 := ae_add_measure_iff.2 ⟨hν.2.1, hπ.2.1⟩
  exact ⟨ρ, ρ', ⟨p, hρ.ae_le hord, gK, gM⟩, ⟨p', hρ'.ae_le hord, gK', gM'⟩, hs⟩

/-- **Uniqueness of `Bichord` laws from the absence of singular left marginals.** -/
theorem bichord_unique_of_not_singular {k : ℝ} {w : Word}
    (hS : ∀ ρ ρ', Bichord k w ρ → Bichord k w ρ' → ¬ ρ.map Prod.fst ⟂ₘ ρ'.map Prod.fst) :
    ∀ ν ν', Bichord k w ν → Bichord k w ν' → ν = ν' := by
  intro ν ν' hν hν'
  by_contra hne
  obtain ⟨ρ, ρ', hρ, hρ', hs⟩ := bichord_split hν hν' hne
  exact hS ρ ρ' hρ hρ' hs

end IGBlueprint.Lib.N14_1
