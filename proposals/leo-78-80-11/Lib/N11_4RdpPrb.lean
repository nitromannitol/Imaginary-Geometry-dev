import IGBlueprint.Lib.N11_4RdpLaw
import IGBlueprint.Lib.N11_4RdrPack

/-!
# Node 11.4, `DepPart`: the measure part

`split_base`: a finite kernel `ρ` of records, compared with one measure `β` of crossings: `ρ t = exp M · β ⊗ E t` wherever the first
marginal is at most `exp M · β`, with one kernel `E` of mass at most 1.
`dep_pack`: the exterior kernel, which sees a key only, and one Borel log factor, for all states at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_4Rdp

open IGBlueprint IGBlueprint.Lib.N11_3Fin

section
variable {T Y X : Type} [MeasurableSpace T] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace X] [StandardBorelSpace X]
  [Nonempty X]

theorem split_base (ρ : Kernel T (Y × X)) [IsFiniteKernel ρ] (β : Measure Y) [IsFiniteMeasure β] (M : ℝ) :
    ∃ E : Kernel (T × Y) X, IsFiniteKernel E ∧ (∀ z, E z univ ≤ 1) ∧
      ∀ t, (ρ t).map Prod.fst ≤ ENNReal.ofReal (Real.exp M) • β →
        ρ t = ENNReal.ofReal (Real.exp M) • (β ⊗ₘ E.comap (Prod.mk t) measurable_prodMk_left) ∧
        ∀ c : ℝ, ENNReal.ofReal c • β ≤ (ρ t).map Prod.fst → ∀ᵐ q ∂β, c * Real.exp (-M) ≤ (E (t, q)).real univ := by
  set C : ℝ≥0∞ := ENNReal.ofReal (Real.exp M) with hC
  have C0 : C ≠ 0 := ex_ne M
  have Ct : C ≠ ⊤ := ENNReal.ofReal_ne_top
  let f : T × Y → ℝ≥0∞ := fun z => Kernel.rnDeriv (Kernel.fst ρ) (Kernel.const T β) z.1 z.2
  have mf : Measurable f := Kernel.measurable_rnDeriv _ _
  let h : T × Y → ℝ≥0∞ := fun z => min 1 (C⁻¹ * f z)
  have mh : Measurable h := measurable_const.min (mf.const_mul _)
  have mu : Measurable (Function.uncurry fun (z : T × Y) (_ : X) => h z) := mh.comp measurable_fst
  let E : Kernel (T × Y) X := Kernel.withDensity (Kernel.condKernel ρ) fun z _ => h z
  have Ev : ∀ z, E z = h z • Kernel.condKernel ρ z := fun z => by
    show Kernel.withDensity _ _ z = _
    rw [Kernel.withDensity_apply _ mu, withDensity_const]
  have E1 : ∀ z, E z univ = h z := fun z => by rw [Ev, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  have Ef : IsFiniteKernel E := ⟨1, ENNReal.one_lt_top, fun z => (E1 z).le.trans (min_le_left _ _)⟩
  refine ⟨E, Ef, fun z => (E1 z).le.trans (min_le_left _ _), fun t ht => ?_⟩
  have fe : (Kernel.fst ρ) t = (ρ t).map Prod.fst := Kernel.fst_apply _ _
  have ac : (Kernel.fst ρ) t ≪ Kernel.const T β t := by
    rw [fe]
    exact (Measure.absolutelyContinuous_of_le ht).trans Measure.smul_absolutelyContinuous
  have mft : Measurable fun q => f (t, q) := mf.comp measurable_prodMk_left
  have e1 : (Kernel.fst ρ) t = β.withDensity fun q => f (t, q) := by
    have a1 : (fun q => f (t, q)) =ᵐ[β] ((Kernel.fst ρ) t).rnDeriv (Kernel.const T β t) :=
      Kernel.rnDeriv_eq_rnDeriv_measure
    rw [withDensity_congr_ae a1]
    exact (Measure.withDensity_rnDeriv_eq _ _ ac).symm
  have up : ∀ᵐ q ∂β, f (t, q) ≤ C := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (g := fun _ => C) mft fun s hs _ => ?_
    rw [← withDensity_apply _ hs, ← e1, fe, setLIntegral_const, ← smul_eq_mul, ← Measure.smul_apply]
    exact ht s
  have hC' : ∀ᵐ q ∂β, C * h (t, q) = f (t, q) := by
    filter_upwards [up] with q hq
    have : C⁻¹ * f (t, q) ≤ 1 := by
      rw [← ENNReal.inv_mul_cancel C0 Ct]
      exact mul_le_mul_right hq _
    show C * min 1 _ = _
    rw [min_eq_right this, ← mul_assoc, ENNReal.mul_inv_cancel C0 Ct, one_mul]
  refine ⟨?_, fun c hc => ?_⟩
  · have e2 : ρ t = (Kernel.fst ρ) t ⊗ₘ (Kernel.condKernel ρ).sectR t := by
      rw [← Kernel.compProd_apply_eq_compProd_sectR, ρ.disintegrate ρ.condKernel]
    refine Measure.ext fun S hS => ?_
    have mk : Measurable fun q => (Kernel.condKernel ρ).sectR t q (Prod.mk q ⁻¹' S) :=
      Kernel.measurable_kernel_prodMk_left (κ := (Kernel.condKernel ρ).sectR t) hS
    rw [e2, Measure.compProd_apply hS, e1, lintegral_withDensity_eq_lintegral_mul _ mft mk, Measure.smul_apply,
      Measure.compProd_apply hS, smul_eq_mul, ← lintegral_const_mul' _ _ Ct]
    refine lintegral_congr_ae ?_
    filter_upwards [hC'] with q hq
    show f (t, q) * _ = C * E (t, q) _
    rw [Ev, Measure.smul_apply, smul_eq_mul, ← mul_assoc, hq]
    rfl
  · have lo : ∀ᵐ q ∂β, ENNReal.ofReal c ≤ f (t, q) := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (f := fun _ => ENNReal.ofReal c) measurable_const fun s hs _ => ?_
      rw [← withDensity_apply (fun q => f (t, q)) hs, ← e1, fe, setLIntegral_const, ← smul_eq_mul, ← Measure.smul_apply]
      exact hc s
    filter_upwards [lo, hC'] with q h1 h2
    have h3 : (h (t, q)).toReal * Real.exp M = (f (t, q)).toReal := by
      rw [← h2, ENNReal.toReal_mul, hC, ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_comm]
    have h4 : c ≤ (f (t, q)).toReal := by
      have ft : f (t, q) ≠ ⊤ := by
        rw [← h2]
        exact ENNReal.mul_ne_top Ct (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
      exact (ENNReal.ofReal_le_iff_le_toReal ft).1 h1
    rw [Measure.real, E1, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), h3]
    exact h4

/-- **The exterior kernel and the log factor.** `κ z`: the records of the true chord; `ν`: those of the alternative chord of a key. -/
theorem dep_pack {Z K : Type} [MeasurableSpace Z] [MeasurableSpace K] (κ : Kernel Z (Y × X)) [IsFiniteKernel κ]
    (ν : Kernel K (Y × X)) [IsFiniteKernel ν] {key : Z → K} (hkey : Measurable key) (β : Measure Y) [IsFiniteMeasure β]
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ (E : Kernel (K × Y) X) (g : Z × (Y × X) → ℝ), IsFiniteKernel E ∧ (∀ q, E q univ ≤ 1) ∧ Measurable g ∧ (∀ q, |g q| ≤ 3 * M) ∧
      ∀ z, (ν (key z)).map Prod.fst ≤ ENNReal.ofReal (Real.exp M) • β → Near (2 * M) (κ z) (ν (key z)) →
        ν (key z) = ENNReal.ofReal (Real.exp M) • (β ⊗ₘ E.comap (Prod.mk (key z)) measurable_prodMk_left) ∧
        κ z = weight (β ⊗ₘ E.comap (Prod.mk (key z)) measurable_prodMk_left) (fun x => Real.exp (g (z, x))) ∧
        (∀ c : ℝ, ENNReal.ofReal c • β ≤ (ν (key z)).map Prod.fst → ∀ᵐ q ∂β, c * Real.exp (-M) ≤ (E (key z, q)).real univ) ∧
        ∀ z', key z' = key z → Near (2 * M) (κ z') (ν (key z')) → ∀ ε : ℝ, Near ε (κ z) (κ z') →
          ∀ᵐ x ∂β ⊗ₘ E.comap (Prod.mk (key z)) measurable_prodMk_left, |g (z, x) - g (z', x)| ≤ ε := by
  obtain ⟨E, Ef, E1, hE⟩ := split_base ν β M
  let c0 : Kernel Z Y := Kernel.const Z β
  let η : Kernel (Z × Y) X := E.comap (fun q => (key q.1, q.2)) ((hkey.comp measurable_fst).prodMk measurable_snd)
  let m : Kernel Z (Y × X) := c0 ⊗ₖ η
  have me : ∀ z, m z = β ⊗ₘ E.comap (Prod.mk (key z)) measurable_prodMk_left := fun z => by
    show (c0 ⊗ₖ η) z = _
    rw [Kernel.compProd_apply_eq_compProd_sectR]
    rfl
  obtain ⟨g, mg, bg, hg⟩ := N11_4Rdr.dens κ m (M := 3 * M) (by linarith)
  refine ⟨E, g, Ef, E1, mg, bg, fun z hz hn => ?_⟩
  obtain ⟨h1, h2⟩ := hE _ hz
  have nm : ∀ z, (ν (key z)).map Prod.fst ≤ ENNReal.ofReal (Real.exp M) • β → Near (2 * M) (κ z) (ν (key z)) →
      Near (3 * M) (κ z) (m z) := fun z hz hn => by
    have a : Near M (ν (key z)) (m z) := by
      have e := (hE _ hz).1
      rw [← me] at e
      refine ⟨e.le, ?_⟩
      rw [e, smul_smul, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      refine Measure.le_iff'.2 fun s => ?_
      rw [Measure.smul_apply, smul_eq_mul]
      refine le_mul_of_one_le_left zero_le ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
    exact (hn.trans a).mono (by linarith)
  have n1 := nm z hz hn
  obtain ⟨g1, g2⟩ := hg z n1
  refine ⟨h1, ?_, h2, fun z' hk hn' ε hε => ?_⟩
  · rw [← me]; exact g1
  · have n2 := nm z' (by rw [hk]; exact hz) hn'
    have em : m z' = m z := by rw [me, me, hk]
    obtain ⟨-, g3⟩ := hg z' n2
    rw [em] at g3 n2
    rw [← me]
    filter_upwards [g2, g3, (lg_spec n1).2.1, (lg_spec n2).2.1] with x a1 a2 a3 a4
    rw [a1, a2]
    exact lg_close n2 hε x ⟨a3, a4⟩

end

end IGBlueprint.Lib.N11_4Rdp
