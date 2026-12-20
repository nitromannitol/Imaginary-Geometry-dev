import IGBlueprint.Lib.N4_5KernelMean
import IGBlueprint.Lib.N4_5ZS

/-! Countable compact tests suffice for all pocket tests, and finite smooth cuts turn their
kernel means into the mean on any finite ball cover in the eligible union. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators

namespace IGBlueprint.Lib.N4_5KernelUnion

open IGBlueprint IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5ZR IGBlueprint.Lib.N4_5ZQ
open IGBlueprint.Lib.N4_5ZS IGBlueprint.Lib.N4_5KernelMean

local notation "BallCode" => ℚ × ℚ × ℚ

/-- A countable family of connected compact sets suffices for the mean identity of a fixed
test in every eligible pocket. -/
theorem mean_of_compacts {k : ℝ} {w : Word} [IsFiniteMeasure (paired k w)]
    (M : Curve → ℂ → ℝ) (Φ : HTest)
    (h : ∀ s : Finset BallCode, tsupport Φ ⊆ Kc s → Kc s ⊆ H → IsPreconnected (Kc s) →
      (Kc s).Nonempty → ∀ᵐ c ∂(paired k w).map Prod.fst, ∀ p : Pocket, p.eligible w c →
        Kc s ⊆ points p.dom → kernelMean k w Φ c = ∫ z, M c z * Φ z) :
    ∀ᵐ c ∂(paired k w).map Prod.fst, ∀ p : Pocket, p.eligible w c → tsupport Φ ⊆ points p.dom →
      kernelMean k w Φ c = ∫ z, M c z * Φ z := by
  have hall : ∀ s : Finset BallCode, ∀ᵐ c ∂(paired k w).map Prod.fst, tsupport Φ ⊆ Kc s →
      Kc s ⊆ H → IsPreconnected (Kc s) → (Kc s).Nonempty →
      ∀ p : Pocket, p.eligible w c → Kc s ⊆ points p.dom →
        kernelMean k w Φ c = ∫ z, M c z * Φ z := fun s => by
    by_cases hs : tsupport Φ ⊆ Kc s ∧ Kc s ⊆ H ∧ IsPreconnected (Kc s) ∧ (Kc s).Nonempty
    · filter_upwards [h s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2] with c hc _ _ _ _ using hc
    · exact ae_of_all _ fun c h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hs
  filter_upwards [ae_all_iff.2 hall] with c hc p hp hΦ
  obtain ⟨z, hz, e⟩ := hp.1.2.2.2.1
  have hpo : IsOpen (points p.dom) := p.dom.isOpen
  have hpc : IsPreconnected (points p.dom) := e ▸ isPreconnected_connectedComponentIn
  have hzp : z ∈ points p.dom := e ▸ mem_connectedComponentIn hz
  have hpH : points p.dom ⊆ H := e ▸ (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨s, hKs, hsp, hsc, hzs⟩ := exists_Kc hpo hpc hzp Φ.hasCompactSupport hΦ
  exact hc s hKs (hsp.trans hpH) hsc ⟨z, hzs⟩ p hp hsp

private theorem integrable_pair {V : Set ℂ} {m : ℂ → ℝ} (hm : LocallyIntegrableOn m V)
    (Φ : HTest) (hΦ : tsupport Φ ⊆ V) : Integrable fun z => m z * Φ z := by
  have hmK := hm.integrableOn_compact_subset hΦ Φ.hasCompactSupport
  have hΦK := Φ.continuous.memLp_top_of_hasCompactSupport Φ.hasCompactSupport
    (volume.restrict (tsupport Φ))
  have hK : IntegrableOn (fun z => m z * Φ z) (tsupport Φ) := by
    change Integrable (m * (Φ : ℂ → ℝ)) (volume.restrict (tsupport Φ))
    simpa only [mul_comm] using hmK.mul_of_top_right hΦK
  apply (integrableOn_iff_integrable_of_support_subset ?_).1 hK
  intro z hz
  by_contra hn
  exact hz (by show m z * Φ z = 0; rw [image_eq_zero_of_notMem_tsupport hn, mul_zero])

/-- The mean of a test in a finite ball cover inside the eligible union follows from the
single-pocket identities for its countably many smooth cuts. -/
theorem mean_of_pocket_cuts {k : ℝ} {w : Word} [IsFiniteMeasure (paired k w)]
    (M : Curve → ℂ → ℝ) (Φ : HTest) {s : Finset BallCode} (hs : tsupport Φ ⊆ ob s)
    (hM : ∀ᵐ c ∂(paired k w).map Prod.fst, LocallyIntegrableOn (M c) (Vs w c))
    (hint : ∀ t : Finset BallCode, ∀ᵐ c ∂(paired k w).map Prod.fst,
      Integrable (fun u : HField => u (cut Φ t)) ((paired k w).condKernel c))
    (hcut : ∀ t : Finset BallCode, ∀ᵐ c ∂(paired k w).map Prod.fst, ∀ p : Pocket,
      p.eligible w c → tsupport (cut Φ t) ⊆ points p.dom →
      kernelMean k w (cut Φ t) c = ∫ z, M c z * cut Φ t z) :
    ∀ᵐ c ∂(paired k w).map Prod.fst, ob s ⊆ Vs w c →
      kernelMean k w Φ c = ∫ z, M c z * Φ z := by
  filter_upwards [hM, ae_all_iff.2 hint, ae_all_iff.2 hcut] with c hmc hic hcc hcover
  obtain ⟨d, hd, he⟩ := exists_sum_cut Φ hs hcover
  calc
    kernelMean k w Φ c = ∑ t ∈ d, kernelMean k w (cut Φ t) c := by
      conv_lhs => rw [he]
      unfold kernelMean
      simp only [map_sum]
      exact integral_finsetSum d (fun t _ => hic t)
    _ = ∑ t ∈ d, ∫ z, M c z * cut Φ t z := by
      refine Finset.sum_congr rfl fun t ht => ?_
      obtain ⟨p, hp, hsub⟩ := hd t ht
      exact hcc t p hp hsub
    _ = ∫ z, M c z * Φ z := by
      rw [← integral_finsetSum d (fun t ht => ?_)]
      · congr 1
        funext z
        rw [← Finset.mul_sum]
        congr 1
        have hev (e : Finset (Finset BallCode)) :
            (∑ t ∈ e, cut Φ t z) = (∑ t ∈ e, cut Φ t) z := by
          refine Finset.induction_on e (by simp) ?_
          intro t f ht ih
          rw [Finset.sum_insert ht, Finset.sum_insert ht]
          change cut Φ t z + ∑ u ∈ f, cut Φ u z = cut Φ t z + (∑ u ∈ f, cut Φ u) z
          rw [ih]
        rw [hev d, ← he]
      · obtain ⟨p, hp, hsub⟩ := hd t ht
        exact integrable_pair hmc _ (hsub.trans (mem_Vs hp))

end IGBlueprint.Lib.N4_5KernelUnion
