import IGBlueprint.Lib.N27_1_TrialGraph
import IGBlueprint.Lib.N27_1_Version
import IGBlueprint.Lib.N27_1_Flattenings
import IGBlueprint.Lib.N27_1_RegularPairs

/-! Node 27.1, piece 13j: one Borel version of the trial predicate on actual and resampled pairs. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items
namespace Versions
variable {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {k : ℝ}
variable {K : Kernel (Fld d.b.U) (ℕ → Ray)}
  {R : Kernel Rc (Input d.b)} {ρ : Ray → Rc}

-- 13j
theorem bothVersions (hv : d.valid k)
    (hK : IsMarkovKernel K) (hg : Given d.P d.h d.γ K)
    (hR : IsMarkovKernel R) (hG : Given d.P d.rc d.raw R) (j n : ℕ) :
    ∃ B : Set Joint, MeasurableSet B ∧
      (∀ᵐ x ∂d.P, d.s x < d.T x →
        (orig d n x ∈ B ↔ d.realTrial k j (d.rc x) n (d.γ x 0) (d.γ x (d.i x n)))) ∧
      ∀ᵐ r ∂d.P.map d.rc, r.2.2.1 < r.1.1 → ∀ᵐ x ∂R r, ∀ᵐ w ∂K x.1,
        (res n r x.2 w ∈ B ↔ d.realTrial k j r n x.2 (w (r.2.2.2 n))) := by
  have : IsProbabilityMeasure d.P := hv.1.2.2.1
  obtain ⟨F, hf⟩ := flattenings
  obtain ⟨D, hD, hDiff⟩ := trialGraph d k j n hf
  obtain ⟨hreg, hreg'⟩ := regularPairs hv hK hg hR hG n
  have hidx : Measurable fun p : Rc => p.2.2.2 n :=
    (measurable_pi_apply n).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have heval : Measurable fun p : ℕ × (ℕ → Ray) => p.2 p.1 :=
    measurable_from_prod_countable_right fun m => measurable_pi_apply m
  -- the actual pairs
  have horig : AEMeasurable (orig d n) d.P := by
    have h : Measurable fun q : Rc × (ℕ → Ray) => ((q.1, q.2 0, q.2 (q.1.2.2.2 n)) : Joint) :=
      measurable_fst.prodMk (((measurable_pi_apply 0).comp measurable_snd).prodMk
        (heval.comp ((hidx.comp measurable_fst).prodMk measurable_snd)))
    exact h.comp_aemeasurable (hG.1.prodMk hg.2.1)
  -- the resampled pairs
  set ν := d.P.map d.rc with hν
  set K' : Kernel (Rc × Input d.b) (ℕ → Ray) :=
    K.comap (fun p => p.2.1) (measurable_fst.comp measurable_snd) with hK'
  have : IsMarkovKernel K' := by rw [hK']; infer_instance
  set κ := (ν ⊗ₘ R) ⊗ₘ K' with hκ
  set rs : (Rc × Input d.b) × (ℕ → Ray) → Joint := fun p => res n p.1.1 p.1.2.2 p.2 with hrs
  have hrsm : Measurable rs := by
    refine (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk ?_)
    exact heval.comp ((hidx.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  obtain ⟨S, hS, hae⟩ := version hD (d.P.map (orig d n) + κ.map rs)
  rw [ae_add_measure_iff] at hae
  have h1 : ∀ᵐ x ∂d.P, orig d n x ∈ S ↔ D (orig d n x) := ae_of_ae_map horig hae.1
  have h2 : ∀ᵐ p ∂κ, rs p ∈ S ↔ D (rs p) := ae_of_ae_map hrsm.aemeasurable hae.2
  have h3 := Measure.ae_ae_of_ae_compProd (Measure.ae_ae_of_ae_compProd h2)
  refine ⟨S, hS, ?_, ?_⟩
  · filter_upwards [h1, hreg] with x hx ht hs
    exact hx.trans (hDiff _ ht.1 (ht.2 hs))
  · filter_upwards [h3, hreg'] with r hr hr' hs
    filter_upwards [hr, hr'] with x hx hx'
    filter_upwards [hx, hx'] with w hw hw'
    exact hw.trans (hDiff _ hw'.1 (hw'.2 hs))

end Versions
end Items

end IGBlueprint.Lib.N27_1.Q025
