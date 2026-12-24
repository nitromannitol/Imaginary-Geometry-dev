import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Node 11.4: a disintegration read through a record

The domain Markov property gives the law of the continuation after a stopped arc. The stroke reads
the arc as a record in other coordinates, from which the arc can be drawn again. Any version of the
continuation given the record is then the continuation given the arc drawn from it.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N11_4

theorem record_markov {α α' β γ : Type*} [MeasurableSpace α] [MeasurableSpace α']
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace.CountableOrCountablyGenerated β γ]
    (μ : Measure α) [IsFiniteMeasure μ] (a : α → α') (b : α → γ) (ha : Measurable a)
    (hb : Measurable b) (M : Kernel α' γ) [IsFiniteKernel M]
    (hsplit : μ.map (fun x => (a x, b x)) = μ.map a ⊗ₘ M)
    (rd : α' → β) (phys : β → α') (hrd : Measurable rd) (hphys : Measurable phys)
    (hinv : ∀ᵐ x ∂μ.map a, phys (rd x) = x)
    (record : α → β) (tail : α → γ) (hrec : ∀ᵐ x ∂μ, record x = rd (a x))
    (htail : ∀ᵐ x ∂μ, tail x = b x)
    (L : Kernel β γ) [IsFiniteKernel L]
    (h : μ.map (fun x => (record x, tail x)) = μ.map record ⊗ₘ L) :
    ∀ᵐ r ∂μ.map record, L r = M (phys r) := by
  set ν := μ.map a with hν
  have h1 : μ.map record = ν.map rd := by
    rw [Measure.map_congr hrec, hν, Measure.map_map hrd ha]
    rfl
  have m2 : Measurable fun p : α' × γ => (rd p.1, p.2) :=
    (hrd.comp measurable_fst).prodMk measurable_snd
  have h2 : μ.map (fun x => (record x, tail x)) = (ν ⊗ₘ M).map (fun p => (rd p.1, p.2)) := by
    have e : (fun x => (record x, tail x)) =ᵐ[μ] fun x => (rd (a x), b x) := by
      filter_upwards [hrec, htail] with x h1 h2
      rw [h1, h2]
    have mab : Measurable fun x => (a x, b x) := ha.prodMk hb
    rw [Measure.map_congr e, ← hsplit, Measure.map_map m2 mab]
    rfl
  have h3 : (ν ⊗ₘ M).map (fun p => (rd p.1, p.2)) = ν.map rd ⊗ₘ M.comap phys hphys := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply m2 hs, Measure.compProd_apply (m2 hs), Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hrd]
    refine lintegral_congr_ae ?_
    filter_upwards [hinv] with x hx
    rw [Kernel.comap_apply, hx]
    rfl
  have h4 : μ.map record ⊗ₘ L = μ.map record ⊗ₘ M.comap phys hphys := by
    rw [← h, h2, h3, h1]
  have : IsFiniteMeasure (μ.map record) := by rw [h1]; infer_instance
  filter_upwards [Kernel.ae_eq_of_compProd_eq h4] with r hr
  rw [hr, Kernel.comap_apply]

end IGBlueprint.Lib.N11_4
