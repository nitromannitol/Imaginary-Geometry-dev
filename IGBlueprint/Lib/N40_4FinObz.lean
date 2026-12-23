import IGBlueprint.Lib.N40_4FinOgf
import IGBlueprint.Lib.N29_8FibObs

/-!
# Node 40.4: observation of the tail of the crossing

`obs_tail`: if a path is observed, then the later part, read through a fixed zipping map, is observed too.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_8Fin (Run Obs)
open IGBlueprint.Lib.N42_1Fin (Geo Seen)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {κ : Measure Ω} {J : ℚ → MeasurableSpace Ω} {I I' : Ω → Set ℝ} {Z Z' : Ω → ℝ → ℂ}
  {f : SphereMap} {q : Curve}

theorem mem_seen {z : ℂ} (h : 0 ≤ z.im) (hq : f (pt z) ∉ q.trace) : pt z ∈ Seen f q := by
  rcases eq_or_lt_of_le h with h | h
  · have hz : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h.symm)
    by_cases h0 : z.re = 0
    · exact Or.inr (Or.inr (Or.inl (by rw [hz, h0, Complex.ofReal_zero])))
    · have : ∃ s : Side, z.re ∈ s.ray := by
        rcases lt_or_gt_of_ne h0 with h | h
        · exact ⟨.left, by show 0 < Side.sign .left * z.re; simp only [Side.sign]; linarith⟩
        · exact ⟨.right, by show 0 < Side.sign .right * z.re; simp only [Side.sign]; linarith⟩
      obtain ⟨s, hs⟩ := this
      exact Or.inr (Or.inr (Or.inr ⟨s, z.re, hs, congrArg pt hz, hq⟩))
  · exact Or.inl ⟨z, h, rfl⟩

theorem obs_tail (hO : Obs κ J I Z) (S : Geo f q) (hR : ∀ x, Run (I' x) (Z' x)) (hm : ∀ t : ℚ, MeasurableSet[J t] {x | (t : ℝ) ∈ I' x})
    (hs : ∀ x, I' x ⊆ I x) (hz : ∀ x, ∀ s ∈ I' x, f (pt (Z' x s)) = pt (Z x s)) (hN : ∀ x, ∀ s ∈ I' x, pt (Z x s) ∉ q.trace) :
    Obs κ J I' Z' := by
  classical
  have := CurveBorel.sph_secondCountable
  have := N14_1.sph_borelM
  refine ⟨hO.le, hO.mono, hO.null, hR, hm, fun t B hB => ?_⟩
  have hpt : Measurable pt := PathMeasurable.measurable_pt
  have hcl : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have hclo : MapsTo pt {z : ℂ | 0 ≤ z.im} (closure half) := fun z hz => StrongMarkov.pt_mem_closure_half' hz
  have hcont : ContinuousOn (fun z : ℂ => f (pt z)) {z : ℂ | 0 ≤ z.im} :=
    S.cont.comp OnePoint.continuous_coe.continuousOn hclo
  have hQt : IsClosed q.trace := (N37_3.isCompact_trace q).isClosed
  set Q : Set ℂ := {z : ℂ | 0 ≤ z.im} ∩ (fun z : ℂ => f (pt z)) ⁻¹' (q.traceᶜ) with hQ
  have hQm : MeasurableSet Q := by
    obtain ⟨V, hV, hV'⟩ := continuousOn_iff'.1 hcont _ hQt.isOpen_compl
    rw [hQ, inter_comm, hV']
    exact hV.measurableSet.inter hcl.measurableSet
  have hQi : InjOn (fun z : ℂ => f (pt z)) Q := fun x hx y hy e =>
    OnePoint.coe_injective (S.inj_seen (mem_seen hx.1 hx.2) (mem_seen hy.1 hy.2) e)
  have himg : MeasurableSet ((fun z : ℂ => f (pt z)) '' (Q ∩ B)) :=
    (hQm.inter hB).image_of_continuousOn_injOn (hcont.mono fun z hz => hz.1.1) (hQi.mono inter_subset_left)
  have hmem : ∀ x, (t : ℝ) ∈ I' x → Z' x t ∈ Q := fun x hx => by
    refine ⟨?_, by show f (pt (Z' x t)) ∉ _; rw [hz x _ hx]; exact hN x _ hx⟩
    have h1 := ((hR x).mem _ hx).1
    exact closure_minimal (fun z hz => le_of_lt (show (0 : ℝ) < z.im from hz)) hcl h1
  have hZ : Measurable[J t] fun x => pt ({x | (t : ℝ) ∈ I x}.indicator (fun x => Z x t) x) := hpt.comp (hO.pos t)
  have e : ({x | (t : ℝ) ∈ I' x}.indicator fun x => Z' x t) ⁻¹' B =
      ({x | (t : ℝ) ∈ I' x} ∩ (fun x => pt ({x | (t : ℝ) ∈ I x}.indicator (fun x => Z x t) x)) ⁻¹' ((fun z : ℂ => f (pt z)) '' (Q ∩ B))) ∪
        ({x | (t : ℝ) ∈ I' x}ᶜ ∩ {_x | (0 : ℂ) ∈ B}) := by
    ext x
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    by_cases ht : (t : ℝ) ∈ I' x
    · rw [indicator_of_mem (show x ∈ {x | (t : ℝ) ∈ I' x} from ht), indicator_of_mem (show x ∈ {x | (t : ℝ) ∈ I x} from hs x ht)]
      constructor
      · exact fun h => Or.inl ⟨ht, Z' x t, ⟨hmem x ht, h⟩, hz x _ ht⟩
      · rintro (⟨-, z, ⟨h1, h2⟩, h3⟩ | ⟨h3, -⟩)
        · rwa [← hQi h1 (hmem x ht) (h3.trans (hz x _ ht).symm)]
        · exact absurd ht h3
    · rw [indicator_of_notMem (show x ∉ {x | (t : ℝ) ∈ I' x} from ht)]
      constructor
      · exact fun h => Or.inr ⟨ht, h⟩
      · rintro (⟨h3, -⟩ | ⟨-, h3⟩)
        · exact absurd h3 ht
        · exact h3
  rw [e]
  exact @MeasurableSet.union _ (J t) _ _ (@MeasurableSet.inter _ (J t) _ _ (hm t) (hZ himg))
    (@MeasurableSet.inter _ (J t) _ _ (@MeasurableSet.compl _ _ (J t) (hm t)) (@MeasurableSet.const _ (J t) _))

end IGBlueprint.Lib.N40_4Fin
