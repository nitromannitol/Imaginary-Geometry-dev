import IGBlueprint.Lib.N24_4TestSpace

/-! An integral separation criterion for extending mixing from bounded tests. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ComplexConjugate
namespace IGBlueprint.Lib.N24_4

theorem extend_tests {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {T : Ω → Ω} (hT : MeasurePreserving T P P)
    {s : Set (Ω → ℂ)} (hs : ∀ u ∈ s, MemLp u 2 P)
    (hc : ∀ u ∈ s, (fun x => conj (u x)) ∈ s)
    (ht : ∀ u ∈ s, ∀ v ∈ s, factors P T u v)
    {f g : Ω → ℂ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (he : separates P s f) (he' : separates P s (fun x => conj (g x))) :
    factors P T f g := by
  have h1 : MemLp (fun _ : Ω => (1 : ℂ)) 2 P := memLp_const _
  have h : MemLp (fun x => conj (f x)) 2 P := hf.star
  have hx := detected_test hs hc h (by simpa only [starRingEnd_self_apply] using he)
  have hy := detected_test hs hc hg he'
  have hz := (factors_iff hT h.coeFn_toLp hg.coeFn_toLp h1.coeFn_toLp).2
  suffices factors P T (fun x => conj (conj (f x))) g by
    simpa only [starRingEnd_self_apply] using this
  apply hz
  refine weak_mix hx hy _ _ ?_
  rintro a ⟨u,hu,ha⟩ b ⟨v,hv,hb⟩
  exact (factors_iff hT ha hb h1.coeFn_toLp).1 (ht _ (hc _ hu) v hv)

end IGBlueprint.Lib.N24_4
