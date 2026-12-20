import IGBlueprint.Lib.N59_2DeckArgument
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N17_2Ends

set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace IGBlueprint.Lib.N59_2

/-- The reciprocal real shifts are mutually inverse sphere homeomorphisms. -/
theorem reciprocal_shift_leftInverse (t : ℝ) :
    LeftInverse (exchange ∘ translate ((-t:ℝ):ℂ) ∘ exchange)
      (exchange ∘ translate (t:ℂ) ∘ exchange) := by
  intro x
  simp only [Function.comp_apply,N3_2.exchange_exchange]
  have he (y : Sph) : translate ((-t:ℝ):ℂ) (translate (t:ℂ) y)=y := by
    induction y using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change pt ((z+(t:ℂ))+((-t:ℝ):ℂ))=pt z
      push_cast
      rw [add_neg_cancel_right]
  rw [he,N3_2.exchange_exchange]

theorem reciprocal_shift_continuous (t : ℝ) :
    Continuous (exchange ∘ translate (t:ℂ) ∘ exchange) :=
  N17_2Rev.continuous_exchange.comp ((N30_2Trace.continuous_translate _).comp N17_2Rev.continuous_exchange)

theorem reciprocal_shift_bijOn_half (t : ℝ) :
    BijOn (exchange ∘ translate (t:ℂ) ∘ exchange) half half := by
  refine ⟨reciprocal_shift_mem_half t,(reciprocal_shift_leftInverse t).injective.injOn,?_⟩
  intro y hy
  refine ⟨(exchange ∘ translate ((-t:ℝ):ℂ) ∘ exchange) y,reciprocal_shift_mem_half (-t) hy,?_⟩
  simpa only [neg_neg] using reciprocal_shift_leftInverse (-t) y

theorem reciprocal_shift_zero (t : ℝ) :
    (exchange ∘ translate (t:ℂ) ∘ exchange) (pt 0)=pt 0 := by
  simp only [Function.comp_apply,N17_2Ends.exchange_pt_zero]
  rw [show translate (t:ℂ) pole=pole from rfl,N17_2Ends.exchange_pole]

theorem reciprocal_shift_comp (s t : ℝ) :
    (exchange ∘ translate (s:ℂ) ∘ exchange) ∘ (exchange ∘ translate (t:ℂ) ∘ exchange)=
      exchange ∘ translate ((s+t:ℝ):ℂ) ∘ exchange := by
  funext x
  simp only [Function.comp_apply,N3_2.exchange_exchange]
  have he (y : Sph) : translate (s:ℂ) (translate (t:ℂ) y)=translate ((s+t:ℝ):ℂ) y := by
    induction y using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change pt ((z+(t:ℂ))+(s:ℂ))=pt (z+((s+t:ℝ):ℂ))
      congr 1
      push_cast
      ring
  rw [he]

theorem reciprocal_shift_identity :
    exchange ∘ translate (0:ℂ) ∘ exchange=id := by
  funext x
  have he (y : Sph) : translate (0:ℂ) y=y := by
    induction y using OnePoint.rec with
    | infty => rfl
    | coe z => change pt (z+0)=pt z; rw [add_zero]
  simp only [Function.comp_apply,he,N3_2.exchange_exchange,id_eq]

end IGBlueprint.Lib.N59_2
