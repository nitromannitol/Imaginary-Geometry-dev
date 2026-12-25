import MoT.S05M6B
import MoT.S05M6A

/-!
# 5.M6, part C: charts which are conformal only almost surely

Off the good event the data are replaced by the data at one good sample point. This is measurable for the
σ-algebra `star 𝒟 P` of the events known from `𝒟` up to null sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S05M6

variable {Ω : Type}

theorem knownBy_self' {α : Type} [MeasurableSpace α] [mΩ : MeasurableSpace Ω] {P : Measure Ω} {f : Ω → α} :
    KnownBy mΩ P f ↔ AEMeasurable f P := Iff.rfl

section
variable {𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The sample point itself on the event `C`, and `ω₀` off `C`. -/
def move (C : Set Ω) (ω₀ ω : Ω) : Ω := if ω ∈ C then ω else ω₀

omit mΩ in
theorem move_mem {C : Set Ω} {ω₀ : Ω} (h : ω₀ ∈ C) (ω : Ω) : move C ω₀ ω ∈ C := by
  unfold move; split_ifs with h1
  · exact h1
  · exact h

omit mΩ in
theorem move_eq {C : Set Ω} {ω₀ ω : Ω} (h : ω ∈ C) : move C ω₀ ω = ω := ite_eq_left h

theorem KnownBy.move {α : Type} [MeasurableSpace α] {f : Ω → α} (hf : KnownBy 𝒟 P f) {C : Set Ω}
    (hC : ∀ᵐ ω ∂P, ω ∈ C) (ω₀ : Ω) : Measurable[S05M6.star 𝒟 P] fun ω => f (S05M6.move C ω₀ ω) := by
  refine KnownBy.star (hf.congr ?_)
  filter_upwards [hC] with ω hω
  rw [move_eq hω]

theorem known_patch (γ : ℝ) {p : Ω → Patch} {V : Ω → Window} {F : Ω → ℂ → ℂ} (hp : KnownBy 𝒟 P p)
    (hV : KnownBy 𝒟 P V) (hc : ∀ᵐ ω ∂P, Conf (F ω) (V ω) (p ω).dom)
    (hF : ∀ z, KnownBy 𝒟 P fun ω => (points (V ω)).indicator (F ω) z) :
    KnownBy 𝒟 P fun ω => (⟨V ω, chg γ (V ω) (F ω) (p ω).h⟩ : Patch) := by
  rcases Set.eq_empty_or_nonempty {ω | Conf (F ω) (V ω) (p ω).dom} with h | ⟨ω₀, h₀⟩
  · refine ⟨fun _ => default, @measurable_const _ _ _ 𝒟 _, hc.mono fun ω hω => ?_⟩
    exact absurd (show ω ∈ {ω | Conf (F ω) (V ω) (p ω).dom} from hω) (h ▸ notMem_empty ω)
  · let r := move {ω | Conf (F ω) (V ω) (p ω).dom} ω₀
    have h1 : KnownBy 𝒟 P fun ω => (⟨V (r ω), chg γ (V (r ω)) (F (r ω)) (p (r ω)).h⟩ : Patch) :=
      knownBy_patch_of_star (@meas_patch Ω (star 𝒟 P) γ (fun ω => p (r ω)) (fun ω => V (r ω))
        (fun ω => F (r ω)) (hp.move hc ω₀) (hV.move hc ω₀) (fun ω => move_mem h₀ ω)
        fun z => (hF z).move hc ω₀)
    refine h1.congr ?_
    filter_upwards [hc] with ω hω
    exact congrArg (fun ω => (⟨V ω, chg γ (V ω) (F ω) (p ω).h⟩ : Patch)) (move_eq hω)

theorem known_family (γ : ℝ) {U V : Window} {h : Ω → Fld U} {F : Ω → ℂ → ℂ} (hh : KnownBy 𝒟 P h)
    (hc : ∀ᵐ ω ∂P, Conf (F ω) V U) (hF : ∀ z ∈ points V, KnownBy 𝒟 P fun ω => F ω z) :
    KnownBy 𝒟 P fun ω => chg γ V (F ω) (h ω) := by
  rcases Set.eq_empty_or_nonempty {ω | Conf (F ω) V U} with h1 | ⟨ω₀, h₀⟩
  · refine ⟨fun _ => 0, @measurable_const _ _ _ 𝒟 _, hc.mono fun ω hω => ?_⟩
    exact absurd (show ω ∈ {ω | Conf (F ω) V U} from hω) (h1 ▸ notMem_empty ω)
  · let r := move {ω | Conf (F ω) V U} ω₀
    have h1 : Measurable[star 𝒟 P] fun ω => chg γ V (F (r ω)) (h ω) :=
      Measurable.comp (g := fun q : Fld U × Ω => chg γ V (F (r q.2)) q.1)
        (@meas_family Ω (star 𝒟 P) γ U V (fun ω => F (r ω)) (fun ω => move_mem h₀ ω)
          fun z hz => (hF z hz).move hc ω₀)
        (hh.star.prodMk (@measurable_id _ (star 𝒟 P)))
    refine (knownBy_of_star h1).congr ?_
    filter_upwards [hc] with ω hω
    have h2 : r ω = ω := move_eq hω
    simp only [h2]

end

end MoT.S05M6
