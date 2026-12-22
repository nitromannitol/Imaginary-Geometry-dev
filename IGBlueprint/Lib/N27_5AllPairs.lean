import IGBlueprint.Lib.N27_5CaptureDefs
import IGBlueprint.Lib.N27_5_SameSide

/-! 27.5, capture: the local rule holds for every ordered pair of helper
rays of the ensemble. Each pair is moved into columns `0` of the two rows
and the other repetitions are kept as dense reserves. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib

/-- Puts the labels `(0,j,n)` and `(1,j',n')` first and keeps reserves in
repetitions which differ from the selected ones. -/
def pickLab (j n : Fin 2 → ℕ) (a : Fin 2 × ℕ) : Lab :=
  (a.1, match a.2 with
    | 0 => (j a.1, n a.1)
    | p+1 => (p, n a.1 + 1))

theorem pickLab_injective (j n : Fin 2 → ℕ) : Function.Injective (pickLab j n) := by
  rintro ⟨i, p⟩ ⟨i', p'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hi : i = i' := h1
  subst hi
  cases p with
  | zero =>
    cases p' with
    | zero => rfl
    | succ q =>
      have h3 := (Prod.mk.inj h2).2
      change n i = n i + 1 at h3
      omega
  | succ q =>
    cases p' with
    | zero =>
      have h3 := (Prod.mk.inj h2).2
      change n i + 1 = n i at h3
      omega
    | succ q' =>
      have h3 := (Prod.mk.inj h2).1
      change q = q' at h3
      rw [h3]

theorem allPairs {k : ℝ} {T : GatePair → Set HField} (ho : Ordinary k T) {D U : Window}
    (hD : Disk D) (hU : Disk U) (hDU : insideCompactly D U)
    {z : List2} (hz : ∀ i, denseList U (z i)) {θ : Fin 2 → ℝ}
    {μ : Measure (Fld U × Draw)} {Q : Kernel (Fld U) Draw}
    (he : Ensemble k U z θ μ Q) :
    ∀ᵐ f ∂diskLaw0 U, ∀ᵐ y ∂Q f, ReadAll k T D U z θ f y := by
  obtain ⟨hf, hQ, hμ, -⟩ := he
  have hprob : IsProbabilityMeasure μ := hf.2.2.1
  have hsf : SFinite (diskLaw0 U) := by
    by_contra h
    have h0 : μ = 0 := by rw [hμ]; exact Measure.compProd_of_not_sfinite _ _ h
    have h1 : μ univ = 1 := measure_univ
    rw [h0] at h1
    simp at h1
  have hall : ∀ᵐ x ∂μ, ReadAll k T D U z θ x.1 x.2 := by
    have key : ∀ j n j' n' : ℕ, ∀ᵐ x ∂μ,
        let u := auxRay k U z θ x.2 (0,j,n)
        let v := auxRay k U z θ x.2 (1,j',n')
        ∀ s t, u.freshAt v s t → u.pos s ∈ points D →
          LocalRule k T (restrictField D x.1) u v s t := by
      intro j n j' n'
      let f := pickLab ![j, j'] ![n, n']
      have h2 := family_select hf f (pickLab_injective _ _)
      have h3 := ho μ U D Prod.fst (fun a => z (f a).1 (f a).2.1) θ
        (fun x a => x.2 (f a)) hU hD hDU h2 (fun i => hz i)
      exact h3
    have h4 := ae_all_iff.2 fun j => ae_all_iff.2 fun n => ae_all_iff.2 fun j' =>
      ae_all_iff.2 fun n' => key j n j' n'
    filter_upwards [h4] with x hx
    intro j n j' n'
    exact hx j n j' n'
  rw [hμ] at hall
  exact Measure.ae_ae_of_ae_compProd hall

end IGBlueprint.Lib.N27_5
