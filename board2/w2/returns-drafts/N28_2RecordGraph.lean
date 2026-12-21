import IGBlueprint.S24Window

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The exact marked-window graph of 24.1 carries every fixed
reference test of the whole local path and field pair. -/
theorem openingLaw_typical {o : Opening} {q : ℝ}
    {J : Measure (Curve × Fld (hCap (2*o.R)))} (hJ : o.Law q J)
    {E : Curve × Fld (hCap (2*o.R)) → Prop}
    (hE : ∀ᵐ x ∂o.reference q, E x) : ∀ᵐ x ∂J, E x := hJ.1.1.ae_le hE

/-- Two actual marked-window samples with laws equivalent to the same
reference and identical calibrated fields have exactly the same
stopped directed graph. This assertion allows any coupling of the
original experiments and any absolutely continuous changes of their
whole local pair laws. -/
theorem opening_graph_common {Ω : Type*} [MeasurableSpace Ω]
    {o : Opening} {q : ℝ} {P : Measure Ω}
    {J K : Measure (Curve × Fld (hCap (2*o.R)))}
    (hJ : o.Law q J) (hK : o.Law q K)
    {A B : Ω → Curve × Fld (hCap (2*o.R))}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hLA : P.map A ≪ J) (hLB : P.map B ≪ K) :
    ∀ᵐ x ∂P, (A x).2 = (B x).2 → (A x).1 = (B x).1 := by
  obtain ⟨_,F,hFm,hFJ,hFRef⟩ := hJ
  have hFK : ∀ᵐ x ∂K, F x.2 = x.1 := openingLaw_typical hK hFRef
  have hAF := ae_of_ae_map hA (hLA.ae_le hFJ)
  have hBF := ae_of_ae_map hB (hLB.ae_le hFK)
  filter_upwards [hAF,hBF] with x hx hy he
  rw [← hx,← hy,he]

/-- The disk graph and every fixed conull reference test can be used
simultaneously at all countably selected actual recorded openings. -/
theorem ae_countable_opening_tests {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (q b C : ℝ) (o : ℕ → Opening) (J : ℕ → Measure DiskPair)
    (F : ℕ → Ω → DiskPair)
    (hF : ∀ n, HasLawOn P (F n) (J n))
    (hG : ∀ n, (o n).graph q b C (J n))
    (hRead : ∀ n, AEMeasurable (fun x : DiskPair =>
      ((o n).cut x.1,(o n).localField q b C x.2)) (J n))
    (E : (n : ℕ) → Curve × Fld (hCap (2*(o n).R)) → Prop)
    (hE : ∀ n, ∀ᵐ x ∂(o n).reference q, E n x) :
    ∀ᵐ x ∂P, ∀ n, ‖(o n).inv ((F n x).1.tip ((o n).time (F n x).1))‖ = (o n).R ∧
      E n ((o n).cut (F n x).1,(o n).localField q b C (F n x).2) := by
  apply ae_all_iff.2
  intro n
  have hTest := ae_of_ae_map (hRead n) (openingLaw_typical (hG n).2 (hE n))
  exact ae_of_ae_map (hF n).1 ((hF n).2.symm ▸ (hG n).1.and hTest)

end IGBlueprint.Lib.N28_2
