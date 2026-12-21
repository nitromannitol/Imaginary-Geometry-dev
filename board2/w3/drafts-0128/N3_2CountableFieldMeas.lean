import IGBlueprint.Lib.N3_2ProtectedFieldMeas

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4.A1Patch

/-- The countable collection of measurable protected rectangle reads
gives precisely the measurable field on their union. For a queried
pair of random times, use the first rectangle containing that pair. -/
theorem isFieldMeas_of_countable_rectangles {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {N : X×Y→ℝ→ℝ→ℝ} {S₁ : ℕ→X→ℝ≥0} {S₂ : ℕ→Y→ℝ≥0}
    (hS₁ : ∀ m,Measurable (S₁ m)) (hS₂ : ∀ m,Measurable (S₂ m))
    (hrect : ∀ m,IsFieldMeas N (fun _ : Unit=>S₁ m) (fun _ : Unit=>S₂ m)) :
    IsFieldMeas N S₁ S₂ := by
  classical
  intro U V hU hV hU0 hV0 hUV
  let D (m : ℕ) (ω : X×Y) := U ω≤S₁ m ω.1 ∧ V ω≤S₂ m ω.2
  have hex (ω : X×Y) : ∃ m,D m ω := hUV ω
  have hD (m : ℕ) : MeasurableSet {ω|D m ω} :=
    (measurableSet_le hU (NNReal.continuous_coe.measurable.comp ((hS₁ m).comp measurable_fst))).inter
      (measurableSet_le hV (NNReal.continuous_coe.measurable.comp ((hS₂ m).comp measurable_snd)))
  let I (ω : X×Y) := Nat.find (hex ω)
  have hI : Measurable I := measurable_find hex hD
  let u (m : ℕ) (ω : X×Y) := min (U ω) (S₁ m ω.1)
  let v (m : ℕ) (ω : X×Y) := min (V ω) (S₂ m ω.2)
  let read (ω : X×Y) (m : ℕ) := N ω (u m ω) (v m ω)
  have hm (m : ℕ) : Measurable (fun ω=>read ω m) :=
    hrect m (u m) (v m)
      (hU.min (NNReal.continuous_coe.measurable.comp ((hS₁ m).comp measurable_fst)))
      (hV.min (NNReal.continuous_coe.measurable.comp ((hS₂ m).comp measurable_snd)))
      (fun ω=>le_min (hU0 ω) (S₁ m ω.1).coe_nonneg)
      (fun ω=>le_min (hV0 ω) (S₂ m ω.2).coe_nonneg)
      (fun ω=>⟨(),min_le_right _ _,min_le_right _ _⟩)
  have hread : Measurable (Function.uncurry read) := measurable_from_prod_countable_left hm
  apply (hread.comp (measurable_id.prodMk hI)).congr
  intro ω
  have hi := Nat.find_spec (hex ω)
  change N ω (min (U ω) (S₁ (I ω) ω.1)) (min (V ω) (S₂ (I ω) ω.2))=_
  rw [min_eq_left hi.1,min_eq_left hi.2]

end IGBlueprint.Lib.N3_2
