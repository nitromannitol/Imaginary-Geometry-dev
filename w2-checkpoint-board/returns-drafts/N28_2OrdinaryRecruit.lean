import IGBlueprint.Lib.N28_2OrdinaryArray

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Reading the centered shifted field back on the physical smaller
window recovers the exact regular field restriction. -/
theorem moveField_back {V O : Window} (hV : V ≠ ⊤) (hOV : O ≤ V)
    (z : ℂ) (c : ℝ) (h : Fld V) :
    moveField O (-z) (-c) (moveField (around V z) z c h) = restrictField O h := by
  have hb := around_translate_bij hV z
  have hm := around_translate_back hV z
  unfold moveField
  rw [show (fun w : ℂ => w+ -z) = (fun w => w-z) from funext fun _ => (sub_eq_add_neg _ _).symm]
  rw [N4_6FieldCompose.pullAdd_comp (differentiable_id.add_const z).differentiableOn
    (fun _ _ _ _ he => add_right_cancel he) hm continuousOn_const
    (hb.1.mono hOV) (hb.2.injOn.mono hOV) (hb.2.mapsTo.mono_left hOV) continuousOn_const]
  have he : (fun w : ℂ => w+z) ∘ (fun w => w-z) = id := funext fun w => sub_add_cancel w z
  rw [he]
  simp only [add_neg_cancel]
  exact N21_2.pullAdd_id_restrict hOV h

/-- Apply the exact ShortHelpers premise of 27.3 to an arbitrary
ordinary family and retain the requested full absolute typicality
sample and its precise field identity. -/
theorem ae_short_helpers_with_sample {Ω : Type*} [MeasurableSpace Ω]
    {V : Window} (hV : Greenian V) (hVtop : V ≠ ⊤) (hConn : IsConnected (points V))
    {k β : ℝ} (hk : flowing k) (P : Measure Ω) (z : ℕ → ℂ)
    (h : Ω → Fld V) (γ : Ω → ℕ → Ray)
    (hFam : OrdinaryFamily (.proper V (fun _ => 0)) k P z (fun _ => β) h γ)
    (hdense : denseList V (fun i => z (i+1))) (B : (V : Window) → (w : ℂ) → ℝ → Set (MaxPair (around V w))) (hB :
      ∀ V w θ, w ∈ points V → Greenian V → IsConnected (points V) →
        ∀ᵐ y ∂maximal (.flow k 0 0) (around V w) (fun _ => θ*chi k), y ∈ B V w θ) :
    ∀ᵐ x ∂P, ∀ r u v, r < u → u < v → (Passage.ray V (z 0) (γ x 0) k β).freshInterval r v →
      ∀ O : Window, O ≤ V → points O ∈ 𝓝 ((Passage.ray V (z 0) (γ x 0) k β).pos r) →
        ∃ i : ℕ, i ≠ 0 ∧ ∃ y ∈ B V (z i) β,
          let a := Passage.ray V (z 0) (γ x 0) k β
          let c := Passage.ray V (z i) y.1 k β
          moveField O (-(z i)) (-β*chi k) y.2 = restrictField O (h x) ∧
          a.confinedHelper c k r u v (points O) := by
  let Y (i : ℕ) (x : Ω) : MaxPair (around V (z i)) :=
    (γ x i,moveField (around V (z i)) (z i) (β*chi k) (h x))
  have hY (i : ℕ) : HasLawOn P (Y i) (maximal (.flow k 0 0) (around V (z i)) (fun _ => β*chi k)) := by
    have hs := hFam.2.2.2.2.1 i
    simpa only [Y,RaySample,Background.proper,if_neg hVtop,zero_add,show (Seed.flow k 0 0).σ = chi k from rfl] using hs.2.2
  have htyp : ∀ᵐ x ∂P, ∀ i : ℕ, Y i x ∈ B V (z i) β := ae_all_iff.2 fun i =>
    ae_of_ae_map (hY i).1 ((hY i).2.symm ▸ hB V (z i) β (hFam.2.2.2.2.1 i).1 hV hConn)
  have hshort := (n27_3 k hk).1 (.proper V (fun _ => 0)) P z β h γ hFam hdense
  filter_upwards [htyp,hshort] with x hx hshortx
  intro r u v hru huv hf O hO hnhds
  obtain ⟨i,hi,hc⟩ := hshortx r u v hru huv hf (points O) hnhds
  refine ⟨i,hi,Y i x,hx i,?_,hc⟩
  change moveField O (-(z i)) (-β*chi k) (moveField (around V (z i)) (z i) (β*chi k) (h x)) = _
  rw [neg_mul]
  exact moveField_back hVtop hO (z i) (β*chi k) (h x)

end IGBlueprint.Lib.N28_2
