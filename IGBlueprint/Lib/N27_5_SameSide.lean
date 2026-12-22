import IGBlueprint.Lib.N27_5Defs
import IGBlueprint.Lib.N27_3Defs
import IGBlueprint.Lib.N29_2Reindex

/-! 27.5, ordinary pairs: the parts which use only a selection from an
ordinary family. Matched arrival continues to matched departure, and
first contacts obey the rule. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

/-- An injective selection of rays from an ordinary family is an
ordinary family. -/
theorem family_select {Ω ι κ : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background}
    {k : ℝ} {z : ι → ℂ} {θ : ι → ℝ} {h : Ω → Fld b.U} {γ : Ω → ι → Ray}
    (hf : OrdinaryFamily b k P z θ h γ) (f : κ → ι) (hf' : Function.Injective f) :
    OrdinaryFamily b k P (fun i => z (f i)) (fun i => θ (f i)) h
      (fun x i => γ x (f i)) := by
  obtain ⟨hk, hfits, hprob, hh, hsam, hind⟩ := hf
  exact ⟨hk, hfits, hprob, hh, fun i => hsam (f i),
    N29_2.independentOver_precomp_map hind f hf' (fun _ => id) (fun _ => measurable_id)⟩

/-- Rays `(0,0)` and `(1,0)` of the family: first contacts obey the
rule, and matched arrival continues. -/
theorem pair_rules {k : ℝ} (hfi : N27_3.First k) (hco : N27_3.ContinueAt k)
    {X : Type} [MeasurableSpace X] (μ : Measure X) (U : Window)
    (h : X → Fld U) (z : Fin 2 × ℕ → ℂ) (θ : Fin 2 → ℝ)
    (γ : X → Fin 2 × ℕ → Ray)
    (hf : OrdinaryFamily (Background.proper U (fun _ => 0)) k μ z (fun i => θ i.1) h γ) :
    ∀ᵐ x ∂μ, let a := Passage.ray U (z (0,0)) (γ x (0,0)) k (θ 0);
      let b := Passage.ray U (z (1,0)) (γ x (1,0)) k (θ 1);
      (∀ T s t, a.firstAt b T s t → a.rule b k s t) ∧
      ∀ s t, a.freshAt b s t → a.matchedIn b k s t → a.matchedOut b k s t := by
  have h2 := family_select hf (fun i : Fin 2 => (i, 0))
    (fun _ _ e => (Prod.mk.inj e).1)
  have h1 := hfi (Background.proper U (fun _ => 0)) μ _ _ h _ h2
  have h3 := hco (Background.proper U (fun _ => 0)) μ _ _ h _ h2
  filter_upwards [h1, h3] with x hx hy
  exact ⟨hx, hy⟩

/-- Row `0` of the family supplies the short helpers of its first ray. -/
theorem row_helpers {k : ℝ} (hs : ShortHelpers k)
    {X : Type} [MeasurableSpace X] (μ : Measure X) (U : Window)
    (h : X → Fld U) (z : Fin 2 × ℕ → ℂ) (θ : Fin 2 → ℝ)
    (γ : X → Fin 2 × ℕ → Ray)
    (hf : OrdinaryFamily (Background.proper U (fun _ => 0)) k μ z (fun i => θ i.1) h γ)
    (i : Fin 2) (hd : denseList U (fun n : ℕ => z (i,n+1))) :
    ∀ᵐ x ∂μ, let a := fun n => Passage.ray U (z (i,n)) (γ x (i,n)) k (θ i);
      ∀ r u v, r < u → u < v → (a 0).freshInterval r v →
        ∀ O ∈ 𝓝 ((a 0).pos r), ∃ n : ℕ, n ≠ 0 ∧ (a 0).confinedHelper (a n) k r u v O := by
  have h2 : OrdinaryFamily (Background.proper U (fun _ => 0)) k μ (fun n => z (i,n))
      (fun _ : ℕ => θ i) h (fun x n => γ x (i,n)) :=
    family_select hf (fun n : ℕ => (i, n)) (fun _ _ e => (Prod.mk.inj e).2)
  have h3 := hs (Background.proper U (fun _ => 0)) μ (fun n => z (i,n)) (θ i) h
    (fun x n => γ x (i,n)) h2 hd
  filter_upwards [h3] with x hx
  intro a r u v hru huv hfr O hO
  exact hx r u v hru huv hfr O hO

end IGBlueprint.Lib.N27_5
