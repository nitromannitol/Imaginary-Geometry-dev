import IGBlueprint.Lib.N27_5_BankStep
import IGBlueprint.Lib.N27_5_SameSide
import IGBlueprint.Lib.N27_5_FromBanks

/-! 27.5, ordinary pairs: what remains after the bank statement and the
27.3 conclusions is the fresh meeting of two rays which did not arrive
from the same side. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

/-- The statement about meetings with different arrival sides. -/
def CrossSides (k : ℝ) (T : GatePair → Set HField) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (U D : Window)
    (h : X → Fld U) (z : Fin 2 × ℕ → ℂ) (θ : Fin 2 → ℝ)
    (γ : X → Fin 2 × ℕ → Ray), Disk U → Disk D → insideCompactly D U →
    OrdinaryFamily (Background.proper U (fun _ => 0)) k μ z (fun i => θ i.1) h γ →
    (∀ i : Fin 2, denseList U (fun n : ℕ => z (i,n+1))) →
    ∀ᵐ x ∂μ, let a := Passage.ray U (z (0,0)) (γ x (0,0)) k (θ 0);
      let b := Passage.ray U (z (1,0)) (γ x (1,0)) k (θ 1);
      ∀ s t, a.freshAt b s t → a.pos s ∈ points D → ¬ a.sameIn b s t →
        RealizedPair k T (restrictField D (h x)) a b s t ∧ a.rule b k s t

theorem ordinary_of_cross {k : ℝ} (hk : flowing k) (hB : Banks k)
    (hfi : N27_3.First k) (hco : N27_3.ContinueAt k)
    {T : GatePair → Set HField} (hc : CrossSides k T) : Ordinary k T := by
  intro X inst μ U D h z θ γ hU hD hDU hf hd
  have h1 := bank_step hk hB μ U D h z θ γ hU (subset_closure.trans hDU.2) hf
  have h2 := pair_rules hfi hco μ U h z θ γ hf
  have h3 := hc μ U D h z θ γ hU hD hDU hf hd
  filter_upwards [h1, h2, h3] with x hx hy hz
  intro a b s t hfr hpos
  have hbank := hx s t hfr hpos
  exact from_banks hk (fun hs => hbank.1 hs)
    (fun hs => hy.2 s t hfr (hbank.1 hs))
    (fun hs => hz s t hfr hpos hs)
    (fun u hu v hv hsu hvt he => absurd ⟨u, hu, v, hv, hsu, hvt, he⟩ hbank.2)

end IGBlueprint.Lib.N27_5
