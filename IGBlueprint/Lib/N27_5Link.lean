import IGBlueprint.Lib.N27_5BankMain
import IGBlueprint.Lib.N27_5Capture
import IGBlueprint.Lib.N27_5ExitLight
import IGBlueprint.Lib.N27_5OpenLight
import IGBlueprint.Lib.N27_5OrdinaryPair
import IGBlueprint.Lib.N27_5PlainLight
import IGBlueprint.Lib.N27_5PlaneSignals
import IGBlueprint.Lib.N27_5ProperSignals
import IGBlueprint.Lib.N27_5SeedLight
import IGBlueprint.Lib.N27_5Sites
import IGBlueprint.Lib.N27_5Transfer
import IGBlueprint.Lib.N27_5Travel
import IGBlueprint.Lib.N27_3_Confined
import IGBlueprint.Lib.N27_3_FirstRule
import IGBlueprint.Lib.N27_1Final
import IGBlueprint.Lib.N25_6InteriorComplete

/-! The final link of 27.5. The open inputs are hypotheses, all from 27.3: the joint rule,
the gate law, the continuation and the near form of the joint rule. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

/-- Every marked fresh arc is seen by the test. -/
theorem signals {k : ℝ} (hk : flowing k) {R : Test} (hr : Sites k R) (hs : ShortHelpers k)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (hp : IsProbabilityMeasure P) (O : Window)
    (a : View Ω) (ha : a.valid P k O) : Signals R P O a := by
  have ht := travelLight hk hr
  have ho := openLight hk (plainLight hk hr (seedLight hk hr hs) ht)
  have he := exitLight hk hr ht ho (Lib.N25_6.interior_complete hk.1)
  by_cases hu : a.b.U = ⊤
  · exact planeSignals hk he P hp O a ha hu
  · exact properSignals hk he P O a ha hu

/-- The conclusion of 27.5 from the open inputs. -/
theorem link {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ)
    (O : Window) (b c : Background) (p q : Seed) (l j : Sheet)
    (θ φ : ℝ) (h : Ω → Fld b.U) (g : Ω → Fld c.U) (γ δ : Ω → Ray)
    (hk : flowing k) (hp : IsProbabilityMeasure P)
    (ha : OnSheet P k b p θ h γ O l) (hb : OnSheet P k c q φ g δ O j)
    (T : GatePair → Set HField) (ht : Typical k T)
    (hj : Lib.N27_3.Joint k)
    (hg : Typical k (fun g => {h |
      Lib.N27_3.BoundedGap k g h ∧ Lib.N27_3.Outcomes k g h}))
    (hc : Lib.N27_3.ContinueAt k) (hjn : JointNear k) :
    ∀ᵐ x ∂P, l.field O p (h x) = j.field O q (g x) →
      ∀ (m n : ℤ) (s t : ℝ),
        let A := Passage.fromRay b.U l.z (γ x) p θ m
        let B := Passage.fromRay c.U j.z (δ x) q φ n
        A.freshAt B s t → A.pos s ∈ points O →
        l.marked b.U (γ x) s m → j.marked c.U (δ x) t n →
          LocalRule k T (l.field O p (h x)) A B s t := by
  let V : View Ω := ⟨b,p,l,θ,h,γ⟩
  let W : View Ω := ⟨c,q,j,φ,g,δ⟩
  have hf : Lib.N27_3.First k := Lib.N27_3.firstRule hk hj hg
  have hs : ShortHelpers k :=
    Lib.N27_3.confined hk (Lib.N27_1.Q025.n27_1_strict k hk).2 hf hc
  obtain ⟨R, hr⟩ := sites hk
  have hB : Banks k := @banks k hk
  have ho : Ordinary k T := @ordinaryPair k hk T ht hB hs hf hc hjn hg
  have h₁ := signals hk hr hs P hp O V ha
  have h₂ := signals hk hr hs P hp O W hb
  filter_upwards [capture hk hr hB ho P hp O V W ha hb h₁ h₂] with x hx
  intro he m n s t A B hf hm hm₁ hm₂
  exact transfer hk ⟨hf.1.1, hf.2.1.1, hf.2.2⟩ (hx he m n s t hf hm hm₁ hm₂)

end IGBlueprint.Lib.N27_5
