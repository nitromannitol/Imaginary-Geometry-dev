import IGBlueprint.Lib.N62_8FinCapC

/-!
# Node 62.8: two rays at a fresh contact

`fresh_pair`: at every fresh contact of two rays which do not arrive together, the contact rule holds, both rays have the
flow line heights on their sides near the contact, and the small caps of the contact start at a landing and have their
bank on the receiver near the contact.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N27_5Fin IGBlueprint.Lib.N36_1Fin

/-- The test on a gate pair. -/
def capTestL (k : ℝ) (T : GraphTest) (g : GatePair) : Set HField :=
  {h | ∀ e : Side, g.ordered k e → ∀ p ∈ (g.first k h).gateContacts (g.second k h),
    CapAtL k (T (gateWord k e (g.height k))) e (g.first k h) (g.second k h) g.β h p.1 p.2}

theorem typical_capL {k : ℝ} (hk : flowing k) {T : GraphTest} (ht : usualGraph k T) : Typical k (capTestL k T) := by
  intro g _
  have h3 : ∀ e : Side, ∀ᵐ h ∂g.steps.law, g.ordered k e → ∀ p ∈ (g.first k h).gateContacts (g.second k h),
      CapAtL k (T (gateWord k e (g.height k))) e (g.first k h) (g.second k h) g.β h p.1 p.2 := fun e => by
    by_cases he : g.ordered k e
    · exact (smallCapsL hk e g he _ (ht _ (gateWord_legal hk he.2.2))).mono fun h h4 _ => h4
    · exact ae_of_all _ fun h h4 => absurd h4 he
  filter_upwards [h3 .left, h3 .right] with h h4 h5 e
  cases e
  exacts [h4, h5]

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Two rays at a fresh contact.** -/
theorem fresh_pair {P : Measure Ω} {k : ℝ} (hk : flowing k) (hP : IsProbabilityMeasure P) {O : Window} {d c : Background}
    {p q : Seed} {l j : Sheet} {θ φ : ℝ} {h : Ω → Fld d.U} {g : Ω → Fld c.U} {γ δ : Ω → Ray}
    (ha : OnSheet P k d p θ h γ O l) (hb : OnSheet P k c q φ g δ O j) {T : GraphTest} (ht : usualGraph k T) :
    ∀ᵐ x ∂P, l.field O p (h x) = j.field O q (g x) → ∀ (m n : ℤ) (s t : ℝ),
      let A := Passage.fromRay d.U l.z (γ x) p θ m
      let B := Passage.fromRay c.U j.z (δ x) q φ n
      A.freshAt B s t → A.pos s ∈ points O → l.marked d.U (γ x) s m → j.marked c.U (δ x) t n → ¬ A.sameIn B s t →
        A.rule B k s t ∧ (∀ᶠ r in 𝓝 s, Banked k (l.field O p (h x)) A r) ∧
          (∀ᶠ r in 𝓝 t, Banked k (l.field O p (h x)) B r) ∧ LandBankE k T (l.field O p (h x)) A B s t := by
  have hT : Typical k fun G => capTestL k T G ∩ BankGates k G := fun G hG => by
    filter_upwards [typical_capL hk ht G hG, typical_banked hk G hG] with H h1 h2 using ⟨h1, h2⟩
  have hT' := typical_facts hk (typical_banked hk)
  filter_upwards [N27_5Closed.n27_5 P k O d c p q l j θ φ h g γ δ hk hP ha hb _ hT',
    orderedGates hk P O d c p q l j θ φ h g γ δ hP ha hb _ hT] with x x1 x2 hE m n s t A B hf hsO hm hn h4
  obtain ⟨-, L2, -, -⟩ := x1 hE m n s t hf hsO hm hn
  obtain ⟨⟨G₀, H₀, C₀, -, ⟨f1, f2⟩, f3, f4, ⟨u₀, f5⟩, ⟨v₀, f6⟩⟩, hr⟩ := L2 h4
  refine ⟨hr, banked_gate f3 f4 f5 f2.line₁ f1.1, banked_gate f3 f4 f6 f2.line₂ f1.2, fun e D hsg hpos V hV hcl N' hN' => ?_⟩
  obtain ⟨-, hr2, -⟩ := hr
  obtain ⟨-, -, -, -, c3⟩ := hr2 e D hsg
  obtain ⟨hon, hnc⟩ := c3.1 hpos
  obtain ⟨G, H', C, u, v, N, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := x2 hE m n s t hf hsO hm hn h4 e hon hnc
  obtain ⟨-, hDG⟩ := signed_unique hon hsg g9
  subst hDG
  refine capMoveE hk _ V A B _ _ s t u v _ _ G.β _ e C H' N _ hV hf.1 hf.2.1 hf.2.2 g3.line₁ g3.line₂ g4 g5 g6 g7 g8 rfl
    g10 (g2.1 e g1 (u, v) ⟨g6.1, g7.1, ?_⟩) hcl N' hN'
  obtain ⟨-, I, hI, -, τ, rfl, -, -, -, hp, -⟩ := g6
  obtain ⟨-, J, hJ, -, σ, rfl, -, -, -, hp', -⟩ := g7
  obtain ⟨i1, i2⟩ := hp s (mem_of_mem_nhds hI)
  obtain ⟨i3, i4⟩ := hp' t (mem_of_mem_nhds hJ)
  exact g4.2.2.2.1 i1 i3 (by rw [i2, i4]; exact hf.2.2)

end IGBlueprint.Lib.N62_8Fin
