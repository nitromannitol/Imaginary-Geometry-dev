import IGBlueprint.Lib.Stm52_1
import IGBlueprint.S52DimensionData
import IGBlueprint.Lib.N36_1FinDefs
import IGBlueprint.Lib.N29_5FinOrd

/-!
# Node 52.1: the steps, and the frozen statement from them

None of the open inputs 34.4, 43.5, 47.2 is used.

`FineGates`: at the contacts of two ordered gate lines with height in the range the dimension is the one of
Miller and Wu, and the later contacts are not seen by conformal maps from either side.
`Boxes`: every contact of two lifted conic lines satisfies the local rule, and has gate pairs in boxes of every
size.
`Sorted`: the lifted lines are ordered by height.
`Heights`: a contact of two ordered lifted lines has the height of the offsets.
`Law`: a deterministic statement, from boxes at all contacts to `dimensionLaw`.
`n52_1_from`: the frozen statement from these five.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N52_1Fin

open IGBlueprint IGBlueprint.Lib.N27_5Fin
open IGBlueprint.Lib.N29_5Fin (Below)

/-- The pairs of `C` near `p`. -/
def Near (C : Set (ℝ × ℝ)) (p : ℝ × ℝ) (δ : ℝ) : Set (ℝ × ℝ) := {q ∈ C | |q.1 - p.1| < δ ∧ |q.2 - p.2| < δ}

/-- The closed upper half-plane. -/
def Hc : Set ℂ := {z | 0 ≤ z.im}

/-- From the side of `c` on which `d` lies, a holomorphic map does not see the pairs of `C` near `p`. -/
def Blind (C : Set (ℝ × ℝ)) (c d : ℝ → ℂ) (p : ℝ × ℝ) : Prop :=
  ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∃ ε > 0, ∀ M ⊆ ball (c p.1) ε, IsPreconnected M →
    (∀ u, |u - p.1| < δ → c u ∉ M) → (∃ v, |v - p.2| < δ ∧ d v ∈ M) →
      ∀ (x₀ r : ℝ) (q : ℂ → ℂ), 0 < r → DifferentiableOn ℂ q (H ∩ ball (x₀ : ℂ) r) →
        ContinuousOn q (Hc ∩ ball (x₀ : ℂ) r) → MapsTo q (H ∩ ball (x₀ : ℂ) r) M →
          volume {x : ℝ | |x - x₀| < r ∧ q x ∈ c '' (Prod.fst '' Near C p δ)} = 0

/-- The facts at the contacts of two ordered gate lines. -/
structure GateFine (k : ℝ) (e : Side) (g : GatePair) (h : HField) : Prop where
  long₁ : ∀ u, (g.first k h).gateArc u → ∃ u' > u, (g.first k h).gateArc u'
  long₂ : ∀ u, (g.second k h).gateArc u → ∃ u' > u, (g.second k h).gateArc u'
  up : dimH ((g.first k h).pos '' (Prod.fst '' (g.first k h).gateContacts (g.second k h))) ≤
    ENNReal.ofReal (contactDimension k (e.sign * g.height k))
  low : ∀ p ∈ (g.first k h).gateContacts (g.second k h),
    (∀ q ∈ (g.first k h).gateContacts (g.second k h), p.1 ≤ q.1) → ∀ δ > 0,
      ENNReal.ofReal (contactDimension k (e.sign * g.height k)) ≤
        dimH ((g.first k h).pos '' (Prod.fst '' Near ((g.first k h).gateContacts (g.second k h)) p δ))
  blind₁ : ∀ p ∈ (g.first k h).gateContacts (g.second k h),
    (∃ q ∈ (g.first k h).gateContacts (g.second k h), q.1 < p.1) →
      Blind ((g.first k h).gateContacts (g.second k h)) (g.first k h).pos (g.second k h).pos p
  blind₂ : ∀ p ∈ (g.first k h).gateContacts (g.second k h),
    (∃ q ∈ (g.first k h).gateContacts (g.second k h), q.1 < p.1) →
      Blind (Prod.swap '' (g.first k h).gateContacts (g.second k h)) (g.second k h).pos (g.first k h).pos p.swap

/-- **Step 1.** -/
def FineGates (k : ℝ) : Prop :=
  ∀ (e : Side) (g : GatePair), g.ordered k e → e.sign * g.height k < 2 * lp k →
    ∀ᵐ h ∂g.steps.law, GateFine k e g h

/-- The test on a gate pair. -/
def fineTest (k : ℝ) (g : GatePair) : Set HField :=
  {h | ∀ e : Side, g.ordered k e → e.sign * g.height k < 2 * lp k → GateFine k e g h}

/-- On `(s₀, s₁]` the passage `a` is the image of the start of the gate line `v`. -/
structure Rail (C : GateChart) (a v : Passage) (τ : ℝ → ℝ) (s₀ s₁ : ℝ) : Prop where
  lt : s₀ < s₁
  cont : ContinuousOn τ (Icc s₀ s₁)
  mono : StrictMonoOn τ (Icc s₀ s₁)
  zero : τ s₀ = 0
  gate : v.gateArc (τ s₁)
  cap : ∀ r ∈ Ioc s₀ s₁, v.pos (τ r) ∈ points C.cap
  pos : ∀ r ∈ Ioc s₀ s₁, C.map (v.pos (τ r)) = a.pos r

/-- A gate pair in the box of size `δ` around the contact `(s, t)`. -/
def Box (k : ℝ) (T : GatePair → Set HField) (a b : Passage) (s t : ℝ) (e : Side) (δ : ℝ) : Prop :=
  ∃ (g : GatePair) (H' : HField) (C : GateChart) (O : Window) (s₀ s₁ t₀ t₁ : ℝ) (τ σ : ℝ → ℝ),
    g.ordered k e ∧ H' ∈ T g ∧ GateFacts k g H' ∧ C.good O ∧ s - δ < s₀ ∧ s₀ < s ∧ s < s₁ ∧ s₁ < s + δ ∧
      t - δ < t₀ ∧ t₀ < t ∧ t < t₁ ∧ t₁ < t + δ ∧ Rail C a (g.first k H') τ s₀ s₁ ∧
      Rail C b (g.second k H') σ t₀ t₁ ∧ a.signed b k s t e (g.height k)

/-- **Step 2.** -/
def Boxes (p : Seed) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
    conicPair p P θ h γ → ∀ T : GatePair → Set HField, Typical p.q T → ∀ᵐ x ∂P, ∀ (i j : ℤ) (s t : ℝ),
      let a := sheets p (θ 0) (γ x 0) i
      let b := sheets p (θ 1) (γ x 1) j
      let A := a.project 0
      let B := b.project 0
      a.pos s = b.pos t → (∃ (O : Window) (f : Fld O), LocalRule p.q T f A B s t) ∧
        (¬ A.sameIn B s t → ∀ e, A.onSide B s t e → A.noCommonNear B s t → ∀ δ > 0, Box p.q T A B s t e δ)

/-- **Step 3.** -/
def Sorted (p : Seed) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
    conicPair p P θ h γ → ∀ᵐ x ∂P, ∀ i j : ℤ, θ 0 * p.σ + i * p.r < θ 1 * p.σ + j * p.r →
      (sheets p (θ 0) (γ x 0) i).line ∧ (sheets p (θ 1) (γ x 1) j).line ∧
        Below (sheets p (θ 0) (γ x 0) i).pos (sheets p (θ 1) (γ x 1) j).pos

/-- **Step 4.** -/
def Heights (k : ℝ) : Prop :=
  ∀ a b : Passage, a.line → b.line → a.arg = logSecants a.I a.pos → b.arg = logSecants b.I b.pos →
    Below a.pos b.pos → ∀ s t, a.pos s = b.pos t →
      ((a.project 0).matchedIn (b.project 0) k s t → a.offset = b.offset) ∧
      ∀ e d, (a.project 0).signed (b.project 0) k s t e d → e = .left ∧ d = b.offset - a.offset

/-- **Step 5.** -/
def Law (k : ℝ) : Prop :=
  ∀ a b : Passage, a.line → b.line → Below a.pos b.pos → a.offset - b.offset < 2 * lp k →
    (∀ s t, a.pos s = b.pos t → ∀ δ > 0, ∃ T : GatePair → Set HField, (∀ g, T g ⊆ fineTest k g ∩
      {_h | g.height k = b.offset - a.offset}) ∧ Box k T (a.project 0) (b.project 0) s t .left δ) →
    dimensionLaw k a b

theorem lp_range {k : ℝ} (hk : flowing k) : 2 * lam k - π * chi k = 2 * lp k := by
  have h0 := hk.1
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 h0
  have h1 : Real.sqrt (16 / k) = 4 / Real.sqrt k := by
    rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt h0.le
  unfold lp dual lam chi InteractingSLE.sleLambda QuantumZipper.chiC
  rw [h1]
  field_simp
  nlinarith

theorem typical_fine {k : ℝ} (h1 : FineGates k) : Typical k (fineTest k) := by
  intro g _
  have h3 : ∀ e : Side, ∀ᵐ h ∂g.steps.law, g.ordered k e → e.sign * g.height k < 2 * lp k → GateFine k e g h :=
    fun e => by
      by_cases he : g.ordered k e ∧ e.sign * g.height k < 2 * lp k
      · exact (h1 e g he.1 he.2).mono fun h h4 _ _ => h4
      · exact ae_of_all _ fun h h4 h5 => absurd ⟨h4, h5⟩ he
  filter_upwards [h3 .left, h3 .right] with h h4 h5 e
  cases e
  exacts [h4, h5]

/-- **The frozen statement of 52.1 from the steps.** -/
theorem n52_1_from (h1 : ∀ k, flowing k → FineGates k) (h2 : ∀ p : Seed, p.good → p.q < 4 → Boxes p)
    (h3 : ∀ p : Seed, p.good → p.q < 4 → Sorted p) (h4 : ∀ k, flowing k → Heights k)
    (h5 : ∀ k, flowing k → Law k) : IGBlueprint.Lib.Stm.n52_1 := by
  intro Ω _ p P θ h γ hp hk hg
  have hf : flowing p.q := ⟨hp.1, hk⟩
  filter_upwards [h2 p hp hk P θ h γ hg _ (typical_fine (h1 _ hf)), h3 p hp hk P θ h γ hg] with x x1 x2 i j hij
  obtain ⟨la, lb, hB⟩ := x2 i j hij
  set a := sheets p (θ 0) (γ x 0) i with ha
  set b := sheets p (θ 1) (γ x 1) j with hb
  have hoff : 0 < a.offset - b.offset := by
    show 0 < (-θ 0 * p.σ - i * p.r) - (-θ 1 * p.σ - j * p.r)
    linarith
  have hH := h4 _ hf a b la lb rfl rfl hB
  -- the facts at one contact
  have key : ∀ s t, a.pos s = b.pos t → a.offset - b.offset < 2 * lp p.q ∧ ∀ δ > 0,
      Box p.q (fineTest p.q) (a.project 0) (b.project 0) s t .left δ := by
    intro s t hst
    obtain ⟨⟨O, f, hr⟩, hbox⟩ := x1 i j s t hst
    have hnot : ¬ (a.project 0).sameIn (b.project 0) s t := fun h6 =>
      hoff.ne' (sub_eq_zero.2 ((hH s t hst).1 (hr.1 h6).1))
    obtain ⟨-, ⟨e, d, hsg⟩, hr2, -⟩ := hr.2.1 hnot
    obtain ⟨rfl, rfl⟩ := (hH s t hst).2 e d hsg
    obtain ⟨c1, -, -, -, c5⟩ := hr2 _ _ hsg
    have e1 : Side.sign .left * (b.offset - a.offset) = a.offset - b.offset := by
      show -1 * _ = _; ring
    rw [e1] at c1 c5
    exact ⟨by rw [← lp_range hf]; exact c1.2, hbox hnot .left (c5.1 hoff).1 (c5.1 hoff).2⟩
  rcases lt_or_ge (a.offset - b.offset) (2 * lp p.q) with hD | hD
  · refine h5 _ hf a b la lb hB hD fun s t hst δ hδ => ⟨fun g => fineTest p.q g ∩
      {_h | g.height p.q = b.offset - a.offset}, fun g => Subset.rfl, ?_⟩
    obtain ⟨g, H', C, O, s₀, s₁, t₀, t₁, τ, σ, b1, b2, b3⟩ := (key s t hst).2 δ hδ
    exact ⟨g, H', C, O, s₀, s₁, t₀, t₁, τ, σ, b1, ⟨b2, ((hH s t hst).2 _ _ b3.2.2.2.2.2.2.2.2.2.2.2.2).2⟩, b3⟩
  · have hE : range a.pos ∩ range b.pos = ∅ := by
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro _ ⟨⟨s, rfl⟩, t, ht⟩
      exact absurd (key s t ht.symm).1 (not_lt.2 hD)
    have hn : ∀ c : Passage, c.harmonicNull (range a.pos ∩ range b.pos) := by
      intro c U f _ _
      rw [hE]; simp
    exact ⟨hn a, hn b, fun _ => hE, fun h6 => absurd h6 (not_lt.2 hD)⟩

end IGBlueprint.Lib.N52_1Fin
