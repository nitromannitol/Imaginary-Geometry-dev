import IGBlueprint.Lib.N27_5Defs
import IGBlueprint.Lib.N27_3Defs

/-! 27.5, ordinary pairs: the choice of two helper rays near a meeting with
different arrival sides, and the three deterministic facts that close it. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

def Shadow (k : ℝ) (a u : Passage) (s l r S : ℝ) (N : Set ℝ) : Prop :=
  S ∈ Ioo l r ∧ SameRead k a u s S ∧
  ∀ i ∈ Ioo l r, ∃ x ∈ N, SameRead k a u x i

def TrialPair (k : ℝ) (V : Window) (a b u v : Passage)
    (s t : ℝ) (N M : Set ℝ) : Prop :=
  ∃ l r m n T' S W s₀ t₀ : ℝ, N27_3.ClearPair V u v l r m n ∧
    Shadow k a u s l r S N ∧ Shadow k b v t m n W M ∧
    S < T' ∧ T' < r ∧ t₀ ≤ W ∧ s₀ ∈ Ioo l T' ∧ t₀ ∈ Ioo m n ∧
    u.firstAt v T' s₀ t₀ ∧ u.pos T' ∉ v.pos '' Icc m W

/-- The choice of helpers near a prescribed visit. A statement about the rays only. -/
def NearSelection (k : ℝ) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (U D : Window)
    (h : X → Fld U) (z : Fin 2 × ℕ → ℂ) (θ : Fin 2 → ℝ)
    (γ : X → Fin 2 × ℕ → Ray), Disk U → Disk D → insideCompactly D U →
    OrdinaryFamily (Background.proper U (fun _ => 0)) k μ z (fun i => θ i.1) h γ →
    (∀ i : Fin 2, denseList U (fun n : ℕ => z (i,n+1))) →
    ∃ Vs : ℕ → Window,
      (∀ i, Vs i ≤ D ∧ IsCompact (closure (points (Vs i))) ∧
        IsConnected ((points (Vs i))ᶜ)) ∧
      ∀ᵐ x ∂μ, let a := Passage.ray U (z (0,0)) (γ x (0,0)) k (θ 0)
        let b := Passage.ray U (z (1,0)) (γ x (1,0)) k (θ 1)
        ∀ s t, a.freshAt b s t → a.pos s ∈ points D → ¬ a.sameIn b s t →
          ∀ N ∈ 𝓝 s, ∀ M ∈ 𝓝 t, ∃ p q i : ℕ,
            TrialPair k (Vs i) a b (Passage.ray U (z (0,p)) (γ x (0,p)) k (θ 0))
              (Passage.ray U (z (1,q)) (γ x (1,q)) k (θ 1)) s t N M

/-- The packet of `jointNear`, with the first launch below `d'`. -/
def NearPacket {V : Window} (k : ℝ) (E : GatePair → Set HField) (h : Fld V)
    (a b : Passage) (l r m n T s t d' : ℝ) : Prop :=
  ∃ (g : GatePair) (H' : HField) (C : GateChart) (e : Side)
    (f j : ℝ → ℝ) (u v : ℝ),
    g.valid k ∧ H' ∈ E g ∧ C.good V ∧
    coordField C.cap C.map C.arg (chi k) h = restrictField C.cap H' ∧
    u ∈ Ioo l d' ∧ v ∈ Ioo m t ∧
    N27_3.Follows C k a (g.first k H') u r f ∧
    N27_3.Follows C k b (g.second k H') v n j ∧
    N27_3.Oriented k g H' e (f T) (f s) (j t)

/-- The statement of `jointNear` (tasks/27.3/JointRootNear.lean). -/
def JointNear (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (d : Background) (P : Measure Ω)
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray),
    OrdinaryFamily d k P z θ h γ →
    ∀ (E : GatePair → Set HField), Typical k E →
    ∀ V : Window, V ≤ d.U → IsCompact (closure (points V)) →
      IsConnected ((points V)ᶜ) →
    ∀ᵐ x ∂P, let a := fun i => Passage.ray d.U (z i) (γ x i) k (θ i);
      ∀ l r m n T s t, N27_3.ClearPair V (a 0) (a 1) l r m n →
        s ∈ Ioo l T → T < r → t ∈ Ioo m n → (a 0).firstAt (a 1) T s t →
        ∀ d' ∈ Ioo l s,
          NearPacket k E (restrictField V (h x)) (a 0) (a 1) l r m n T s t d'

/-- The statement of card 27.3/07 (`rule_of_one`). -/
def RuleOfOne (k : ℝ) : Prop :=
  ∀ (a b : Passage) (s t d : ℝ) (e : Side),
    OrdConnected a.I → ContinuousOn a.pos a.I →
    OrdConnected b.I → ContinuousOn b.pos b.I →
    a.signed b k s t e d →
    e.sign*d ∈ Ioo (-π*chi k) (2*lam k - π*chi k) →
    (e.sign*d < 0 → a.crossesAt b s t e) →
    (e.sign*d = 0 → a.matchedOut b k s t) →
    (0 < e.sign*d → a.onSide b s t e ∧ a.noCommonNear b s t) →
    a.rule b k s t

/-- Two passages carried into one chart see the same local data there
as the two passages that carry them. The chart does not fix the argument
of a chart passage, so the way back needs the chart passages to meet; a
shared piece in the chart may run far from the meeting, so it needs them
continuous. -/
def ChartFacts (k : ℝ) : Prop :=
  ∀ (C : GateChart) (O : Window), C.good O → ∀ (a b A B : Passage) (s t x y : ℝ),
    OrdConnected a.I → ContinuousOn a.pos a.I →
    OrdConnected b.I → ContinuousOn b.pos b.I →
    C.carries k a s A x → C.carries k b t B y → a.pairedAt b s t →
    (∀ e, (A.crossesAt B x y e → a.crossesAt b s t e) ∧
      (A.pairedAt B x y → a.crossesAt b s t e → A.crossesAt B x y e)) ∧
    (∀ e, A.onSide B x y e → a.onSide b s t e) ∧
    (∀ e d, A.signed B k x y e d → a.signed b k s t e d) ∧
    (A.noCommonNear B x y → a.noCommonNear b s t) ∧
    (OrdConnected A.I → ContinuousOn A.pos A.I →
      OrdConnected B.I → ContinuousOn B.pos B.I →
      A.matchedOut B k x y → a.matchedOut b k s t)

/-- A shared piece after a first contact lasts until any later meeting of
the two clear arms, if a matched arrival always continues. -/
def Merged (k : ℝ) : Prop :=
  ∀ (V : Window) (u v : Passage) (l r m n T s₀ t₀ S W : ℝ),
    OrdConnected u.I → ContinuousOn u.pos u.I →
    OrdConnected v.I → ContinuousOn v.pos v.I →
    N27_3.ClearPair V u v l r m n →
    (∀ s t, u.freshAt v s t → u.matchedIn v k s t → u.matchedOut v k s t) →
    s₀ ∈ Ioo l T → T < r → t₀ ∈ Ioo m n → u.firstAt v T s₀ t₀ →
    u.matchedOut v k s₀ t₀ →
    S ∈ Ioo l r → t₀ < W → W < n → u.pos S = v.pos W →
    u.pos T ∉ v.pos '' Icc m W →
    u.sameIn v S W

end IGBlueprint.Lib.N27_5
