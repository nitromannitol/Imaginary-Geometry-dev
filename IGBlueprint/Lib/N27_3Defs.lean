import IGBlueprint.S27ArrivalData
import IGBlueprint.CommonGate

/-! Definitions of the root check of node 27.3. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

def ClearArm (V : Window) (a : Passage) (l r : ℝ) : Prop :=
  a.freshInterval l r ∧ MapsTo a.pos (Icc l r) (points V) ∧
  ∃ u ∈ a.I, u < l ∧ a.pos u ∉ points V

def ClearPair (V : Window) (a b : Passage) (l r m n : ℝ) : Prop :=
  ClearArm V a l r ∧ ClearArm V b m n ∧
  Disjoint (a.pos '' Icc l r) (b.earlier m) ∧
  Disjoint (b.pos '' Icc m n) (a.earlier l)

def Follows (C : GateChart) (k : ℝ) (a A : Passage)
    (l r : ℝ) (f : ℝ → ℝ) : Prop :=
  StrictMonoOn f (Ioo l r) ∧ ContinuousOn f (Ioo l r) ∧
    ∀ x ∈ Ioo l r, C.carries k a x A (f x)

def Oriented (k : ℝ) (g : GatePair) (H' : HField)
    (e : Side) (T s t : ℝ) : Prop :=
  let A := g.first k H'
  let B := g.second k H'
  0 < e.sign * (g.y - g.x) ∧ A.gateArc T ∧ B.gateArc t ∧
    A.firstAt B T s t ∧ A.signed B k s t e (g.height k)

def Packet {V : Window} (k : ℝ) (E : GatePair → Set HField) (h : Fld V)
    (a b : Passage) (l r m n T s t : ℝ) : Prop :=
  ∃ (g : GatePair) (H' : HField) (C : GateChart) (e : Side)
    (f j : ℝ → ℝ) (u v : ℝ),
    g.valid k ∧ H' ∈ E g ∧ C.good V ∧
    coordField C.cap C.map C.arg (chi k) h = restrictField C.cap H' ∧
    u ∈ Ioo l s ∧ v ∈ Ioo m t ∧
    Follows C k a (g.first k H') u r f ∧
    Follows C k b (g.second k H') v n j ∧
    Oriented k g H' e (f T) (f s) (j t)

def Joint (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (d : Background) (P : Measure Ω)
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray),
    OrdinaryFamily d k P z θ h γ →
    ∀ (E : GatePair → Set HField), Typical k E →
    ∀ V : Window, V ≤ d.U → IsCompact (closure (points V)) →
      IsConnected ((points V)ᶜ) →
    ∀ᵐ x ∂P, let a := fun i => Passage.ray d.U (z i) (γ x i) k (θ i);
      ∀ l r m n T s t, ClearPair V (a 0) (a 1) l r m n →
        s ∈ Ioo l T → T < r → t ∈ Ioo m n → (a 0).firstAt (a 1) T s t →
          Packet k E (restrictField V (h x)) (a 0) (a 1) l r m n T s t

-- Strong form used by 28.2. The index X can include all stopped data.
def ChartTypical (k : ℝ) (E : GatePair → GateChart → Set HField) : Prop :=
  ∀ g : GatePair, g.valid k →
    ∀ {X : Type} [MeasurableSpace X] (C : X → GateChart) (W : Window),
      (∀ r, (C r).cap = W) →
      Measurable (fun p : X × ℂ => (C p.1).map p.2) →
      Measurable (fun p : X × ℂ => (C p.1).arg p.2) →
      Measurable (fun p : X × ℂ × ℂ => (C p.1).turn p.2.1 p.2.2) →
      ∃ A : Set (X × HField), MeasurableSet A ∧
        (∀ r, ∀ᵐ h ∂g.steps.law, (r,h) ∈ A) ∧
        ∀ r h, (r,h) ∈ A → h ∈ E g (C r)

def IndexedPacket {V : Window} (k : ℝ) (E : GatePair → GateChart → Set HField) (h : Fld V)
    (a b : Passage) (l r m n T s t : ℝ) : Prop :=
  ∃ (g : GatePair) (H' : HField) (C : GateChart) (e : Side)
    (f j : ℝ → ℝ) (u v : ℝ),
    g.valid k ∧ H' ∈ E g C ∧ C.good V ∧
    coordField C.cap C.map C.arg (chi k) h = restrictField C.cap H' ∧
    u ∈ Ioo l s ∧ v ∈ Ioo m t ∧
    Follows C k a (g.first k H') u r f ∧
    Follows C k b (g.second k H') v n j ∧
    Oriented k g H' e (f T) (f s) (j t)

def IndexedJoint (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (d : Background) (P : Measure Ω)
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray),
    OrdinaryFamily d k P z θ h γ →
    ∀ (E : GatePair → GateChart → Set HField), ChartTypical k E →
    ∀ V : Window, V ≤ d.U → IsCompact (closure (points V)) →
      IsConnected ((points V)ᶜ) →
    ∀ᵐ x ∂P, let a := fun i => Passage.ray d.U (z i) (γ x i) k (θ i);
      ∀ l r m n T s t, ClearPair V (a 0) (a 1) l r m n →
        s ∈ Ioo l T → T < r → t ∈ Ioo m n → (a 0).firstAt (a 1) T s t →
          IndexedPacket k E (restrictField V (h x)) (a 0) (a 1) l r m n T s t

def BoundedGap (k : ℝ) (g : GatePair) (H' : HField) : Prop :=
  ∀ e T s t, Oriented k g H' e T s t →
    e.sign * g.height k / lam k - 2 ∈ Ioo (crit k) (avoid k)

def Outcomes (k : ℝ) (g : GatePair) (H' : HField) : Prop :=
  let A := g.first k H'
  let B := g.second k H'
  ∀ e T s t, Oriented k g H' e T s t →
    (e.sign * g.height k < 0 → A.crossesAt B s t e ∧
      ∀ p ∈ A.gateContacts B, p ≠ (s,t) → p ∉ A.crossPairs B) ∧
    (e.sign * g.height k = 0 → A.matchedOut B k s t) ∧
    (0 < e.sign * g.height k →
      A.gateOrder B k e (g.height k) (fun _ => ∅))

def First (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (d : Background) (P : Measure Ω)
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray),
    OrdinaryFamily d k P z θ h γ →
    ∀ᵐ x ∂P, let a := fun i => Passage.ray d.U (z i) (γ x i) k (θ i);
      ∀ T s t, (a 0).firstAt (a 1) T s t → (a 0).rule (a 1) k s t

def ContinueAt (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (d : Background) (P : Measure Ω)
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray),
    OrdinaryFamily d k P z θ h γ →
    ∀ᵐ x ∂P, let a := fun i => Passage.ray d.U (z i) (γ x i) k (θ i);
      ∀ s t, (a 0).freshAt (a 1) s t → (a 0).matchedIn (a 1) k s t →
        (a 0).matchedOut (a 1) k s t

end IGBlueprint.Lib.N27_3
