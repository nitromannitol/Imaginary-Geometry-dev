import IGBlueprint.S35Targets
import IGBlueprint.S27Order

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! A boundary graph in the incident field, anchored at an
excursion end. Its starting record can precede the contact. -/

abbrev GraphTest := Word → Set (Curve × Fld (hCap 2))

def usualGraph (k : ℝ) (T : GraphTest) :=
  ∀ w, w.legal → ∀ᵐ x ∂localReference k w, x ∈ T w

def Passage.clearSide (a : Passage) (s : ℝ) (e : Side) (V : Window) :=
  ∃ F : Flattening, F.straight a s ∧
    ∀ᶠ z in 𝓝 (a.pos s), 0 < -(F.F z).im*e.sign → z ∈ points V

namespace RecordCap

def incident (R : RecordCap) (V : Window) (a b : Passage) (s t : ℝ) (e : Side) :=
  let C := R.chart
  C.r = 2 ∧ C.withLift R.arg ∧
  C.f '' halfDisk 2 ⊆ points V ∧
  R.covers a b s t ∧ Icc R.old s ⊆ a.I ∧ Icc R.incoming R.finish ⊆ b.I ∧
  (∃ x y, C.realizes e a b R.old R.incoming x y ∧
    ∀ᶠ v in 𝓝[<] R.incoming, b.arg v R.incoming - C.turn (y v) 0 = e.select 0 π) ∧
  (∃ u ∈ a.I, ∃ v ∈ b.I, s < u ∧ v < R.incoming ∧
    Disjoint (C.f '' halfDisk 2)
      (a.pos '' (a.I ∩ Iic u) ∪ b.pos '' (b.I ∩ Iic R.incoming)) ∧
    C.f '' (Complex.ofReal '' (e.opp.ray ∩ Icc (-2) 2)) ⊆ a.pos '' Ioc R.old u ∧
    C.f '' (Complex.ofReal '' (e.ray ∩ Icc (-2) 2)) ⊆ b.pos '' Ico v R.incoming) ∧
  (∀ v ∈ Ico R.incoming R.finish, b.pos v ∈ C.f '' (closure H ∩ Metric.ball 0 1)) ∧
  b.pos R.finish ∈ C.f '' (closure H ∩ circle)

def incidentField (R : RecordCap) (k : ℝ) (b : Passage) {V : Window} (h : Fld V) :=
  coordField (hCap 2) R.chart.f R.arg (chi k) (shift h (-b.offset))

end RecordCap

def atOpenBank (k : ℝ) (T : GraphTest) {O : Window} (h : Fld O)
    (a b : Passage) (s t : ℝ) (e : Side) :=
  (a.sameIn b s t → a.matchedOut b k s t) ∧
  (¬a.sameIn b s t →
    (∃ d, a.signed b k s t e d) ∧
    ∀ d, a.signed b k s t e d →
      let D₀ := e.sign*d
      0 ≤ D₀ ∧ (D₀ = 0 → a.matchedOut b k s t) ∧
      (0 < D₀ →
        let w := Word.one e.opp 0 (D₀/lam k-2)
        w.legal ∧ Recovers (localReference k w) Prod.snd Prod.fst ∧
        ∀ V ≤ O, a.clearSide s e V →
          ∃ R : RecordCap, R.incident V a b s t e ∧
            (R.segment b,R.incidentField k b (restrictField V h)) ∈ T w))

/-- 36.1. Apply also with V the open incident disk of 34.4.
Both given rays can be fresh representatives of other passages.
The test of the boundary graph may require any prescribed version. -/
theorem n36_1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ)
    (O : Window) (d c : Background) (p q : Seed) (l j : Sheet)
    (θ φ : ℝ) (h : Ω → Fld d.U) (g : Ω → Fld c.U) (γ δ : Ω → Ray)
    (hk : flowing k) (hp : IsProbabilityMeasure P)
    (ha : OnSheet P k d p θ h γ O l) (hb : OnSheet P k c q φ g δ O j)
    (T : GraphTest) (ht : usualGraph k T) :
    ∀ᵐ x ∂P, l.field O p (h x) = j.field O q (g x) →
      ∀ (m n : ℤ) (s t : ℝ) (e : Side),
        let A := Passage.fromRay d.U l.z (γ x) p θ m
        let B := Passage.fromRay c.U j.z (δ x) q φ n
        A.freshAt B s t → A.pos s ∈ points O →
        l.marked d.U (γ x) s m → j.marked c.U (δ x) t n →
        A.onSide B s t e → atOpenBank k T (l.field O p (h x)) A B s t e := by
  sorry

end IGBlueprint
