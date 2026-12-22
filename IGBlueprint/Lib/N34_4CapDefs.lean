import IGBlueprint.Lib.N34_4AtlasDefs

/-! Common interface of the pieces of `covers_isolated44` and `covers_accum44` (node 34.4):
what the almost sure part gives about the two gate lines (`Site44`), and the radius-four chart
which the landing pieces build and the record piece reads (`Cap44`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4

/-- What the deterministic pieces know about the two lines. -/
structure Site44 (k : ℝ) (e : Side) (a b : Passage) (d : ℝ) : Prop where
  conta : ContinuousOn a.pos (Ico 0 1)
  contb : ContinuousOn b.pos (Ico 0 1)
  inja : InjOn a.pos (Ico 0 1)
  injb : InjOn b.pos (Ico 0 1)
  seca : liftedSecants (Ico 0 1) a.pos a.arg
  secb : liftedSecants (Ico 0 1) b.pos b.arg
  /-- Every gate contact lies in a valid record cap (of no particular size). -/
  cap : ∀ q ∈ a.gateContacts b, ∃ R : RecordCap, R.valid e a b ∧ R.covers a b q.1 q.2
  order : a.gateOrder b k e d (fun _ => ∅)

/-- A radius-four chart at the contact `(s₀, t₁)` which is read by one code of the atlas and
which covers the contact `(s, t)`. This is `slot44` without the record cap. -/
structure Cap44 (C : GateChart) (e : Side) (a b : Passage) (s t u v r s₀ t₁ : ℝ)
    (f : ℂ → ℂ) : Prop where
  old : s₀ ∈ Ioc 0 s
  late : t₁ ∈ Ioc 0 t
  base : a.pos s₀ = b.pos t₁
  zero : f 0 = a.pos s₀
  isolated : Isolated44 a b u t₁
  code : ∃ (M P : Set ℂ) (i : ℕ),
    let K := C.map '' (M ∩ (a.pos '' Icc 0 u ∪ b.pos '' Icc 0 t₁))
    Box44 M ∧ M ⊆ points C.cap ∧ M ⊆ Metric.ball (a.pos s) r ∧
    Box44 P ∧ P ⊆ C.map '' interior M ∧
    MapsTo (C.map ∘ f) (closure (halfDisk 4)) (interior P) ∧
    ContinuousOn f (closure (halfDisk 4)) ∧ InjOn f (closure (halfDisk 4)) ∧
    DifferentiableOn ℂ f (halfDisk 4) ∧ MapsTo f (closure (halfDisk 4)) (interior M) ∧
    f '' (Complex.ofReal '' (e.opp.ray ∩ Icc (-4) 4)) ⊆ a.pos '' Ioc s₀ u ∧
    f '' (Complex.ofReal '' (e.ray ∩ Icc (-4) 4)) ⊆ b.pos '' Ico 0 t₁ ∧
    Disjoint (f '' halfDisk 4) (a.pos '' Icc 0 u ∪ b.pos '' Icc 0 t₁) ∧
    EqOn (C.map ∘ f) (policy44 i (K ∩ P) (C.map (b.pos t₁))) (halfDisk 4)
  front : ∀ᶠ x in 𝓝[>] s₀, ∃ y ∈ e.opp.ray ∩ Icc (-2 : ℝ) 2, f y = a.pos x
  back : ∀ᶠ x in 𝓝[<] t₁, ∃ y ∈ e.ray ∩ Icc (-2 : ℝ) 2, f y = b.pos x
  contact : a.pos s ∈ f '' (Complex.ofReal '' Ioo (-1) 1)
  exit : ∃ w ∈ Ioo t v, b.pos w ∈ f '' (closure H ∩ IGBlueprint.circle) ∧
    b.pos '' Ico t₁ w ⊆ f '' (closure H ∩ Metric.ball 0 1)

end IGBlueprint.Lib.N34_4
