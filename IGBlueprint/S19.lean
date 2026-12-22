import IGBlueprint.S17Refine
import IGBlueprint.S03
import IGBlueprint.Lib.N19_2

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Filled profiles in the chart from the original seed to the
original target, with the reversed physical shore labels exchanged. -/

def Word.filling (w : Word) (K : ℝ) :=
  w.legal ∧ ∀ s r, 0 ≤ r → w.cum s r ≤ crit K

def Word.nonneg (w : Word) := ∀ s r, 0 ≤ r → 0 ≤ w.cum s r

def Word.complementSide (w : Word) (K : ℝ) (s : Side) : Marks :=
  (0,crit K - w.total s) :: (((w.atSide s).filter (fun m => m.1 ≠ 0)).reverse.map
    (fun m => (-(m.1)⁻¹,m.2)))

def Word.complement (w : Word) (K : ℝ) : Word :=
  ⟨w.complementSide K .right, w.complementSide K .left⟩

/-- A boundary contact inherits the old value only on a genuine old interval.
Points of a new bank can touch the old shore without following it. -/
def Chamber.inherits (C : Chamber) (K : ℝ) (w v : Word) (past : Bool) :=
  v.filling K ∧
  ∀ s, ∀ x ∈ s.ray, x ∉ v.marks →
    let z := C.chart (realPt x)
    (z ∈ half → v.cum s |x| = if past then crit K else 0) ∧
    ∀ t : Side, ∀ y ∈ t.ray, z = realPt y → y ∉ w.marks →
      (∃ a b : ℝ, x ∈ Ioo a b ∧
        ∀ u ∈ Ioo a b, C.chart (realPt u) ∈ t.physicalRay) →
      v.cum s |x| = w.cum t |y|

structure WideSplit where
  arc : Curve
  order : Layout
  past : ℕ → Bool

namespace WideSplit

instance : MeasurableSpace WideSplit := observed fun a : WideSplit => (a.arc,a.order,a.past)

def pieces (a : WideSplit) := a.order.disk '' a.order.used

def divides (a : WideSplit) (w : Word) (x : ℝ) (s : Side) :=
  a.arc.Simple ∧ a.arc.start = realPt x ∧ a.arc.finish ∈ s.opp.physicalRay ∧
  a.arc.openTrace ⊆ half ∪ s.physicalRay ∧ a.order.valid ∧
  (fun C : Chamber => C.U) '' a.pieces = componentsOf (half \ a.arc.trace) ∧
  (w.nonneg → Crosscut half a.arc ∧ a.pieces.encard = 2)

def cutTime (a : WideSplit) (c : Curve) := c.firstTime {a.arc.start}

def traversed (a : WideSplit) (c : Curve) :=
  a.arc.start ∈ c.trace ∧
  a.order.realized (a.cutTime c) c (fun i => (a.order.disk i).first c)
    (fun i => (a.order.disk i).last c) ∧
  ∀ i ∈ a.order.used, a.past i = true ↔ (a.order.disk i).last c ≤ a.cutTime c

def childLaws (a : WideSplit) (w : Word) (K : ℝ) (P : Measure Curve) :=
  (∀ i ∈ a.order.used, let C := a.order.disk i
    ∃ v, C.inherits K w v (a.past i) ∧ HasLawOn P C.piece (chordIn C.chart K v)) ∧
  iIndepFun (fun i : a.order.used => (a.order.disk i.val).piece) P

end WideSplit

/-- 19.1. The old readings are inherited, including on connectors.
The new banks use d before the cut and zero afterwards. -/
theorem n19_1 (K : ℝ) (hK : 8 ≤ K) (w : Word) (hw : w.filling K) (s : Side)
    (x : ℝ) (hx : x ∈ s.ray) (hfree : x ∉ w.marks) :
    let μ := chordal K w
    ∃ A : Curve → WideSplit, AEMeasurable A μ ∧
      (∀ᵐ c ∂μ, (A c).divides w x s ∧ (A c).traversed c) ∧
      Conditional μ A id (fun a P => a.childLaws w K P) := by
  sorry

/-- 19.2. Filling of the full closed Jordan domain. -/
theorem n19_2 (K : ℝ) (hK : 8 ≤ K) (w : Word) (hw : w.filling K)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y) :
    ∀ᵐ c ∂chordIn f K w, c.trace = closure U := by
  refine IGBlueprint.Lib.N19_2.fill_closure (K := K) (by linarith) (arcOf := WideSplit.arc)
    (ordOf := WideSplit.order) ?_ (Filling := fun v => v.filling K) (fun v h => h.1) ?_ hw hf
  · exact measurable_fst.comp (measurable_snd.comp (comap_measurable _))
  · intro v hv s x hx hfree
    obtain ⟨A, hA, hae, hcond⟩ := n19_1 K hK v hv s x hx hfree
    refine ⟨A, hA, hae.mono fun c h => ⟨h.1.1, h.1.2.1, h.1.2.2.2.2.1, h.1.2.2.2.2.2.1, h.2.1,
      h.2.2.1⟩, ?_⟩
    obtain ⟨κ, hG, hR⟩ := hcond
    exact ⟨κ, hG, hR.mono fun a h i hi => by
      obtain ⟨v', hv', hl⟩ := h.1 i hi
      exact ⟨v', hv'.1, hl⟩⟩

/-- 19.3. Each physical interval changes from s to d-s. The separated
increments in reverse order therefore keep their sign. -/
theorem n19_3 (K : ℝ) (hK : 8 ≤ K) (w : Word) (hw : w.filling K) (hn : w.nonneg)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y) :
    backwards (chordIn f K w) = chordIn (f ∘ exchange) K (w.complement K) := by
  sorry

def antiSymmetric (μ : Measure Curve) :=
  ∀ a : ℝ, 0 < a → inChart (dilation a ∘ antiExchange) (backwards μ) = μ

/-- 19.4. Ordinary adjacent chords at strictly super-eight variance. -/
theorem n19_4 (K a b : ℝ) (hK : 8 < K) (ha : -2 < a) (hb : -2 < b) :
    antiSymmetric (adjLaw K a b) ↔ a = K/4-2 ∧ b = K/4-2 := by
  sorry

/-- 19.5. At the endpoint, every pair of nonnegative weights qualifies. -/
theorem n19_5 (a b : ℝ) (ha : -2 < a) (hb : -2 < b) :
    antiSymmetric (adjLaw 8 a b) ↔ 0 ≤ a ∧ 0 ≤ b := by
  sorry

end IGBlueprint
