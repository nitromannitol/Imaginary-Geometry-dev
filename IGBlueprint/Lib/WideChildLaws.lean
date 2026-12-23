import IGBlueprint.Lib.N19_2
import IGBlueprint.S19Data

/-!
# Child laws of a wide split, with old readings on the open connectors

`inherits'` keeps the old readings of the boundary word on the open genuine connectors of a child disk; every other
point of the chart lies on the new bank. `childLaws'` is the law of the children with these words, and `Corrected` the
statement of node 19.1 with it. Node 19.2 follows from it (`n19_2_of_corrected`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.WideChildLaws

/-- Every listed position is a possible jump. -/
theorem mem_marks (v : Word) (s : Side) (i : Fin (v.atSide s).length) :
    ((v.atSide s).get i).1 ∈ v.marks := by
  cases s
  · exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inr (Or.inr ⟨i, rfl⟩)

/-- **The cumulative is constant between marks.** The word need not be ordered,
but the listed positions must lie on their own side. -/
theorem cum_congr {v : Word} (hv : v.ordered) {s : Side} {ξ ζ : ℝ} (hξ : ξ ∈ s.ray)
    (hζ : ζ ∈ s.ray) (hd : Disjoint (uIcc ξ ζ) v.marks) : v.cum s |ξ| = v.cum s |ζ| := by
  unfold Word.cum
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm := mem_marks v s i
  have hn : ((v.atSide s).get i).1 ∉ uIcc ξ ζ := fun h => Set.disjoint_left.1 hd h hm
  have hsgn : 0 ≤ s.sign * ((v.atSide s).get i).1 := by
    cases s
    · have : v.xL i ≤ 0 := hv.2.1 i
      change 0 ≤ (-1 : ℝ) * v.xL i
      linarith
    · have : 0 ≤ v.xR i := hv.2.2.2 i
      change 0 ≤ (1 : ℝ) * v.xR i
      linarith
  generalize ((v.atSide s).get i).1 = m at hn hsgn ⊢
  have hiff : |m| ≤ |ξ| ↔ |m| ≤ |ζ| := by
    rw [mem_uIcc] at hn
    push_neg at hn
    cases s
    · have h1 : ξ < 0 := by have : 0 < (-1 : ℝ) * ξ := hξ; linarith
      have h2 : ζ < 0 := by have : 0 < (-1 : ℝ) * ζ := hζ; linarith
      have h3 : m ≤ 0 := by have : 0 ≤ (-1 : ℝ) * m := hsgn; linarith
      rw [abs_of_neg h1, abs_of_neg h2, abs_of_nonpos h3]
      constructor
      · intro h
        by_contra h'
        exact absurd (hn.1 (by linarith)) (not_lt.2 (by linarith))
      · intro h
        by_contra h'
        exact absurd (hn.2 (by linarith)) (not_lt.2 (by linarith))
    · have h1 : 0 < ξ := by have : 0 < (1 : ℝ) * ξ := hξ; linarith
      have h2 : 0 < ζ := by have : 0 < (1 : ℝ) * ζ := hζ; linarith
      have h3 : 0 ≤ m := by have : 0 ≤ (1 : ℝ) * m := hsgn; linarith
      rw [abs_of_pos h1, abs_of_pos h2, abs_of_nonneg h3]
      constructor
      · intro h
        by_contra h'
        exact absurd (hn.2 (by linarith)) (not_lt.2 (by linarith))
      · intro h
        by_contra h'
        exact absurd (hn.1 (by linarith)) (not_lt.2 (by linarith))
  by_cases h : |m| ≤ |ξ|
  · rw [if_pos h, if_pos (hiff.1 h)]
  · rw [if_neg h, if_neg fun h' => h (hiff.2 h')]

/-! ### The child laws -/

/-- The word of a child: old readings are kept on the OPEN
genuine connectors, every other point of the chart is on the new bank. -/
def inherits' (C : Chamber) (K : ℝ) (w v : Word) (past : Bool) :=
  v.filling K ∧
  ∀ s, ∀ x ∈ s.ray, x ∉ v.marks →
    let j := interior {r : ℝ | C.chart (realPt r) ∈ frontier half}
    (x ∉ j → v.cum s |x| = if past then crit K else 0) ∧
    (x ∈ j → ∀ t : Side, ∀ y ∈ t.ray, C.chart (realPt x) = realPt y → y ∉ w.marks →
      v.cum s |x| = w.cum t |y|)

def childLaws' (a : WideSplit) (w : Word) (K : ℝ) (P : Measure Curve) :=
  (∀ i ∈ a.order.used, let C := a.order.disk i
    ∃ v, inherits' C K w v (a.past i) ∧ HasLawOn P C.piece (chordIn C.chart K v)) ∧
  iIndepFun (fun i : a.order.used => (a.order.disk i.val).piece) P

/-- Node 19.1 with these child laws. -/
def Corrected : Prop :=
  ∀ (K : ℝ), 8 ≤ K → ∀ w : Word, w.filling K → ∀ (s : Side) (x : ℝ), x ∈ s.ray →
    x ∉ w.marks →
    let μ := chordal K w
    ∃ A : Curve → WideSplit, AEMeasurable A μ ∧
      (∀ᵐ c ∂μ, (A c).divides w x s ∧ (A c).traversed c) ∧
      Conditional μ A id (fun a P => childLaws' a w K P)

/-- Node 19.2 follows from it. -/
theorem n19_2_of_corrected (h191 : Corrected) (K : ℝ) (hK : 8 ≤ K) (w : Word)
    (hw : w.filling K) (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y) :
    ∀ᵐ c ∂chordIn f K w, c.trace = closure U := by
  refine IGBlueprint.Lib.N19_2.fill_closure (K := K) (by linarith) (arcOf := WideSplit.arc)
    (ordOf := WideSplit.order) ?_ (Filling := fun v => v.filling K) (fun v h => h.1) ?_ hw hf
  · exact measurable_fst.comp (measurable_snd.comp (comap_measurable _))
  · intro v hv s x hx hfree
    obtain ⟨A, hA, hae, hcond⟩ := h191 K hK v hv s x hx hfree
    refine ⟨A, hA, hae.mono fun c h => ⟨h.1.1, h.1.2.1, h.1.2.2.2.2.1, h.1.2.2.2.2.2.1, h.2.1,
      h.2.2.1⟩, ?_⟩
    obtain ⟨κ, hG, hR⟩ := hcond
    exact ⟨κ, hG, hR.mono fun a h i hi => by
      obtain ⟨v', hv', hl⟩ := h.1 i hi
      exact ⟨v', hv'.1, hl⟩⟩

end IGBlueprint.Lib.WideChildLaws
