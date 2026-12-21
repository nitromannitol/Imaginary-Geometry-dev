import IGBlueprint.Lib.N14_2Adjacent
import IGBlueprint.Lib.N14_3Strict
import IGBlueprint.S03
import IGBlueprint.Bichords
import IGBlueprint.S01

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 14.1. Locations are in f-coordinates. Each of the two outside
increments is added to every cumulative of the corresponding shore. -/
theorem n14_1 (k : ℝ) (hk : ordinary k) (w : Word) (hw : w.legal)
    (U : Region) (a b : Sph) (f : SphereMap) (hf : StripChart f U a b) :
    (∃! μ, BichordIn f k w μ) ∧
    ∀ μ, BichordIn f k w μ →
      μ.map Prod.fst = chordIn f k (w.more 0 2) ∧
      μ.map Prod.snd = chordIn f k (w.more 2 0) := by
  sorry

def planeSlitLaw (k l r : ℝ) (c : Curve) (μ : Measure Curve) :=
  ∃ U f, IsComp c.traceᶜ U ∧ ChordChart f U (pt 0) pole ∧ μ = inChart f (adjLaw k l r)

def AlternatingPlaneChords (k l r : ℝ) (μ : Measure (Curve × Curve)) :=
  IsProbabilityMeasure μ ∧
  (∀ᵐ z ∂μ, ∀ c ∈ ({z.1,z.2} : Set Curve), c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) ∧
  Conditional μ Prod.snd Prod.fst (planeSlitLaw k l r) ∧
  Conditional μ Prod.fst Prod.snd (planeSlitLaw k r l)

def reciprocalReverse (c : Curve) := c.rev.map antiExchange

/-- 14.2. The final implication assumes uniqueness for the two opposite
orders of adjacent data. The coordinates of the pair are not exchanged. -/
theorem n14_2 (k : ℝ) (hk : ordinary k) :
    (∀ (U : Region) (x y : Sph) (f : SphereMap), ChordChart f U x y →
      backwards (chordIn f k .bare) = chordIn (f ∘ exchange) k .bare) ∧
    (∀ (s : Side) (r : ℝ), -2 < r → r ≤ 0 →
      ∃ F, MarkedFamily s.opp F ∧ F 0 = reverseLaw (chordal k (.one s 0 r)) ∧
        ∀ x, 0 ≤ x → F x = chordal k (.one s.opp (s.opp.sign*x) r)) ∧
    ∀ l r, -2 < l → -2 < r → ∀ μ, AlternatingPlaneChords k l r μ →
      (∀ ν, AlternatingPlaneChords k l r ν → ν = μ) →
        μ.map (Prod.map reciprocalReverse reciprocalReverse) = μ := by
  have ha := Lib.N14_2.ordinary_adjacent hk
  have h0 : (-2 : ℝ) < 0 := by norm_num
  refine ⟨fun _ _ _ _ hf => Lib.N14_2.bare_reversal hk.1 (ha 0 0 h0 h0) hf,?_,?_⟩
  · intro s r hr _
    apply Lib.N14_2.marked_reversal hk s hr
    cases s
    · exact ha 0 r h0 hr
    · exact ha r 0 hr h0
  · intro l r hl hr μ hμ hun
    exact Lib.N14_2.pair_invariant (R := planeSlitLaw k l r) (S := planeSlitLaw k r l)
      (A := AlternatingPlaneChords k l r) (fun _ => Iff.rfl)
      (fun _ hp => Lib.N14_2.dilation_rule hk.1 hp)
      (fun _ hp => Lib.N14_2.dilation_rule hk.1 hp)
      (fun _ hc => Lib.N14_2.inversion_rule hk.1 (ha l r hl hr) hc)
      (fun _ hc => Lib.N14_2.inversion_rule hk.1 (ha r l hr hl) hc) hμ hun

/-- 14.3. Equality of the increments alone would imply a false equality
of the right marginals. -/
theorem n14_3 :
    ∃ μ ν, Bichord 2 (.one .right 1 1) μ ∧ Bichord 2 (.one .right 2 1) ν ∧
      μ.map Prod.snd ≠ ν.map Prod.snd := by
  exact Lib.N14_3Strict.n14_3_strict

/-- 14.4. All sites are resampled given the entire complement.
The field in H is the one for the leftmost path. -/
theorem n14_4 (k : ℝ) (hk : ordinary k) (w : Word) (hw : w.legal)
    (U : Region) (a b : Sph) (f : SphereMap) (hf : StripChart f U a b)
    (n : ℕ) (hn : 2 ≤ n) :
    (∃! μ : Measure (Fin n → Curve), OrderedIn f k w μ) ∧
    (k < 4 → ∀ μ : Measure (Fin n → Curve), OrderedIn f k w μ →
      let P := (w.more 0 (2*(n-1 : ℕ))).field k
      HasLawOn P (fun h i => (stackGraph k w h i).map f) μ ∧
      ∀ i : Fin n, PathOf k (w.stack i) P (fun h => shift h (-2*i.val*lam k))
        (fun h => stackGraph k w h i)) := by
  sorry

end IGBlueprint
