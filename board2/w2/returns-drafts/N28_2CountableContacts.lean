import IGBlueprint.Lib.N28_2ContactPullback
import IGBlueprint.Lib.N28_2HelperSample

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Every pair of recruited ordinary marginal samples satisfies
all of its countably enumerated common-sheet contact tests on a
single event. The chosen time pair and its deck indices can be
selected later using the actual repeated visit. -/
theorem ae_countable_contact_tests {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {k : ℝ} (hk : flowing k)
    (V : ℕ→Window) (z : ℕ→ℂ) (β : ℕ→ℝ)
    (hData : ∀ n, Greenian (V n) ∧ V n≠⊤ ∧ IsConnected (points (V n)) ∧ z n∈points (V n) ∧
      Greenian (around (V n) (z n)) ∧ around (V n) (z n)≠⊤ ∧ IsConnected (points (around (V n) (z n))))
    (F : (n : ℕ) → Ω → MaxPair (around (V n) (z n))) (hF : ∀ n,Measurable (F n))
    (hAC : ∀ n,P.map (F n) ≪ maximal (.flow k 0 0) (around (V n) (z n)) (fun _ => β n*chi k))
    (W : ℕ→Window) (L J : ℕ→Sheet)
    (I K : ℕ→ℕ)
    (hTest : ∀ n, W n≤V (I n) ∧ W n≤V (K n) ∧ (L n).z=z (I n) ∧ (J n).z=z (K n) ∧
      (L n).«over» (W n) ∧ (J n).«over» (W n))
    (T : GatePair→Set HField) (ht : Typical k T) :
    ∀ᵐ x ∂P,∀ n,
      let h₁ := moveField (V (I n)) (-(z (I n))) (-(β (I n))*chi k) (F (I n) x).2
      let h₂ := moveField (V (K n)) (-(z (K n))) (-(β (K n))*chi k) (F (K n) x).2
      (L n).field (W n) (.flow k 0 0) h₁ = (J n).field (W n) (.flow k 0 0) h₂ →
      ∀ (m j : ℤ) (s t : ℝ),
        let A := Passage.fromRay (V (I n)) (z (I n)) (F (I n) x).1 (.flow k 0 0) (β (I n)) m
        let B := Passage.fromRay (V (K n)) (z (K n)) (F (K n) x).1 (.flow k 0 0) (β (K n)) j
        A.freshAt B s t → A.pos s∈points (W n) →
        (L n).marked (V (I n)) (F (I n) x).1 s m →
        (J n).marked (V (K n)) (F (K n) x).1 t j →
        LocalRule k T ((L n).field (W n) (.flow k 0 0) h₁) A B s t := by
  apply ae_all_iff.2
  intro n
  let μ (i : ℕ) := maximal (.flow k 0 0) (around (V i) (z i)) (fun _ => β i*chi k)
  let h (i : ℕ) (x : MaxPair (around (V i) (z i))) :=
    moveField (V i) (-(z i)) (-(β i)*chi k) x.2
  have hRef (i : ℕ) := by
    obtain ⟨hv,htop,hconn,hz,hw,hwtop,hwconn⟩ := hData i
    exact reference_helper_sample hv htop hconn hz hw hwtop hwconn (β:=β i) hk
  letI : ∀ i,IsProbabilityMeasure (μ i) := fun i => (hRef i).1
  obtain ⟨hWI,hWK,hLI,hJK,hL,hJ⟩ := hTest n
  have ha : OnSheet (μ (I n)) k (Background.proper (V (I n)) (fun _ => 0))
      (.flow k 0 0) (β (I n)) (h (I n)) Prod.fst (W n) (L n) := by
    refine ⟨(ordinary_seed_calibration hk).1,rfl,(hRef (I n)).2.1,(hRef (I n)).2.2.1,?_,hWI,hL⟩
    rw [hLI]
    exact (hRef (I n)).2.2.2
  have hb : OnSheet (μ (K n)) k (Background.proper (V (K n)) (fun _ => 0))
      (.flow k 0 0) (β (K n)) (h (K n)) Prod.fst (W n) (J n) := by
    refine ⟨(ordinary_seed_calibration hk).1,rfl,(hRef (K n)).2.1,(hRef (K n)).2.2.1,?_,hWK,hJ⟩
    rw [hJK]
    exact (hRef (K n)).2.2.2
  have hRule := ae_contact_of_ac_observations P (μ (I n)) (μ (K n)) (hF (I n)) (hF (K n))
    (hAC (I n)) (hAC (K n)) k (W n) _ _ _ _ (L n) (J n) (β (I n)) (β (K n))
    (h (I n)) (h (K n)) Prod.fst Prod.fst hk ha hb T ht
  filter_upwards [hRule] with x hx
  simpa only [hLI,hJK] using hx

end IGBlueprint.Lib.N28_2
