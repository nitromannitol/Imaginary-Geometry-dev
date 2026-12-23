import IGBlueprint.Lib.N63_7FinPrb
import IGBlueprint.Lib.N63_7FinTwn
import IGBlueprint.Lib.N63_7FinRot
import IGBlueprint.Lib.N57_1FinLaw

/-!
# Node 63.7: the two normalizations of the rooted field

`other`: constant data with the same total height modulo the period have the same ray as the outward arrival, and their jumps. `root_returns`: the two
arrivals of the rooted field have the completed curve and the pieces of the outward arrival, and their integers differ by one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)

variable {K : ℝ} {s : Side} {u : ℂ}

/-- What is proved for the outward arrival of a root word. -/
def Rt (K : ℝ) (s : Side) (v : ℂ) (e : Side) (g : HField) : Prop :=
  let c := outw K s v e g
  c.regularHit ∧ c.jumpLaw ∧ pieces c ∧ completed c = (geometricBanks K (s.rootWord K) v g e).map (coverOut v) ∧
    Slit c.stem c.z c.x c.port c.seam

/-- The outward arrival of a root word for a given outward field. -/
abbrev oa (K : ℝ) (s : Side) (u : ℂ) (e : Side) (h : HField) : Arrival := ⟨dual K, e.θ + π - π, (s.rootWord K).outerSteps K, u, h⟩
/-- An arrival with constant data. -/
abbrev ca (K c : ℝ) (u : ℂ) (e : Side) (h : HField) : Arrival := ⟨dual K, e.θ + π, StepConstant c, u, h⟩

/-- **Constant data with the same total height** modulo the period. -/
theorem other (hR : RayStep) (hK : narrow K) (hu : u ∈ H) (e : Side) {c : ℝ} (m : ℤ)
    (hc : s.rootHeight K - π * chi (dual K) + (e.θ + π - π) * chi (dual K) = c + (e.θ + π) * chi (dual K) + m * period (dual K)) :
    ∀ᵐ h ∂s.rootLaw K, let b := ca K c u e (shift h (-(π * chi (dual K)) + ((e.θ + π - π) * chi (dual K) - (e.θ + π) * chi (dual K) - m * period (dual K))))
      (oa K s u e (shift h (-(π * chi (dual K))))).stem = b.stem ∧ Ray.closedAt hWin u b.ray b.stem ∧ (b.regularHit → b.jumpLaw) := by
  have hk := flow_of hK
  have hbv : ((s.rootWord K).outerSteps K).valid := N47_2Fin.outerSteps_valid K _
  have hcv : (StepConstant c).valid := fun y _ => Eventually.of_forall fun _ => rfl
  obtain ⟨h1, h2⟩ := hR (dual K) (e.θ + π - π) (e.θ + π) _ _ u m hk hbv hcv hu fun x hx _ => by
    rw [outer_value hK s fun h0 => hx (by rw [outer_changes, h0]; simp)]; exact hc
  have h3 := N62_1Fin.jumpStep K hK (StepConstant c) hcv u hu (e.θ + π)
  rw [← h1.2] at h3
  have h4 := ae_of_ae_map h1.1 h3
  have h5 : HasLawOn (s.rootLaw K) (fun h => shift h (-(π * chi (dual K)))) ((s.rootWord K).outerSteps K).law := by
    have h6 := N57_1Fin.lawStep K s 0 hK
    have e1 : (fun h => shift h (-(π * chi (dual K)))) = centeredOut (dual K) ∘ rootSigned K 0 := funext fun h => (out_signed K h).symm
    refine ⟨?_, ?_⟩
    · rw [e1]; exact (N56_9Fin.meas_out _).comp_aemeasurable h6.1
    · rw [e1, ← AEMeasurable.map_map_of_aemeasurable (N56_9Fin.meas_out _).aemeasurable h6.1, h6.2, N56_9Fin.out_law]
  have h7 := ae_of_ae_map h5.1 (by rw [h5.2]; exact h2.and h4)
  filter_upwards [h7] with h ⟨⟨a1, a2⟩, a3⟩
  dsimp only at a1 a2 a3 ⊢
  rw [N21_2.shift_shift_window] at a1 a2 a3
  exact ⟨a1, a2, a3⟩

theorem hit_of {a b : Arrival} (hs : a.stem = b.stem) (hc : Ray.closedAt hWin b.z b.ray b.stem) (hb : b.b.changes = ∅) (ha : a.regularHit) :
    b.regularHit := by
  have hx : a.x = b.x := by unfold Arrival.x; rw [hs]
  obtain ⟨⟨-, h2, h3⟩, -⟩ := ha
  rw [hs] at h2 h3; rw [hx] at h3
  exact ⟨⟨hc, h2, h3⟩, by rw [hb]; simp⟩

/-- The jumps do not depend on the normalization. -/
theorem jump_move (k c : ℝ) (n m : ℤ) : genuineJump k (c + m * period k) (n + m) = genuineJump k c n := by
  funext s
  unfold genuineJump arriveHeight
  push_cast; ring

/-- **The two normalizations** from the outward arrival. -/
theorem twins (hT : TwinStep) (hMk : MarkStep) (hK : narrow K) (hu : u ∈ H) (e : Side) {h : HField} {X : Curve}
    (hc : let c := oa K s u e (shift h (-(π * chi (dual K))))
      c.regularHit ∧ c.jumpLaw ∧ pieces c ∧ completed c = X ∧ Slit c.stem c.z c.x c.port c.seam)
    (hb : let b := rootNative K s u e h
      (oa K s u e (shift h (-(π * chi (dual K))))).stem = b.stem ∧ Ray.closedAt hWin u b.ray b.stem ∧ (b.regularHit → b.jumpLaw))
    (ha : let a := rootArrival K s u e h
      (oa K s u e (shift h (-(π * chi (dual K))))).stem = a.stem ∧ Ray.closedAt hWin u a.ray a.stem ∧ (a.regularHit → a.jumpLaw)) :
    let a := rootArrival K s u e h
    let b := rootNative K s u e h
    a.jumpLaw ∧ b.jumpLaw ∧ b.c = s.select (-lam K) (lam K-period (dual K)) + (e.θ + π)*chi (dual K) ∧ a.c = b.c + period (dual K) ∧
      a.index = b.index+1 ∧ a.jumps = b.jumps ∧ pieces b ∧ completed b = X := by
  intro a b
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨b1, b2, b3⟩ := hb
  obtain ⟨a1, a2, a3⟩ := ha
  have hP : period (dual K) = 2 * (π * chi (dual K)) := by unfold period; ring
  have hbr : b.regularHit := hit_of b1 b2 rfl c1
  have har : a.regularHit := hit_of a1 a2 rfl c1
  have hbv : ((s.rootWord K).outerSteps K).valid := N47_2Fin.outerSteps_valid K _
  have hcv : ∀ c, (StepConstant c).valid := fun c y _ => Eventually.of_forall fun _ => rfl
  have T0 : Twin 0 (oa K s u e (shift h (-(π * chi (dual K))))) b := by
    refine ⟨rfl, rfl, hu, b1, ?_, fun x hx _ => ?_, hbv, hcv _, c1, hbr⟩
    · show shift (shift h (-(π * chi (dual K)))) ((e.θ + π - π) * chi (dual K)) =
        shift (shift (shift h (-period (dual K))) ((e.θ + π) * chi (dual K))) ((0:ℤ) * period (dual K))
      simp only [N21_2.shift_shift_window]
      congr 1; rw [hP]; push_cast; ring
    · show ((s.rootWord K).outerSteps K).value x + _ = s.rootHeight K - period (dual K) + _ + _
      rw [outer_value hK s fun h0 => hx (by show x ∈ ((s.rootWord K).outerSteps K).changes; rw [outer_changes, h0]; simp), hP]
      show _ = _ + (e.θ + π) * chi (dual K) + _
      show _ + (e.θ + π - π) * chi (dual K) = _
      push_cast; ring
  have T1 : Twin 1 a b := by
    refine ⟨rfl, rfl, hu, a1.symm.trans b1, ?_, fun x _ _ => ?_, hcv _, hcv _, har, hbr⟩
    · show shift h ((e.θ + π) * chi (dual K)) =
        shift (shift (shift h (-period (dual K))) ((e.θ + π) * chi (dual K))) ((1:ℤ) * period (dual K))
      simp only [N21_2.shift_shift_window]
      congr 1; push_cast; ring
    · show s.rootHeight K + (e.θ + π) * chi (dual K) = s.rootHeight K - period (dual K) + (e.θ + π) * chi (dual K) + (1:ℤ) * period (dual K)
      push_cast; ring
  have hj := a3 har
  have hj' := b3 hbr
  have hac : a.c = b.c + period (dual K) := by
    have := T1.c; rw [Int.cast_one, one_mul] at this; exact this
  have hi : a.index = b.index + 1 := (hj.2.1 _ (hMk 1 a b T1 _ hj'.1)).symm
  obtain ⟨t1, t2⟩ := hT _ b T0 c2 hj' c5
  refine ⟨hj, hj', ?_, hac, hi, ?_, t2 c3, t1.symm.trans c4⟩
  · show s.rootHeight K - period (dual K) + (e.θ + π) * chi (dual K) = _
    cases s
    · show period (dual K) - lam K - _ + _ = -lam K + _; ring
    · rfl
  · have h1 : ∀ s, a.jump s = b.jump s := fun s => by
      have h2 := congrFun (jump_move (dual K) b.c b.index 1) s
      rw [Int.cast_one, one_mul, ← hac, ← hi] at h2
      exact h2
    unfold Arrival.jumps; rw [h1, h1]

theorem root_returns (hR : RayStep) (hT : TwinStep) (hMk : MarkStep) (hK : narrow K) (hu : u ∈ H)
    (h : ∀ e, ∀ᵐ g ∂JR K s, Rt K s (-u⁻¹) e g) : ∀ᵐ h ∂s.rootLaw K, rootReturns K s u h := by
  unfold rootReturns
  rw [ae_all_iff]; intro e
  have hP : period (dual K) = 2 * (π * chi (dual K)) := by unfold period; ring
  have hL := N57_1Fin.lawStep K s 0 hK
  have h1 := ae_of_ae_map hL.1 (by rw [hL.2]; exact h e)
  have h2 := other (s := s) hR hK hu e (c := s.rootHeight K - period (dual K)) 0 (by rw [hP]; push_cast; ring)
  have h3 := other (s := s) hR hK hu e (c := s.rootHeight K) (-1) (by rw [hP]; push_cast; ring)
  filter_upwards [h1, h2, h3] with h a1 a2 a3
  have hz : -(-u⁻¹)⁻¹ = u := by rw [inv_neg, inv_inv, neg_neg]
  have e1 : outw K s (-u⁻¹) e (rootSigned K 0 h) = oa K s u e (shift h (-(π * chi (dual K)))) := by
    show (⟨dual K, e.θ + π - π, _, -(-u⁻¹)⁻¹, centeredOut (dual K) (rootSigned K 0 h)⟩ : Arrival) = _
    rw [hz, out_signed]
  have a1 : let c := outw K s (-u⁻¹) e (rootSigned K 0 h)
      c.regularHit ∧ c.jumpLaw ∧ pieces c ∧ completed c = _ ∧ Slit c.stem c.z c.x c.port c.seam := a1
  rw [e1] at a1
  have e2 : shift h (-(π * chi (dual K)) + ((e.θ + π - π) * chi (dual K) - (e.θ + π) * chi (dual K) - (0:ℤ) * period (dual K))) =
      shift h (-period (dual K)) := by congr 1; rw [hP]; push_cast; ring
  have e3 : shift h (-(π * chi (dual K)) + ((e.θ + π - π) * chi (dual K) - (e.θ + π) * chi (dual K) - (-1:ℤ) * period (dual K))) = h := by
    rw [show (-(π * chi (dual K)) + ((e.θ + π - π) * chi (dual K) - (e.θ + π) * chi (dual K) - (-1:ℤ) * period (dual K))) = 0 by
      rw [hP]; push_cast; ring]
    exact N21_2.shift_zero_window h
  rw [e2] at a2; rw [e3] at a3
  exact twins hT hMk hK hu e a1 a2 a3

end IGBlueprint.Lib.N63_7Fin
