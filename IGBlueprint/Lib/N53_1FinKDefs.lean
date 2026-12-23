import IGBlueprint.Lib.N53_1FinFloDefs
import IGBlueprint.Lib.N53_1FinChd
import IGBlueprint.Lib.N48_2FinEnv
import IGBlueprint.Lib.N48_5FinOrd
import IGBlueprint.Lib.N16_1FinThr

/-!
# Node 53.1: `HostStep` with the correct side of the landing point

`hostStep_false`: `HostStep` as typed in `N53_1FinFloDefs` is false, as soon as a filling exists. The past `A` of the label is the part of the filling
*after* the label, seen from the far end, so it has the real points outside the two landing points. The clause `Past.side` has the points inside, and
these come close to the pole, which is not in the past.

`PastC`, `HostGoodC`, `HostStepC`: the same text with the inequality of `side` turned round. Nothing else is changed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N53_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (Basis)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_3Fin (JJ pair_ae endStep)

/-- The clause `side` of `Past` puts the pole in the past. -/
theorem past_pole {A : Curve} {β : Side → ℝ → ℂ} {T : Side → ℝ} (P : Past A β T) (h : 0 < (β .right (T .right)).re) : pole ∈ A.trace := by
  have h1 : Tendsto (fun x : ℝ => exchange (realPt x)) (𝓝[>] 0) (𝓝 pole) := by
    have h2 : Continuous fun x : ℝ => exchange (realPt x) :=
      N17_2Rev.continuous_exchange.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
    have h3 : exchange (realPt 0) = pole := by
      show exchange (pt ((0 : ℝ) : ℂ)) = pole
      rw [Complex.ofReal_zero]; exact N17_2Ends.exchange_pt_zero
    rw [← h3]; exact (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (N9_8.isClosed_trace A).mem_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT h] with x hx
  refine (P.side .right x (show (0:ℝ) < 1 * x by linarith [hx.1])).2 ?_
  show (1:ℝ) * x ≤ 1 * _
  linarith [hx.2]

variable {ι : Type} {K : ℝ} {G : HGraph} {S : Set Sample} {q : ℕ → ℂ} {w : ι → Window × Window}

/-- The law of the signed field. -/
theorem map_in {K : ℝ} (hK : 0 < K) : (UU K).map (signedIn (dual K)) = JJ K := by
  have e1 : signedIn (dual K) = reverseSigned K ∘ fun T : HField => -T := by
    funext H
    show _ = reverseSigned K (-H)
    rw [N48_1Fin.rev_exch, neg_neg, N48_1Fin.in_exch]
  rw [e1, ← Measure.map_map (N48_1Fin.meas_revSigned K) N34_5FinDsk.meas_neg, N36_2Fin.neg_plain hK]
  exact N48_1Fin.law_rev hK

/-- **`HostGood` as typed fails almost surely**, at each label. -/
theorem hostGood_false (H : Inp K G) {x : ℂ} (hx : x ∈ IGBlueprint.H) : ∀ᵐ h ∂UU K, ¬ HostGood K G S q w x h := by
  have hK := H.narrow
  have e : (UU K).map (signedIn (dual K)) = JJ K := map_in (by linarith [hK.1])
  have h1 := (pair_ae hK H.fill).and (endStep K G hK H.fill)
  rw [← e] at h1
  filter_upwards [ae_of_ae_map (N48_1Fin.meas_in _).aemeasurable h1] with h ⟨a1, a2⟩
  rintro ⟨β, T, hF, P⟩
  have h2 := past_pole P (by have := (hF .right).last.2; simpa [Side.sign] using this)
  set a := pairG K G (signedIn (dual K) h)
  have x0 : x ≠ 0 := N43_5Fin.ne_zero_of_H hx
  rw [N6_3.exchange_pt x0] at h2
  have h3 : pt (-x⁻¹) ∈ a.trace := by
    rw [a1.2.2.1]; exact subset_closure ⟨_, N48_2Fin.inv_H hx, rfl⟩
  have h2 : pole ∈ (a.through {pt (-x⁻¹)}).trace := h2
  rw [N16_1Fin.trace_through] at h2
  obtain ⟨t, ht, e4⟩ := h2
  obtain ⟨f1, f2⟩ := N17_2Step.firstTime_spec h3
  have h5 : t ∈ a.times pole := ⟨⟨ht.1, ht.2.trans f1.2⟩, e4⟩
  rw [a2, mem_singleton_iff] at h5
  have h6 : a.firstTime {pt (-x⁻¹)} = 1 := le_antisymm f1.2 (h5 ▸ ht.2)
  rw [h6] at f2
  exact OnePoint.infty_ne_coe _ (a1.2.1.symm.trans f2)

/-- **`HostStep` as typed is false**, as soon as a filling exists. -/
theorem hostStep_false (H : Inp K G) (hS : N62_8Fin.Carrier (dual K) S) [Countable ι] (hq : denseList hWin q) (hw : Basis (points hWin) w) :
    ¬ HostStep := fun h => by
  have hP : IsProbabilityMeasure (UU K) := N34_5FinDsk.prob_plain _
  have h1 := (hostGood_false (S := S) (q := q) (w := w) H (hq.1 ⟨0, rfl⟩)).and (h K G H S hS q w hq hw 0)
  obtain ⟨g, h2, h3⟩ := h1.exists
  exact h2 h3

/-- `Past` with the real points outside the landing points. -/
structure PastC (A : Curve) (β : Side → ℝ → ℂ) (T : Side → ℝ) : Prop where
  sub : ∀ e, ∀ t ∈ Icc 0 (T e), exchange (pt (β e t)) ∈ A.trace
  rim : ∀ z ∈ IGBlueprint.H, exchange (pt z) ∈ frontier A.trace → ∃ e, ∃ t ∈ Icc 0 (T e), z = β e t
  side : ∀ e, ∀ x ∈ e.ray, exchange (realPt x) ∈ A.trace ↔ e.sign * (β e (T e)).re ≤ e.sign * x

/-- `HostGood` with `PastC`. -/
def HostGoodC {ι : Type} (K : ℝ) (G : HGraph) (S : Set Sample) (q : ℕ → ℂ) (w : ι → Window × Window) (x : ℂ) (h : HField) : Prop :=
  ∃ (β : Side → ℝ → ℂ) (T : Side → ℝ), (∀ e, Flow K S q w h x e (β e) (T e)) ∧
    PastC ((pairG K G (signedIn (dual K) h)).byLabel (value (exchange (pt x)))) β T

/-- **The flow paths of a label bound its past**: `HostStep` with `PastC`. -/
def HostStepC : Prop := ∀ (K : ℝ) (G : HGraph), Inp K G → ∀ S : Set Sample, N62_8Fin.Carrier (dual K) S → ∀ {ι : Type} [Countable ι]
  (q : ℕ → ℂ) (w : ι → Window × Window), denseList hWin q → Basis (points hWin) w → ∀ n, ∀ᵐ h ∂UU K, HostGoodC K G S q w (q n) h

end IGBlueprint.Lib.N53_1Fin
