import IGBlueprint.Lib.N22_1ForceCloseStop
import IGBlueprint.Lib.N22_1BoundedModeStops

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3

/-- The countable deterministic horizons of the bounded Itô
localizations give the full force integral through the actual exit.
The last horizon above the exit provides the required reciprocal
integrability at the endpoint. -/
theorem force_of_rational_horizons {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {R : Ω→PlaneRay} {s : ℝ} {T : Ω→ℝ≥0}
    (hCont : ∀ᵐ x∂P,Continuous (R x).X ∧ Continuous (R x).V)
    (hLocal : ∀ r : ℚ,∀ᵐ x∂P,
      noCollisionTime (fun t=>(R x).X (s+t)) (min (r:ℝ).toNNReal (T x)) ∧
      ((r:ℝ).toNNReal≤T x→∀ t : ℝ≥0,t≤(r:ℝ).toNNReal→
        (R x).V (s+t)-(R x).V s=cotInt (fun u=>(R x).X (s+u)) t)) :
    ∀ᵐ x∂P,noCollisionTime (fun t=>(R x).X (s+t)) (T x) ∧
      ∀ t : ℝ≥0,t≤T x→(R x).V (s+t)-(R x).V s=cotInt (fun u=>(R x).X (s+u)) t := by
  filter_upwards [hCont,ae_all_iff.2 hLocal] with x hc hl
  obtain ⟨r,hr⟩ := exists_rat_gt (T x:ℝ)
  have hTr : T x≤(r:ℝ).toNNReal := by
    apply NNReal.coe_le_coe.1
    rw [Real.coe_toNNReal _ (le_trans (T x).2 hr.le)]
    exact hr.le
  have hn : noCollisionTime (fun t=>(R x).X (s+t)) (T x) := by
    simpa only [min_eq_right hTr] using (hl r).1
  refine ⟨hn,force_close_stop hc.1 hc.2 hn ?_⟩
  intro t ht
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 ht)
  have hq0 : 0≤(q:ℝ) := t.2.trans hq.le
  have hqt : t≤(q:ℝ).toNNReal := by
    apply NNReal.coe_le_coe.1
    rw [Real.coe_toNNReal _ hq0]
    exact hq.le
  have hqT : (q:ℝ).toNNReal≤T x := Real.toNNReal_le_iff_le_coe.2 hq'.le
  exact (hl q).2 hqT t hqt

/-- Countably many localized events exhausting the actual stopped
clock transfer any almost-sure property of the stop to that clock. -/
theorem ae_of_exhausting_stops {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Set Ω} (hE : ∀ᵐ x∂P,x∈E)
    {S : ℕ→Set Ω} {τ : ℕ→Ω→ℝ≥0} {T : Ω→ℝ≥0}
    (hEx : ∀ x∈E,∃ n : ℕ,∀ m≥n,x∈S m ∧ τ m x=T x)
    {p : Ω→ℝ≥0→Prop}
    (hLocal : ∀ n,∀ᵐ x∂P,x∈S n→p x (τ n x)) :
    ∀ᵐ x∂P,p x (T x) := by
  filter_upwards [hE,ae_all_iff.2 hLocal] with x hx h
  obtain ⟨n,hn⟩ := hEx x hx
  have hh := hn n le_rfl
  exact hh.2 ▸ h n hh.1

end IGBlueprint.Lib.N22_1
