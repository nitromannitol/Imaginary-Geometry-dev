import IGBlueprint.Lib.N14_1FinTrcFwdLow
import IGBlueprint.Lib.N14_1FinTrcTrfTst
import IGBlueprint.Lib.N14_1FinTrcFwdRsz

/-!
# The record of an inward chord

* `recV_of`: a record which passes the test (`RecE`) has the form `RecV` which the room at the tip asks for. `meas_recE`: this is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcRom IGBlueprint.Lib.N11_3Fin

attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {Q : Tst} {y c : Curve} {b h : ℝ} {S : Region}

theorem i0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
theorem i1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩

theorem meas_recE (hQ : Q.ok) : MeasurableSet {y : Curve | RecE Q y} := by
  have mr : Measurable Curve.rev := N12_1Fin.measurable_rev
  have a1 := meas_finish (v_closed hQ.box)
  have mT := (meas_toW hQ.box).comp mr
  have a2 := (measurableSet_tame hQ.box (1 / 4) (3 / 8)).preimage mT
  have a3 := (measurableSet_tame hQ.box (7 / 4) (15 / 8)).preimage mT
  have a4 := (meas_upp hQ).preimage ((meas_fromW hQ.box).comp mr)
  convert a1.inter (a2.inter (a3.inter a4)) using 1
  ext y
  constructor
  · exact fun h => ⟨h.fin, ⟨h.mid, h.tameV⟩, ⟨h.mid, h.tameW⟩, h.inn, h.off, h.rcd⟩
  · exact fun h => have g := (show UppG Q (Q.E.fromW y.rev) from h.2.2.2); ⟨h.1, h.2.1.1, g.inn, g.off, h.2.1.2, h.2.2.1.2, g.rcd⟩

/-- **The form of the record.** -/
theorem recV_of (hQ : Q.ok) (h : RecE Q y) : RecV Q y := by
  refine ⟨h.fin, ?_⟩
  set u := y.rev with hu
  have hz := run_cont u
  obtain ⟨x, hx, -, -, e1, e2⟩ := through_seg u (w_closed hQ.box)
  have t1 : Q.E.toW u = seg u.run 0 x := e1
  have t2 : Q.E.fromW u = seg u.run x 1 := e2
  have m1 : ∀ r ∈ Icc 0 x, u.run r ∈ (Q.E.toW u).trace := fun r hr => by
    rw [t1, seg_trace hz i0 hx, uIcc_of_le hx.1]; exact ⟨r, hr, rfl⟩
  have m2 : ∀ r ∈ Icc x 1, u.run r ∈ (Q.E.fromW u).trace := fun r hr => by
    rw [t2, seg_trace hz hx i1, uIcc_of_le hx.2]; exact ⟨r, hr, rfl⟩
  -- the clock of the reversed path
  have ey : y = seg u.run 1 0 := by
    have h3 := seg_rev hz i0 i1
    rw [← seg_run, hu, N6_5Fin.rev_rev] at h3
    exact h3
  obtain ⟨φ, g1, g2, g3, g4, g4', g5, g6⟩ := N11_1FinFin.clock_exists (seg_cont hz i1 i0)
  have g6 : ∀ r ∈ I, y.run (φ r) = u.run (1 - r) := fun r hr => by
    have := g6 r hr
    rw [show (1 : ℝ) + (0 - 1) * r = 1 - r by ring] at this
    rw [← this]; exact congrArg (fun c : Curve => c.run (φ r)) ey
  have hx' : 1 - x ∈ I := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine ⟨φ (1 - x), g3 hx', fun s hs => ?_, fun s hs => ?_, fun t s h1 h2 h3 h4 h5 => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := g5 s ⟨hs.1, hs.2.trans (g3 hx').2⟩
    have h6 : ∃ r' ∈ Icc x 1, y.run (φ r) = u.run r' := by
      rcases le_total r (1 - x) with h7 | h7
      · exact ⟨1 - r, ⟨by linarith, by linarith [hr.1]⟩, g6 r hr⟩
      · have : φ r = φ (1 - x) := le_antisymm hs.2 (g1 hx' hr h7)
        exact ⟨x, ⟨le_rfl, hx.2⟩, by rw [this, g6 _ hx']; congr 1; ring⟩
    obtain ⟨r', hr', e⟩ := h6
    rw [e]
    exact ⟨h.rcd (m2 r' hr'), disjoint_left.1 h.inn.2 (m2 r' hr')⟩
  · obtain ⟨r, hr, rfl⟩ := g5 s ⟨(g3 hx').1.trans hs.1, hs.2⟩
    have h6 : ∃ r' ∈ Icc 0 x, y.run (φ r) = u.run r' := by
      rcases le_total (1 - x) r with h7 | h7
      · exact ⟨1 - r, ⟨by linarith [hr.2], by linarith⟩, g6 r hr⟩
      · have : φ r = φ (1 - x) := le_antisymm (g1 hr hx' h7) hs.1
        exact ⟨x, ⟨hx.1, le_rfl⟩, by rw [this, g6 _ hx']; congr 1; ring⟩
    obtain ⟨r', hr', e⟩ := h6
    rw [e]
    exact h.mid (m1 r' hr')
  · -- the tame clause
    obtain ⟨r, hr, rfl⟩ := g5 t ⟨(g3 hx').1.trans h1, h2.trans h3⟩
    obtain ⟨r', hr', rfl⟩ := g5 s ⟨(g3 hx').1.trans (h1.trans h2), h3⟩
    have key : ∃ σ τ : ℝ, 0 ≤ σ ∧ σ ≤ τ ∧ τ ≤ x ∧ y.run (φ r') = u.run σ ∧ y.run (φ r) = u.run τ := by
      have q1 : ∃ q ∈ I, 1 - x ≤ q ∧ φ q = φ r := by
        rcases le_total (1 - x) r with h7 | h7
        · exact ⟨r, hr, h7, rfl⟩
        · exact ⟨1 - x, hx', le_rfl, le_antisymm h1 (g1 hr hx' h7)⟩
      obtain ⟨q, hq, q2, q3⟩ := q1
      rcases le_total q r' with h7 | h7
      · exact ⟨1 - r', 1 - q, by linarith [hr'.2], by linarith, by linarith, g6 r' hr', by rw [← q3, g6 q hq]⟩
      · have : φ q = φ r' := le_antisymm (q3 ▸ h2) (g1 hr' hq h7)
        exact ⟨1 - q, 1 - q, by linarith [hq.2], le_rfl, by linarith, by rw [← this, g6 q hq], by rw [← q3, g6 q hq]⟩
    obtain ⟨σ, τ, k1, k2, k3, k4, k5⟩ := key
    rw [k5] at h4; rw [k4] at h5
    obtain ⟨ψ, f1, f2, f3, f4, f4', f5, f6⟩ := N11_1FinFin.clock_exists (seg_cont hz i0 hx)
    have f6 : ∀ r ∈ I, (Q.E.toW u).run (ψ r) = u.run (x * r) := fun r hr => by
      have := f6 r hr
      rw [show (0 : ℝ) + (x - 0) * r = x * r by ring] at this
      rw [t1]; exact this
    rcases hx.1.eq_or_lt with h0 | h0
    · have e3 : σ = τ := by linarith
      subst e3
      obtain ⟨z, hz1, hz2⟩ := h4; obtain ⟨z', hz3, hz4⟩ := h5
      have := hQ.box.2.1 hz1.1 hz3.1 (hz2.trans hz4.symm)
      rw [this] at hz1; linarith [hz1.2, hz3.2]
    · have iσ : σ / x ∈ I := ⟨div_nonneg k1 hx.1, (div_le_one h0).2 (k2.trans k3)⟩
      have iτ : τ / x ∈ I := ⟨div_nonneg (k1.trans k2) hx.1, (div_le_one h0).2 k3⟩
      have b1 := f6 _ iσ; have b2 := f6 _ iτ
      rw [mul_div_cancel₀ _ h0.ne'] at b1 b2
      exact h.tameV (ψ (σ / x)) (ψ (τ / x)) (f3 iσ).1 (f1 iσ iτ (div_le_div_of_nonneg_right k2 h0.le)) (f3 iτ).2 (b1 ▸ h5) (b2 ▸ h4)

end IGBlueprint.Lib.N14_1FinTrcFwd
