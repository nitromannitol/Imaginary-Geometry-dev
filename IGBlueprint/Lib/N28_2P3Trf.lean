import IGBlueprint.Lib.N28_2P3Cong
import IGBlueprint.Lib.N28_2P3Sid

/-!
# Node 28.2, piece P3: the force point of a stopped ray

`ae_side`: the statement `SideGoal` on the side of the force point passes from the plane ray to the stopped rays of the
exit law, because it only reads the ray before the exit and does not read the lift.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P3

open IGBlueprint.Lib.N22_1Fin (Leaves)
open IGBlueprint.Lib.N26_1Fin (bare)

/-- The force point is on the side of the wall at every return before the exit. -/
def SideTo (V : Window) (e : PlaneRay) : Prop :=
  ∀ τ < e.exitTime V, ∀ (D : Set ℂ) (u : ℂ) (N : Nest) (E : Side) (χ : ℂ → ℂ),
    (∃ q < τ, e.η τ ∈ e.trace q ∧ ∀ v ∈ Ioo q τ, e.η v ∉ e.trace q) → IsOpen D → N.valid →
    Lands D (e.trace τ) u N E e.η τ χ → e.X τ = E.select 0 fullTurn

/-- The statement reads the path and the gap up to the exit. -/
theorem SideTo.congr {V : Window} {e e' : PlaneRay} (ht : e'.exitTime V = e.exitTime V)
    (hη : ∀ u ≤ e.exitTime V, e'.η u = e.η u) (hX : ∀ u ≤ e.exitTime V, e'.X u = e.X u) (h : SideTo V e) :
    SideTo V e' := by
  intro τ hτ D u N E χ hr hD hN hL
  rw [ht] at hτ
  have htr : ∀ q ≤ τ, e'.trace q = e.trace q := fun q hq => N29_6Fin.trace_congr hη (hq.trans hτ.le)
  rw [hX τ hτ.le]
  refine h τ hτ D u N E χ ?_ hD hN ?_
  · obtain ⟨q, hq, h1, h2⟩ := hr
    rw [htr q hq.le, hη τ hτ.le] at h1
    refine ⟨q, hq, h1, fun v hv => ?_⟩
    have h3 := h2 v hv
    rwa [htr q hq.le, hη v (hv.2.le.trans hτ.le)] at h3
  · rw [htr τ le_rfl] at hL
    exact lands_congr hN hL (by filter_upwards [Iio_mem_nhds hτ] with t ht' using hη t (le_of_lt ht')) rfl
      (fun y hy => hy.2) fun x _ hx => hx

/-- **The side statement passes to the stopped rays.** -/
theorem ae_side (hside : SideGoal) {p : Seed} (hp : p.good) (hq : p.q < 4) {U V : Window} {m : ℂ → ℝ} (hU : properData U m)
    (hV : exitWindow V U) : ∀ᵐ x ∂exitJoint p m V U, ∀ τ < x.1.exitTime V, ∀ (D : Set ℂ) (u : ℂ) (N : Nest) (E : Side)
      (χ : ℂ → ℂ), (∃ q < τ, x.1.η τ ∈ x.1.trace q ∧ ∀ v ∈ Ioo q τ, x.1.η v ∉ x.1.trace q) → IsOpen D → N.valid →
      Lands D (x.1.trace τ) u N E x.1.η τ χ → x.1.X τ = E.select 0 fullTurn := by
  refine N29_6Fin.transfer hp hU hV (N22_1Fin.uniqueExit _ hp _ _ hU V hV) (P := SideTo V) ?_ ?_
  · intro e hl
    have hb := N26_1Fin.bare_exit hl
    have hX : ∀ u ≤ e.exitTime V, (bare V e).X u = e.X u := fun u hu => by
      show e.X (min (e.exitTime V) u) = _
      rw [min_eq_right hu]
    have hη : ∀ u ≤ e.exitTime V, (bare V e).η u = e.η u := fun u hu => by
      show e.η (min (e.exitTime V) u) = _
      rw [min_eq_right hu]
    exact ⟨SideTo.congr hb.symm (fun u hu => (hη u (hu.trans_eq hb)).symm) fun u hu => (hX u (hu.trans_eq hb)).symm,
      SideTo.congr hb hη hX⟩
  · filter_upwards [N28_1Fin.ae_goodPlane hp hq] with e h1 τ _ D u N E χ hr hD hN hL
    exact hside e τ D u N E χ h1 hr hD hN hL

end IGBlueprint.Lib.N28_2P3
