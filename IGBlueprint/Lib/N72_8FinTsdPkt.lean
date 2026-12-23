import IGBlueprint.Lib.N72_8FinTtlDefs
import IGBlueprint.Lib.N33_1FinDetChart
import IGBlueprint.Lib.N3_2FreeLaw
import IGBlueprint.Lib.N59_2FinCurve
import IGBlueprint.Lib.N27_1FinRdB

/-!
# Node 72.8, `SideStep`: the whole pocket on the right of a curve

`Rgt p C`: the pocket `p` on the right of the simple chord `C`, which misses the line at `y > 0`. `iv p` is its inverse chart in the plane: holomorphic on the domain, continuous on the
closure; the curve goes to the negative reals, the positive reals to themselves, the root to the root.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Tsd

open IGBlueprint IGBlueprint.Lib

/-- **The pocket on the right** of a simple chord which misses the line at `y > 0`. -/
structure Rgt (p : Pocket) (C : Curve) : Prop where
  hp : p.ofChord C
  side : p.side = .right
  simple : C.Simple
  chord : halfChord C
  miss : Disjoint C.realTrace Side.right.ray

/-- The inverse chart in the plane. -/
def iv (p : Pocket) (z : ℂ) : ℂ := value (InverseOn p.chart (closure half) (pt z))

/-- The closure of the domain, in the plane. -/
def cl (p : Pocket) : Set ℂ := {z | pt z ∈ closure (onSphere p.dom)}

namespace Rgt

variable {p : Pocket} {C : Curve} (K : Rgt p C)
include K

theorem ends : p.chart (pt 0) = pt 0 ∧ p.chart pole = pole := N3_2.free_ends K.miss K.simple K.chord K.hp K.side

theorem cont : ContinuousOn p.chart (closure half) := K.hp.2.2.2.2.1.1.1.2
theorem inj : InjOn p.chart (closure half) := K.hp.2.2.2.2.1.2

/-- A point of the closed half-plane which goes to a finite point is finite. -/
theorem fin_of {q : Sph} (_ : q ∈ closure half) {z : ℂ} (e : p.chart q = pt z) : pt (value q) = q := by
  refine N59_2Fin.pt_value fun h => ?_
  rw [h, K.ends.2] at e
  exact OnePoint.coe_ne_infty _ e.symm

/-- What the inverse chart does. -/
theorem spec {z : ℂ} (hz : z ∈ cl p) : 0 ≤ (iv p z).im ∧ p.chart (pt (iv p z)) = pt z ∧ InverseOn p.chart (closure half) (pt z) = pt (iv p z) := by
  have h1 : pt z ∈ p.chart '' closure half := by rw [N6_6Branch.closed_image K.hp]; exact hz
  obtain ⟨q, hq, e⟩ := h1
  have h2 : InverseOn p.chart (closure half) (pt z) = q := by rw [← e]; exact N6_6Branch.inverse_at K.hp hq
  have h3 : pt (iv p z) = q := by unfold iv; rw [h2]; exact K.fin_of hq e
  exact ⟨N59_2Fin.closure_half_im (h3 ▸ hq), by rw [h3, e], by rw [h2, h3]⟩

/-- The inverse chart at the image of a point. -/
theorem iv_eq {z ζ : ℂ} (hζ : 0 ≤ ζ.im) (e : p.chart (pt ζ) = pt z) : z ∈ cl p ∧ iv p z = ζ := by
  have h1 : pt ζ ∈ closure half := N4_5.pt_mem_closure_half hζ
  refine ⟨?_, ?_⟩
  · show pt z ∈ closure (onSphere p.dom)
    rw [← N6_6Branch.closed_image K.hp, ← e]; exact mem_image_of_mem _ h1
  · unfold iv; rw [← e, N6_6Branch.inverse_at K.hp h1]; rfl

theorem iv_inj : InjOn (iv p) (cl p) := fun z hz z' hz' e => by
  have h1 := (K.spec hz).2.1
  rw [e, (K.spec hz').2.1] at h1
  exact (OnePoint.coe_injective h1).symm

theorem iv_cont : ContinuousOn (iv p) (cl p) := fun z hz => by
  have h1 := N6_6Branch.inverse_continuous K.hp (pt z) hz
  have h2 : ContinuousWithinAt (fun z => InverseOn p.chart (closure half) (pt z)) (cl p) z :=
    ContinuousWithinAt.comp (g := InverseOn p.chart (closure half)) (t := closure (onSphere p.dom)) h1 OnePoint.continuous_coe.continuousWithinAt fun z hz => hz
  refine ContinuousAt.comp_continuousWithinAt (g := value) ?_ h2
  rw [(K.spec hz).2.2]
  exact N59_2Fin.continuousAt_value

omit K in
theorem dom_cl : points p.dom ⊆ cl p := fun z hz => subset_closure ⟨z, hz, rfl⟩

theorem iv_zero : (0 : ℂ) ∈ cl p ∧ iv p 0 = 0 := K.iv_eq (by simp) K.ends.1

/-- The positive reals. -/
theorem iv_pos {y : ℝ} (hy : 0 < y) : (y : ℂ) ∈ cl p ∧ ∃ x : ℝ, 0 < x ∧ iv p y = x := by
  have h1 : y ∈ p.side.ray := by rw [K.side]; show 0 < (1 : ℝ) * y; linarith
  obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := N3_2.whole_base K.hp (by rw [K.side]; exact K.miss) y h1
  have h2 : 0 < x := by rw [K.side] at hx; have : 0 < (1 : ℝ) * x := hx; linarith
  obtain ⟨h3, h4⟩ := K.iv_eq (z := (y : ℂ)) (ζ := (x : ℂ)) (by simp) e
  exact ⟨h3, x, h2, h4⟩

/-- The points of the curve. -/
theorem iv_neg {z : ℂ} (hz : pt z ∈ C.run '' Ioo 0 1) : z ∈ cl p ∧ ∃ x : ℝ, x < 0 ∧ iv p z = x := by
  obtain ⟨h1, h2⟩ := N14_1.first_last K.simple K.chord.1 K.chord.2.1 K.hp (by rw [K.side]; exact K.miss)
  have h3 := K.hp.2.2.2.2.2.2.2.1
  unfold Pocket.arc at h3
  rw [h1, h2, N1_1.part_zero_one, K.side] at h3
  have h4 : pt z ∈ bank p.chart Side.left := by
    show pt z ∈ bank p.chart Side.right.opp
    rw [h3]; exact hz
  obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := h4
  have h5 : x < 0 := by have : 0 < (-1 : ℝ) * x := hx; linarith
  obtain ⟨h6, h7⟩ := K.iv_eq (z := z) (ζ := (x : ℂ)) (by simp) e
  exact ⟨h6, x, h5, h7⟩

/-- The domain goes to the half-plane, holomorphically, and the chart rule holds. -/
theorem iv_dom : DifferentiableOn ℂ (iv p) (points p.dom) ∧ MapsTo (iv p) (points p.dom) H ∧ ∀ z ∈ points p.dom, localCoord p.chart (iv p z) = z := by
  obtain ⟨-, h2, h3, -, h5, h6⟩ := N33_1FinDet.chart_facts K.hp.2.2.2.2.1
  have key : ∀ z ∈ points p.dom, iv p z ∈ H ∧ iv p z = localCoord (InverseOn p.chart half) z ∧ localCoord p.chart (iv p z) = z := fun z hz => by
    obtain ⟨ζ, hζ, rfl⟩ := h2.surjOn hz
    have h7 := (K.iv_eq (le_of_lt hζ) (h6 ζ hζ)).2
    rw [h7]; exact ⟨hζ, (h5 ζ hζ).symm, rfl⟩
  exact ⟨h3.congr fun z hz => (key z hz).2.1, fun z hz => (key z hz).1, fun z hz => (key z hz).2.2⟩

theorem chart_diff : DifferentiableOn ℂ (localCoord p.chart) H ∧ MapsTo (localCoord p.chart) H (points p.dom) ∧ InjOn (localCoord p.chart) H := by
  obtain ⟨h1, h2, -⟩ := N33_1FinDet.chart_facts K.hp.2.2.2.2.1
  exact ⟨h1, h2.mapsTo, h2.injOn⟩

theorem lift : Lift H (localCoord p.chart) p.arg := K.hp.2.2.2.2.2.2.2.2.2.1

/-- **The argument of the transition.** -/
theorem lift_iv {W : Set ℂ} (hW : IsOpen W) {Γ : ℂ → ℂ} {a : ℂ → ℝ} (hd : DifferentiableOn ℂ Γ W) (hm : MapsTo Γ W (points p.dom)) (ha : Lift W Γ a) :
    Lift W (iv p ∘ Γ) fun z => a z - p.arg (iv p (Γ z)) := by
  obtain ⟨h1, h2, h3⟩ := K.iv_dom
  have ho : IsOpen (points p.dom) := p.dom.isOpen
  refine ⟨ha.1.sub (K.lift.1.comp (h1.continuousOn.comp hd.continuousOn hm) fun z hz => h2 (hm hz)), fun z hz => ?_⟩
  have h4 := N27_1Fin.argOf_div' (ha.2 z hz) (K.lift.2 _ (h2 (hm hz)))
  have d1 : HasDerivAt (iv p ∘ Γ) (deriv (iv p) (Γ z) * deriv Γ z) z :=
    ((h1 _ (hm hz)).differentiableAt (ho.mem_nhds (hm hz))).hasDerivAt.comp z ((hd z hz).differentiableAt (hW.mem_nhds hz)).hasDerivAt
  have d2 : HasDerivAt (localCoord p.chart) (deriv (localCoord p.chart) (iv p (Γ z))) ((iv p ∘ Γ) z) :=
    ((K.chart_diff.1 _ (h2 (hm hz))).differentiableAt (QuantumZipper.isOpen_H.mem_nhds (h2 (hm hz)))).hasDerivAt
  have d3 : HasDerivAt Γ (deriv (localCoord p.chart) (iv p (Γ z)) * (deriv (iv p) (Γ z) * deriv Γ z)) z :=
    (d2.comp z d1).congr_of_eventuallyEq (by filter_upwards [hW.mem_nhds hz] with y hy using (h3 _ (hm hy)).symm)
  have e : deriv Γ z / deriv (localCoord p.chart) (iv p (Γ z)) = deriv (iv p ∘ Γ) z := by
    rw [d1.deriv, div_eq_iff (K.lift.2 _ (h2 (hm hz))).1]
    exact d3.deriv.trans (mul_comm _ _)
  rwa [e] at h4

end Rgt

end IGBlueprint.Lib.N72_8Fin.Tsd
