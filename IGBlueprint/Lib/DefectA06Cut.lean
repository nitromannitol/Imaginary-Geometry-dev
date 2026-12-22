import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.DefectA06Cover
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N5_2FinU

/-!
# A06: two chosen records with free coordinates (nodes 72.4-72.7, 77.2)

`ConeCollision.atCut p x` is a `Classical.epsilon` choice from `atFusion ∧ atRecords`. This predicate
never mentions `lap`, `remainder`, `fill`, and reads `projection` only on the trace of `future`.
Nodes 72.5-72.7 assert facts about `lap`, node 72.4 pulls a field back through `projection`.
`coordinateRay A` is chosen from a predicate that puts no equation on the separator `X`, while node
77.2 asserts `banksAt`, which does. Below, a *selection* is any function with the property which
defines the frozen choice; overwriting the free coordinates gives a selection again, and the
statements fail for some selections. So they cannot follow from the defining property.
This is not a formal independence proof: neither the nodes nor their negations are proved.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.DefectA06

theorem trace_const (q : Sph) : (Curve.const q).trace = {q} := by
  have h := N5_2Fin.run_const (q := q) (F := fun _ => q) fun _ => rfl
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  · rintro _ rfl
    exact ⟨0, by simp, h 0 (by simp)⟩

theorem start_const (q : Sph) : (Curve.const q).start = q :=
  N5_2Fin.run_const (q := q) (F := fun _ => q) (fun _ => rfl) 0 (by simp)

/-! ## The cut of section 72 -/

/-- A choice of a cut with the property that defines `ConeCollision.atCut`. -/
def CutSelection (S : ConeProfile → DiskPair → ConeCollision) :=
  ∀ p x, (∃ d : ConeCollision, d.atFusion p x ∧ d.atRecords p) →
    (S p x).atFusion p x ∧ (S p x).atRecords p

theorem atCut_selection : CutSelection ConeCollision.atCut :=
  fun _ _ h => Classical.epsilon_spec h

/-- Overwrite the lap. -/
def withLap (L : Curve) (d : ConeCollision) : ConeCollision := { d with lap := L }

theorem withLap_selection {S : ConeProfile → DiskPair → ConeCollision} (hS : CutSelection S)
    (L : Curve) : CutSelection fun p x => withLap L (S p x) := hS

/-- The conclusion of 72.5 determines the lap, so it fails for one of two selections which differ
from `atCut` only in the lap. -/
theorem n72_5_free (p : ConeProfile) (h0 : p.law ≠ 0) : ∃ L : Curve,
    ¬ ∀ᵐ x ∂p.law, (withLap L (ConeCollision.atCut p x)).oldLap p x := by
  by_contra h
  push Not at h
  have : NeZero p.law := ⟨h0⟩
  obtain ⟨x, h1, h2⟩ := ((h (Curve.const pole)).and (h (Curve.const (pt 0)))).exists
  have e1 : (Curve.const pole).trace = _ := h1.2.2.2.2.2.1
  have e2 : (Curve.const (pt 0)).trace = _ := h2.2.2.2.2.2.1
  have e : ({pole} : Set Sph) = {pt 0} := by
    rw [← trace_const, ← trace_const (pt 0)]
    exact e1.trans e2.symm
  exact OnePoint.infty_ne_coe _ (singleton_injective e)

/-- With the constant lap at the pole the gluing of 72.6 fails for every sample. -/
theorem n72_6_free (p : ConeProfile) (d : ConeCollision) (x : DiskPair) :
    ¬ (withLap (Curve.const pole) d).glued p x := by
  rintro ⟨-, -, h, -⟩
  have h1 : realPt d.foot ∈ (Curve.const pole).trace := h.1
  rw [trace_const] at h1
  exact OnePoint.coe_ne_infty _ h1

/-- The second conclusion of 72.7 fails for the same selection. -/
theorem n72_7_free (d : ConeCollision) :
    coverDisk Complex.I (withLap (Curve.const pole) d).lap.start ∉ disc := by
  show coverDisk Complex.I (Curve.const pole).start ∉ disc
  rw [start_const]
  unfold coverDisk
  rw [ite_eq_right (show pole ≠ pt 0 from OnePoint.infty_ne_coe _)]
  rintro ⟨z, hz, h⟩
  have h1 : z = cis (2*Complex.I.arg) * Complex.exp (coverTurn (value pole)) :=
    OnePoint.coe_injective h
  have h2 : ‖z‖ = 1 := by
    rw [h1, norm_mul]
    simp [cis, Complex.norm_exp, coverTurn, value, pole]
  have h3 : ‖z‖ < 1 := by simpa [D] using hz
  linarith

/-- Blank the projection off the retained future trace. -/
def blank (d : ConeCollision) : ConeCollision :=
  { d with projection := fun q => if q ∈ d.future.trace then d.projection q else pole }

theorem blank_selection {S : ConeProfile → DiskPair → ConeCollision} (hS : CutSelection S) :
    CutSelection fun p x => blank (S p x) := by
  intro p x h
  obtain ⟨h1, h2⟩ := hS p x h
  refine ⟨⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.1, ?_⟩, h2⟩
  refine Eq.trans ?_ h1.2.2.2.2.2.2.2.2.2.2
  exact N17_2Chart.map_congr Subset.rfl fun q hq => ite_eq_left hq

/-- For that selection the field in which 72.4 draws the wall is the default field in every chart
whose region is not covered by the future trace. -/
theorem blank_field_junk (d : ConeCollision) {f : SphereMap} (hf : ContinuousOn f half) {z : ℂ}
    (hz : 0 < z.im) (hfz : f (pt z) ∉ d.future.trace) (a : ℂ → ℝ) (σ : ℝ) (h : DiskField) :
    coordField hWin (localCoord ((blank d).projection ∘ f)) a σ h = junkField hWin := by
  refine pullAdd_junk_of fun k H => ?_
  have hc : IsClosed d.future.trace :=
    (isCompact_Icc.image (N17_2Window.continuous_run d.future)).isClosed
  have hzero : localCoord ((blank d).projection ∘ f) =ᶠ[𝓝 z] fun _ => 0 := by
    have hcz : ContinuousAt (fun w : ℂ => f (pt w)) z := by
      have h1 : ContinuousAt f (pt z) := hf.continuousAt
        ((OnePoint.isOpenEmbedding_coe.isOpenMap _
          (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds
          (N17_2Chart.mem_half.2 hz))
      exact h1.comp (OnePoint.continuous_coe.continuousAt)
    filter_upwards [hcz.preimage_mem_nhds (hc.isOpen_compl.mem_nhds hfz)] with w hw
    show value (if f (pt w) ∈ d.future.trace then _ else pole) = 0
    rw [ite_eq_right hw]
    rfl
  have hd : deriv (localCoord ((blank d).projection ∘ f)) z = 0 := by
    rw [hzero.deriv_eq]; simp
  obtain ⟨φ, h1, -⟩ := exists_test (V := hWin) (z := z) (w := z+1) hz (by simp)
  obtain ⟨ψ, -, hψ, -⟩ := H φ
  have := hψ z hz
  rw [hd, h1] at this
  norm_num at this

/-! ## The coordinates of a whole-plane path -/

/-- A choice with the property that defines `coordinateRay`. -/
def RaySelection (S : Curve → PlaneRay) :=
  ∀ A, (∃ e : PlaneRay, e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ) ∧ e.path = A) →
    (S A).generated ∧ Tendsto (S A).η atTop (Bornology.cobounded ℂ) ∧ (S A).path = A

theorem coordinateRay_selection : RaySelection coordinateRay :=
  fun _ h => Classical.epsilon_spec h

/-- Forget the separator. -/
def forgetX (e : PlaneRay) : PlaneRay := { e with X := fun _ => 0 }

theorem forgetX_generated {e : PlaneRay} (h : e.generated) : (forgetX e).generated := by
  intro T
  obtain ⟨h1, h2, h3, h4⟩ := h T
  exact ⟨h1, h2, h3, fun s hs => ⟨⟨le_rfl, by unfold fullTurn; positivity⟩, (h4 s hs).2.1,
    (h4 s hs).2.2.1, (h4 s hs).2.2.2⟩⟩

theorem forgetX_selection {S : Curve → PlaneRay} (hS : RaySelection S) :
    RaySelection fun A => forgetX (S A) := fun A h =>
  ⟨forgetX_generated (hS A h).1, (hS A h).2.1, (hS A h).2.2⟩

theorem forgetX_banks (e : PlaneRay) (t : ℝ) : ¬ (forgetX e).banksAt t :=
  fun h => lt_irrefl _ h.1.1

/-- `stubGeometry` with the choice of coordinates explicit. -/
def stubGeometryOf (S : Curve → PlaneRay) (A : Curve) :=
  let e := S A
  e.path = A ∧ e.generated ∧
  (∀ s, A.run '' Icc (e.capTime A s) 1 ⊆ closedExterior (e.prefixTo s)) ∧
  StrictMono (e.capTime A) ∧ Continuous (e.capTime A) ∧
    Tendsto (e.capTime A) atBot (𝓝 0) ∧ Tendsto (e.capTime A) atTop (𝓝 1) ∧
    ∀ s, A.times (pt (e.η s)) = {e.capTime A s} → e.banksAt s

theorem stubGeometry_eq (A : Curve) : stubGeometry A = stubGeometryOf coordinateRay A := rfl

/-- The first conclusion of 77.2 fails for this selection at every path with a single tip. -/
theorem n77_2_free {A : Curve} {s : ℝ} (h : singleTip A s) :
    ¬ stubGeometryOf (fun A => forgetX (coordinateRay A)) A :=
  fun H => forgetX_banks _ s (H.2.2.2.2.2.2.2 s h)

end IGBlueprint.Lib.DefectA06
