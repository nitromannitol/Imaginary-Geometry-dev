import IGBlueprint.Lib.N63_6FinEch
import IGBlueprint.Lib.N43_3FinMir

/-!
# Node 63.6: both orientations of a sample

`Rdb k a`: the arrival `a` and its mirror image are read in almost all charts. `ae_rdb`: this holds almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_3Fin (flip flip_apply mir mir_apply meas_flip law_flip mirrorStep sigma sigma_H flip_flip)

/-- The seed seen from a side. -/
def sdz (s : Side) (z : ℂ) : ℂ := s.select (-star z) z

/-- An arrival and its mirror image are read in almost all charts. -/
def Rdb (k : ℝ) (a : Arrival) : Prop :=
  ∀ s : Side, Rdg k (sdz s a.z) (s.select (flip a.angleField) a.angleField) (a.stem.map s.toRight)

theorem mass_mir (φ : Test hWin) : mass (mir φ) = mass φ := by
  have h1 : MeasurePreserving (fun z : ℂ => -star z) := by
    have h2 := (Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ)).measurePreserving
    exact h2
  have h3 : MeasurableEmbedding (fun z : ℂ => -star z) :=
    (Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ)).toHomeomorph.measurableEmbedding
  exact h1.integral_comp h3 fun z => φ z

theorem flip_shift (h : HField) (c : ℝ) : flip (shift h c) = shift (flip h) (-c) :=
  N25_2Pin.fld_ext fun φ => by
    rw [flip_apply, N25_2Pin.shift_apply, N25_2Pin.shift_apply, flip_apply, mass_mir]; ring

/-- The mirrored data. -/
def mst (b : Steps) : Steps := ⟨fun x => -b.value (-x), b.changes.image fun x => -x⟩

theorem mem_mst {b : Steps} {x : ℝ} : x ∈ (mst b).changes ↔ -x ∈ b.changes := by
  show x ∈ b.changes.image (fun x => -x) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; rwa [neg_neg]
  · intro h; exact ⟨-x, h, neg_neg x⟩

theorem mst_valid {b : Steps} (hb : b.valid) : (mst b).valid := fun y hy => by
  have h1 := hb (-y) fun h => hy (mem_mst.2 h)
  have h2 : Tendsto (fun x : ℝ => -x) (𝓝 y) (𝓝 (-y)) := continuous_neg.tendsto y
  filter_upwards [h2.eventually h1] with x hx
  show -b.value (-x) = -b.value (-y)
  rw [hx]

/-- **Almost every sample is read in both orientations.** -/
theorem ae_rdb {k θ : ℝ} {b : Steps} {z : ℂ} (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, Rdb k ⟨k,θ,b,z,h⟩ := by
  have hb' := mst_valid hb
  have hv : ∀ x ∉ b.changes, (mst b).value (-x) = -b.value x := fun x _ => by show -b.value (- -x) = _; rw [neg_neg]
  have h1 := ae_rdg (θ := θ) hk hb hz
  have h2 := ae_rdg (θ := -θ) hk hb' (sigma_H hz)
  rw [← law_flip hb hb' hv] at h2
  have h3 := ae_of_ae_map meas_flip.aemeasurable h2
  have h4 := mirrorStep k θ b (mst b) z hk hb hb' hz (fun x => by rw [mem_mst, neg_neg]) hv
  filter_upwards [h1, h3, h4] with h g1 g2 g3 s
  cases s
  · show Rdg k (-star z) (flip (shift h (θ * chi k))) ((halfPath k θ b z h).map mirror)
    rw [flip_shift, ← g3, ← neg_mul]; exact g2
  · show Rdg k z (shift h (θ * chi k)) ((halfPath k θ b z h).map id)
    rw [N1_1.map_id]; exact g1

end IGBlueprint.Lib.N63_6Fin
