import IGBlueprint.Lib.N79_1FedBevTst
import IGBlueprint.Lib.N79_1FedBevFam

/-!
# `BadEvent` of node 79.1: tests on the past

`InP`: a point is in the union of the paths of `past_family`. `inP_meas`, `free_meas`: to be in the past, and that the open door misses it, are events. `same_wall`: that the
wall of the past is the wall of a curve is an event up to null sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1FedBev

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd
open IGBlueprint.Lib.N24_2Fin (pd)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N22_1Fin.fldStd
attribute [-instance] curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

/-- The families of `past_family`. -/
structure Fm where
  E : Option ℚ≥0 → Set Cod
  f : Option ℚ≥0 → Cod → C(unitInterval, ℂ)
  mE : ∀ n, MeasurableSet (E n)
  mf : ∀ n, Measurable (f n)

/-- The point `w` is on one of the paths. -/
def InP (F : Fm) (z : Cod) (w : Sph) : Prop := ∃ n, z ∈ F.E n ∧ ∃ v, dist w (pt (F.f n z v)) = 0

variable {F : Fm} {I : AnnularCut} {x : ℝ} {s : ℝ≥0} {z : Cod} {c ε : ℚ}

/-- The union of the paths is the past. -/
def Is (F : Fm) (I : AnnularCut) (x : ℝ) (s : ℝ≥0) (z : Cod) : Prop := ∀ w : Sph, w ∈ Past I x (pd z).1 s ↔ InP F z w

variable {Ω : Type} [MeasurableSpace Ω]

theorem fv_meas {Z : Ω → Cod} (hZ : Measurable Z) (n : Option ℚ≥0) (v : unitInterval) : Measurable fun ω => F.f n (Z ω) v :=
  ContinuousMap.measurable_iff_eval.1 ((F.mf n).comp hZ) v

theorem inP_meas {Z : Ω → Cod} (hZ : Measurable Z) {w : Ω → Sph} (hw : Measurable w) : MeasurableSet {ω | InP F (Z ω) (w ω)} := by
  unfold InP
  simp only [ofPred_exists (p := fun n ω => Z ω ∈ F.E n ∧ ∃ v, dist (w ω) (pt (F.f n (Z ω) v)) = 0)]
  refine .iUnion fun n => (hZ (F.mE n)).inter (ex_zero (fun _ _ => dist_nonneg) (fun ω => ?_) fun v => hw.dist (pt_cont.measurable.comp (fv_meas hZ n v)))
  exact continuous_const.dist (pt_cont.comp (F.f n (Z ω)).continuous)

/-- `Free` by the paths. -/
def FreeQ (F : Fm) (Θ : Th c ε) (z : Cod) : Prop := ∀ (j : ℤ) (n : Option ℚ≥0), z ∈ F.E n →
  ∀ r : {ζ : lowS c ε // 0 < (ζ : ℂ).im} × unitInterval, 0 < dist (-Complex.I * Θ r.1 + (j * (2 * π) : ℝ) * Complex.I) (F.f n z r.2)

theorem free_iff (h : Is F I x s z) (Θ : Th c ε) : Free I x (pd z).1 s (drs Θ 0) ↔ FreeQ F Θ z := by
  constructor
  · intro hf j n hn r
    refine dist_pos.2 fun e => hf r.1 r.1.1.2 r.1.2 j ((h _).2 ⟨n, hn, r.2, dist_eq_zero.2 ?_⟩)
    rw [← e]
    show lift j (exv Θ (r.1 : ℂ)) = _
    rw [exv_of Θ r.1.1.2]; rfl
  · intro hf ζ hζ h0 j hP
    obtain ⟨n, hn, v, e⟩ := (h _).1 hP
    refine (hf j n hn (⟨⟨ζ, hζ⟩, h0⟩, v)).ne' (dist_eq_zero.2 (OnePoint.coe_injective ((?_ : _ = lift j (exv Θ ζ)).trans (dist_eq_zero.1 e))))
    rw [exv_of Θ hζ]; rfl

theorem free_meas {Θ : Ω → Th c ε} (hΘ : Measurable Θ) {Z : Ω → Cod} (hZ : Measurable Z) : MeasurableSet {ω | FreeQ F (Θ ω) (Z ω)} := by
  have h1 : ∀ (j : ℤ) (n : Option ℚ≥0), MeasurableSet {ω | ∀ r : {ζ : lowS c ε // 0 < (ζ : ℂ).im} × unitInterval,
      0 < dist (-Complex.I * Θ ω r.1 + (j * (2 * π) : ℝ) * Complex.I) (F.f n (Z ω) r.2)} := fun j n => by
    refine all_pos (fun ω => ?_) fun r => (((th_ev hΘ _).const_mul _).add_const _).dist (fv_meas hZ n _)
    exact (((continuous_const.mul ((Θ ω).continuous.comp (continuous_subtype_val.comp continuous_fst)))).add continuous_const).dist
      ((F.f n (Z ω)).continuous.comp continuous_snd)
  unfold FreeQ
  simp only [ofPred_forall (p := fun (j : ℤ) ω => ∀ n : Option ℚ≥0, Z ω ∈ F.E n → ∀ r : {ζ : lowS c ε // 0 < (ζ : ℂ).im} × unitInterval,
      0 < dist (-Complex.I * Θ ω r.1 + (j * (2 * π) : ℝ) * Complex.I) (F.f n (Z ω) r.2)),
    ofPred_forall (p := fun (n : Option ℚ≥0) ω => Z ω ∈ F.E n → _)]
  exact .iInter fun j => .iInter fun n => MeasurableSet.imp (hZ (F.mE n)) (h1 j n)

theorem lift_cont (k : ℤ) : Continuous (lift k) :=
  pt_cont.comp ((continuous_const.mul continuous_id).add continuous_const)

/-- Two walls are equal. -/
theorem wall_iff (h : Is F I x s z) (W : Curve) (k : ℤ) (o ρ : ℝ) :
    pastWall I x (pd z).1 s k o ρ = wallOf W o ρ ↔ ∀ ζ : ℂ, dist ζ o ≤ ρ → (InP F z (lift k ζ) ↔ trd id W (pt ζ) ≤ 0) := by
  have h1 : ∀ ζ : ℂ, pt ζ ∈ W.trace ↔ trd id W (pt ζ) ≤ 0 := fun ζ => by rw [trd_le continuous_id, image_id]
  constructor
  · intro e ζ hζ
    rw [← h, ← h1]
    have := Set.ext_iff.1 e ζ
    exact ⟨fun a => (this.1 ⟨hζ, a⟩).2, fun a => (this.2 ⟨hζ, a⟩).2⟩
  · intro e
    ext ζ
    refine and_congr_right fun hζ => ?_
    rw [h, h1]; exact e ζ hζ

/-- **The walls are equal: an event up to null sets.** -/
theorem same_wall {P : Measure Ω} [IsFiniteMeasure P] (hP : IGBlueprint.Lib.N22_1Fin.StdAe P) {Z : Ω → Cod} (hZ : Measurable Z) {W : Ω → Curve} (hW : Measurable W)
    (k : ℤ) (o ρ : ℝ) : NullMeasurableSet {ω | ∀ ζ : ℂ, dist ζ o ≤ ρ → (InP F (Z ω) (lift k ζ) ↔ trd id (W ω) (pt ζ) ≤ 0)} P := by
  have hR : MeasurableSet {q : Ω × ℂ | dist q.2 o ≤ ρ → (InP F (Z q.1) (lift k q.2) ↔ trd id (W q.1) (pt q.2) ≤ 0)} := by
    refine MeasurableSet.imp (measurableSet_le (measurable_snd.dist measurable_const) measurable_const) (MeasurableSet.iff ?_ ?_)
    · exact inP_meas (hZ.comp measurable_fst) ((lift_cont k).measurable.comp measurable_snd)
    · exact measurableSet_le (trd_meas continuous_id (hW.comp measurable_fst) (pt_cont.measurable.comp measurable_snd)) measurable_const
  exact IGBlueprint.Lib.N27_1Fin.forall_null hP hR

end IGBlueprint.Lib.N79_1FedBev
