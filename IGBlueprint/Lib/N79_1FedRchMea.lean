import IGBlueprint.Lib.N79_1FedRchDet
import IGBlueprint.Lib.N25_6TailClockRead
import IGBlueprint.Lib.N27_3FinSamp

/-!
# `ReachStep` of node 79.1: the event is measurable
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedRch

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_6 (tailEndVersion tailPointVersion measurable_tailEndVersion measurable_tailPointVersion)

local instance : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
local instance : BorelSpace Sph := ⟨rfl⟩

/-- The rational times of life of a ray. -/
def lvz (z : ℂ) (γ : Ray) (r : ℚ) : Prop := ∃ n, (r : ℝ) ≤ tailEndVersion (around hWin z) γ n

/-- The point of a ray at a rational time. -/
def ptz (z : ℂ) (γ : Ray) (r : ℚ) : ℂ := tailPointVersion hWin z γ r

theorem isOpen_near (δ : ℝ) : IsOpen {q : Sph × ℂ | q.1 ∈ pt '' ball q.2 δ} := by
  have h : {q : Sph × ℂ | q.1 ∈ pt '' ball q.2 δ} = (fun q : ℂ × ℂ => (pt q.1, q.2)) '' {q | dist q.1 q.2 < δ} := by
    ext ⟨s, w⟩
    constructor
    · rintro ⟨ζ, h1, h2⟩; exact ⟨(ζ, w), h1, Prod.ext h2 rfl⟩
    · rintro ⟨⟨ζ, w'⟩, h1, h2⟩
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
      exact ⟨ζ, by have h5 : w' = w := h4; rw [← h5]; exact h1, h3⟩
  rw [h]
  exact (OnePoint.isOpenEmbedding_coe.prodMap Topology.IsOpenEmbedding.id).isOpenMap _ (isOpen_lt continuous_dist continuous_const)

theorem measurable_hit (z : ℂ) (y : ℝ) (e : Side) (c₁ ρ₁ : ℝ) (s₀ : ℚ) {L : HField → Curve} (hL : Measurable L) :
    MeasurableSet {p : Ray × HField | Hit (lvz z p.1) (ptz z p.1) y e c₁ ρ₁ s₀ (L p.2)} := by
  have hrun : ∀ q : ℚ, Measurable fun p : Ray × HField => (L p.2).run q := fun q => (N1_1.measurable_run (q:ℝ)).comp (hL.comp measurable_snd)
  have hQ : ∀ r : ℚ, Measurable fun p : Ray × HField => ptz z p.1 r := fun r =>
    (measurable_tailPointVersion hWin z (measurable_const (a := (r:ℝ)))).comp measurable_fst
  have hlv : ∀ r : ℚ, Measurable fun p : Ray × HField => lvz z p.1 r := fun r =>
    Measurable.exists fun n => measurableSet_setOfPred.1 (measurableSet_le measurable_const ((measurable_tailEndVersion _ n).comp measurable_fst))
  have hn : ∀ (q r : ℚ) (δ : ℝ), Measurable fun p : Ray × HField => (L p.2).run q ∈ pt '' ball (ptz z p.1 r) δ := fun q r δ =>
    measurableSet_setOfPred.1 (((hrun q).prodMk (hQ r)) (isOpen_near δ).measurableSet)
  have hb : ∀ q : ℚ, Measurable fun p : Ray × HField => (L p.2).run q ∈ pt '' box c₁ ρ₁ := fun q =>
    measurableSet_setOfPred.1 (hrun q ((isClosed_box c₁ ρ₁).image OnePoint.continuous_coe).isClosed.measurableSet)
  refine measurableSet_setOfPred.2 ?_
  unfold Hit
  refine Measurable.exists fun s₁ => Measurable.exists fun s₂ => measurable_const.and ((hlv s₂).and (Measurable.exists fun δ => measurable_const.and
    (Measurable.and (Measurable.forall fun r => measurable_const.imp ((hlv r).imp ?_)) (Measurable.forall fun m => Measurable.exists fun q => measurable_const.and
      (Measurable.and (Measurable.exists fun r => measurable_const.and (measurable_const.and (hn q r _))) (Measurable.forall fun q' => measurable_const.imp
        (measurable_const.imp ((hb q').and (Measurable.forall fun r => measurable_const.imp ((hlv r).imp (hn q' r _).not))))))))))
  exact measurableSet_setOfPred.1 (measurableSet_le measurable_const (measurable_const.mul (measurable_const.sub (Complex.measurable_re.comp (hQ r)))))

/-- The event for one choice of the constants. -/
def Evn (k : ℝ) (b : Steps) (z : ℂ) (e : Side) (c₁ ρ₁ : ℝ) (s₀ : ℚ) : Set (Ray × HField) :=
  {p | ∃ y : ℚ, (b.word k y 0).ready ∧ |(y : ℝ) - c₁| < ρ₁ ∧ Hit (lvz z p.1) (ptz z p.1) y e c₁ ρ₁ s₀ (b.line k y 0 p.2)}

theorem measurableSet_evn {k : ℝ} (hk : flowing k) (b : Steps) (z : ℂ) (e : Side) (c₁ ρ₁ : ℝ) (s₀ : ℚ) : MeasurableSet (Evn k b z e c₁ ρ₁ s₀) := by
  refine measurableSet_setOfPred.2 (Measurable.exists fun y => measurable_const.and (measurable_const.and ?_))
  exact measurableSet_setOfPred.1 (measurable_hit z y e c₁ ρ₁ s₀ (N27_3Fin.measurable_line hk b y 0))

/-- What holds a.s. holds a.s. under the conditional laws. -/
theorem ae_kernel {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Y} {F : Y → X} {κ : X → Measure Y} (h : Given P F id κ)
    {q : Y → Prop} (hq : ∀ᵐ y ∂P, q y) : ∀ᵐ y ∂P, ∀ᵐ y' ∂κ (F y), q y' := by
  obtain ⟨h1, -, h3, -, h5⟩ := h
  set N := toMeasurable P {y | ¬ q y} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have h6 := h5 univ N MeasurableSet.univ hNm
  have h7 : P {ω | F ω ∈ univ ∧ id ω ∈ N} = 0 := by
    rw [show {ω | F ω ∈ univ ∧ id ω ∈ N} = N by ext; simp, hN, measure_toMeasurable]; exact hq
  rw [h7, preimage_univ, Measure.restrict_univ] at h6
  have h8 : AEMeasurable (fun ω => κ (F ω) N) P := (Measure.measurable_coe hNm).comp_aemeasurable (h3.comp_aemeasurable h1)
  filter_upwards [(lintegral_eq_zero_iff' h8).1 h6.symm] with y hy
  exact measure_mono_null (subset_toMeasurable _ _) hy

end IGBlueprint.Lib.N79_1FedRch
