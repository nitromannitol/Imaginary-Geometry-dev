import IGBlueprint.Lib.N21_1PairSegmentMax
import IGBlueprint.Lib.N21_1PairDetGlobal

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

namespace BoundedRadialSegment

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {q μ : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}
  {z : Ω → RawState a} {H K : ℝ≥0}

def widen (X : BoundedRadialSegment P F q μ a B z H) (h : H ≤ K) :
    BoundedRadialSegment P F q μ a B z K :=
  ⟨X.X,X.τ,X.measurable_X,X.adapted_X,X.frozen_X,X.stop,fun ω => (X.cap ω).trans h,X.through⟩

end BoundedRadialSegment

/-- Start with the full labelled local solution and then choose
compatible maximal bounded segments through successively larger
integer horizons. -/
theorem exists_growing_radial_segments {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous]
    {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered) (haK : ¬a.killed)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω,B 0 ω=0)
    (hnull : ∀ S : Set Ω, MeasurableSet S → P S=0 → MeasurableSet[F 0] S) :
    ∃ f : ∀ n : ℕ,BoundedRadialSegment P F q μ a B (fun _ => wordRawStart a) ((n:ℝ≥0)+1),
      (∀ n,∀ᵐ ω ∂P, (f n).τ ω=(n:ℝ≥0)+1 ∨ (((f n).X ω).atCut a ((f n).τ ω)).killed) ∧
      ∀ n,∀ᵐ ω ∂P, (f n).τ ω ≤ (f (n+1)).τ ω ∧ ∀ t ≤ (f n).τ ω,
        ((f n).X ω).W t=((f (n+1)).X ω).W t ∧ ∀ i,((f n).X ω).V i t=((f (n+1)).X ω).V i t := by
  obtain ⟨X,hXm,hXa,hXf,τ,hτ,hX⟩ := exists_radial_live_window (μ := μ) hq ha haK hB hBc hB₀ hnull
  let Seg (n : ℕ) := BoundedRadialSegment P F q μ a B (fun _ => wordRawStart a) ((n:ℝ≥0)+1)
  let X₀ : Seg 0 := by
    refine ⟨X,fun ω => min (τ ω) 1,hXm,hXa,hXf,hτ.min_const 1,
      fun ω => by simpa only [Nat.cast_zero,zero_add] using min_le_right (τ ω) 1,?_⟩
    filter_upwards [hX] with ω hw
    refine ⟨lt_min hw.1 one_pos,fun t ht => ?_⟩
    obtain ⟨ho,hk,hf,hw'⟩ := hw.2.2.2 t (ht.trans (min_le_left _ _))
    exact ⟨ho,fun _ => hk,hf,hw'⟩
  obtain ⟨Y₀,_,hY₀⟩ := BoundedRadialSegment.exists_maximal_segment hq hB hBc hB₀ hnull X₀
  have hwiden (n : ℕ) : (n:ℝ≥0)+1 ≤ ((n+1:ℕ):ℝ≥0)+1 := by
    norm_cast
    omega
  have he (n : ℕ) (Y : Seg n) :
      ∃ Z : Seg (n+1), Y.widen (hwiden n) ≤ Z ∧
        ∀ᵐ ω ∂P, Z.τ ω=((n+1:ℕ):ℝ≥0)+1 ∨ ((Z.X ω).atCut a (Z.τ ω)).killed :=
    BoundedRadialSegment.exists_maximal_segment hq hB hBc hB₀ hnull (Y.widen (hwiden n))
  choose next hnext hreach using he
  let f : ∀ n : ℕ, Seg n := Nat.rec Y₀ (fun n Y => next n Y)
  have hf₀ : f 0=Y₀ := rfl
  have hfstep (n : ℕ) : f (n+1)=next n (f n) := rfl
  refine ⟨f,fun n => ?_,fun n => ?_⟩
  · cases n with
    | zero => exact hY₀
    | succ n => exact hreach n (f n)
  · exact hnext n (f n)

end IGBlueprint.Lib.N21_1Pair
