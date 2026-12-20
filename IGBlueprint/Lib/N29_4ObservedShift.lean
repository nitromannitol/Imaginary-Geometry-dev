import IGBlueprint.Lib.N29_4ObservedDeriv
import IGBlueprint.Lib.N29_4DenseMean
import IGBlueprint.Lib.N29_4RightEndRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- The weighted boundary-argument sum computed from the observed marks. -/
def observedArgs (a : HalfPath) (w : Word) (s : Side) (t : ℝ≥0) (z : ℂ) : ℝ :=
  ∑ i : Fin (w.atSide s).length, ((w.atSide s).get i).2*
    (z-observedMark a s t ((w.atSide s).get i).1).arg

theorem measurable_observedArgs {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} (hA : ∀ u, Measurable[F u] fun x => (X x).η u)
    (t : ℝ≥0) (w : Word) (s : Side) {z : Ω → ℂ} (hz : Measurable[F t] z) :
    Measurable[F t] fun x => observedArgs (X x) w s t (z x) := by
  letI : MeasurableSpace Ω := F t
  unfold observedArgs
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.mul (measurable_arg.comp (hz.sub (measurable_ofReal.comp
    (@measurable_observedMark Ω mΩ F X hA s t ((w.atSide s).get i).1))))

theorem observedArgs_eq {a : HalfPath} (ha : a.valid) {w : Word} (hw : w.legal) (s : Side)
    (t : ℝ≥0) (z : ℂ) : observedArgs a w s t z = a.weightedArgs w s t z := by
  unfold observedArgs HalfPath.weightedArgs
  apply Finset.sum_congr rfl
  intro i _
  rw [observedMark_eq ha s t (by
    cases s
    · simpa [Word.atSide,Side.select,Side.sign,Word.xL] using hw.1.2.1 i
    · simpa [Word.atSide,Side.select,Side.sign,Word.xR] using hw.1.2.2.2 i)]

/-- A high point, an observed driver and the conditional bump mean
determine the actual extra real height mass. -/
def observedShift (a : HalfPath) (q : ℝ) (w : Word) (b : ℝ) (t : ℝ≥0) (v μ r : ℝ) : ℝ :=
  let y := observedMap a t (r*I)
  ((b-μ/GFF.bumpMass-chi q*(observedDeriv a t (r*I)).arg)*Real.sqrt q-
    2*(y-v).arg-observedArgs a w .left t y-observedArgs a w .right t y)/
    ((y-observedMark a .right t 0).arg-(y-observedMark a .left t 0).arg)

theorem measurable_observedShift {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} (hA : ∀ u, Measurable[F u] fun x => (X x).η u)
    (q : ℝ) (w : Word) (b : ℝ) (t : ℝ≥0) (r : ℝ)
    {v μ : Ω → ℝ} (hv : Measurable[F t] v) (hμ : Measurable[F t] μ) :
    Measurable[F t] fun x => observedShift (X x) q w b t (v x) (μ x) r := by
  letI : MeasurableSpace Ω := F t
  have hy := @measurable_observedMap Ω mΩ F X hA t (r*I)
  have hd := @measurable_observedDeriv Ω mΩ F X hA t (r*I)
  have h1 := @measurable_observedArgs Ω mΩ F X hA t w .left _ hy
  have h2 := @measurable_observedArgs Ω mΩ F X hA t w .right _ hy
  have hL := @measurable_observedMark Ω mΩ F X hA .left t 0
  have hR := @measurable_observedMark Ω mΩ F X hA .right t 0
  unfold observedShift
  dsimp only
  exact (((((measurable_const.sub (hμ.div_const _)).sub (measurable_const.mul (measurable_arg.comp hd))).mul_const
    _).sub (measurable_const.mul (measurable_arg.comp (hy.sub (measurable_ofReal.comp hv))))).sub h1).sub h2 |>.div
      ((measurable_arg.comp (hy.sub (measurable_ofReal.comp hR))).sub (measurable_arg.comp (hy.sub (measurable_ofReal.comp hL))))

theorem observedShift_eq {a : HalfPath} (ha : a.valid) {q : ℝ} (hq : 0 < q) {w : Word}
    (hw : w.legal) (b : ℝ) {t : ℝ≥0} (ht : 0 < t) (v e : ℝ) {R r : ℝ}
    (hR : 0 < R) (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R) (hr : 8*R+2 < r) :
    observedShift a q w b t v (a.forceMean q w b t v e (r*I)*GFF.bumpMass) r = e := by
  have hr' : 8*R < r := by linarith
  have hz : (r : ℂ)*I ∈ a.exterior t := highBump_survives ha hR hK hr le_rfl (mem_closedBall_self zero_le_one)
  have hg := (actual_mapOut ha t).1.2.mapsTo (by rwa [←exterior_eq_fill ha] : (r : ℂ)*I ∈ H \ fillH (a.track t))
  have hne : (a.g t (r*I)-a.edge .right t).arg-(a.g t (r*I)-a.edge .left t).arg ≠ 0 := by
    intro he
    have h := arg_real_sub_injective (show 0 < (a.g t (r*I)).im from hg) (sub_eq_zero.1 he)
    exact (ne_of_gt ((n29_3 a ha).2.2.2.2.2.2.1 t (cap_pos_of_time_pos ha ht))) h
  unfold observedShift
  dsimp only
  rw [observedMap_eq ha t hz,observedDeriv_eq ha t hz,←high_arg_eq ha t hR hK hr',
    observedArgs_eq ha hw .left,observedArgs_eq ha hw .right,
    observedMark_eq ha .left t (by simp),observedMark_eq ha .right t (by simp),
    mark_zero_eq_edge ha .left,mark_zero_eq_edge ha .right,mul_div_cancel_right₀ _ GFF.bumpMass_pos.ne']
  apply (div_eq_iff hne).2
  unfold HalfPath.forceMean
  field_simp [Real.sqrt_pos.2 hq |>.ne']
  ring

end IGBlueprint.Lib.N29_4
