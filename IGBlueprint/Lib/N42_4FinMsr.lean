import IGBlueprint.Lib.N42_4FinCdx
import IGBlueprint.Lib.N29_8PlaneMeas

/-!
# Node 42.4: the relation between two lines and a code is Borel

`Rl n j k ℓ c e`: the lines of the code `c` have the values `ℓ` at the rational times, and the conditions `Chart2`, `ArgOK`, `Ends2`
hold. `meas_rl`: this is a Borel relation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc pk continuous_pk)
open IGBlueprint.Lib.N29_8Plane (Hs Cd toCode ArgOK meas_ex meas_diff meas_inj meas_arg meas_lt meas_le measurable_lt)

/-- The values of two lines at the rational times. -/
abbrev Lq := (ℚ → ℂ) × (ℚ → ℂ)

/-- The times of the two ends. -/
abbrev Eq2 := (ℝ × ℝ) × (ℝ × ℝ)

/-- **The relation between two lines and a code.** -/
structure Rl (n j : ℕ) (k : ℤ) (ℓ : Lq) (c : Cd) (e : Eq2) : Prop where
  lineA : ∀ s : ℚ, c.2.1.1 s = ℓ.1 s
  lineB : ∀ s : ℚ, c.2.1.2 s = ℓ.2 s
  chart : Chart2 n j c.2.1.1 c.2.1.2 c.1.1
  arg : ArgOK k c.1.1 c.1.2
  ends : Ends2 c.2.1.1 c.2.1.2 c.1.1 e

theorem meas_off2 : Measurable fun c : Cd => ∀ (z : Hs) (t : ℝ), c.1.1 z ≠ c.2.1.1 t ∧ c.1.1 z ≠ c.2.1.2 t := by
  have h : IsClosed ({q : Cd × (Hs × ℝ) | q.1.1.1 q.2.1 = q.1.2.1.1 q.2.2} ∪
      {q : Cd × (Hs × ℝ) | q.1.1.1 q.2.1 = q.1.2.1.2 q.2.2}) :=
    (isClosed_eq (by fun_prop) (by fun_prop)).union (isClosed_eq (by fun_prop) (by fun_prop))
  convert (meas_ex h).not using 2 with c
  constructor
  · rintro h1 ⟨⟨z, t⟩, h2 | h2⟩
    · exact (h1 z t).1 h2
    · exact (h1 z t).2 h2
  · exact fun h1 z t => ⟨fun h2 => h1 ⟨(z, t), Or.inl h2⟩, fun h2 => h1 ⟨(z, t), Or.inr h2⟩⟩

theorem meas_prop2 : Measurable fun c : Cd => ∀ R m : ℕ, ∃ N : ℕ, ∀ i : ℕ,
    denseSeq Hs i ∈ CompactExhaustion.choice Hs N ∨ (R : ℝ) ≤ ‖c.1.1 (denseSeq Hs i)‖ ∨
    ∃ t : ℚ, ‖c.1.1 (denseSeq Hs i) - c.2.1.1 t‖ < 1 / ((m : ℝ) + 1) ∨
      ‖c.1.1 (denseSeq Hs i) - c.2.1.2 t‖ < 1 / ((m : ℝ) + 1) := by
  refine .forall fun R => .forall fun m => .exists fun N => .forall fun i => measurable_const.or (.or ?_ ?_)
  · exact meas_le measurable_const (by fun_prop : Continuous fun c : Cd => ‖c.1.1 (denseSeq Hs i)‖).measurable
  · refine .exists fun t => .or (meas_lt ?_ measurable_const) (meas_lt ?_ measurable_const)
    · exact (by fun_prop : Continuous fun c : Cd => ‖c.1.1 (denseSeq Hs i) - c.2.1.1 t‖).measurable
    · exact (by fun_prop : Continuous fun c : Cd => ‖c.1.1 (denseSeq Hs i) - c.2.1.2 t‖).measurable

theorem meas_chart2 (n j : ℕ) : Measurable fun c : Cd => Chart2 n j c.2.1.1 c.2.1.2 c.1.1 := by
  have h1 : Measurable fun c : Cd => ∃ z : Hs, c.1.1 z = denseSeq ℂ n :=
    meas_ex (S := {q : Cd × Hs | q.1.1.1 q.2 = denseSeq ℂ n}) (isClosed_eq (by fun_prop) (by fun_prop))
  have h2 : Measurable fun c : Cd => ∀ i < j, ∀ z : Hs, Complex.exp (c.1.1 z) ≠ planeList i := by
    refine .forall fun i => measurable_const.imp ?_
    convert (meas_ex (S := {q : Cd × Hs | Complex.exp (q.1.1.1 q.2) = planeList i})
      (isClosed_eq (by fun_prop) (by fun_prop))).not using 2 with c
    exact ⟨fun h ⟨z, hz⟩ => h z hz, fun h z hz => h ⟨z, hz⟩⟩
  have h3 : Measurable fun c : Cd => ∃ z : Hs, ‖z.1‖ = 1 ∧ Complex.exp (c.1.1 z) = planeList j :=
    meas_ex (S := {q : Cd × Hs | ‖q.2.1‖ = 1 ∧ Complex.exp (q.1.1.1 q.2) = planeList j})
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))
  convert meas_diff.and (meas_inj.and (meas_off2.and (meas_prop2.and (h1.and (h2.and h3))))) using 2 with c
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

/-- The point of a line in diamond coordinates is a measurable function of the line and the time. -/
theorem meas_arc {X : Type} [MeasurableSpace X] {f : X → C(ℝ, ℂ)} (hf : Measurable f) {s : X → ℝ} (hs : Measurable s) :
    Measurable fun x => lineArc (f x) (s x) := by
  unfold lineArc
  refine Measurable.ite (measurableSet_le hs measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_const hs) measurable_const ?_)
  exact continuous_pk.measurable.comp ((continuous_eval (F := C(ℝ, ℂ)) (X := ℝ) (Y := ℂ)).measurable.comp
    (hf.prodMk (measurable_lt.comp hs)))

theorem meas_ends : Measurable fun q : Cd × Eq2 => Ends2 q.1.2.1.1 q.1.2.1.2 q.1.1.1 q.2 := by
  have hL : Measurable fun q : Cd × Eq2 => q.1.2.1.1 := (by fun_prop : Continuous fun q : Cd × Eq2 => q.1.2.1.1).measurable
  have hM : Measurable fun q : Cd × Eq2 => q.1.2.1.2 := (by fun_prop : Continuous fun q : Cd × Eq2 => q.1.2.1.2).measurable
  have e1 : Measurable fun q : Cd × Eq2 => q.2.1.1 := by fun_prop
  have e2 : Measurable fun q : Cd × Eq2 => q.2.1.2 := by fun_prop
  have e3 : Measurable fun q : Cd × Eq2 => q.2.2.1 := by fun_prop
  have e4 : Measurable fun q : Cd × Eq2 => q.2.2.2 := by fun_prop
  have hF : ∀ z : Hs, Measurable fun q : Cd × Eq2 => pk (q.1.1.1 z) := fun z =>
    continuous_pk.measurable.comp (by fun_prop : Continuous fun q : Cd × Eq2 => q.1.1.1 z).measurable
  have l1 : Measurable fun q : Cd × Eq2 => Tendsto (fun m => pk (q.1.1.1 (dn m))) atTop (𝓝 (lineArc q.1.2.1.1 q.2.1.1)) :=
    measurableSet_setOfPred.1 (measurableSet_tendsto_fun (fun m => hF (dn m)) (meas_arc hL e1))
  have l2 : Measurable fun q : Cd × Eq2 => Tendsto (fun m => pk (q.1.1.1 (fr m))) atTop (𝓝 (lineArc q.1.2.1.1 q.2.1.2)) :=
    measurableSet_setOfPred.1 (measurableSet_tendsto_fun (fun m => hF (fr m)) (meas_arc hL e2))
  convert (meas_le measurable_const e1).and ((meas_lt e1 e2).and ((meas_le e2 measurable_const).and
    ((measurableSet_setOfPred.1 (e3 measurableSet_Icc)).and ((measurableSet_setOfPred.1 (e4 measurableSet_Icc)).and
    ((measurableSet_setOfPred.1 (measurableSet_eq_fun (meas_arc hL e1) (meas_arc hM e3))).and
    ((measurableSet_setOfPred.1 (measurableSet_eq_fun (meas_arc hL e2) (meas_arc hM e4))).and
    (l1.and l2))))))) using 2 with q
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩⟩

/-- **The relation is Borel.** -/
theorem meas_rl (n j : ℕ) (k : ℤ) : Measurable fun z : Lq × (Cd × Eq2) => Rl n j k z.1 z.2.1 z.2.2 := by
  have h1 : Measurable fun z : Lq × (Cd × Eq2) => ∀ s : ℚ, z.2.1.2.1.1 s = z.1.1 s := .forall fun s =>
    measurableSet_setOfPred.1 (measurableSet_eq_fun ((by fun_prop : Continuous fun q : Cd × Eq2 => q.1.2.1.1 s).measurable.comp
      measurable_snd) (by fun_prop))
  have h2 : Measurable fun z : Lq × (Cd × Eq2) => ∀ s : ℚ, z.2.1.2.1.2 s = z.1.2 s := .forall fun s =>
    measurableSet_setOfPred.1 (measurableSet_eq_fun ((by fun_prop : Continuous fun q : Cd × Eq2 => q.1.2.1.2 s).measurable.comp
      measurable_snd) (by fun_prop))
  have hc : Measurable fun z : Lq × (Cd × Eq2) => z.2.1 := measurable_fst.comp measurable_snd
  convert h1.and (h2.and (((meas_chart2 n j).comp hc).and (((meas_arg k).comp hc).and (meas_ends.comp measurable_snd)))) using 2 with z
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

end IGBlueprint.Lib.N42_4Fin
