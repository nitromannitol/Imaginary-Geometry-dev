import IGBlueprint.Lib.N78_XoneFinAsm
import IGBlueprint.Lib.N77_1FinMixCod
import IGBlueprint.Lib.N77_2FinMea

/-!
# The tip is jointly measurable, part 1: the lift of the run and the time of a capacity

A line `f` is fixed. `Rd f (A,s) (h,v)`: the line `h` lies between `f` and its next sheet and is a lift of the run of `A` in the clock `sig'`,
and `sig' v` is the time of the run at which the capacity is `s`. This is the projection of a Borel relation (`ana_rd`) and `(h,v)` is unique
(`rd_unique`). For a good curve it exists, `h v` is the tip, and the flag `Bef` is read on `h` after `v` (`exists_rd`).

`capRead`, `Cap`, `meas_cap`, `cap_iff`, `sig'`, `sig_mem`, `sig_continuous`, `sig_onto` are taken over from `OP78_1_SingleTips` with their
words, so that this file can be imported together with each file of the other group.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_XoneMea

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_1Fin IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N78_XoneFin

/-! ### The time of a capacity -/

/-- The capacity reading of the run. -/
def capRead (q : {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1}) : Curve → ℝ := Classical.choose (exists_time_read q.2)

/-- `y` is the run time of the capacity `s`. -/
def Cap (A : Curve) (s y : ℝ) : Prop :=
  y ∈ Ioo (0 : ℝ) 1 ∧ ∀ q : {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1}, (((q : ℚ) : ℝ) < y ↔ capRead q A < s)

theorem meas_cap {Z : Type} [MeasurableSpace Z] {A : Z → Curve} {s y : Z → ℝ} (hA : Measurable A) (hs : Measurable s)
    (hy : Measurable y) : MeasurableSet {z | Cap (A z) (s z) (y z)} := by
  have e : {z | Cap (A z) (s z) (y z)} = y ⁻¹' Ioo (0 : ℝ) 1 ∩
      ⋂ q : {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1}, {z | ((q : ℚ) : ℝ) < y z ↔ capRead q (A z) < s z} := by
    ext z; simp only [Cap, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
  rw [e]
  refine (measurableSet_Ioo.preimage hy).inter (.iInter fun q => ?_)
  exact (measurableSet_lt measurable_const hy).iff
    (measurableSet_lt ((Classical.choose_spec (exists_time_read q.2)).1.comp hA) hs)

theorem cap_unique {A : Curve} {s y y' : ℝ} (h : Cap A s y) (h' : Cap A s y') : y = y' := by
  have key : ∀ {y y' : ℝ}, Cap A s y → Cap A s y' → ¬ y < y' := by
    intro y y' h h' hlt
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    have h3 : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨h.1.1.trans h1, h2.trans h'.1.2⟩
    exact absurd ((h.2 ⟨q, h3⟩).2 ((h'.2 ⟨q, h3⟩).1 h2)) (not_lt.2 h1.le)
  exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))

theorem cap_of {A : Curve} {κ : ℝ → ℝ} (hκ : Kap (coordinateRay' A) κ) (hg : (coordinateRay' A).generated)
    (hp : (coordinateRay' A).path = A) (s : ℝ) : Cap A s (κ s) := by
  refine ⟨hκ.mem s, fun q => ?_⟩
  have := (Classical.choose_spec (exists_time_read q.2)).2 _ κ hg hκ s
  rw [hp] at this
  exact this.symm

/-! ### The clock of the run -/

/-- The run times of a continuous lift. -/
def sig' (v : ℝ) : ℝ := Real.exp v / (1 + Real.exp v)

theorem sig_mem (v : ℝ) : sig' v ∈ Ioo (0 : ℝ) 1 := by
  have := Real.exp_pos v
  exact ⟨by unfold sig'; positivity, by unfold sig'; rw [div_lt_one (by positivity)]; linarith⟩

theorem sig_continuous : Continuous sig' :=
  Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun v => by positivity

theorem sig_onto {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : ∃ v, sig' v = y := by
  have h1 : 0 < y / (1 - y) := div_pos hy.1 (by linarith [hy.2])
  refine ⟨Real.log (y / (1 - y)), ?_⟩
  unfold sig'
  rw [Real.exp_log h1]
  have : (1 : ℝ) - y ≠ 0 := by linarith [hy.2]
  field_simp
  ring

theorem sig_mono : StrictMono sig' := by
  intro v w h
  have h1 := Real.exp_lt_exp.2 h
  have h2 := Real.exp_pos v
  unfold sig'
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The change from the clock `sig'` to the capacity. -/
theorem exists_change {e : PlaneRay} {κ : ℝ → ℝ} (hκ : Kap e κ) : ∃ S : ℝ ≃o ℝ, ∀ v, κ (S v) = sig' v := by
  let κ' : ℝ ≃o Ioo (0 : ℝ) 1 := StrictMono.orderIsoOfSurjective (fun t => ⟨κ t, hκ.mem t⟩) (fun _ _ h => hκ.mono h)
    (fun ⟨x, hx⟩ => by obtain ⟨t, ht⟩ := hκ.onto x hx; exact ⟨t, Subtype.ext ht⟩)
  let σ' : ℝ ≃o Ioo (0 : ℝ) 1 := StrictMono.orderIsoOfSurjective (fun t => ⟨sig' t, sig_mem t⟩) (fun _ _ h => sig_mono h)
    (fun ⟨x, hx⟩ => by obtain ⟨t, ht⟩ := sig_onto hx; exact ⟨t, Subtype.ext ht⟩)
  exact ⟨σ'.trans κ'.symm, fun v => congrArg Subtype.val (κ'.apply_symm_apply (σ' v))⟩

/-! ### The relation -/

/-- `w.1` is the lift of the run of `x.1` between `f` and its next sheet, `w.2` is its time at the capacity `x.2`. -/
def Rd (f : ℝ → ℂ) (x : Curve × ℝ) (w : Ln × ℝ) : Prop :=
  Core f w.1 ∧ (∀ q : ℚ, pt (Complex.exp (w.1 q)) = x.1.run (sig' q)) ∧ Cap x.1 x.2 (sig' w.2)

theorem rd_unique {f : ℝ → ℂ} {x : Curve × ℝ} {w w' : Ln × ℝ} (h : Rd f x w) (h' : Rd f x w') : w = w' := by
  obtain ⟨g, v⟩ := w
  obtain ⟨g', v'⟩ := w'
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  dsimp only at h1 h2 h3 h1' h2' h3'
  have hexp : (fun v => pt (Complex.exp (g v))) = fun v => pt (Complex.exp (g' v)) :=
    Continuous.ext_on Rat.denseRange_cast (OnePoint.continuous_coe.comp (Complex.continuous_exp.comp g.continuous))
      (OnePoint.continuous_coe.comp (Complex.continuous_exp.comp g'.continuous)) (by rintro _ ⟨q, rfl⟩; exact (h2 q).trans (h2' q).symm)
  obtain ⟨k, hk⟩ := turn_const g.continuous g'.continuous fun t => OnePoint.coe_injective (congrFun hexp t)
  have e : ⇑g = deck k ∘ g' := by
    funext t
    show g t = deck k (g' t)
    rw [hk t]; simp only [deck, fullTurn]; push_cast; ring
  have hk0 : k = 0 := h1'.sheet (e ▸ h1)
  have hg : g = g' := by ext t; rw [hk t, hk0, Int.cast_zero, zero_mul, add_zero]
  exact Prod.ext hg (sig_mono.injective (cap_unique h3 h3'))

section Sphere
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem meas_sph_eq {Z : Type} [MeasurableSpace Z] {f g : Z → Sph} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {z | f z = g z} :=
  measurableSet_eq_fun hf hg

/-- The point `Q` is on the line after the time `v`, below the packing. -/
def Aft (y : (Ln × ℝ) × Sph) : Prop := ∃ v, y.1.2 ≤ v ∧ packed (y.1.1 v) = y.2

theorem meas_aft : Measurable Aft := by
  have hp : Continuous packed := OnePoint.continuous_coe.comp N29_5Fin.continuous_pk
  have h1 : IsClosed {z : ((Ln × ℝ) × Sph) × ℝ | z.1.1.2 ≤ z.2} := isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {z : ((Ln × ℝ) × Sph) × ℝ | packed (z.1.1.1 z.2) = z.1.2} := isClosed_eq (hp.comp (by fun_prop)) (by fun_prop)
  exact N29_8Plane.meas_ex (h1.inter h2)

end Sphere

theorem ana_rd (f : Ln) : Ana fun z : (Curve × ℝ) × (Ln × ℝ) => Rd f z.1 z.2 := by
  have m1 : Measurable fun z : (Curve × ℝ) × (Ln × ℝ) => z.1.1 := by fun_prop
  have m2 : Measurable fun z : (Curve × ℝ) × (Ln × ℝ) => z.1.2 := by fun_prop
  have m3 : Measurable fun z : (Curve × ℝ) × (Ln × ℝ) => z.2.1 := by fun_prop
  have m4 : Measurable fun z : (Curve × ℝ) × (Ln × ℝ) => z.2.2 := by fun_prop
  refine (ana_core.comp (f := fun z : (Curve × ℝ) × (Ln × ℝ) => (f, z.2.1)) (measurable_const.prodMk m3)).and
    (Ana.of_meas ((Measurable.forall fun q => ?_).and (measurableSet_setOfPred.1 (meas_cap m1 m2 (sig_continuous.measurable.comp m4)))))
  refine measurableSet_setOfPred.1 (meas_sph_eq ?_ (meas_runs.comp (m1.prodMk measurable_const)))
  exact OnePoint.continuous_coe.measurable.comp (Complex.measurable_exp.comp ((continuous_eval_const (q : ℝ)).measurable.comp m3))

/-- **The relation of a good curve**: it has a solution, which gives the tip and reads the flag. -/
theorem exists_rd {B A : Curve} (h : Good B A) (s : ℝ) : ∃ w, Rd (heldLift' B).pos (A, s) w ∧ w.1 w.2 = tip B A s ∧
    ∀ (l : Lens) (d : ℚ × ℚ × ℚ), Bef B l d A s ↔ Aft (w, l.chart ((trv B l A).through (bal d)).finish) := by
  have hC := core_of_ordered h.1
  have hL : Lined A := ⟨_, (cuts_of_ordered h.1).2, h.1.2.1⟩
  obtain ⟨κ, hκ, hg, hp, -⟩ := hL.kap
  obtain ⟨S, hS⟩ := exists_change hκ
  have hc := clk_spec h
  set c := clk B A with hcd
  have hC' : Core (heldLift' B).pos ((bl B A).pos ∘ S.trans c) := hC.time (OrderIso.refl ℝ) (S.trans c)
  let g : Ln := ⟨(bl B A).pos ∘ S.trans c, hC'.lg.cont⟩
  have hgv (v : ℝ) : g v = (bl B A).pos (c (S v)) := rfl
  have hrun (v : ℝ) : pt (Complex.exp (g v)) = A.run (sig' v) := by
    have h1 := hκ.run (S v)
    rw [hp, hS, hc] at h1
    exact h1.symm
  refine ⟨(g, S.symm s), ⟨hC', fun q => hrun q, ?_⟩, ?_, fun l d => ⟨?_, ?_⟩⟩
  · show Cap A s (sig' (S.symm s))
    rw [← hS, S.apply_symm_apply]
    exact cap_of hκ hg hp s
  · show g (S.symm s) = (bl B A).pos (c s)
    rw [hgv, S.apply_symm_apply]
  · rintro ⟨u, hu, he⟩
    refine ⟨S.symm (c.symm u), S.symm.monotone ((c.le_symm_apply).2 hu), ?_⟩
    show packed (g (S.symm (c.symm u))) = _
    rw [hgv, S.apply_symm_apply, c.apply_symm_apply]
    exact he
  · rintro ⟨v, hv, he⟩
    exact ⟨c (S v), c.monotone ((S.symm_apply_le).1 hv), he⟩

end IGBlueprint.Lib.N78_XoneMea
