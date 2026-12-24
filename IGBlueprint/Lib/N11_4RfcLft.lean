import IGBlueprint.Lib.N11_4RfcGat
import IGBlueprint.Lib.N11_1WidObs
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N42_1FinWMean

/-! # Node 11.4, `FacFull`: the observation of a Borel family

The lift of the argument of the derivative of a tall gate at a point of the slab is measurable in the parameter (`meas_lf`): it is the end value
of the only continuous function on the vertical segment which vanishes at the rail and is a value of the argument at a dense set of times. So the
observation is jointly measurable (`meas_obs`), and the laws of the gates before the curve are a kernel (`meas_initial`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical unitInterval

noncomputable section

namespace IGBlueprint.Lib.N11_4Rfc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_1Wid (tallC)
open IGBlueprint.Lib.Wid (Tall Hh Hh_pos)
open IGBlueprint.Lib.Wid.N11_1FinGeo (gp gp_rail rect_eq)
open IGBlueprint.Lib.Wid.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinRail (IsArg)
open IGBlueprint.Lib.N11_1FinCov (box)

theorem meas_isArg : MeasurableSet {q : ℝ × ℂ | IsArg q.1 q.2} := by
  refine (measurable_snd (measurableSet_singleton (0 : ℂ)).compl).inter (measurableSet_eq_fun measurable_snd ?_)
  fun_prop

/-- Two continuous arguments along a dense set of times which start together end together. -/
theorem arg_unique {u v : C(I, ℝ)} (h0 : u 0 = v 0) {D : I → ℂ} (hu : ∀ n, denseSeq I n ≠ 0 → IsArg (u (denseSeq I n)) (D (denseSeq I n)))
    (hv : ∀ n, denseSeq I n ≠ 0 → IsArg (v (denseSeq I n)) (D (denseSeq I n))) : u 1 = v 1 := by
  have key : ∀ s : I, ∃ m : ℤ, u s - v s = m * (2 * π) := by
    have e : ∀ s : I, Complex.exp ((u s - v s : ℝ) * Complex.I) = 1 := by
      have hc : IsClosed {s : I | Complex.exp ((u s - v s : ℝ) * Complex.I) = 1} := isClosed_eq (by fun_prop) continuous_const
      intro s
      have hr : range (denseSeq I) ⊆ {s : I | Complex.exp ((u s - v s : ℝ) * Complex.I) = 1} := ?_
      · exact closure_minimal hr hc ((denseRange_denseSeq I) s)
      rintro _ ⟨n, rfl⟩
      show Complex.exp ((u _ - v _ : ℝ) * Complex.I) = 1
      by_cases hn : denseSeq I n = 0
      · rw [hn, h0]; simp
      · have a1 := (hu n hn).2
        have a2 := (hv n hn).2
        have a3 : ((‖D (denseSeq I n)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hu n hn).1
        have a4 := mul_left_cancel₀ a3 (a1.symm.trans a2)
        push_cast
        rw [sub_mul, Complex.exp_sub, a4, div_self (Complex.exp_ne_zero _)]
    intro s
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 (e s)
    refine ⟨m, ?_⟩
    have h2 : ((u s - v s : ℝ) : ℂ) * Complex.I = ((m * (2 * π) : ℝ) : ℂ) * Complex.I := by rw [hm]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2
  choose m hm using key
  have hc : Continuous fun s : I => (u s - v s) / (2 * π) := by fun_prop
  have hi : ∀ s : I, (u s - v s) / (2 * π) = m s := fun s => by rw [hm s]; field_simp
  have hl : IsLocallyConstant m := by
    refine IsLocallyConstant.iff_continuous _ |>.2 ?_
    refine Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
    convert hc using 1
    funext s; exact (hi s).symm
  have h1 : m 1 = m 0 := hl.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)
  have h2 : m 0 = 0 := by
    have := hi 0
    rw [h0, sub_self, zero_div] at this
    exact_mod_cast this.symm
  have := hm 1
  rw [h1, h2] at this
  simp at this
  linarith

section
variable [Tall] {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {V : Set Z} {n N : ℕ} {C : Z → Comparison n} {k δ B : ℝ}
variable (hV : Ana V) (hH : Hh * min δ 1 = 1) (hδ : 0 < δ) (hC : ∀ z ∈ V, N11_1Wid.Comparison.valid' (C z) N B δ) (F : Fam V C)
include hV hH hδ hC F

/-- The vertical segment from the rail to a point. -/
def seg (ζ : ℂ) (s : I) : ℂ := ⟨ζ.re, s * ζ.im⟩

omit hV hH hδ hC F [MeasurableSpace Z] [StandardBorelSpace Z] in
theorem seg_box {ζ : ℂ} (hζ : ζ ∈ box N11_1FinRail.J 0 Hh) {s : I} (hs : s ≠ 0) : seg ζ s ∈ box N11_1FinRail.J 0 Hh := by
  have h1 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h => hs (Subtype.ext h.symm)
  refine ⟨hζ.1, mul_pos h1 hζ.2.1, lt_of_le_of_lt ?_ hζ.2.2⟩
  exact mul_le_of_le_one_left hζ.2.1.le s.2.2

/-- **The lift of the argument at a point is measurable.** -/
theorem meas_lf (t : Bool) (i : Fin n) {ζ : ℂ} (hζ : ζ ∈ box N11_1FinRail.J 0 Hh) : Measurable fun z : V => lf ((tallC (C z) δ).A t) i ζ := by
  let D : V → I → ℂ := fun z s => deriv (gp ((tallC (C z) δ).A t) i) (seg ζ s)
  have mD : ∀ s : I, s ≠ 0 → Measurable fun z => D z s := fun s hs =>
    meas_dgp hV hH hδ hC F t i (by rw [rect_eq]; exact seg_box hζ hs)
  let S : Set ((V × ℝ) × C(I, ℝ)) := {q | q.2 0 = 0 ∧ q.2 1 = q.1.2 ∧ ∀ m, denseSeq I m ≠ 0 → IsArg (q.2 (denseSeq I m)) (D q.1.1 (denseSeq I m))}
  have me : ∀ s : I, Measurable fun q : (V × ℝ) × C(I, ℝ) => q.2 s := fun s => (continuous_eval_const s).measurable.comp measurable_snd
  have mS : MeasurableSet S := by
    refine (measurableSet_eq_fun (me 0) measurable_const).inter ((measurableSet_eq_fun (me 1) (measurable_snd.comp measurable_fst)).inter ?_)
    have e : {q : (V × ℝ) × C(I, ℝ) | ∀ m, denseSeq I m ≠ 0 → IsArg (q.2 (denseSeq I m)) (D q.1.1 (denseSeq I m))} =
      ⋂ m, {q | denseSeq I m ≠ 0 → IsArg (q.2 (denseSeq I m)) (D q.1.1 (denseSeq I m))} := by ext; simp
    refine MeasurableSet.congr (MeasurableSet.iInter fun m => ?_) e.symm
    by_cases hm : denseSeq I m = 0
    · simp [hm]
    · simp only [ne_eq, hm, not_false_eq_true, true_imp_iff]
      exact ((me _).prodMk ((mD _ hm).comp (measurable_fst.comp measurable_fst))) meas_isArg
  refine meas_graph hV (R := {q : V × ℝ | ∃ u, (q, u) ∈ S}) mS.ana.proj fun z y => ?_
  have hL := lf_spec (tval hH hδ hC z t) i
  set a := lf ((tallC (C z) δ).A t) i
  have ex : ∃ u : C(I, ℝ), u 0 = 0 ∧ u 1 = a ζ ∧ ∀ s : I, s ≠ 0 → IsArg (u s) (D z s) := by
    have cs : Continuous (seg ζ) := by
      have e : seg ζ = fun s : I => (ζ.re : ℂ) + ((s * ζ.im : ℝ) : ℂ) * Complex.I := funext fun s => Complex.mk_eq_add_mul_I _ _
      rw [e]; fun_prop
    have s0 : seg ζ 0 = (ζ.re : ℂ) := by apply Complex.ext <;> simp [seg]
    refine ⟨⟨fun s => if s = 0 then 0 else a (seg ζ s), ?_⟩, ?_, ?_, ?_⟩
    · refine continuous_iff_continuousAt.2 fun s => ?_
      by_cases hs : s = 0
      · subst hs
        refine continuousAt_iff_punctured_nhds.2 ?_
        simp only [ite_true]
        refine ((hL.rail ζ.re hζ.1).comp (f := seg ζ) (x := 𝓝[≠] 0) ?_).congr' ?_
        · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · rw [← s0]; exact cs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with s hs using seg_box hζ hs
        · filter_upwards [self_mem_nhdsWithin] with s hs
          simp only [Function.comp_apply]
          rw [ite_eq_right (show ¬ s = 0 from hs)]
      · have h1 : ContinuousAt (fun s => a (seg ζ s)) s := by
          have ho : IsOpen (box N11_1FinRail.J 0 Hh) := N11_1FinCov.isOpen_box N11_1FinRail.isOpen_J 0 Hh
          exact ContinuousAt.comp (f := seg ζ) (g := a) (hL.cont.continuousAt (ho.mem_nhds (seg_box hζ hs))) cs.continuousAt
        refine h1.congr ?_
        filter_upwards [isOpen_ne.mem_nhds hs] with s hs using (ite_eq_right (show ¬ s = 0 from hs)).symm
    · simp
    · show (if (1 : I) = 0 then 0 else a (seg ζ 1)) = a ζ
      rw [ite_eq_right one_ne_zero]
      congr 1
      apply Complex.ext <;> simp [seg]
    · intro s hs
      show IsArg (if s = 0 then 0 else a (seg ζ s)) _
      rw [ite_eq_right (show ¬ s = 0 from hs)]
      exact hL.arg _ (seg_box hζ hs)
  obtain ⟨u, u0, u1, u2⟩ := ex
  constructor
  · rintro ⟨v, v0, v1, v2⟩
    have v1 : v 1 = y := v1
    rw [← v1, ← u1]
    exact arg_unique (D := D z) (v0.trans u0.symm) v2 fun m hm => u2 _ hm
  · rintro rfl
    exact ⟨u, u0, u1, fun m hm => u2 _ hm⟩

omit hV hH hδ hC F [MeasurableSpace Z] [StandardBorelSpace Z] in
theorem obs_pull (k : ℝ) (P : Wid.Partition n) (h : HField) (i : Fin n) :
    obs k P h i = pullAdd slab (gp P i) (fun ζ => -chi k * lf P i ζ) h := rfl

/-- **The observation of one gate is jointly measurable.** -/
theorem meas_obs1 (k : ℝ) (t : Bool) (i : Fin n) :
    Measurable fun p : HField × V => pullAdd slab (gp ((tallC (C p.2) δ).A t) i) (fun ζ => -chi k * lf ((tallC (C p.2) δ).A t) i ζ) p.1 :=
  N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := slab) (fun z : V => gp ((tallC (C z) δ).A t) i)
    (fun z ζ => -chi k * lf ((tallC (C z) δ).A t) i ζ) (fun z => gp_diff (tval hH hδ hC z t) i) (fun z => gp_inj (tval hH hδ hC z t) i)
    (fun z => gp_maps (tval hH hδ hC z t) i) (fun ζ hζ => meas_gp hV hH hδ hC F t i (by rw [rect_eq]; exact slab_box hζ))
    (fun z => continuousOn_const.mul (lf_cont (tval hH hδ hC z t) i)) fun ζ hζ => (meas_lf hV hH hδ hC F t i (slab_box hζ)).const_mul _

/-- **The observation is jointly measurable.** -/
theorem meas_obs (k : ℝ) (t : Bool) : Measurable fun p : V × HField => obs k ((tallC (C p.1) δ).A t) p.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  simp only [obs_pull]
  have h := (meas_obs1 hV hH hδ hC F k t i).comp (measurable_snd.prodMk measurable_fst : Measurable fun p : V × HField => (p.2, p.1))
  exact h

omit [Tall] hV hH hδ hC [StandardBorelSpace Z] in
theorem meas_word (t : Bool) : Measurable fun z : V => ((C z).A t).d.w := by
  obtain ⟨w, mw, hw⟩ := F.words
  convert (mw t).comp (measurable_subtype_coe (p := (· ∈ V))) using 1
  funext z; exact hw z z.2 t

/-- **The laws of the gates before the curve are a kernel.** -/
theorem meas_initial (k : ℝ) (t : Bool) : Measurable fun z : V => initial k ((tallC (C z) δ).A t) := by
  have := fun z : V => N7_1F.isProb_word k ((C z).A t).d.w
  exact meas_map (μ := fun z : V => ((C z).A t).d.w.field k) ((N42_1Fin.measurable_wfield k).comp (meas_word F t)) (meas_obs hV hH hδ hC F k t)

end

end IGBlueprint.Lib.N11_4Rfc
