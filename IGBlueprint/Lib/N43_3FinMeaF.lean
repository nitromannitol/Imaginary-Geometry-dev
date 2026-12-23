import IGBlueprint.Lib.N43_3FinMeaE
import IGBlueprint.Lib.N42_1FinMRoot

/-!
# Node 43.3: the word of measurable steps, and the steps of a measurable slit

`mea_stepWord`: the word of random steps is measurable when the values are jointly measurable and the breaks are listed by
measurable points. `mea_slitCum`: the cumulatives of a measurable slit are jointly measurable.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (measurable_sort)
open InteractingSLE.PiecewiseConstantBoundaryData (jumpSet leftLim rightLim)

variable {Ω : Type} [MeasurableSpace Ω]

section Steps

variable {B : Ω → Steps} (hv : ∀ ω, (B ω).valid) (hm : Measurable fun x : Ω × ℝ => (B x.1).value x.2)
include hv hm

theorem mea_right {x : Ω → ℝ} (hx : Measurable x) : Measurable fun ω => rightLim (B ω).value (x ω) := by
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) ω => (B ω).value (x ω + 1 / ((n : ℝ) + 1)))
    (fun n => hm.comp (measurable_id.prodMk (hx.add_const _))) (tendsto_pi_nhds.2 fun ω => ?_)
  have h1 := N5_2Fin.eventually_limR (hv ω) (x ω)
  have h2 : Tendsto (fun n : ℕ => x ω + 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (x ω)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (x ω)
    · show x ω < x ω + 1 / ((n : ℝ) + 1)
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  exact tendsto_const_nhds.congr' ((h2.eventually h1).mono fun n hn => hn.2.symm)

theorem mea_left {x : Ω → ℝ} (hx : Measurable x) : Measurable fun ω => leftLim (B ω).value (x ω) := by
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) ω => (B ω).value (x ω - 1 / ((n : ℝ) + 1)))
    (fun n => hm.comp (measurable_id.prodMk (hx.sub_const _))) (tendsto_pi_nhds.2 fun ω => ?_)
  have h1 := N5_2Fin.eventually_limL (hv ω) (x ω)
  have h2 : Tendsto (fun n : ℕ => x ω - 1 / ((n : ℝ) + 1)) atTop (𝓝[<] (x ω)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (x ω)
    · show x ω - 1 / ((n : ℝ) + 1) < x ω
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  exact tendsto_const_nhds.congr' ((h2.eventually h1).mono fun n hn => hn.2.symm)

/-- **The word of random steps is measurable.** -/
theorem mea_stepWord {p : ℕ → Ω → ℝ} {q : ℕ → Ω → Prop} (hp : ∀ j, Measurable (p j)) (hq : ∀ j, MeasurableSet {ω | q j ω})
    (h : ∀ ω y, y ∈ (B ω).changes ↔ ∃ j, q j ω ∧ p j ω = y) (k : ℝ) : Measurable fun ω => (B ω).word k 0 0 := by
  have hmark : Measurable (Function.uncurry fun ω y => N8_1Fin.jmark k (B ω).value 0 y) := by
    refine (measurable_snd.sub measurable_const).prodMk (Measurable.div_const ?_ _)
    exact (mea_right (B := fun x : Ω × ℝ => B x.1) (fun x => hv x.1) (hm.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)) measurable_snd).sub (mea_left (B := fun x : Ω × ℝ => B x.1) (fun x => hv x.1)
        (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) measurable_snd)
  have hjump : ∀ j, MeasurableSet {ω | q j ω ∧ leftLim (B ω).value (p j ω) ≠ rightLim (B ω).value (p j ω)} := fun j =>
    (hq j).inter (measurableSet_eq_fun (mea_left hv hm (hp j)) (mea_right hv hm (hp j))).compl
  have h1 : Measurable fun ω => ((B ω).word k 0 0).right := by
    simp only [N8_1Fin.word_right]
    refine N42_1Fin.measurable_cons (measurable_const.prodMk ((((mea_right hv hm measurable_const).add_const _).div_const
      _).sub_const _)) (N42_1Fin.measurable_map ?_ hmark)
    refine measurable_sort (p := p) (q := fun j ω => (q j ω ∧ leftLim (B ω).value (p j ω) ≠ rightLim (B ω).value (p j ω)) ∧
      0 < p j ω) hp (fun j => (hjump j).inter (measurableSet_lt measurable_const (hp j))) ?_
    intro ω y
    simp only [jumpSet, Finset.mem_filter, h]
    constructor
    · rintro ⟨⟨⟨j, h1, rfl⟩, h2⟩, h3⟩; exact ⟨j, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    · rintro ⟨j, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨⟨⟨j, h1, rfl⟩, h2⟩, h3⟩
  have h2 : Measurable fun ω => ((B ω).word k 0 0).left := by
    simp only [N8_1Fin.word_left]
    refine N42_1Fin.measurable_cons (measurable_const.prodMk ((((mea_left hv hm measurable_const).add_const _).neg.div_const
      _).sub_const _)) (N42_1Fin.measurable_reverse (N42_1Fin.measurable_map ?_ hmark))
    refine measurable_sort (p := p) (q := fun j ω => (q j ω ∧ leftLim (B ω).value (p j ω) ≠ rightLim (B ω).value (p j ω)) ∧
      p j ω < 0) hp (fun j => (hjump j).inter (measurableSet_lt (hp j) measurable_const)) ?_
    intro ω y
    simp only [jumpSet, Finset.mem_filter, h]
    constructor
    · rintro ⟨⟨⟨j, h1, rfl⟩, h2⟩, h3⟩; exact ⟨j, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    · rintro ⟨j, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨⟨⟨j, h1, rfl⟩, h2⟩, h3⟩
  exact N42_1Fin.measurable_word h2 h1

end Steps

section Slit

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem mea_translate : Measurable fun x : Sph × ℝ => translate (x.2 : ℂ) x.1 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun (p : Sph) (b : ℝ) => translate (b : ℂ) p)
    (fun _ => continuous_translate _) fun p => N42_1Fin.measurable_translate_pt p

variable {L : Ω → ArmSlit} (ho : Measurable fun ω => (L ω).opening) (hs : Measurable fun ω => (L ω).seed)
  (ht : Measurable fun ω => (L ω).other) (hf : Measurable fun x : Ω × Sph => (L x.1).f x.2)

include ho in
theorem mea_q : Measurable fun ω => (L ω).q := ho.inv.neg

include ho in
theorem mea_invM : Measurable fun x : Ω × Sph => (L x.1).invM x.2 := by
  have h1 : Measurable fun x : Ω × Sph => translate ((-(L x.1).q : ℝ) : ℂ) x.2 :=
    mea_translate.comp (measurable_snd.prodMk ((mea_q ho).neg.comp measurable_fst))
  have h2 : Measurable fun x : Ω × Sph => exchange (translate ((-(L x.1).q : ℝ) : ℂ) x.2) :=
    N6_3.iso_exchange.continuous.measurable.comp h1
  have h3 : Measurable fun x : Ω × Sph =>
      translate ((L x.1).opening : ℂ) (exchange (translate ((-(L x.1).q : ℝ) : ℂ) x.2)) :=
    mea_translate.comp (h2.prodMk (ho.comp measurable_fst))
  have e : (fun x : Ω × Sph => (L x.1).invM x.2) = fun x : Ω × Sph =>
      translate ((L x.1).opening : ℂ) (exchange (translate ((-(L x.1).q : ℝ) : ℂ) x.2)) := by
    funext x
    rw [Complex.ofReal_neg]
    rfl
  rw [e]
  exact h3

include ho hf in
theorem mea_realAt : Measurable fun x : Ω × ℝ => (L x.1).realAt x.2 := by
  have g1 : Measurable fun x : Ω × ℝ => ((x.1, realPt x.2) : Ω × Sph) :=
    measurable_fst.prodMk (continuous_realPt.measurable.comp measurable_snd)
  have h1 := (mea_invM ho).comp g1
  have g2 := (measurable_fst (α := Ω) (β := ℝ)).prodMk h1
  exact measurable_re.comp (hf.comp g2)

include ho hs ht hf in
theorem mea_slitCum (a : ArmInput) : Measurable fun x : Ω × ℝ => (L x.1).cum a x.2 := by
  have hr := mea_realAt ho hf
  have hq : Measurable fun x : Ω × ℝ => (L x.1).q := (mea_q ho).comp measurable_fst
  have h2 : Measurable fun x : Ω × ℝ => x.2 := measurable_snd
  have hM : ∀ {u : Ω → ℝ}, Measurable u → Measurable fun x : Ω × ℝ => (L x.1).M (u x.1) := fun hu =>
    hq.sub (((hu.sub ho).comp measurable_fst).inv)
  have hc : Measurable fun x : Ω × ℝ => a.w.cum (if (L x.1).q < x.2 then .left else .right) |(L x.1).realAt x.2| := by
    have e : (fun x : Ω × ℝ => a.w.cum (if (L x.1).q < x.2 then .left else .right) |(L x.1).realAt x.2|) =
        fun x : Ω × ℝ => if (L x.1).q < x.2 then a.w.cum .left |(L x.1).realAt x.2| else a.w.cum .right |(L x.1).realAt x.2| := by
      funext x; split_ifs <;> rfl
    rw [e]
    exact Measurable.ite (measurableSet_lt hq h2) ((mea_cum _ _).comp hr) ((mea_cum _ _).comp hr)
  unfold ArmSlit.cum
  refine Measurable.ite (measurableSet_lt h2 measurable_const) (by fun_prop) ?_
  refine Measurable.ite (measurableSet_lt h2 (hM hs)) measurable_const ?_
  refine Measurable.ite (measurableSet_lt h2 (hM ht)) measurable_const ?_
  exact Measurable.ite (measurableSet_lt h2 hq) (by fun_prop) (by fun_prop)

include ho hs ht hf in
theorem mea_slitValue (a : ArmInput) : Measurable fun x : Ω × ℝ => ((L x.1).steps a).value x.2 :=
  ((Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const measurable_const).mul
    (measurable_const.add (mea_slitCum ho hs ht hf a))).mul_const _

end Slit

end IGBlueprint.Lib.N43_3Fin
