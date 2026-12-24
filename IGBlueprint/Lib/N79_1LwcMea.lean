import IGBlueprint.Lib.N79_1LwcPoi
import IGBlueprint.Lib.N42_1ListCode

/-!
# Node 79.1, `LawCode`: the Poisson integral depends measurably on the data

The heights of the two edges of a cut are Borel in the cut and the height, so is their Poisson integral in the cut and the point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Lwc

open IGBlueprint IGBlueprint.Lib.N79_2

variable {X : Type*} [MeasurableSpace X]

/-- The Poisson kernel as a function of a triple. -/
theorem measurable_P3 : Measurable fun q : ℝ × ℝ × ℝ => P q.1 q.2.1 q.2.2 := by
  unfold P
  fun_prop

theorem measurable_V {m : X → ℝ} {g : X → ℝ → ℝ} (hm : Measurable m) (hg : Measurable fun q : X × ℝ => g q.1 q.2) :
    Measurable fun q : X × ℂ => V (m q.1) (g q.1) q.2 := by
  have h0 : Measurable fun q : (X × ℂ) × ℝ => (m q.1.1, q.1.2.re, q.1.2.im - q.2) :=
    (hm.comp (measurable_fst.comp measurable_fst)).prodMk
      ((Complex.measurable_re.comp (measurable_snd.comp measurable_fst)).prodMk
        ((Complex.measurable_im.comp (measurable_snd.comp measurable_fst)).sub measurable_snd))
  have h2 : Measurable fun q : (X × ℂ) × ℝ => g q.1.1 q.2 :=
    hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h1 := (measurable_P3.comp h0).mul h2
  have h3 := (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  exact h3

theorem measurable_cyl {m : X → ℝ} {gL gR : X → ℝ → ℝ} (hm : Measurable m) (hL : Measurable fun q : X × ℝ => gL q.1 q.2)
    (hR : Measurable fun q : X × ℝ => gR q.1 q.2) : Measurable fun q : X × ℂ => cyl (m q.1) (gL q.1) (gR q.1) q.2 := by
  have h1 := measurable_V hm hL
  have h0 : Measurable fun q : X × ℝ => gR q.1 (-q.2) := hR.comp (measurable_fst.prodMk measurable_snd.neg)
  have h2 := measurable_V (g := fun x s => gR x (-s)) hm h0
  have h3 : Measurable fun q : X × ℂ => (q.1, (m q.1 : ℂ) - q.2) :=
    measurable_fst.prodMk ((Complex.measurable_ofReal.comp (hm.comp measurable_fst)).sub measurable_snd)
  have h4 := h2.comp h3
  have h5 := h1.add h4
  exact h5

theorem measurable_leftData_comp {d f : X → ℝ} (r a b₁ b₂ : ℝ) (hd : Measurable d) (hf : Measurable f) :
    Measurable fun q : X × ℝ => leftData r (d q.1) (f q.1) a b₁ b₂ q.2 := by
  have hn : Measurable fun q : X × ℝ => ((⌊(q.2 - d q.1) / (2 * π)⌋ : ℤ) : ℝ) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
      ((measurable_snd.sub (hd.comp measurable_fst)).div_const _).floor
  unfold leftData
  refine Measurable.sub (measurable_const.add (Measurable.ite ?_ measurable_const measurable_const)) (hn.mul_const _)
  exact measurableSet_lt (measurable_snd.sub (hn.const_mul _)) (hf.comp measurable_fst)

theorem measurable_rightData_comp {b : X → ℝ → ℝ} (r : ℝ) (hb : Measurable fun q : X × ℝ => b q.1 q.2) :
    Measurable fun q : X × ℝ => rightData r (b q.1) q.2 := by
  have hn : Measurable fun q : X × ℝ => ((⌊q.2 / (2 * π)⌋ : ℤ) : ℝ) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (measurable_snd.div_const _).floor
  exact (hb.comp (measurable_fst.prodMk (measurable_snd.sub (hn.const_mul _)))).sub (hn.mul_const _)

theorem sum_getD (g : ℝ × ℝ → ℝ) (l : List (ℝ × ℝ)) :
    (l.map g).sum = ∑ i ∈ Finset.range l.length, g (l.getD i 0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih, add_comm]
    simp

/-- The value of a step function depends measurably on the list of its jumps and the place. -/
theorem measurable_jumps : Measurable fun q : List (ℝ × ℝ) × ℝ => (jumpSteps q.1).value q.2 := by
  let G : ℕ × (List (ℝ × ℝ) × ℝ) → ℝ := fun p =>
    ∑ i ∈ Finset.range p.1, if (p.2.1.getD i 0).1 ≤ p.2.2 then (p.2.1.getD i 0).2 else 0
  have hG : Measurable G := by
    refine measurable_from_prod_countable_right fun n => ?_
    show Measurable fun q : List (ℝ × ℝ) × ℝ => ∑ i ∈ Finset.range n, if (q.1.getD i 0).1 ≤ q.2 then (q.1.getD i 0).2 else 0
    refine Finset.measurable_sum _ fun i _ => ?_
    have h1 : Measurable fun q : List (ℝ × ℝ) × ℝ => q.1.getD i 0 := (N42_1ListCode.measurable_getD 0 i).comp measurable_fst
    exact Measurable.ite (measurableSet_le h1.fst measurable_snd) h1.snd measurable_const
  have h2 : (fun q : List (ℝ × ℝ) × ℝ => (jumpSteps q.1).value q.2) = fun q => G (q.1.length, q) := by
    funext q
    exact sum_getD (fun m => if m.1 ≤ q.2 then m.2 else 0) q.1
  rw [h2]
  exact hG.comp ((N42_1ListCode.measurable_length.comp measurable_fst).prodMk measurable_id)

theorem measurable_readSteps {l : X → List (ℝ × ℝ)} {θ : X × ℝ → ℝ} (hl : Measurable l) (hθ : Measurable θ) :
    Measurable fun q : X × ℝ => (readSteps (jumpSteps (l q.1)) (fun y => θ (q.1, y)) (2 * π)).value q.2 := by
  refine Measurable.ite (measurable_snd measurableSet_Ioo) ?_ measurable_const
  exact measurable_jumps.comp ((hl.comp measurable_fst).prodMk hθ)

end IGBlueprint.Lib.N79_1Lwc
