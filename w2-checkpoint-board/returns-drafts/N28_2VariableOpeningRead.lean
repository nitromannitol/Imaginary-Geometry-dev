import IGBlueprint.Lib.N28_2OpeningExplicit
import IGBlueprint.Lib.N29_2BankWindow
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N21_2NormalizeRestart
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint PlaneTurn

/-- A record-dependent target can be used before conditioning.  All charts
have the same source cap, and the exact normalized logarithms are Borel
functions of the target and driver. -/
theorem measurable_variable_opening_evaluations {X : Type*} [MeasurableSpace X]
    (p : Seed) (w v : X→ℝ) (z : X→ℂ) (x : ℝ)
    (hw : Measurable w) (hz : Measurable z) (hzim : ∀ a,8<(z a).im) :
    (∀ u∈points (hCap (2*1)),Measurable fun a=>(before (w a) (v a) p.ρ (z a) 1 x).f u) ∧
    (∀ u∈points (hCap (2*1)),Measurable fun a=>(before (w a) (v a) p.ρ (z a) 1 x).correction p.q p.b u) := by
  let o := fun a => before (w a) (v a) p.ρ (z a) 1 x
  have hsub : points (hCap (2*1)) ⊆ ball (0:ℂ) (3*1) := by
    intro u hu
    exact mem_ball_zero_iff.2 ((mem_of_points_hCap hu).2.trans (by norm_num))
  have hzstar : Measurable (fun a => star (z a)) := Complex.continuous_conj.measurable.comp hz
  have hwc : Measurable (fun a => (w a:ℂ)) := Complex.continuous_ofReal.measurable.comp hw
  constructor
  · intro u hu
    simp only [o,f_apply]
    exact ((((Complex.continuous_exp.measurable.comp (hwc.mul_const _)).mul hzstar).div hz).mul
      (measurable_const.sub hz)).div (measurable_const.sub hzstar)
  · intro u hu
    let A := fun a => Complex.log (1-u/z a)
    let B := fun a => Complex.log (1-u/star (z a))
    have hA : Measurable A := Complex.measurable_log.comp (measurable_const.sub (measurable_const.div hz))
    have hB : Measurable B := Complex.measurable_log.comp (measurable_const.sub (measurable_const.div hzstar))
    let G := fun a => (w a:ℂ)*Complex.I+A a-B a
    let D := fun a => ((w a:ℂ)+(π:ℂ)/2)*Complex.I-2*B a
    have hG : Measurable G := ((hwc.mul_const _).add hA).sub hB
    have hD : Measurable D := ((hwc.add_const _).mul_const _).sub (hB.const_mul _)
    have he : (fun a => (o a).correction p.q p.b u) =
        fun a => (chi p.q+(2+p.ρ)/(2*Real.sqrt p.q))*(G a).im+p.b*(G a).re-chi p.q*(D a).im := by
      funext a
      obtain ⟨hg,hd⟩ := opening_logs_explicit (w a) (v a) p.ρ (z a) 1 x one_pos
        (by simpa using hzim a)
      have hstrength : (o a).a.strength p.q=chi p.q+(2+p.ρ)/(2*Real.sqrt p.q) := by
        unfold CircleWord.strength
        rw [total_reciprocal]
      rw [Opening.correction,hstrength,hg (hsub hu),hd (hsub hu)]
      simp [G,D,A,B,Complex.sub_im,Complex.add_im]
    rw [he]
    exact ((Complex.continuous_im.measurable.comp hG).const_mul _ |>.add
      ((Complex.continuous_re.measurable.comp hG).const_mul _)).sub
      ((Complex.continuous_im.measurable.comp hD).const_mul _)

/-- The actual chart and correction evaluations give the jointly
Borel pullback on the fixed cap. -/
theorem measurable_variable_opening {X : Type*} [MeasurableSpace X]
    (p : Seed) (w v : X→ℝ) (z : X→ℂ) (x : ℝ)
    (hw : Measurable w) (hz : Measurable z) (hzim : ∀ a,8<(z a).im) :
    Measurable (fun y : Fld punctured × X=>
      let o := before (w y.2) (v y.2) p.ρ (z y.2) 1 x
      pullAdd (hCap (2*1)) o.f (o.correction p.q p.b) y.1) := by
  let o := fun a=>before (w a) (v a) p.ρ (z a) 1 x
  have hgeom (a : X) := opening_chart (w a) (v a) p.ρ (z a) 1 x one_pos (by simpa using hzim a)
  have hsub : points (hCap (2*1)) ⊆ ball (0:ℂ) (3*1) := fun u hu=>
    mem_ball_zero_iff.2 ((mem_of_points_hCap hu).2.trans (by norm_num))
  obtain ⟨hf,hb⟩ := measurable_variable_opening_evaluations p w v z x hw hz hzim
  exact N29_2.measurable_pullAdd_chartFamily (fun a=>(o a).f) (fun a=>(o a).correction p.q p.b)
    (fun a=>(hgeom a).1) (fun a=>(hgeom a).2.1) (fun a=>(hgeom a).2.2) hf
    (fun a=>(continuousOn_correction (w a) (v a) p.ρ (z a) 1 x one_pos (by simpa using hzim a) p.q p.b).mono hsub) hb

/-- For a valid unforced cap whose annulus has no force mark, a single
fixed bank-read sequence selects the actual anchored representative.
The limiting real subtraction is Borel on all fields, including where
the actual graph's unique-anchor predicate is absent. -/
theorem measurable_variable_anchor {X : Type*} [MeasurableSpace X]
    (p : Seed) (w v : X→ℝ) (z : X→ℂ) (x : ℝ)
    (hw : Measurable w) (hz : Measurable z) (hzim : ∀ a,8<(z a).im) :
    ∃ K : Fld punctured × X→Fld (hCap (2*1)),Measurable K ∧
      ∃ E : Set (Fld punctured×X),MeasurableSet E ∧ ∀ (h : ModField punctured p.r) a,
        let o := before (w a) (v a) p.ρ (z a) 1 x
        o.valid → o.unforced → o.interval=N29_2.unmarkedAnchorInterval 1 x →
        ((∃! k,reduceField p.r k=o.quotient p h ∧ o.reads p.q k) → (h.rep,a)∈E) ∧
        ((h.rep,a)∈E → K (h.rep,a)=o.anchored p h) := by
  let o := fun a => before (w a) (v a) p.ρ (z a) 1 x
  let g := fun y : Fld punctured × X=>
    pullAdd (hCap (2*1)) (o y.2).f ((o y.2).correction p.q p.b) y.1
  have hg : Measurable g := measurable_variable_opening p w v z x hw hz hzim
  let T := fun n => bankTest (hCap (2*1)) (bumpIn (N29_2.unmarkedAnchorInterval 1 x)) n
  let m := fun y => limUnder atTop fun n : ℕ=>g y (T n)
  have hm : Measurable m := (StronglyMeasurable.limUnder fun n =>
    ((LQGMetric.measurable_distOn_apply (T n)).comp hg).stronglyMeasurable).measurable
  let b := if x<0 then -lam p.q else lam p.q
  let K := fun y => shift (g y) (b-m y)
  have hK : Measurable K := N21_2.measurable_shift_eval.comp ((measurable_const.sub hm).prodMk hg)
  let E := {y : Fld punctured×X | ∃ j : ℤ,Tendsto (fun n : ℕ=>g y (T n)) atTop (𝓝 (b-(j:ℝ)*p.r))}
  have hE : MeasurableSet E := by
    have he : E=⋃ j : ℤ,{y | Tendsto (fun n : ℕ=>g y (T n)) atTop (𝓝 (b-(j:ℝ)*p.r))} := by
      ext y;simp [E]
    rw [he]
    exact MeasurableSet.iUnion fun j=>measurableSet_tendsto_fun (l:=atTop)
      (fun n=>(LQGMetric.measurable_distOn_apply (T n)).comp hg) measurable_const
  refine ⟨K,hK,E,hE,fun h a hv hu hi=>?_⟩
  have hmass : ∀ᶠ n in atTop,mass (T n)=1 := by
    have ha := BankTest.eventually_mass_bankTest hv
    rw [hi] at ha
    exact ha
  constructor
  · intro hex
    let k := (o a).anchored p h
    have hk : reduceField p.r k=(o a).quotient p h ∧ (o a).reads p.q k :=
      Classical.epsilon_spec hex.exists
    have hr : reduceField p.r (g (h.rep,a))=reduceField p.r k := hk.1.symm
    obtain ⟨j,hj⟩ := N21_2.reduce_eq_iff_window.mp hr
    have hread : Tendsto (fun n => k (T n)) atTop (𝓝 b) := by
      have h := hk.2
      unfold Opening.reads at h
      rw [hi,N29_2.heights_at_unforced hu] at h
      exact h
    have hlim : Tendsto (fun n => g (h.rep,a) (T n)) atTop (𝓝 (b-(j:ℝ)*p.r)) := by
      refine (hread.sub_const ((j:ℝ)*p.r)).congr' ?_
      filter_upwards [hmass] with n hn
      rw [hj,N21_2.shift_apply_window,hn,mul_one,add_sub_cancel_right]
    exact ⟨j,hlim⟩
  · rintro ⟨j,hlim⟩
    have he : m (h.rep,a)=b-(j:ℝ)*p.r := hlim.limUnder_eq
    have hKj : K (h.rep,a)=shift (g (h.rep,a)) ((j:ℝ)*p.r) := by
      change shift (g (h.rep,a)) (b-m (h.rep,a))=_
      rw [he,sub_sub_cancel]
    have hkred : reduceField p.r (K (h.rep,a))=(o a).quotient p h := by
      rw [hKj]
      exact (Quot.sound (show fieldCongr p.r (g (h.rep,a)) (shift (g (h.rep,a)) ((j:ℝ)*p.r)) from ⟨j,rfl⟩)).symm
    have hkread : (o a).reads p.q (K (h.rep,a)) := by
      unfold Opening.reads
      rw [hi,N29_2.heights_at_unforced hu]
      change Tendsto (fun n =>K (h.rep,a) (T n)) atTop (𝓝 b)
      have h := hlim.add_const ((j:ℝ)*p.r)
      rw [sub_add_cancel] at h
      refine h.congr' ?_
      filter_upwards [hmass] with n hn
      rw [hKj,N21_2.shift_apply_window,hn,mul_one]
    have hanchor : reduceField p.r ((o a).anchored p h)=(o a).quotient p h ∧
        (o a).reads p.q ((o a).anchored p h) := Classical.epsilon_spec ⟨K (h.rep,a),hkred,hkread⟩
    obtain ⟨i,hi'⟩ := N21_2.reduce_eq_iff_window.mp (hkred.trans hanchor.1.symm)
    have hshift : (o a).reads p.q (shift (K (h.rep,a)) ((i:ℝ)*p.r)) := hi'.symm ▸ hanchor.2
    have hzero := BankTest.reads_shift hv hkread hshift
    rw [hi',hzero,N21_2.shift_zero_window]

end IGBlueprint.Lib.N28_2
