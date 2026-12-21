import IGBlueprint.Lib.N28_2RecordWordReady
import IGBlueprint.Lib.N28_2VariableOpeningCut

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint PlaneTurn

/-- Every fixed optical target determines a countable sequence of
measurable force rationalizations converging to that target. The
unit radius and unforced anchor are fixed, and the pole and its
angular pivot are unchanged on every sample. -/
theorem rational_record_labels {X : Type*} [MeasurableSpace X]
    (p : Seed) (hp : p.good) (w v : X→ℝ) (hw : Measurable w) (hv : Measurable v)
    (z : ℂ) (hz : 8<z.im) (x : ℝ) (hx : |x|∈Ioo (3*(1:ℝ)/2) (2*1)) :
    ∃ c : ℕ→X→ℝ, (∀ n,Measurable (c n)) ∧ ∃ q : ℕ→X→ℚ,(∀ n,Measurable (q n)) ∧
      ∃ D : ℕ→Set X,(∀ n,MeasurableSet (D n)) ∧
        (∀ a,Tendsto (fun n=>c n a) atTop (𝓝 1)) ∧
        (∀ n a,0<c n a ∧ 8<((c n a:ℂ)*z).im) ∧
        (∀ n a,c n a*(before (w a) (v a) p.ρ z 1 x).location (0:Fin 1)=(q n a:ℝ)) ∧
        (∀ n a,a∈D n → (CircleWord.reciprocal (w a) (v a) p.ρ).legal →
          let O := before (w a) (v a) p.ρ ((c n a:ℂ)*z) 1 x
          O.valid ∧ O.unforced ∧ O.interval=N29_2.unmarkedAnchorInterval 1 x ∧
            O.word=Word.one (if x<0 then .right else .left) (q n a:ℝ) p.ρ ∧ O.word.ready) ∧
        ∀ a,let o := before (w a) (v a) p.ρ z 1 x
          o.valid → o.unforced → |o.location (0:Fin 1)|∉Icc (3*(1:ℝ)/2) (2*1) →
          ∀ᶠ n in atTop,a∈D n := by
  let o := fun a=>before (w a) (v a) p.ρ z 1 x
  let s := fun a=>(o a).location (0:Fin 1)
  let θ := (before 0 0 p.ρ z 1 x).pivot
  let g := fun a=>(o a).a.gap (0:Fin 1)
  have hpole : Measurable (fun a=>(o a).poleImage) :=
    ((N21_2.continuous_cis.measurable.comp hw).mul_const _).div_const _
  have hcis := N21_2.continuous_cis.measurable.comp hv
  have hs : Measurable s := by
    change Measurable (fun a=>((cis (v a)*star z-(o a).poleImage*z)/(cis (v a)-(o a).poleImage)).re)
    exact Complex.continuous_re.measurable.comp (((hcis.mul_const _).sub (hpole.mul_const _)).div (hcis.sub hpole))
  have hg : Measurable g := (hv.add_const _).sub hw
  have hz0 : z≠0 := by intro he;rw [he,Complex.zero_im] at hz;norm_num at hz
  have hzpos : 0<z.im := by linarith
  let ε := fun n : ℕ=>min (1/((n:ℝ)+1)) ((z.im-8)/(2*z.im))
  have hε (n : ℕ) : 0<ε n := lt_min (by positivity) (div_pos (sub_pos.2 hz) (by positivity))
  choose c hc q hq hspec using fun n : ℕ=>measurable_rational_scale s (fun _=>ε n) hs measurable_const (fun _=>hε n)
  let D := fun n => {a | cis (v a)≠(o a).poleImage ∧ |c n a*s a|∉Ioo (3*(1:ℝ)/2) (2*1) ∧
    (g a<θ → x<0) ∧ (θ<g a → 0<x)}
  have himp (u : X→Prop) (v : Prop) (h : MeasurableSet {a | u a}) : MeasurableSet {a | u a → v} := by
    rw [show {a | u a→v}={a | u a}ᶜ∪{a : X | v} by ext a;simp [imp_iff_not_or]]
    exact h.compl.union (MeasurableSet.const _)
  have hD (n : ℕ) : MeasurableSet (D n) := (measurableSet_eq_fun hcis hpole).compl.inter
    ((((hc n).mul hs).abs (isOpen_Ioo.measurableSet : MeasurableSet (Ioo (3*(1:ℝ)/2) (2*1)))).compl.inter
      ((himp _ _ (measurableSet_lt hg measurable_const)).inter (himp _ _ (measurableSet_lt measurable_const hg))))
  have hcLim (a : X) : Tendsto (fun n=>c n a) atTop (𝓝 1) := by
    apply Metric.tendsto_atTop.2
    intro δ hδ
    obtain ⟨N,hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N,fun n hn=>?_⟩
    rw [Real.dist_eq]
    exact ((hspec n a).2.1.trans_le (min_le_left _ _)).trans_le
      ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le)
  have hZ (n : ℕ) (a : X) : 0<c n a ∧ 8<((c n a:ℂ)*z).im := by
    have h := (hspec n a).2.1.trans_le (min_le_right _ _)
    have hlo := (abs_lt.1 h).1
    have h' := (lt_div_iff₀ (show 0<2*z.im by positivity)).1 (show 1-c n a<(z.im-8)/(2*z.im) by linarith)
    rw [Complex.mul_im];simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact ⟨(hspec n a).1,by nlinarith⟩
  refine ⟨c,hc,q,hq,D,hD,hcLim,hZ,fun n a=>(hspec n a).2.2,?_,?_⟩
  · intro n a ha hlegal
    let O := before (w a) (v a) p.ρ ((c n a:ℂ)*z) 1 x
    obtain ⟨hP,hPv,hloc,_⟩ := opening_scale_mark (o a) (hZ n a).1 hz0
    have hPv0 : (o a).pivot=θ := N29_2.pivot_fixed_target _ _ _ _ _ _
    have hReady : N29_2.openingReady (w a) (v a) p.ρ ((c n a:ℂ)*z) 1 x := by
      change cis (v a)≠O.poleImage ∧ |O.location (0:Fin 1)|∉Ioo _ _ ∧
        (g a<O.pivot→x<0)∧(O.pivot<g a→0<x)
      rw [show O.poleImage=(o a).poleImage from hP,show O.pivot=(o a).pivot from hPv,hPv0,
        show O.location (0:Fin 1)=c n a*s a from hloc 0]
      exact ha
    obtain ⟨hvalid,hunforced,hI⟩ := N29_2.openingReady_spec hlegal one_pos
      (by simpa using (hZ n a).2) hx hReady
    obtain ⟨e,he⟩ := reciprocal_word_one (by linarith [(hZ n a).2] : 0<((c n a:ℂ)*z).im) hReady.1
    have hgapNe : g a≠O.pivot := by
      intro heq
      apply hReady.1
      rw [←(N29_1.opening_pivot_spec (w a) (v a) p.ρ ((c n a:ℂ)*z) 1 x
        (by linarith [(hZ n a).2])).2,←heq]
      change cis (v a)=cis (w a+(v a+2*π*((1:ℤ):ℝ)-w a))
      rw [show w a+(v a+2*π*((1:ℤ):ℝ)-w a)=v a+2*π by push_cast;ring]
      simpa using (PlaneTurn.cis_sub_two_pi (v a+2*π)).symm
    have hsite : O.location (0:Fin 1)=(q n a:ℝ) := (hloc 0).trans (hspec n a).2.2
    have hWord : O.word=Word.one (if x<0 then .right else .left) (q n a:ℝ) p.ρ := by
      let i : O.a.Idx := (0:Fin 1)
      have hI : List.ofFn (fun j : O.a.Idx=>j)=[i] := by change List.ofFn (fun j : Fin 1=>j)=[0];simp [List.ofFn_succ]
      unfold Opening.word
      rw [hI,List.reverse_singleton]
      rcases lt_or_gt_of_ne hgapNe with h|h
      · have hx' := (hunforced i).1 h
        simp [i,h,not_lt_of_ge h.le,hx',hsite,Word.one,Side.select]
      · have hx' := (hunforced i).2 h
        simp [i,h,not_lt_of_ge h.le,not_lt_of_ge hx'.le,hsite,Word.one,Side.select]
    have hgap : v a+fullTurn-w a∈Icc 0 fullTurn := by
      have h := hlegal.1.2 (0:Fin 1)
      simpa [CircleWord.gap,CircleWord.v,CircleWord.offset,CircleWord.turns,CircleWord.reciprocal,fullTurn] using h
    obtain ⟨hpos,hneg⟩ := opening_location_side (by linarith [(hZ n a).2]) hgap hReady.1
    have hsigned : (if x<0 then Side.right else Side.left).select ((q n a:ℝ)≤0) (0≤(q n a:ℝ)) := by
      rcases lt_or_gt_of_ne hgapNe with h|h
      · rw [if_pos ((hunforced (0:Fin 1)).1 h)]
        change 0≤(q n a:ℝ)
        rw [←hsite]
        exact hpos h
      · rw [if_neg (not_lt_of_ge ((hunforced (0:Fin 1)).2 h).le)]
        change (q n a:ℝ)≤0
        rw [←hsite]
        exact hneg h
    have hready : O.word.ready := by rw [hWord];exact ready_one_signed _ hp.2 hsigned
    exact ⟨hvalid,hunforced,hI,hWord,hready⟩
  · intro a hvalid hunforced hroom
    have hroom' : ∀ᶠ n in atTop,|c n a*s a|∉Icc (3*(1:ℝ)/2) (2*1) :=
      ((continuous_abs.tendsto (1*s a)).comp ((hcLim a).mul_const (s a))).eventually
        (isClosed_Icc.isOpen_compl.mem_nhds (by simpa using hroom))
    filter_upwards [hroom'] with n hn
    refine ⟨hvalid.2.2.2.1 0,fun h=>hn (Ioo_subset_Icc_self h),?_,?_⟩
    · rw [←N29_2.pivot_fixed_target (w a) (v a) p.ρ z 1 x]
      exact (hunforced (0:Fin 1)).1
    · rw [←N29_2.pivot_fixed_target (w a) (v a) p.ρ z 1 x]
      exact (hunforced (0:Fin 1)).2

end IGBlueprint.Lib.N28_2
