import IGBlueprint.Lib.N28_2ClosedClockRead
import IGBlueprint.Lib.N28_2VariableOpeningRead
import IGBlueprint.Lib.N17_2Chart
import InteractingSLE.Spec.Sec2.AssemblyCode

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint PlaneTurn
open InteractingSLE.Sec2.Assembly (dyad flr measurable_flr tendsto_dyad_flr)

/-- The actual radial tip at a variable finite capacity is a Borel read
on continuous, generated, infinite-lifetime paths. -/
theorem exists_variable_tip_read :
    ∃ F : Radial×ℝ≥0→ℂ,Measurable F ∧ ∀ r t,r.valid → r.life=⊤ → Continuous r.W → F (r,t)=r.tip t := by
  let f (n : ℕ) (y : Radial×ℝ≥0) := N20_1T.tipM (dyad n (flr n y.2)) y.1.W
  have hf (n : ℕ) : Measurable (f n) := by
    let B := fun y : ℕ×Radial => N20_1T.tipM (dyad n y.1) y.2.W
    have hB : Measurable B := measurable_from_prod_countable_left fun i =>
      (N20_1T.measurable_tipM (dyad n i)).comp N20_1T.measurable_W
    exact hB.comp (((measurable_flr n).comp measurable_snd).prodMk measurable_fst)
  refine ⟨fun y=>limUnder atTop (fun n=>f n y),
    (StronglyMeasurable.limUnder fun n=>(hf n).stronglyMeasurable).measurable,fun r t hv hl hw=>?_⟩
  have hc : Continuous r.tip := continuousOn_univ.1 (hv.1.mono fun u _=>hl.symm ▸ ENNReal.coe_lt_top)
  have h (n : ℕ) : f n (r,t)=r.tip (dyad n (flr n t)) :=
    N20_1T.tipM_eq hw (hv.2 _ (hl.symm ▸ ENNReal.coe_lt_top))
  exact (((hc.tendsto t).comp (tendsto_dyad_flr t)).congr' (Eventually.of_forall fun n=>(h n).symm)).limUnder_eq

/-- Borel opening coordinate read for varying targets. The formula is
rational, and the selected pole is avoided on the valid path. -/
theorem measurable_variable_opening_inv {X : Type*} [MeasurableSpace X]
    (p : Seed) (w v : X→ℝ) (z : X→ℂ) (x : ℝ)
    (hw : Measurable w) (hz : Measurable z) :
    Measurable (fun y : X×ℂ => (before (w y.1) (v y.1) p.ρ (z y.1) 1 x).inv y.2) := by
  have hW : Measurable (fun y : X×ℂ => (w y.1:ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hw.comp measurable_fst)
  have hZ : Measurable (fun y : X×ℂ => z y.1) := hz.comp measurable_fst
  have hS : Measurable (fun y : X×ℂ => star (z y.1)) := Complex.continuous_conj.measurable.comp hZ
  let P := fun y : X×ℂ => Complex.exp ((w y.1:ℂ)*Complex.I)*star (z y.1)/z y.1
  have hP : Measurable P := ((Complex.continuous_exp.measurable.comp (hW.mul_const _)).mul hS).div hZ
  change Measurable (fun y : X×ℂ => (y.2*star (z y.1)-P y*z y.1)/(y.2-P y))
  exact ((measurable_snd.mul hS).sub (hP.mul hZ)).div (measurable_snd.sub hP)

/-- Clear the rational denominator before testing the first unit cap exit.
The first closed threshold occurs while the denominator is nonzero,
even for a path that may subsequently visit the original pole. -/
theorem closed_fraction_clock {A B : ℝ≥0→ℂ} (hA : Continuous A) (hB : Continuous B)
    (h0 : ‖A 0‖<‖B 0‖) (hp : ∀ t,B t=0 → A t≠0)
    (hn : {t | 1≤1+‖A t‖-‖B t‖}.Nonempty) :
    let f := fun t=>1+‖A t‖-‖B t‖
    let T := sInf {t | 1≤f t}
    T=sInf {t | 1≤‖A t/B t‖} ∧ (∀ t≤T,B t≠0) ∧ {t | 1≤‖A t/B t‖}.Nonempty := by
  intro f T
  let S := {t : ℝ≥0 | 1≤f t}
  let U := {t : ℝ≥0 | 1≤‖A t/B t‖}
  have hf : Continuous f := (continuous_const.add hA.norm).sub hB.norm
  have hS : IsClosed S := isClosed_Ici.preimage hf
  have hSb : BddBelow S := ⟨0,fun _ _=>zero_le _⟩
  have hUb : BddBelow U := ⟨0,fun _ _=>zero_le _⟩
  have hUS : U⊆S := by
    intro t ht
    by_cases hb : B t=0
    · simp [U,hb] at ht
    · change 1≤‖A t/B t‖ at ht
      rw [norm_div,le_div_iff₀ (norm_pos_iff.2 hb),one_mul] at ht
      change 1≤1+‖A t‖-‖B t‖
      linarith
  have hSn : S.Nonempty := hn
  have hT : T∈S := hS.csInf_mem hSn hSb
  have hTval : f T=1 := by
    have hge : 1≤f T := hT
    apply le_antisymm _ hge
    by_contra! hgt
    have hstart : f 0<1 := by dsimp [f];linarith
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc (zero_le T) hf.continuousOn
      (show (1:ℝ)∈Icc (f 0) (f T) from ⟨hstart.le,hgt.le⟩)
    have huS : u∈S := he.ge
    have hTu : T≤u := csInf_le hSb huS
    have huT := le_antisymm hu.2 hTu
    rw [huT] at he
    exact hgt.ne' he
  have hno (t : ℝ≥0) (ht : t≤T) : B t≠0 := by
    intro hb
    have ha : 0<‖A t‖ := norm_pos_iff.2 (hp t hb)
    have ht1 : 1<f t := by change 1<1+‖A t‖-‖B t‖;rw [hb,norm_zero];linarith
    have htS : t∈S := ht1.le
    have he := le_antisymm ht (csInf_le hSb htS)
    rw [he,hTval] at ht1
    exact (lt_irrefl _ ht1)
  have hTU : T∈U := by
    have h := hTval
    change 1+‖A T‖-‖B T‖=1 at h
    change 1≤‖A T/B T‖
    rw [norm_div,le_div_iff₀ (norm_pos_iff.2 (hno T le_rfl)),one_mul]
    linarith
  exact ⟨le_antisymm (le_csInf ⟨T,hTU⟩ fun t ht=>csInf_le hSb (hUS ht)) (csInf_le hUb hTU),hno,⟨T,hTU⟩⟩

/-- A variable opening's exact stopped curve and cap clock can be read
jointly. Only the finite actual hit and the normalized starting point are needed in addition to ordinary radial regularity. -/
theorem exists_measurable_variable_cut {X : Type*} [MeasurableSpace X]
    (p : Seed) (w v : X→ℝ) (z : X→ℂ) (x : ℝ)
    (hw : Measurable w) (hz : Measurable z) (hzim : ∀ a,8<(z a).im) :
    ∃ T : X×Radial→ℝ≥0,Measurable T ∧ ∃ C : X×Radial→Curve,Measurable C ∧
      ∃ E : Set (X×Radial),MeasurableSet E ∧ ∀ a r, let o := before (w a) (v a) p.ρ (z a) 1 x
        r.valid → r.life=⊤ → Continuous r.W → r.tip 0=cis (w a) →
        ({t | 1≤‖o.inv (r.tip t)‖}.Nonempty ↔ (a,r)∈E) ∧
        ((a,r)∈E → T (a,r)=o.time r ∧ C (a,r)=o.cut r) := by
  let o := fun a => before (w a) (v a) p.ρ (z a) 1 x
  have hI := measurable_variable_opening_inv p w v z x hw hz
  obtain ⟨F,hF,hFe⟩ := exists_variable_tip_read
  let P := fun a => (o a).poleImage
  have hZs : Measurable (fun a=>star (z a)) := Complex.continuous_conj.measurable.comp hz
  have hP : Measurable P := (((Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp hw).mul_const _)).mul hZs).div hz)
  let cost := fun a u => 1+‖u*star (z a)-P a*z a‖-‖u-P a‖
  have hcost : Measurable (fun y : X×ℂ=>cost y.1 y.2) :=
    (measurable_const.add (((measurable_snd.mul (hZs.comp measurable_fst)).sub
      ((hP.comp measurable_fst).mul (hz.comp measurable_fst))).norm)).sub
      ((measurable_snd.sub (hP.comp measurable_fst)).norm)
  let f := fun y : X×Radial=>fun t : ℝ≥0=>cost y.1 (y.2.tip t)
  let B := fun d : ℚ≥0=>fun y : X×Radial=>cost y.1 (F (y.2,d))
  have hB (d : ℚ≥0) : Measurable (B d) := hcost.comp (measurable_fst.prodMk
    (hF.comp (measurable_snd.prodMk measurable_const)))
  obtain ⟨T,hT,hTe⟩ := exists_measurable_closedClock f B hB
  obtain ⟨E,hE,hEe⟩ := exists_measurable_closedHit f B hB
  let H := fun y : X×Radial=>fun u : unitInterval=>pt ((o y.1).inv
    (F (y.2,((T y:ℝ)*(u:ℝ)).toNNReal)))
  have hH (u : unitInterval) : Measurable fun y=>H y u :=
    OnePoint.continuous_coe.measurable.comp (hI.comp (measurable_fst.prodMk
      (hF.comp (measurable_snd.prodMk (continuous_real_toNNReal.measurable.comp
        ((NNReal.continuous_coe.measurable.comp hT).mul_const _))))))
  obtain ⟨C,hC,hCe⟩ := exists_measurable_curve_read H hH
  refine ⟨T,hT,C,hC,E,hE,fun a r hv hl hW hPole=>?_⟩
  have hc : Continuous r.tip := continuousOn_univ.1 (hv.1.mono fun t _=>hl.symm ▸ ENNReal.coe_lt_top)
  let A := fun t=>r.tip t*star (z a)-P a*z a
  let B' := fun t=>r.tip t-P a
  have hAc : Continuous A := (hc.mul_const _).sub continuous_const
  have hBc : Continuous B' := hc.sub continuous_const
  have hz0 : z a≠0 := by intro he;have hh:=hzim a;rw [he,Complex.zero_im] at hh;norm_num at hh
  have hp0 : P a≠0 := div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hz0)) hz0
  have hstar : star (z a)≠z a := by
    intro he
    have hh:=congrArg Complex.im he
    simp at hh
    linarith [hzim a]
  have hpne : P a≠cis (w a) := by
    intro he
    have h := (div_eq_iff hz0).1 he
    exact hstar (mul_left_cancel₀ (Complex.exp_ne_zero _) h)
  have hzero : A 0=0 := by
    change r.tip 0*star (z a)-P a*z a=0
    rw [hPole]
    change cis (w a)*star (z a)-(cis (w a)*star (z a)/z a)*z a=0
    rw [div_mul_cancel₀ _ hz0,sub_self]
  have hstart : ‖A 0‖<‖B' 0‖ := by
    rw [hzero,norm_zero]
    exact norm_pos_iff.2 (by change r.tip 0-P a≠0;rw [hPole];exact sub_ne_zero.2 hpne.symm)
  have hp (t : ℝ≥0) (hb : B' t=0) : A t≠0 := by
    have ht : r.tip t=P a := sub_eq_zero.1 hb
    change r.tip t*star (z a)-P a*z a≠0
    rw [ht,←mul_sub]
    exact mul_ne_zero hp0 (sub_ne_zero.2 hstar)
  have hfc : Continuous (f (a,r)) := (continuous_const.add hAc.norm).sub hBc.norm
  have hBC (d : ℚ≥0) : B d (a,r)=f (a,r) d := by
    change cost a (F (r,d))=cost a (r.tip d)
    rw [hFe r d hv hl hW]
  have hEvent := hEe (a,r) hfc hBC
  have hCost (hn : {t | 1≤‖(o a).inv (r.tip t)‖}.Nonempty) : {t | 1≤f (a,r) t}.Nonempty := by
    obtain ⟨t,ht⟩ := hn
    have hb : B' t≠0 := by intro hb;change 1≤‖A t/B' t‖ at ht;simp [hb] at ht
    change 1≤‖A t/B' t‖ at ht
    rw [norm_div,le_div_iff₀ (norm_pos_iff.2 hb),one_mul] at ht
    refine ⟨t,?_⟩
    change 1≤1+‖A t‖-‖B' t‖
    linarith
  refine ⟨⟨fun hn=>hEvent.2 (hCost hn),fun hE'=>?_⟩,fun hE'=>?_⟩
  · exact (closed_fraction_clock hAc hBc hstart hp (hEvent.1 hE')).2.2
  have hN := hEvent.1 hE'
  obtain ⟨heClock,hNo,_⟩ := closed_fraction_clock hAc hBc hstart hp hN
  have ht : T (a,r)=(o a).time r := (hTe (a,r) ((continuous_const.add hAc.norm).sub hBc.norm)
    (fun d => by change cost a (F (r,d))=cost a (r.tip d);rw [hFe r d hv hl hW]) hN).trans heClock
  have hInv : ContinuousOn (fun t => (o a).inv (r.tip t)) (Icc 0 ((o a).time r)) := by
    refine hAc.continuousOn.div hBc.continuousOn fun t htu=>hNo t ?_
    rwa [heClock]
  let clock := fun u : unitInterval => (((o a).time r:ℝ)*(u:ℝ)).toNNReal
  have hclock : Continuous clock := continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val)
  have hclockM : MapsTo clock univ (Icc 0 ((o a).time r)) := by
    intro u _
    refine ⟨zero_le _,?_⟩
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ (mul_nonneg (by positivity) u.2.1)]
    exact mul_le_of_le_one_right (by positivity) u.2.2
  let g : RawCurve := ⟨fun u=>pt ((o a).inv (r.tip (clock u))),
    OnePoint.continuous_coe.comp (continuousOn_univ.1 (hInv.comp hclock.continuousOn hclockM))⟩
  refine ⟨ht,(hCe (a,r) g (fun u=>?_)).trans ?_⟩
  · change pt ((o a).inv (F (r,((T (a,r):ℝ)*(u:ℝ)).toNNReal)))=g u
    rw [ht,hFe r _ hv hl hW]
    rfl
  · symm
    exact N17_2Chart.ofFun_eq (fun u=>rfl)

end IGBlueprint.Lib.N28_2
