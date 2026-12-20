import IGBlueprint.Lib.N5_2PocketReady
import IGBlueprint.Lib.N5_2PocketDeath

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_3

private theorem finite_eventually_avoid {S : Set ℝ} (hS : S.Finite) {a b : ℝ} (hb : b≠0) :
    ∀ᶠ r in atTop,a+b*r∉S := by
  have hI : Function.Injective (fun r : ℝ=>a+b*r) := fun r t he=>mul_left_cancel₀ hb (add_left_cancel he)
  obtain ⟨M,hM⟩ := (hS.preimage hI.injOn).bddAbove
  filter_upwards [eventually_gt_atTop M] with r hr
  exact fun h=>hr.not_ge (hM h)

/-- At large radius the cumulative is the full finite weight. -/
theorem eventually_cum_total (w : Word) (s : Side) : ∀ᶠ r in atTop,w.cum s r=w.total s := by
  let M := ∑ i : Fin (w.atSide s).length, |((w.atSide s).get i).1|
  filter_upwards [eventually_ge_atTop M] with r hr
  unfold Word.cum Word.total
  apply Finset.sum_congr rfl
  intro i hi
  exact if_pos ((Finset.single_le_sum (f := fun j : Fin (w.atSide s).length=>|((w.atSide s).get j).1|)
    (fun j _=>abs_nonneg _) hi).trans hr)

/-- At sufficiently far genuine boundary points, the recentered word's
height is exactly its total-weight height. -/
theorem eventual_total_height {k : ℝ} (hk : 0<k) {d : Steps} (hd : d.valid) (x : ℝ) (s : Side) :
    ∀ᶠ r in atTop,d.value (x+s.sign*r)=s.sign*lam k*(1+(d.word k x 0).total s) := by
  let w := d.word k x 0
  have hw := word_ordered d k x 0
  have hsign : s.sign≠0 := by cases s <;> simp [Side.sign]
  filter_upwards [eventually_cum_total w s,eventually_gt_atTop (0:ℝ),
    finite_eventually_avoid (marks_finite w) (a := 0) hsign,
    finite_eventually_avoid d.changes.finite_toSet (a := x) hsign] with r htot hr hm hdJ
  have hm' : s.sign*r∉w.marks := by simpa using hm
  have hs0 : s.sign*r≠0 := mul_ne_zero hsign hr.ne'
  have he := heights_flowWord hk hd x 0 (s.sign*r) hs0 (by simpa [add_comm] using hdJ)
  rw [zero_mul,add_zero,show s.sign*r+x=x+s.sign*r by ring] at he
  cases s with
  | left =>
    change w.heights k (-1*r)=d.value (x+(-1)*r) at he
    change d.value (x+(-1)*r)=(-1)*lam k*(1+w.total .left)
    rw [←he,heights_left (w := w) hw k (x := -1*r) (by linarith) (fun i hi=>hm' (Or.inr (Or.inl ⟨i,hi⟩)))]
    simp only [Side.sign,neg_one_mul,abs_neg,abs_of_pos hr]
    rw [htot]
  | right =>
    change w.heights k (1*r)=d.value (x+1*r) at he
    change d.value (x+1*r)=1*lam k*(1+w.total .right)
    rw [←he,heights_right hw k (by positivity)]
    simp only [Side.sign,one_mul]
    rw [htot]

/-- The total on the opposite bank is exactly minus two, while the
far genuine total is legal if the finite physical closing endpoint
has an admissible reading in the original continuation's angle. -/
theorem pocket_totals {k u θ : ℝ} (hk : 0<k) {b : Steps} (hb : b.valid)
    {c : Curve} {p : Pocket} (hp : p.ofChord c) {x e : ℝ} (hx : x∈p.side.ray)
    (he : p.exit=realPt e) (heJ : e+u∉b.changes)
    (hHeight : -lam k<p.side.sign*(b.value (e+u)+θ*QuantumZipper.chiC k)) :
    let d := wordSteps k (pocketWord p (b.word k u θ) (-2))
    let w := d.word k x 0
    w.total p.side.opp= -2 ∧ -2<w.total p.side := by
  intro d w
  have hsign : p.side.sign≠0 := by cases p.side <;> simp [Side.sign]
  have hsgn : p.side.sign*p.side.sign=1 := N6_6.sign_mul_self _
  have hlam := lam_pos hk
  have htail : Tendsto (fun r : ℝ=>p.atReal (x+p.side.sign*r)+u) atTop (𝓝 (e+u)) := by
    have h := (N4_5ZE.tendsto_exit hp).comp (tendsto_atTop_add_const_right _ (p.side.sign*x) tendsto_id)
    have h' : Tendsto (fun r : ℝ=>p.chart (realPt (x+p.side.sign*r))) atTop (𝓝 (realPt e)) := by
      rw [he] at h
      apply h.congr'
      filter_upwards with r
      have harg : p.side.sign*(r+p.side.sign*x)=x+p.side.sign*r := by
        rw [mul_add,←mul_assoc,hsgn,one_mul]
        ring
      change p.chart (realPt (p.side.sign*(r+p.side.sign*x)))=p.chart (realPt (x+p.side.sign*r))
      rw [harg]
    have h'' := (Complex.continuous_re.continuousAt.comp (N4_5.continuousAt_value (OnePoint.coe_ne_infty (e:ℂ)))).tendsto.comp h'
    exact h''.add_const u
  have hVal : ∀ᶠ r in atTop, b.value (p.atReal (x+p.side.sign*r)+u)=b.value (e+u) := htail (hb _ heJ)
  obtain ⟨S,hS,hread⟩ := pocket_height_read (u := u) (v := u) (θ := θ) hk hb hp
  have hgood : ∀ᶠ r in atTop, x+p.side.sign*r∈p.side.ray := by
    filter_upwards [eventually_gt_atTop (-(p.side.sign*x))] with r hr
    change 0<p.side.sign*(x+p.side.sign*r)
    rw [mul_add,←mul_assoc,hsgn,one_mul]
    linarith
  have hfar : -2<w.total p.side := by
    obtain ⟨r,ht,hv,hr,ha⟩ := (eventual_total_height (d := d) hk (wordSteps_valid k _) x p.side).and (hVal.and (hgood.and (finite_eventually_avoid hS (a := x) hsign))) |>.exists
    have hdv := (hread _ hr ha).2.2.2
    rw [ht,hv] at hdv
    have hh := congrArg (fun z=>p.side.sign*z) hdv
    rw [←mul_assoc,←mul_assoc,hsgn,one_mul] at hh
    by_contra hn
    have hnn : 0≤-(w.total p.side+2) := by linarith
    nlinarith [mul_nonneg hlam.le hnn]
  refine ⟨?_,hfar⟩
  have hOpp : ∀ᶠ r in atTop,x+p.side.opp.sign*r∈p.side.opp.ray := by
    filter_upwards [eventually_gt_atTop (-(p.side.opp.sign*x))] with r hr
    change 0<p.side.opp.sign*(x+p.side.opp.sign*r)
    rw [mul_add,←mul_assoc,N6_6.sign_mul_self,one_mul]
    linarith
  obtain ⟨r,hr,hopp⟩ := ((eventual_total_height (d := d) hk (wordSteps_valid k _) x p.side.opp).and hOpp).exists
  let z := x+p.side.opp.sign*r
  have hz : z∉p.changes (b.word k u θ) := by
    have hsg := N6_6.opp_sign p.side
    have h : 0<p.side.opp.sign*z := hopp
    have hn : z∉p.side.ray := by intro hy; change 0<p.side.sign*z at hy; rw [hsg,neg_mul] at h; linarith
    have hz0 : z≠0 := by intro he; rw [he,mul_zero] at h; linarith
    simp only [Pocket.changes,mem_insert_iff,mem_setOf_eq,hz0,hn,false_and,or_false,not_false_eq_true]
  have hh : d.value z=p.side.sign*lam k := by
    change (pocketWord p (b.word k u θ) (-2)).heights k z=_
    rw [pocketWord_heights_eqOn (word_ordered b k u θ) hp hz,Pocket.pocketHeights]
    have hn : z∉p.side.ray := by
      intro hz'; change 0<p.side.sign*z at hz'
      change 0<p.side.opp.sign*z at hopp
      rw [N6_6.opp_sign,neg_mul] at hopp
      linarith
    rw [if_neg hn]
  change d.value z=p.side.opp.sign*lam k*(1+w.total p.side.opp) at hr
  rw [hh,N6_6.opp_sign] at hr
  have hh' : lam k= -lam k*(1+w.total p.side.opp) := by
    calc
      lam k=p.side.sign*(p.side.sign*lam k) := by rw [←mul_assoc,hsgn,one_mul]
      _=p.side.sign*(-p.side.sign*lam k*(1+w.total p.side.opp)) := congrArg (fun z=>p.side.sign*z) hr
      _= -(p.side.sign*p.side.sign)*lam k*(1+w.total p.side.opp) := by ring
      _= -lam k*(1+w.total p.side.opp) := by rw [hsgn]; ring
  nlinarith [mul_pos hlam (show 0<(1:ℝ) from zero_lt_one)]

end IGBlueprint.Lib.N5_2
