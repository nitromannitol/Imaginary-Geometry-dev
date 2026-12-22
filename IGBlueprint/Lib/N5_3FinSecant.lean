import IGBlueprint.Lib.N5_3FinLift
import IGBlueprint.Lib.N4_5B

/-! Forward secants of a chord along a pocket arc, read through the pocket chart. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint IGBlueprint.Lib.N4_2
open IGBlueprint.Lib.N5_3LiftBase IGBlueprint.Lib.N5_3LiftDivide IGBlueprint.Lib.N5_3LiftTransport

/-- Simple chord of the closed half-plane. -/
def Good (c : Curve) : Prop := c.Simple ∧ halfChord c

variable {c : Curve} {p : Pocket}

/-- The chord in round coordinates. -/
def roundRun (c : Curve) (t : ℝ) : ℂ := toRound (c.run t)

theorem run_mem_half (hc : Good c) (t : ℝ) : c.run t ∈ closure half :=
  hc.2.2.2 (N9_8.run_mem_trace c t)

theorem roundRun_cont (hc : Good c) : ContinuousOn (roundRun c) (Icc 0 1) :=
  continuousOn_toRound.comp (N17_2Window.continuous_run c).continuousOn fun t _ => run_mem_half hc t

theorem roundRun_inj (hc : Good c) : InjOn (roundRun c) (Icc 0 1) := fun s hs t ht h =>
  hc.1 hs ht (injOn_toRound (run_mem_half hc s) (run_mem_half hc t) h)

theorem roundRun_zero (hc : Good c) : roundRun c 0 = -1 := by
  rw [roundRun,show c.run 0 = pt 0 from hc.2.1,toRound_zero]

theorem roundRun_one (hc : Good c) : roundRun c 1 = 1 := by
  rw [roundRun,show c.run 1 = pole from hc.2.2.1,toRound_pole]

theorem roundRun_norm (hc : Good c) (t : ℝ) : ‖roundRun c t‖ ≤ 1 := norm_toRound (run_mem_half hc t)

/-- The normalized argument of the forward secants of a chord. -/
structure ChordLift (c : Curve) (a : ℝ × ℝ → ℝ) : Prop where
  cont : ContinuousOn a orderedTriangle
  arg : ∀ q ∈ orderedTriangle, ArgOf (a q) (secant (roundRun c) q)
  ends : a (0,1) = 0

theorem exists_chordLift (hc : Good c) : ∃ a, ChordLift c a := by
  obtain ⟨a,h1,h2,h3⟩ := exists_secant_lift (roundRun_cont hc) (roundRun_inj hc) (roundRun_zero hc)
    (roundRun_one hc)
  exact ⟨a,h1,h3,h2⟩

theorem limits (hp : p.ofChord c) :
    c.run p.first ∈ closure p.side.physicalRay ∧ c.run p.last ∈ closure p.side.physicalRay := by
  have hsub : p.side.physicalRay ⊆ closure half := by
    rintro _ ⟨x,_,rfl⟩; exact N9_8.realPt_mem_closure_half x
  have hb : p.base ⊆ p.side.physicalRay := hp.2.2.2.2.2.1
  rw [← chart_zero hp,← chart_pole hp]
  have h0 : pt 0 ∈ closure half := by simpa [realPt] using N9_8.realPt_mem_closure_half 0
  exact ⟨closure_mono hb (((chart_cont hp _ h0).mono hsub).mem_closure_image
      (N14_1.zero_mem_closure_ray _)),
    closure_mono hb (((chart_cont hp _ N17_2Chart.pole_mem).mono hsub).mem_closure_image
      (N14_1.pole_mem_closure_ray _))⟩

theorem round_norm_limit {s : Side} {z : Sph} (hz : z ∈ closure s.physicalRay) : ‖toRound z‖ = 1 := by
  rcases N14_1.closure_physicalRay s hz with rfl|⟨x,_,rfl⟩
  · simp [toRound_pole]
  · exact norm_real_round x

theorem time_mem (hp : p.ofChord c) : p.first ∈ Icc (0:ℝ) 1 ∧ p.last ∈ Icc (0:ℝ) 1 :=
  ⟨⟨hp.1,hp.2.1.le.trans hp.2.2.1⟩,⟨hp.1.trans hp.2.1.le,hp.2.2.1⟩⟩

/-- The affine clock of a pocket arc. -/
def arcTime (p : Pocket) (u : ℝ) : ℝ := p.first + (p.last - p.first) * u

theorem arcTime_mem (hp : p.ofChord c) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    arcTime p u ∈ Icc p.first p.last := by
  have h := sub_pos.2 hp.2.1
  exact ⟨le_add_of_nonneg_right (mul_nonneg h.le hu.1),by
    unfold arcTime; nlinarith [mul_le_mul_of_nonneg_left hu.2 h.le]⟩

/-- Position in the chart of the point of the arc, in round coordinates. -/
def arcPos (p : Pocket) (c : Curve) (u : ℝ) : ℂ :=
  toRound (InverseOn p.chart (closure half) (c.run (arcTime p u)))

theorem arc_closure (hc : Good c) (hp : p.ofChord c) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    c.run (arcTime p u) ∈ closure (onSphere p.dom) := by
  have h := arcTime_mem hp hu
  exact (N6_6Region.run_mem hp hc.1 ⟨hp.1.trans h.1,h.2.trans hp.2.2.1⟩).2 h

theorem inverse_mem (hp : p.ofChord c) {z : Sph} (hz : z ∈ closure (onSphere p.dom)) :
    InverseOn p.chart (closure half) z ∈ closure half ∧
      p.chart (InverseOn p.chart (closure half) z) = z :=
  N14_1.inverseOn_spec ((N6_6Branch.closed_image hp).symm ▸ hz)

theorem arcPos_cont (hc : Good c) (hp : p.ofChord c) : ContinuousOn (arcPos p c) (Icc 0 1) := by
  refine continuousOn_toRound.comp ((N6_6Branch.inverse_continuous hp).comp
    ((N17_2Window.continuous_run c).comp
      (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
    fun u hu => arc_closure hc hp hu) fun u hu => (inverse_mem hp (arc_closure hc hp hu)).1

theorem chart_arcPos (hc : Good c) (hp : p.ofChord c) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    roundChart p (arcPos p c u) = roundRun c (arcTime p u) := by
  have h := inverse_mem hp (arc_closure hc hp hu)
  rw [roundChart,arcPos,ofRound_toRound h.1,h.2,roundRun]

theorem arcPos_closed (hc : Good c) (hp : p.ofChord c) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    arcPos p c u ∈ closure (ball (0:ℂ) 1) :=
  mem_closure_unit.2 (norm_toRound (inverse_mem hp (arc_closure hc hp hu)).1)

theorem arcTime_inj (hp : p.ofChord c) {u v : ℝ} (h : arcTime p u = arcTime p v) : u = v :=
  mul_left_cancel₀ (sub_pos.2 hp.2.1).ne' (add_left_cancel h)

theorem arcPos_inj (hc : Good c) (hp : p.ofChord c) : InjOn (arcPos p c) (Icc 0 1) := by
  intro u hu v hv h
  have e := congrArg (roundChart p) h
  rw [chart_arcPos hc hp hu,chart_arcPos hc hp hv] at e
  have hI {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) : arcTime p w ∈ Icc (0:ℝ) 1 := by
    have h := arcTime_mem hp hw
    exact ⟨hp.1.trans h.1,h.2.trans hp.2.2.1⟩
  exact arcTime_inj hp (roundRun_inj hc (hI hu) (hI hv) e)

theorem arcPos_zero (hp : p.ofChord c) : arcPos p c 0 = -1 := by
  have h0 : pt 0 ∈ closure half := by simpa [realPt] using N9_8.realPt_mem_closure_half 0
  have e : arcTime p 0 = p.first := by simp [arcTime]
  rw [arcPos,e,← chart_zero hp,N6_6Branch.inverse_at hp h0,toRound_zero]

theorem arcPos_one (hp : p.ofChord c) : arcPos p c 1 = 1 := by
  have e : arcTime p 1 = p.last := by simp [arcTime]
  rw [arcPos,e,← chart_pole hp,N6_6Branch.inverse_at hp N17_2Chart.pole_mem,toRound_pole]

theorem arc_open (hc : Good c) (hp : p.ofChord c) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    ∃ x ∈ p.side.opp.ray, arcPos p c u = toRound (realPt x) := by
  have hb : bank p.chart p.side.opp = (p.arc c).openTrace := hp.2.2.2.2.2.2.2.1
  have h := sub_pos.2 hp.2.1
  have hm : c.run (arcTime p u) ∈ bank p.chart p.side.opp := by
    rw [hb]
    change _ ∈ (c.part p.first p.last).openTrace
    rw [N4_5B.openTrace_part hc.1 hp.1 hp.2.1 hp.2.2.1]
    exact ⟨u,hu,rfl⟩
  obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := hm
  exact ⟨x,hx,by rw [arcPos,← he,N6_6Branch.inverse_at hp (N9_8.realPt_mem_closure_half x)]⟩

theorem arcPos_mono (hc : Good c) (hp : p.ofChord c) :
    StrictMonoOn (fun u => (arcPos p c u).re) (Icc 0 1) := by
  have hcont : ContinuousOn (fun u => (arcPos p c u).re) (Icc 0 1) :=
    continuous_re.comp_continuousOn (arcPos_cont hc hp)
  have hin {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (h0 : u ≠ 0) (h1 : u ≠ 1) :=
    arc_open hc hp (u := u) ⟨lt_of_le_of_ne hu.1 (Ne.symm h0),lt_of_le_of_ne hu.2 h1⟩
  have hgt (x : ℝ) (hx : x ≠ 0) : (-1:ℝ) < (toRound (realPt x)).re := by
    have h := real_re_lt (x := 0) (y := x) (by simpa using hx)
    rw [show realPt 0 = pt 0 by simp [realPt],toRound_zero] at h
    simpa using h
  have hne {s : Side} {x : ℝ} (hx : x ∈ s.ray) : x ≠ 0 := fun h => by
    subst h; simp [Side.ray] at hx
  have hinj : InjOn (fun u => (arcPos p c u).re) (Icc 0 1) := by
    intro u hu v hv h
    by_contra huv
    have hsame : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, (arcPos p c u).re = (arcPos p c v).re →
        u ≠ v → u ≠ 0 ∧ u ≠ 1 := by
      intro u hu v hv h huv
      constructor
      · rintro rfl
        rw [arcPos_zero hp] at h
        by_cases h1 : v = 1
        · subst h1; rw [arcPos_one hp] at h; norm_num at h
        · obtain ⟨x,hx,he⟩ := hin hv (Ne.symm huv) h1
          rw [he] at h
          have := hgt x (hne hx)
          simp only [neg_re,one_re] at h; linarith
      · rintro rfl
        rw [arcPos_one hp] at h
        by_cases h0 : v = 0
        · subst h0; rw [arcPos_zero hp] at h; norm_num at h
        · obtain ⟨x,hx,he⟩ := hin hv h0 (Ne.symm huv)
          rw [he] at h
          have := real_re_lt_one x
          simp only [one_re] at h; linarith
    have a := hsame u hu v hv h huv
    have b := hsame v hv u hu h.symm (Ne.symm huv)
    obtain ⟨x,hx,ex⟩ := hin hu a.1 a.2
    obtain ⟨y,hy,ey⟩ := hin hv b.1 b.2
    refine huv (arcPos_inj hc hp hu hv ?_)
    simp only [ex,ey] at h ⊢
    rcases lt_trichotomy |x| |y| with hlt|heq|hlt
    · exact ((real_re_lt hlt).ne h).elim
    · congr 2
      rcases abs_eq_abs.1 heq with e|e
      · exact e
      · exfalso
        have hx' : 0 < p.side.opp.sign * x := hx
        have hy' : 0 < p.side.opp.sign * y := hy
        rw [e] at hx'; linarith [mul_neg p.side.opp.sign y]
    · exact ((real_re_lt hlt).ne h.symm).elim
  refine hcont.strictMonoOn_of_injOn_Icc zero_le_one ?_ hinj
  simp only [arcPos_zero hp,arcPos_one hp]
  norm_num

/-- **Secants of the chord along a pocket arc** are read through the pocket lift. -/
theorem secant_arc (hc : Good c) (hp : p.ofChord c) {a : ℝ × ℝ → ℝ} (ha : ChordLift c a)
    {B : ℂ × ℂ → ℝ} (hB : PocketLift p B) {q : ℝ × ℝ} (hq : q ∈ orderedTriangle) :
    a (arcTime p q.1,arcTime p q.2) =
      Complex.arg (arcPos p c q.2 - arcPos p c q.1) +
        extendFrom (ball (0:ℂ) 1 ×ˢ ball (0:ℂ) 1) B (arcPos p c q.1,arcPos p c q.2) := by
  have h := sub_pos.2 hp.2.1
  have hI {q : ℝ × ℝ} (hq : q ∈ orderedTriangle) : q.1 ∈ Icc (0:ℝ) 1 ∧ q.2 ∈ Icc (0:ℝ) 1 :=
    ⟨⟨hq.1,hq.2.1.le.trans hq.2.2⟩,⟨hq.1.trans hq.2.1.le,hq.2.2⟩⟩
  have htri {q : ℝ × ℝ} (hq : q ∈ orderedTriangle) :
      (arcTime p q.1,arcTime p q.2) ∈ orderedTriangle := by
    have h1 := arcTime_mem hp (hI hq).1
    have h2 := arcTime_mem hp (hI hq).2
    exact ⟨hp.1.trans h1.1,by
      unfold arcTime; simp only; linarith [mul_lt_mul_of_pos_left hq.2.1 h],h2.2.trans hp.2.2.1⟩
  obtain ⟨hu,hu'⟩ := N5_3LiftArc.increasing_arc_principal (arcPos_cont hc hp) (arcPos_mono hc hp)
  have hclock : Continuous fun q : ℝ × ℝ => (arcTime p q.1,arcTime p q.2) := by
    unfold arcTime; fun_prop
  have hv : ContinuousOn (fun q : ℝ × ℝ => a (arcTime p q.1,arcTime p q.2)) orderedTriangle :=
    ha.cont.comp hclock.continuousOn fun q hq => htri hq
  have hsec {q : ℝ × ℝ} (hq : q ∈ orderedTriangle) :
      secant (roundChart p ∘ arcPos p c) q = secant (roundRun c) (arcTime p q.1,arcTime p q.2) := by
    unfold secant
    simp only [Function.comp_apply]
    rw [chart_arcPos hc hp (hI hq).1,chart_arcPos hc hp (hI hq).2]
  have h01 : ((0:ℝ),(1:ℝ)) ∈ orderedTriangle := ⟨le_rfl,zero_lt_one,le_rfl⟩
  have key := N5_3LiftArc.secant_transport_chart (convex_ball (0:ℂ) 1) isOpen_ball (round_diff hp)
    (round_cont hp) (round_inj hp) hB.cont hB.arg (arcPos_cont hc hp)
    (fun u hu => arcPos_closed hc hp hu) (arcPos_inj hc hp) hu hv hu'
    (fun q hq => by rw [hsec hq]; exact ha.arg _ (htri hq)) h01 ?_
  · exact key hq
  have e0 : arcTime p 0 = p.first := by simp [arcTime]
  have e1 : arcTime p 1 = p.last := by simp [arcTime]
  have r0 : roundChart p (-1) = roundRun c p.first := by
    have := chart_arcPos hc hp (left_mem_Icc.2 zero_le_one)
    rwa [arcPos_zero hp,e0] at this
  have r1 : roundChart p 1 = roundRun c p.last := by
    have := chart_arcPos hc hp (right_mem_Icc.2 zero_le_one)
    rwa [arcPos_one hp,e1] at this
  have hre := round_ends_re hp
  rw [r0,r1] at hre
  have hp' := N5_3LiftEdge.principal_from_boundary (roundRun_cont hc) (roundRun_inj hc)
    (roundRun_zero hc) (roundRun_one hc) (fun t _ => roundRun_norm hc t) ha.cont ha.arg ha.ends
    (s := p.first) (t := p.last) ⟨hp.1,hp.2.1.trans_le hp.2.2.1⟩ ⟨hp.2.1,hp.2.2.1⟩
    (round_norm_limit (limits hp).1) hre
  simp only [secant,arcPos_zero hp,arcPos_one hp,e0,e1]
  rw [hp',hB.ends,r0,r1]
  have h2 : Complex.arg ((1:ℂ) - -1) = 0 := by
    rw [show (1:ℂ) - -1 = ((2:ℝ):ℂ) by push_cast; ring]
    exact arg_ofReal_of_nonneg (by norm_num)
  rw [h2,zero_add]

/-- The same in terms of points of the closed half-plane. -/
theorem secant_points (hc : Good c) (hp : p.ofChord c) {a : ℝ × ℝ → ℝ} (ha : ChordLift c a)
    {B : ℂ × ℂ → ℝ} (hB : PocketLift p B) {s t : ℝ} (hs : p.first ≤ s) (hst : s < t) (ht : t ≤ p.last)
    {x y : Sph} (hx : x ∈ closure half) (hy : y ∈ closure half) (ex : p.chart x = c.run s)
    (ey : p.chart y = c.run t) :
    a (s,t) = Complex.arg (toRound y - toRound x) +
      extendFrom (ball (0:ℂ) 1 ×ˢ ball (0:ℂ) 1) B (toRound x,toRound y) := by
  have h := sub_pos.2 hp.2.1
  let u := (s-p.first)/(p.last-p.first)
  let v := (t-p.first)/(p.last-p.first)
  have eu : arcTime p u = s := by unfold arcTime u; field_simp; ring
  have ev : arcTime p v = t := by unfold arcTime v; field_simp; ring
  have hq : (u,v) ∈ orderedTriangle :=
    ⟨div_nonneg (sub_nonneg.2 hs) h.le,div_lt_div_of_pos_right (sub_lt_sub_right hst _) h,
      (div_le_one h).2 (sub_le_sub_right ht _)⟩
  have key := secant_arc hc hp ha hB hq
  have e1 : arcPos p c u = toRound x := by rw [arcPos,eu,← ex,N6_6Branch.inverse_at hp hx]
  have e2 : arcPos p c v = toRound y := by rw [arcPos,ev,← ey,N6_6Branch.inverse_at hp hy]
  simpa only [eu,ev,e1,e2] using key

end IGBlueprint.Lib.N5_3Fin
