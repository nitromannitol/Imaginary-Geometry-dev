import IGBlueprint.Lib.N27_5ExitIndex
import IGBlueprint.Lib.N27_5ExitLaw
import IGBlueprint.Lib.N27_5ExitMarginal
import IGBlueprint.Lib.N27_5ExitIdent
import IGBlueprint.Lib.N22_1AdmissibleBall

/-! # Node 27.5, exit light: travel along sub-arcs on one fibre

On a fibre over the recorded past, a recorded curve of the exit experiment stays recorded, with
all its sub-arcs, after it is carried back to the plane by the chart of the past. -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology Complex Metric Function

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1
open LQGMetric InteractingSLE.GFF
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

/-- The disk with rational centre and radius. -/
def exitBall (q : ℚ × ℚ × ℚ) : Window :=
  ⟨Metric.ball (⟨(q.1 : ℝ), (q.2.1 : ℝ)⟩ : ℂ) (q.2.2 : ℝ), Metric.isOpen_ball⟩

theorem points_exitBall (q : ℚ × ℚ × ℚ) :
    points (exitBall q) = Metric.ball (⟨(q.1 : ℝ), (q.2.1 : ℝ)⟩ : ℂ) (q.2.2 : ℝ) := rfl

theorem exit_ball_disk {q : ℚ × ℚ × ℚ} (h : 0 < q.2.2) : Disk (exitBall q) :=
  ⟨_, _, by exact_mod_cast h, rfl⟩

theorem exit_ball_nonempty {q : ℚ × ℚ × ℚ} (h : 0 < q.2.2) : (points (exitBall q)).Nonempty :=
  ⟨_, mem_ball_self (by exact_mod_cast h)⟩

theorem exit_ball_admissible (q : ℚ × ℚ × ℚ) : ZBAdmissible (exitBall q) := by
  set a : ℂ := ⟨(q.1 : ℝ), (q.2.1 : ℝ)⟩ with ha
  set r : ℝ := (q.2.2 : ℝ) with hr
  refine N22_1.zbAdmissible_of_disjoint_ball (c := a + ((|r| + 2 : ℝ) : ℂ)) (R := 1) one_pos ?_
  rw [points_exitBall]
  refine Metric.ball_disjoint_ball ?_
  rw [dist_eq_norm, show a - (a + ((|r| + 2 : ℝ) : ℂ)) = -((|r| + 2 : ℝ) : ℂ) by ring, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith [le_abs_self r]

/-- The chart of the past is injective on the outer cap. -/
theorem exit_chart_injOn {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {o : Opening} {N : Nest}
    (hu : o.usable N) : InjOn (exitChart e s o) (points N.outer.inside) := by
  intro a ha b hb h
  have h1 := congrArg (e.jCoord s) h
  rw [exit_jCoord hf hu ha, exit_jCoord hf hu hb] at h1
  have hz : 0 < o.z.im := by linarith [hu.1.2.1, hu.1.2.2.1]
  have hne : ∀ w ∈ points N.outer.inside, w - star o.z ≠ 0 := by
    intro w hw h0
    have hw0 : 0 < w.im := exit_outer_subset hu.2.1 hw
    have := congrArg Complex.im h0
    simp at this
    linarith
  have hP : o.poleImage ≠ 0 := norm_ne_zero_iff.1 (by rw [exit_norm_poleImage hu.1]; norm_num)
  have hzz : o.z - star o.z ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    linarith
  unfold Opening.f at h1
  rw [div_eq_div_iff (hne a ha) (hne b hb)] at h1
  have h2 : o.poleImage * (o.z - star o.z) * (a - b) = 0 := by linear_combination h1
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (mul_ne_zero hP hzz))

/-- On one fibre: whatever is recorded by the exit experiment near a point is recorded, with all
its sub-arcs, after it is carried back to the plane. -/
theorem exit_fibre_travel {k : ℝ} (hk : 0 < k) {R : Test} (htr : Travel k R) {p : Seed}
    {U V : Window} (hVU : V ≤ U) {e : PlaneRay} {c : ℝ}
    (he : reciprocalDisk (e.trace c) c (e.inv c))
    {L : Measure (ExitPair U)} [IsFiniteMeasure L]
    (hGood : ∀ᵐ x ∂L, x.1 ∈ planeCont ∧ x.1.stoppedAt V ∧ c ≤ x.1.exitTime V ∧
      x.1.admissibleTo (x.1.exitTime V) ∧ x.1.absolute c = e)
    (htest : ∀ (o : Opening) (N : Nest), o.a = e.lifted p.ρ c → o.usable N → o.unforced →
      MapsTo (localCoord (e.inv c) ∘ o.f) (closure (points N.outer.inside)) (points V) →
      o.tested N k (L.map (o.fromExit N p c))) (z0 : ℂ) :
    ∀ᵐ x ∂L, ∀ (i : ExitIdx)
      (h : ExitHyp k (exitOpening (e.U c) (e.V c) p.ρ i.1) i.2.1 i.2.2 (localCoord (e.inv c)) V)
      (j : ℤ) (qa qb qe qm qf : ℚ × ℚ × ℚ),
      0 < qa.2.2 → 0 < qe.2.2 → 0 < qm.2.2 → 0 < qf.2.2 →
      insideCompactly (exitBall qa) (exitBall qb) →
      points (exitBall qb) ⊆ points (exitNest h).middle.inside →
      MapsTo (fun w => exitChart e c (exitOpening (e.U c) (e.V c) p.ρ i.1) w + z0)
        (points (exitBall qb)) (points (exitBall qe)) →
      insideCompactly (exitBall qe) (exitBall qm) →
      insideCompactly (exitBall qm) (exitBall qf) →
      points (exitBall qf) ⊆
        (fun w => exitChart e c (exitOpening (e.U c) (e.V c) p.ρ i.1) w + z0) ''
          points (exitNest h).middle.inside →
      ∀ K : Curve, K.Simple → K.Nontrivial → K.trace ⊆ onSphere (exitBall qa) →
        AreaHit R (restrictField (exitBall qa)
          ((exitOpening (e.U c) (e.V c) p.ρ i.1).fromExit (exitNest h) p c x).2) K →
        ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
          AreaHit R (pullAdd (U := (exitNest h).middle.inside) (exitBall qe)
              (invFunOn (fun w => exitChart e c (exitOpening (e.U c) (e.V c) p.ρ i.1) w + z0)
                (points (exitNest h).middle.inside))
              (fun y => chi k * (exitArg e c (exitOpening (e.U c) (e.V c) p.ρ i.1) (exitNest h)
                (invFunOn (fun w => exitChart e c (exitOpening (e.U c) (e.V c) p.ρ i.1) w + z0)
                  (points (exitNest h).middle.inside) y) + j * fullTurn))
              ((exitOpening (e.U c) (e.V c) p.ρ i.1).fromExit (exitNest h) p c x).2)
            ((K.part u v).map (atInfinity
              (fun w => exitChart e c (exitOpening (e.U c) (e.V c) p.ρ i.1) w + z0))) := by
  rw [ae_all_iff]
  intro i
  by_cases h : ExitHyp k (exitOpening (e.U c) (e.V c) p.ρ i.1) i.2.1 i.2.2 (localCoord (e.inv c)) V
  swap
  · exact ae_of_all _ fun x h' => absurd h' h
  suffices hall : ∀ (j : ℤ) (qa qb qe qm qf : ℚ × ℚ × ℚ), ∀ᵐ x ∂L,
      0 < qa.2.2 → 0 < qe.2.2 → 0 < qm.2.2 → 0 < qf.2.2 →
      insideCompactly (exitBall qa) (exitBall qb) →
      points (exitBall qb) ⊆ points (exitNest h).middle.inside →
      MapsTo (fun w => exitChart e c (exitOpening (e.U c) (e.V c) p.ρ i.1) w + z0)
        (points (exitBall qb)) (points (exitBall qe)) →
      insideCompactly (exitBall qe) (exitBall qm) →
      insideCompactly (exitBall qm) (exitBall qf) →
      points (exitBall qf) ⊆
        (fun w => exitChart e c (exitOpening (e.U c) (e.V c) p.ρ i.1) w + z0) ''
          points (exitNest h).middle.inside →
      ∀ K : Curve, K.Simple → K.Nontrivial → K.trace ⊆ onSphere (exitBall qa) →
        AreaHit R (restrictField (exitBall qa)
          ((exitOpening (e.U c) (e.V c) p.ρ i.1).fromExit (exitNest h) p c x).2) K →
        ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
          AreaHit R (pullAdd (U := (exitNest h).middle.inside) (exitBall qe)
              (invFunOn (fun w => exitChart e c (exitOpening (e.U c) (e.V c) p.ρ i.1) w + z0)
                (points (exitNest h).middle.inside))
              (fun y => chi k * (exitArg e c (exitOpening (e.U c) (e.V c) p.ρ i.1) (exitNest h)
                (invFunOn (fun w => exitChart e c (exitOpening (e.U c) (e.V c) p.ρ i.1) w + z0)
                  (points (exitNest h).middle.inside) y) + j * fullTurn))
              ((exitOpening (e.U c) (e.V c) p.ρ i.1).fromExit (exitNest h) p c x).2)
            ((K.part u v).map (atInfinity
              (fun w => exitChart e c (exitOpening (e.U c) (e.V c) p.ρ i.1) w + z0))) by
    have h' : ∀ᵐ x ∂L, ∀ j qa qb qe qm qf, _ :=
      ae_all_iff.2 fun j => ae_all_iff.2 fun qa => ae_all_iff.2 fun qb => ae_all_iff.2 fun qe =>
        ae_all_iff.2 fun qm => ae_all_iff.2 fun qf => hall j qa qb qe qm qf
    exact h'.mono fun x hx _ => hx
  intro j qa qb qe qm qf
  obtain ⟨hu, hmv, -, -, -, -, -, hfit⟩ := exitNest_spec h
  set o := exitOpening (e.U c) (e.V c) p.ρ i.1 with hodef
  set N := exitNest h with hNdef
  by_cases hcond : 0 < qa.2.2 ∧ 0 < qe.2.2 ∧ 0 < qm.2.2 ∧ 0 < qf.2.2 ∧
      insideCompactly (exitBall qa) (exitBall qb) ∧
      points (exitBall qb) ⊆ points N.middle.inside ∧
      MapsTo (fun w => exitChart e c o w + z0) (points (exitBall qb)) (points (exitBall qe)) ∧
      insideCompactly (exitBall qe) (exitBall qm) ∧
      insideCompactly (exitBall qm) (exitBall qf) ∧
      points (exitBall qf) ⊆ (fun w => exitChart e c o w + z0) '' points N.middle.inside
  swap
  · exact ae_of_all _ fun x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      absurd ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ hcond
  obtain ⟨ha0, he0, hm0, hf0, hAB, hBM, hfB, hEm, hmf, hff⟩ := hcond
  have hN : N.valid := hu.2.1
  have hMN : points N.middle.inside ⊆ points N.outer.inside :=
    fun z hz => by
      obtain ⟨w, hw, hwz⟩ := hN.2.2.2.2.2.2.1 ⟨z, hz, rfl⟩
      rw [← OnePoint.coe_injective hwz]
      exact hw
  have hoa : o.a = e.lifted p.ρ c := rfl
  have ht := htest o N hoa hu h.unforced hfit
  have hgood := exit_fibre_good (U := U) (V := V) hGood h.valid
    (o := o) (show o.a.w = -e.U c from rfl)
  have hmeas := N25_6.aemeasurable_fromExit_fixed hVU he hu p hfit hgood
  obtain ⟨hFd, hFl⟩ := exit_lift he hu (N.middle.inside).isOpen hMN
  have hFi : InjOn (exitChart e c o) (points N.middle.inside) := (exit_chart_injOn he hu).mono hMN
  have hfd : DifferentiableOn ℂ (fun w => exitChart e c o w + z0) (points N.middle.inside) :=
    hFd.add_const z0
  have hfi : InjOn (fun w => exitChart e c o w + z0) (points N.middle.inside) :=
    fun a ha b hb hab => hFi ha hb (add_right_cancel hab)
  have hα := exit_lift_turn (z0 := z0) hFl j
  set f : ℂ → ℂ := fun w => exitChart e c o w + z0 with hfdef
  set α : ℂ → ℝ := fun w => exitArg e c o N w + j * fullTurn with hαdef
  have hgd : DifferentiableOn ℂ (invFunOn f (points N.middle.inside)) (points (exitBall qf)) :=
    (exit_differentiableOn_inv (N.middle.inside).isOpen hfd hfi).mono hff
  have hgi : InjOn (invFunOn f (points N.middle.inside)) (points (exitBall qf)) := by
    intro a ha b hb hab
    have := congrArg f hab
    rwa [invFunOn_eq (hff ha), invFunOn_eq (hff hb)] at this
  have hgm : MapsTo (invFunOn f (points N.middle.inside)) (points (exitBall qf))
      (points N.middle.inside) := fun y hy => invFunOn_mem (hff hy)
  have hβ : Harmonic (points (exitBall qf))
      (fun y => chi k * α (invFunOn f (points N.middle.inside) y)) :=
    exit_harmonic_inv (N.middle.inside).isOpen hfd hfi hα (chi k) hff
  have hlaw := exit_law_ac hk hN hmv h.ready ht (E := exitBall qe) (E'' := exitBall qm)
    (E' := exitBall qf) (exit_ball_nonempty hm0) hEm hmf (exit_ball_admissible qf) hgd hgi hgm hβ
  have hP := exit_pull_measurable (N := N.middle.inside) hEm hmf hgd hgi hgm hβ
  have hEf : insideCompactly (exitBall qe) (exitBall qf) :=
    ⟨hEm.1, hEm.2.trans (subset_closure.trans hmf.2)⟩
  have hBsub : points (exitBall qb) ⊆ points N.middle.inside := hBM
  have htrav := exit_ac_travel htr (A := exitBall qa) (D := exitBall qe) (D' := exitBall qf)
    (B := exitBall qb) (exit_ball_disk ha0) (exit_ball_disk he0) (exit_ball_disk hf0) hEf
    (exit_ball_admissible qf) hAB (hfd.mono hBsub) (hfi.mono hBsub) hfB
    ⟨hα.1.mono hBsub, fun w hw => hα.2 w (hBsub hw)⟩ hlaw
  have h1 := ae_of_ae_map hP.aemeasurable htrav
  have h2 := ae_of_ae_map measurable_snd.aemeasurable h1
  have h3 := ae_of_ae_map hmeas h2
  filter_upwards [h3] with x hx _ _ _ _ _ _ _ _ _ _ K hK hKn hKt hAr u v huv0 huv hv1
  refine hx K hK hKn hKt ?_ u v huv0 huv hv1
  have hAsub : points (exitBall qa) ⊆ points (exitBall qb) := fun w hw =>
    hAB.2 (subset_closure hw)
  have hEf' : points (exitBall qe) ⊆ f '' points N.middle.inside :=
    (subset_closure.trans hEf.2).trans hff
  have hid := exit_field_coord (U := U) (M := N.middle.inside) (E := exitBall qe)
    (A := exitBall qa) (F := exitChart e c o) (z0 := z0) (α := α) (χ := chi k)
    (W := points N.middle.inside) (N.middle.inside).isOpen subset_rfl hFd hFi hα hEf'
    (hAsub.trans hBsub) (fun w hw => hfB (hAsub hw)) (o.fromExit N p c x).2
  rw [hid]
  exact hAr

end IGBlueprint.Lib.N27_5
