import IGBlueprint.Lib.N27_5ExitStepNest
import IGBlueprint.Lib.N27_5ExitTravel
import IGBlueprint.Lib.N27_5ExitIdent
import IGBlueprint.Lib.N27_5ExitLocal
import IGBlueprint.Lib.N27_5ExitCurve
import IGBlueprint.Lib.N27_5ExitShift
import IGBlueprint.Lib.N29_1Deck

/-!
# The recorded arc at one point of a simple stretch

Fix a fibre over the ray at a cut `c`. If the finitely many openings shine, the travel rule holds
and the target field is local, then every point of a simple stretch after `c` carries a recorded
arc of the target field with rational ends.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real NNReal

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib N20_0 N4_3Rep

/-- Three concentric rational disks around a point of an open set. -/
theorem exit_three_balls {S : Set ℂ} (hS : IsOpen S) {z : ℂ} (hz : z ∈ S) :
    ∃ q : ℚ × ℚ × ℚ, 0 < q.2.2 ∧ z ∈ ball (⟨q.1, q.2.1⟩ : ℂ) q.2.2 ∧
      closedBall (⟨q.1, q.2.1⟩ : ℂ) (3 * q.2.2) ⊆ S := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hS z hz
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show δ / 8 < δ / 6 by linarith)
  have hr : (0 : ℝ) < r := by linarith
  obtain ⟨a, ha⟩ := exists_rat_near z.re (show (0 : ℝ) < r / 4 by linarith)
  obtain ⟨b, hb⟩ := exists_rat_near z.im (show (0 : ℝ) < r / 4 by linarith)
  have hd : dist z (⟨a, b⟩ : ℂ) < r / 2 := by
    rw [Complex.dist_eq]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 : |(z - (⟨a, b⟩ : ℂ)).re| < (r : ℝ) / 4 := by simpa using ha
    have h2 : |(z - (⟨a, b⟩ : ℂ)).im| < (r : ℝ) / 4 := by simpa using hb
    linarith
  refine ⟨(a, b, r), by exact_mod_cast hr, lt_of_lt_of_le hd (show (r : ℝ) / 2 ≤ (r : ℝ) by linarith), ?_⟩
  intro y hy
  apply hball
  rw [mem_ball]
  have h1 := dist_triangle y (⟨a, b⟩ : ℂ) z
  rw [dist_comm (⟨a, b⟩ : ℂ) z] at h1
  have h2 : dist y (⟨a, b⟩ : ℂ) ≤ 3 * r := mem_closedBall.1 hy
  linarith

/-- A disk whose closure lies in a window lies compactly inside it. -/
theorem exit_insideCompactly_ball {q : ℚ × ℚ × ℚ} {W : Window}
    (h : closedBall (⟨q.1, q.2.1⟩ : ℂ) q.2.2 ⊆ points W) : insideCompactly (exitBall q) W := by
  have h1 : closure (points (exitBall q)) ⊆ closedBall (⟨q.1, q.2.1⟩ : ℂ) q.2.2 := by
    rw [points_exitBall]
    exact closure_ball_subset_closedBall
  exact ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure h1, h1.trans h⟩

/-- **The recorded arc at one point.** -/
theorem exit_step {k : ℝ} {R : Test} {p : Seed} (hp : p.good) (hpk : p.q = k)
    {U V Δ : Window} (hVU : V ≤ U) {l : Sheet} (hover : l.«over» Δ)
    (hΔU : ∀ w ∈ points Δ, w - l.z ∈ points U)
    {e : PlaneRay} {c w : ℝ} {x : ExitPair U}
    (hc : x.1 ∈ planeCont) (hstop : x.1.stoppedAt V)
    (hadm : x.1.admissibleTo (x.1.exitTime V))
    (hcw : c < w) (hwT : w < x.1.exitTime V) (habs : x.1.absolute c = e)
    (he : reciprocalDisk (e.trace c) c (e.inv c)) (hX : e.X c ∈ Ioo 0 fullTurn)
    (hinj : InjOn x.1.η (Icc c w)) (hdis : Disjoint (x.1.η '' Ioc c w) (x.1.trace c))
    (htip : ∀ t ≤ x.1.exitTime V, Complex.exp (x.1.tipLog t) = x.1.η t)
    (hΔ : ∀ t ∈ Icc c w, x.1.η t + l.z ∈ points Δ)
    {j : ℤ} (hmark : l.log (e.η c + l.z) = deck j (e.tipLog c))
    (hshine : ∀ (i : ExitIdx)
      (h : ExitHyp k (exitOpening (e.U c) (e.V c) p.ρ i.1) i.2.1 i.2.2 (localCoord (e.inv c)) V),
      Shines R ((exitOpening (e.U c) (e.V c) p.ρ i.1).fromExit (exitNest h) p c x))
    (htravel : ∀ (i : ExitIdx)
      (h : ExitHyp k (exitOpening (e.U c) (e.V c) p.ρ i.1) i.2.1 i.2.2 (localCoord (e.inv c)) V)
      (j : ℤ) (qa qb qe qm qf : ℚ × ℚ × ℚ),
      0 < qa.2.2 → 0 < qe.2.2 → 0 < qm.2.2 → 0 < qf.2.2 →
      insideCompactly (exitBall qa) (exitBall qb) →
      points (exitBall qb) ⊆ points (exitNest h).middle.inside →
      MapsTo (fun w => exitChart e c (exitOpening (e.U c) (e.V c) p.ρ i.1) w + l.z)
        (points (exitBall qb)) (points (exitBall qe)) →
      insideCompactly (exitBall qe) (exitBall qm) →
      insideCompactly (exitBall qm) (exitBall qf) →
      points (exitBall qf) ⊆
        (fun w => exitChart e c (exitOpening (e.U c) (e.V c) p.ρ i.1) w + l.z) ''
          points (exitNest h).middle.inside →
      ∀ K : Curve, K.Simple → K.Nontrivial → K.trace ⊆ onSphere (exitBall qa) →
        AreaHit R (restrictField (exitBall qa)
          ((exitOpening (e.U c) (e.V c) p.ρ i.1).fromExit (exitNest h) p c x).2) K →
        ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
          AreaHit R (pullAdd (U := (exitNest h).middle.inside) (exitBall qe)
              (invFunOn (fun w => exitChart e c (exitOpening (e.U c) (e.V c) p.ρ i.1) w + l.z)
                (points (exitNest h).middle.inside))
              (fun y => chi k * (exitArg e c (exitOpening (e.U c) (e.V c) p.ρ i.1) (exitNest h)
                (invFunOn (fun w => exitChart e c (exitOpening (e.U c) (e.V c) p.ρ i.1) w + l.z)
                  (points (exitNest h).middle.inside) y) + j * fullTurn))
              ((exitOpening (e.U c) (e.V c) p.ρ i.1).fromExit (exitNest h) p c x).2)
            ((K.part u v).map (atInfinity
              (fun w => exitChart e c (exitOpening (e.U c) (e.V c) p.ρ i.1) w + l.z))))
    (hloc : ∀ (qa qb : ℚ × ℚ × ℚ), 0 < qa.2.2 →
      insideCompactly (exitBall qa) (exitBall qb) → insideCompactly (exitBall qb) Δ →
      ∀ K : Curve, K.Simple → K.Nontrivial → K.trace ⊆ onSphere (exitBall qa) →
        AreaHit R (restrictField (exitBall qa) (exitTarget p l Δ j x.2)) K →
        ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → AreaHit R (exitTarget p l Δ j x.2) (K.part u v))
    {s : ℝ} (hs : s ∈ Ioo c w) {m : ℝ} (hm : m < s) :
    ∃ a b : ℚ, m < a ∧ c < a ∧ (a : ℝ) < s ∧ s < b ∧ (b : ℝ) < w ∧
      AreaHit R (exitTarget p l Δ j x.2)
        (Curve.ofFun fun t => pt (x.1.η (a + ((b : ℝ) - a) * t) + l.z)) := by
  have hU : e.U c = x.1.U c := by
    rw [← habs]
    change x.1.U (min c c) = x.1.U c
    rw [min_self]
  have hηc : e.η c = x.1.η c := by
    rw [← habs]
    change x.1.η (min c c) = x.1.η c
    rw [min_self]
  have htr : e.trace c = x.1.trace c := by
    rw [← habs]
    unfold PlaneRay.trace
    congr 1
    exact image_congr fun t ht => congrArg x.1.η (min_eq_right ht)
  have hinv : e.inv c = x.1.inv c := by
    unfold PlaneRay.inv
    rw [htr]
  obtain ⟨i, h, τ, γ, hγdef, hτdef, hτs, hγ0, hγc, hγi, hγH, hγf, hγin, hγout, hγτ, hFc⟩ :=
    exit_step_nest (k := k) hp hc hstop hadm hcw hwT hU hinv he hX hinj hdis hs
  set o := exitOpening (e.U c) (e.V c) p.ρ i.1 with hodef
  set D := exitNest h with hDdef
  obtain ⟨hu, -, -, -, -, -, -, hfit⟩ := exitNest_spec h
  have hgeo : x.1.geometricTo (x.1.exitTime V) := hadm.1
  set f : ℂ → ℂ := fun w => exitChart e c o w + l.z with hfdef
  set M : Set ℂ := points D.middle.inside with hMdef
  have hMo : IsOpen M := D.middle.inside.2
  have hMO : M ⊆ points D.outer.inside := by
    intro z hz
    have h1 := hu.2.1.2.2.2.2.2.2.1
    obtain ⟨y, hy, hyz⟩ := h1 (mem_image_of_mem pt hz)
    exact OnePoint.coe_injective hyz ▸ hy
  have hlift := exit_lift (e := e) (s := c) he hu D.outer.inside.2 Subset.rfl
  have hfd : DifferentiableOn ℂ f M := (hlift.1.mono hMO).add_const _
  have hfi : InjOn f M := fun a ha b hb hab =>
    exit_chart_injOn he hu (hMO ha) (hMO hb) (add_right_cancel hab)
  have hs0 : 0 < s - c := by linarith [hs.1]
  have hsw : s - c < w - c := by linarith [hs.2]
  have hτ0 : 0 < τ := hs0.trans hτs
  have hinM : ∀ t, 0 < t → t ≤ w - c → t ≤ τ → γ t ∈ M := fun t ht0 htw htτ =>
    exit_inner_middle hu.2.1 (hγin t ⟨ht0.le, htτ⟩) (hγH t ⟨ht0, htw⟩)
  have hfγ : ∀ t ∈ Icc 0 (w - c), f (γ t) = x.1.η (c + t) + l.z := fun t ht => by
    change exitChart e c o (γ t) + l.z = _
    rw [hγf t ht]
  set w0 := γ (s - c) with hw0def
  have hw0H : w0 ∈ H := hγH _ ⟨hs0, hsw.le⟩
  have hw0M : w0 ∈ M := hinM _ hs0 hsw.le hτs.le
  set S : Set ℂ := M ∩ f ⁻¹' points Δ with hSdef
  have hSo : IsOpen S := hfd.continuousOn.isOpen_inter_preimage hMo Δ.2
  have hγS : ∀ t ∈ Ioc 0 (s - c), γ t ∈ S := by
    intro t ht
    have htw : t ≤ w - c := ht.2.trans hsw.le
    refine ⟨hinM t ht.1 htw (ht.2.trans hτs.le), ?_⟩
    change f (γ t) ∈ points Δ
    rw [hfγ t ⟨ht.1.le, htw⟩]
    exact hΔ _ ⟨by linarith [ht.1], by linarith⟩
  have hw0S : w0 ∈ S := hγS _ ⟨hs0, le_rfl⟩
  have hfSo : IsOpen (f '' S) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨v, hv, rfl⟩
    have h1 : HasStrictDerivAt f (deriv f v) v :=
      (hfd.analyticAt (hMo.mem_nhds hv.1)).hasStrictDerivAt
    have h2 := QuantumZipper.CA.deriv_ne_zero_of_injOn hMo hfd hfi hv.1
    rw [← h1.map_nhds_eq h2]
    exact image_mem_map (hSo.mem_nhds hv)
  obtain ⟨qz, hqz, hzq, hball⟩ := exit_three_balls hfSo (mem_image_of_mem f hw0S)
  set c1 : ℂ := ⟨qz.1, qz.2.1⟩ with hc1
  have hqzR : (0 : ℝ) < qz.2.2 := by exact_mod_cast hqz
  set qe : ℚ × ℚ × ℚ := qz with hqe
  set qm : ℚ × ℚ × ℚ := (qz.1, qz.2.1, 2 * qz.2.2) with hqm
  set qf : ℚ × ℚ × ℚ := (qz.1, qz.2.1, 3 * qz.2.2) with hqf
  have hqmb : points (exitBall qm) = ball c1 (2 * qz.2.2) := by
    rw [points_exitBall]
    simp [qm, c1]
  have hqfb : points (exitBall qf) = ball c1 (3 * qz.2.2) := by
    rw [points_exitBall]
    simp [qf, c1]
  have hqeb : points (exitBall qe) = ball c1 qz.2.2 := points_exitBall _
  have hfSΔ : f '' S ⊆ points Δ := by
    rintro _ ⟨v, hv, rfl⟩
    exact hv.2
  have hTo : IsOpen (M ∩ f ⁻¹' (points Δ ∩ ball c1 qz.2.2)) :=
    hfd.continuousOn.isOpen_inter_preimage hMo (Δ.2.inter isOpen_ball)
  have hw0T : w0 ∈ M ∩ f ⁻¹' (points Δ ∩ ball c1 qz.2.2) := ⟨hw0M, hw0S.2, hzq⟩
  obtain ⟨qw, hqw, hwq, hball2⟩ := exit_three_balls hTo hw0T
  set c2 : ℂ := ⟨qw.1, qw.2.1⟩ with hc2
  have hqwR : (0 : ℝ) < qw.2.2 := by exact_mod_cast hqw
  set qa : ℚ × ℚ × ℚ := qw with hqa
  set qb : ℚ × ℚ × ℚ := (qw.1, qw.2.1, 2 * qw.2.2) with hqb
  have hqab : points (exitBall qa) = ball c2 qw.2.2 := points_exitBall _
  have hqbb : points (exitBall qb) = ball c2 (2 * qw.2.2) := by
    rw [points_exitBall]
    simp [qb, c2]
  have hqbT : ball c2 (2 * qw.2.2) ⊆ M ∩ f ⁻¹' (points Δ ∩ ball c1 qz.2.2) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hball2
  have hqbM : points (exitBall qb) ⊆ M := by
    rw [hqbb]
    exact fun y hy => (hqbT hy).1
  have hqaqb : insideCompactly (exitBall qa) (exitBall qb) := by
    refine exit_insideCompactly_ball ?_
    rw [hqbb]
    exact closedBall_subset_ball (by linarith)
  have hfqb : MapsTo f (points (exitBall qb)) (points (exitBall qe)) := by
    rw [hqbb, hqeb]
    exact fun y hy => (hqbT hy).2.2
  have hqeqm : insideCompactly (exitBall qe) (exitBall qm) := by
    refine exit_insideCompactly_ball ?_
    rw [hqmb]
    exact closedBall_subset_ball (by change (qz.2.2 : ℝ) < _; linarith)
  have hqmqf : insideCompactly (exitBall qm) (exitBall qf) := by
    refine exit_insideCompactly_ball ?_
    rw [hqfb]
    have e1 : closedBall (⟨qm.1, qm.2.1⟩ : ℂ) qm.2.2 = closedBall c1 (2 * qz.2.2) := by
      simp [qm, c1]
    rw [e1]
    exact closedBall_subset_ball (by linarith)
  have hqmΔ : insideCompactly (exitBall qm) Δ := by
    refine exit_insideCompactly_ball ?_
    have e1 : closedBall (⟨qm.1, qm.2.1⟩ : ℂ) qm.2.2 = closedBall c1 (2 * qz.2.2) := by
      simp [qm, c1]
    rw [e1]
    exact (closedBall_subset_closedBall (by linarith)).trans (hball.trans hfSΔ)
  have hqfS : ball c1 (3 * qz.2.2) ⊆ f '' S := ball_subset_closedBall.trans hball
  have hqfM : points (exitBall qf) ⊆ f '' M := by
    rw [hqfb]
    exact hqfS.trans (image_mono inter_subset_left)
  -- the component of the preimage through the point
  set W : Set ℂ := connectedComponentIn S w0 with hWdef
  have hWo : IsOpen W := hSo.connectedComponentIn
  have hWS : W ⊆ S := connectedComponentIn_subset _ _
  have hWM : W ⊆ M := hWS.trans inter_subset_left
  have hγW : γ '' Ioc 0 (s - c) ⊆ W := by
    refine (isPreconnected_Ioc.image γ (hγc.mono fun t ht => ⟨ht.1.le, ht.2.trans hsw.le⟩))
      |>.subset_connectedComponentIn (mem_image_of_mem γ ⟨hs0, le_rfl⟩) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hγS t ht
  have h0W : (0 : ℂ) ∈ closure W := by
    have h1 : ContinuousWithinAt γ (Ioc 0 (s - c)) 0 :=
      (hγc 0 ⟨le_rfl, hs0.le.trans hsw.le⟩).mono fun t ht => ⟨ht.1.le, ht.2.trans hsw.le⟩
    have h2 : (0 : ℝ) ∈ closure (Ioc 0 (s - c)) := by
      rw [closure_Ioc hs0.ne]
      exact ⟨le_rfl, hs0.le⟩
    have h3 := h1.mem_closure_image h2
    rw [hγ0] at h3
    exact closure_mono hγW h3
  have hqbW : ball c2 (2 * qw.2.2) ⊆ W :=
    (convex_ball c2 _).isPreconnected.subset_connectedComponentIn
      (ball_subset_ball (by linarith) hwq) fun y hy => ⟨(hqbT hy).1, (hqbT hy).2.1⟩
  have hgf : ∀ v ∈ M, invFunOn f M (f v) = v := fun v hv => hfi.leftInvOn_invFunOn hv
  have hgW : invFunOn f M '' ball c1 (3 * qz.2.2) ⊆ W := by
    refine ((convex_ball c1 _).isPreconnected.image _
      ((exit_differentiableOn_inv hMo hfd hfi).continuousOn.mono
        (hqfS.trans (image_mono inter_subset_left)))).subset_connectedComponentIn ?_ ?_
    · exact ⟨f w0, ball_subset_ball (by linarith) hzq, hgf w0 hw0M⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hqfS hy
      rw [hgf v hv.1]
      exact hv
  have hqeW : points (exitBall qe) ⊆ f '' W := by
    rw [hqeb]
    intro y hy
    have h3 : y ∈ ball c1 (3 * qz.2.2) := ball_subset_ball (by linarith) hy
    obtain ⟨v, hv, hvy⟩ := hqfS h3
    refine ⟨v, ?_, hvy⟩
    refine hgW ⟨y, h3, ?_⟩
    rw [← hvy, hgf v hv.1]
  -- the shining experiment at the pulled-back point
  set y1 := o.fromExit D p c x with hy1
  set F : ℝ → Sph := fun z => pt (γ (τ * z)) with hFdef
  have hy11 : y1.1 = Curve.ofFun F := by
    subst hγdef hτdef
    rfl
  set u0 : ℝ := (s - c) / τ with hu0def
  have hu0 : u0 ∈ unitInterval := ⟨(div_pos hs0 hτ0).le, (div_le_one hτ0).2 hτs.le⟩
  have hFu0 : F u0 = pt w0 := by
    change pt (γ (τ * ((s - c) / τ))) = pt w0
    rw [mul_div_cancel₀ _ hτ0.ne']
  have hF0 : F 0 = pt 0 := by
    change pt (γ (τ * 0)) = pt 0
    rw [mul_zero, hγ0]
  have hne0 : F 0 ≠ F u0 := by
    rw [hF0, hFu0]
    intro h1
    have h2 : (0 : ℂ) = w0 := OnePoint.coe_injective h1
    have h3 : 0 < w0.im := hw0H
    rw [← h2] at h3
    simp at h3
  have hne1 : F u0 ≠ F 1 := by
    intro h1
    have h2 : F 1 ∈ D.inner.edge.trace := by
      change pt (γ (τ * 1)) ∈ _
      rw [mul_one]
      exact hγτ
    rw [← h1, hFu0] at h2
    exact hγout (s - c) ⟨hs0.le, le_rfl⟩ h2
  have hclock := exit_clock_pos hFc unitInterval.zero_mem hu0 hne0
  set P := N5_2.rawOf F with hPdef
  have hrun : ∀ v : unitInterval, y1.1.run (Phi P v) = F v := fun v => by
    rw [hy11]
    exact N5_2.run_Phi hFc hclock v
  set t0 : unitInterval := Phi P ⟨u0, hu0⟩ with ht0def
  have ht00 : (0 : ℝ) < t0 := by
    refine lt_of_le_of_ne t0.2.1 fun h1 => hne0 ?_
    have h2 : t0 = Phi P 0 := by
      rw [Phi_zero P hclock]
      exact Subtype.ext h1.symm
    have h3 := hrun ⟨u0, hu0⟩
    rw [← ht0def, h2, hrun 0] at h3
    exact h3
  have ht01 : (t0 : ℝ) < 1 := by
    refine lt_of_le_of_ne t0.2.2 fun h1 => hne1 ?_
    have h2 : t0 = Phi P 1 := by
      rw [Phi_one P hclock]
      exact Subtype.ext h1
    have h3 := hrun ⟨u0, hu0⟩
    rw [← ht0def, h2, hrun 1] at h3
    exact h3.symm
  have hw0a : w0 ∈ points (exitBall qa) := by
    rw [hqab]
    exact hwq
  have hqaM : insideCompactly (exitBall qa) D.middle.inside := by
    refine exit_insideCompactly_ball ?_
    exact (closedBall_subset_closedBall (by change (qw.2.2 : ℝ) ≤ _; linarith)).trans
      (hball2.trans inter_subset_left)
  have hrunmem : y1.1.run t0 ∈ onSphere (exitBall qa) := by
    rw [ht0def, hrun, hFu0]
    exact mem_image_of_mem _ hw0a
  obtain ⟨r1, s1, hr1, hr1t, hts1, hs11, hmaps, hinj1, hhit⟩ :=
    hshine i h (exitBall qa) ⟨qw.1, qw.2.1, qw.2.2, hqw, rfl⟩ hqaM t0 ⟨ht00, ht01⟩ hrunmem
  change MapsTo y1.1.run (Icc (r1 : ℝ) s1) (onSphere (exitBall qa)) at hmaps
  change InjOn y1.1.run (Icc (r1 : ℝ) s1) at hinj1
  change AreaHit R (restrictField (exitBall qa) y1.2) (y1.1.part r1 s1) at hhit
  have hr1R : (0 : ℝ) < r1 := by exact_mod_cast hr1
  have hs1R : (s1 : ℝ) < 1 := by exact_mod_cast hs11
  have hrs : (r1 : ℝ) < s1 := hr1t.trans hts1
  have hds : (0 : ℝ) < s1 - r1 := by linarith
  set H1 : ℝ → Sph := fun z => y1.1.run (r1 + ((s1 : ℝ) - r1) * z) with hH1def
  have haff : MapsTo (fun z : ℝ => (r1 : ℝ) + ((s1 : ℝ) - r1) * z) unitInterval
      (Icc (r1 : ℝ) s1) := by
    intro z hz
    have h1 := mul_nonneg hds.le hz.1
    have h2 := mul_le_of_le_one_right hds.le hz.2
    exact ⟨by linarith, by linarith⟩
  have hrsI : Icc (r1 : ℝ) s1 ⊆ unitInterval := fun z hz =>
    ⟨hr1R.le.trans hz.1, hz.2.trans hs1R.le⟩
  have hH1c : ContinuousOn H1 unitInterval :=
    (N1_2.continuousOn_run y1.1).comp (by fun_prop) (haff.mono_right hrsI)
  have hH1i : InjOn H1 unitInterval := by
    intro a ha b hb hab
    have h1 := hinj1 (haff ha) (haff hb) hab
    exact mul_left_cancel₀ hds.ne' (add_left_cancel h1)
  have h01 : H1 0 ≠ H1 1 := fun h1 =>
    zero_ne_one (hH1i unitInterval.zero_mem unitInterval.one_mem h1)
  set K : Curve := y1.1.part r1 s1 with hKdef
  have hKH : K = Curve.ofFun H1 := rfl
  have hKs : K.Simple := hKH ▸ exit_simple_ofFun hH1c hH1i
  have hKn : K.Nontrivial :=
    hKH ▸ exit_nontrivial_ofFun hH1c unitInterval.zero_mem unitInterval.one_mem h01
  have hKt : K.trace ⊆ onSphere (exitBall qa) := by
    rw [hKH, N5_2.trace_ofFun hH1c]
    rintro _ ⟨z, hz, rfl⟩
    exact hmaps (haff hz)
  -- rational times near the point
  have hopen : IsOpen {v : unitInterval | ((Phi P v : unitInterval) : ℝ) ∈ Ioo (r1 : ℝ) s1} :=
    isOpen_Ioo.preimage (continuous_subtype_val.comp (Phi_continuous P))
  obtain ⟨δ, hδ, hδP⟩ := Metric.isOpen_iff.1 hopen ⟨u0, hu0⟩ ⟨hr1t, hts1⟩
  have hτδ : 0 < τ * δ := mul_pos hτ0 hδ
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn
    (show max (max m c) (s - τ * δ) < s from
      max_lt (max_lt hm hs.1) (by linarith))
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn
    (show s < min (min w (s + τ * δ)) (c + τ) from
      lt_min (lt_min hs.2 (by linarith)) (by linarith))
  have ham : m < (a : ℝ) := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt ha1)
  have hac : c < (a : ℝ) := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt ha1)
  have haδ : s - τ * δ < (a : ℝ) := (le_max_right _ _).trans_lt ha1
  have hbw : (b : ℝ) < w := hb2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hbδ : (b : ℝ) < s + τ * δ := hb2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hbτ : (b : ℝ) < c + τ := hb2.trans_le (min_le_right _ _)
  have hab : (a : ℝ) < b := ha2.trans hb1
  have huI : ∀ y : ℝ, c < y → y < c + τ → (y - c) / τ ∈ unitInterval := fun y h1 h2 =>
    ⟨(div_pos (by linarith) hτ0).le, (div_le_one hτ0).2 (by linarith)⟩
  set u1 : unitInterval := ⟨((a : ℝ) - c) / τ, huI a hac (hab.trans hbτ)⟩ with hu1def
  set u2 : unitInterval := ⟨((b : ℝ) - c) / τ, huI b (hac.trans hab) hbτ⟩ with hu2def
  have hnear : ∀ v : unitInterval, (u1 : ℝ) ≤ v → (v : ℝ) ≤ u2 →
      ((Phi P v : unitInterval) : ℝ) ∈ Ioo (r1 : ℝ) s1 := by
    intro v h1 h2
    apply hδP
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |(v : ℝ) - (s - c) / τ| < δ
    have h3 : (s - c) / τ - δ < ((a : ℝ) - c) / τ := by
      rw [lt_div_iff₀ hτ0, sub_mul, div_mul_cancel₀ _ hτ0.ne']
      linarith
    have h4 : ((b : ℝ) - c) / τ < (s - c) / τ + δ := by
      rw [div_lt_iff₀ hτ0, add_mul, div_mul_cancel₀ _ hτ0.ne']
      linarith
    change ((a : ℝ) - c) / τ ≤ (v : ℝ) at h1
    change (v : ℝ) ≤ ((b : ℝ) - c) / τ at h2
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hu12 : (u1 : ℝ) ≤ u2 := by
    change ((a : ℝ) - c) / τ ≤ ((b : ℝ) - c) / τ
    exact div_le_div_of_nonneg_right (by linarith) hτ0.le
  have hP1 := hnear u1 le_rfl hu12
  have hP2 := hnear u2 hu12 le_rfl
  have hta : (a : ℝ) - c ∈ Icc 0 (w - c) := ⟨by linarith, by linarith⟩
  have htb : (b : ℝ) - c ∈ Icc 0 (w - c) := ⟨by linarith, by linarith⟩
  have hFu1 : F u1 = pt (γ ((a : ℝ) - c)) := by
    change pt (γ (τ * (((a : ℝ) - c) / τ))) = _
    rw [mul_div_cancel₀ _ hτ0.ne']
  have hFu2 : F u2 = pt (γ ((b : ℝ) - c)) := by
    change pt (γ (τ * (((b : ℝ) - c) / τ))) = _
    rw [mul_div_cancel₀ _ hτ0.ne']
  have hF12 : F u1 ≠ F u2 := by
    rw [hFu1, hFu2]
    intro h1
    have h2 := hγi hta htb (OnePoint.coe_injective h1)
    linarith
  have hPlt : ((Phi P u1 : unitInterval) : ℝ) < Phi P u2 := by
    refine lt_of_le_of_ne (Phi_mono P (show u1 ≤ u2 from hu12)) fun h1 => hF12 ?_
    rw [← hrun u1, ← hrun u2, h1]
  set h1 : ℝ := (((Phi P u1 : unitInterval) : ℝ) - r1) / (s1 - r1) with hh1
  set h2 : ℝ := (((Phi P u2 : unitInterval) : ℝ) - r1) / (s1 - r1) with hh2
  have hh10 : 0 ≤ h1 := (div_pos (by linarith [hP1.1]) hds).le
  have hh12 : h1 < h2 := div_lt_div_of_pos_right (by linarith) hds
  have hh21 : h2 ≤ 1 := (div_le_one hds).2 (by linarith [hP2.2])
  have e1 : (r1 : ℝ) + ((s1 : ℝ) - r1) * h1 = (Phi P u1 : unitInterval) := by
    rw [hh1, mul_div_cancel₀ _ hds.ne']
    ring
  have e2 : (r1 : ℝ) + ((s1 : ℝ) - r1) * h2 = (Phi P u2 : unitInterval) := by
    rw [hh2, mul_div_cancel₀ _ hds.ne']
    ring
  have hH12 : H1 h1 ≠ H1 h2 := by
    change y1.1.run _ ≠ y1.1.run _
    rw [e1, e2, hrun, hrun]
    exact hF12
  obtain ⟨u', v', hu'0, hu'v, hv'1, hpart⟩ := exit_exists_part hH1c hh10 hh12 hh21 hH12
  set Γ : ℝ → Sph := fun z => pt (γ (((a : ℝ) - c) + ((b : ℝ) - a) * z)) with hΓdef
  have hKpart : K.part u' v' = Curve.ofFun Γ := by
    have h3 : Curve.ofFun (fun z => H1 (h1 + (h2 - h1) * z)) =
        y1.1.part (Phi P u1) (Phi P u2) := by
      unfold Curve.part
      congr 1
      funext z
      change y1.1.run _ = y1.1.run _
      congr 1
      rw [← e1, ← e2]
      ring
    have h4 : y1.1.part (Phi P u1) (Phi P u2) =
        Curve.ofFun (fun z => F ((u1 : ℝ) + ((u2 : ℝ) - u1) * z)) := by
      rw [hy11]
      exact exit_part_between hFc hclock u1 u2 hPlt
    rw [hKH, hpart, h3, h4]
    congr 1
    funext z
    change pt (γ (τ * (((a : ℝ) - c) / τ + (((b : ℝ) - c) / τ - ((a : ℝ) - c) / τ) * z))) = _
    change _ = pt (γ (((a : ℝ) - c) + ((b : ℝ) - a) * z))
    congr 2
    field_simp
    ring
  have htr1 := htravel i h j qa qb qe qm qf hqw hqz (show (0 : ℚ) < 2 * qz.2.2 by linarith)
    (show (0 : ℚ) < 3 * qz.2.2 by linarith)
    hqaqb hqbM hfqb hqeqm hqmqf hqfM K hKs hKn hKt hhit u' v' hu'0 hu'v hv'1
  -- the physical arc
  have htI : ∀ z ∈ unitInterval, ((a : ℝ) - c) + ((b : ℝ) - a) * z ∈
      Icc ((a : ℝ) - c) ((b : ℝ) - c) := by
    intro z hz
    have h3 := mul_nonneg (sub_nonneg.2 hab.le) hz.1
    have h4 := mul_le_of_le_one_right (sub_nonneg.2 hab.le) hz.2
    exact ⟨by linarith, by linarith⟩
  have hsub : Icc ((a : ℝ) - c) ((b : ℝ) - c) ⊆ Icc 0 (w - c) := fun t ht =>
    ⟨hta.1.trans ht.1, ht.2.trans htb.2⟩
  have htM : ∀ t ∈ Icc ((a : ℝ) - c) ((b : ℝ) - c), γ t ∈ M := fun t ht =>
    hinM t (by linarith [ht.1]) (hsub ht).2 (by linarith [ht.2])
  set G2 : ℝ → Sph := fun z => pt (x.1.η (a + ((b : ℝ) - a) * z) + l.z) with hG2def
  have hmapK : (K.part u' v').map (atInfinity f) = Curve.ofFun G2 := by
    rw [hKpart]
    have hcomp : IsCompact (pt '' (γ '' Icc ((a : ℝ) - c) ((b : ℝ) - c))) :=
      (isCompact_Icc.image_of_continuousOn (hγc.mono hsub)).image OnePoint.continuous_coe
    have hcont : ContinuousOn (atInfinity f) (pt '' (γ '' Icc ((a : ℝ) - c) ((b : ℝ) - c))) := by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      refine OnePoint.continuousAt_coe.2 ?_
      change ContinuousAt (fun y : ℂ => pt (f y)) (γ t)
      exact OnePoint.continuous_coe.continuousAt.comp
        (hfd.continuousOn.continuousAt (hMo.mem_nhds (htM t ht)))
    have hΓc : ContinuousOn Γ unitInterval :=
      OnePoint.continuous_coe.comp_continuousOn
        ((hγc.mono hsub).comp (by fun_prop) htI)
    have hΓm : MapsTo Γ unitInterval (pt '' (γ '' Icc ((a : ℝ) - c) ((b : ℝ) - c))) :=
      fun z hz => mem_image_of_mem _ (mem_image_of_mem _ (htI z hz))
    rw [N4_1.map_ofFun_closed hcomp hcont hΓc hΓm]
    refine N1_2.ofFun_congr fun z hz => ?_
    change pt (f (γ (((a : ℝ) - c) + ((b : ℝ) - a) * z))) = G2 z
    rw [hfγ _ (hsub (htI z hz))]
    change _ = pt (x.1.η (a + ((b : ℝ) - a) * z) + l.z)
    congr 3
    ring
  rw [hmapK] at htr1
  -- the field identity
  set βe : ℂ → ℝ := fun w => -p.A * (exitLog e c o D w).im - p.b * (exitLog e c o D w).re -
    chi p.q * exitArg e c o D w with hβedef
  have hfield : y1.2 = pullAdd D.middle.inside (exitChart e c o) βe x.2 :=
    exit_field habs he hp (o := o) (N := D) rfl hu
  set β1 : ℂ → ℝ := fun v => l.insertion p v + j * p.r with hβ1def
  have hβ1 : ContinuousOn β1 (points Δ) := by
    have h3 := hover.1.continuousOn
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h3)).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h3))).add continuousOn_const
  have hshift : exitTarget p l Δ j x.2 = pullAdd (U := U) Δ (fun w => w - l.z) β1 x.2 :=
    exit_shift_pull l.z hΔU (l.insertion p) β1 ((j : ℝ) * p.r) hβ1 (fun _ _ => rfl) x.2
  have hWN : W ⊆ points D.outer.inside := hWM.trans hMO
  have hat : e.atTip c := by
    have h3 := (hgeo.2.2.2 c (hcw.le.trans hwT.le)).2.1
    refine ⟨he, ?_⟩
    have h4 : e.w c = x.1.w c := by
      unfold PlaneRay.w
      rw [hU]
    rw [hinv, h4, hηc]
    exact h3.2
  have hηne : e.η c ≠ 0 := by
    rw [hηc, ← htip c (hcw.le.trans hwT.le)]
    exact Complex.exp_ne_zero _
  have hsheet := exit_sheet_log hat hηne (o := o) (N := D) (p := p) rfl hu (l := l) hover
    (j := j) hmark (by rw [hηc]; exact hΔ c ⟨le_rfl, hcw.le⟩) (W := W)
    isPreconnected_connectedComponentIn h0W hWN (fun v hv => (hWS hv).2)
  have hβe : ContinuousOn βe M := by
    have h3 := (exit_continuousOn_log he hu).mono hMO
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h3)).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h3))).sub
      (continuousOn_const.mul (hlift.2.1.mono hMO))
  have hfU : MapsTo (exitChart e c o) M (points U) := fun v hv =>
    hVU (hfit (subset_closure (hMO hv)))
  have hlW : Lift W (fun v => exitChart e c o v + l.z)
      (fun v => exitArg e c o D v + j * fullTurn) := by
    refine ⟨(hlift.2.1.mono hWN).add continuousOn_const, fun z hz => ?_⟩
    rw [deriv_add_const]
    exact (N29_1.argOf_add_int_mul j).2 (hlift.2.2 z (hWN hz))
  have hid : ∀ v ∈ W, exitChart e c o v + l.z ∈ points Δ →
      β1 (exitChart e c o v + l.z) = βe v + chi k * (exitArg e c o D v + j * fullTurn) := by
    intro v hv _
    rw [← hpk]
    exact exit_beta_id (hsheet v hv)
  have hpull := exit_field_pull (U := U) (M := D.middle.inside) (D := Δ) (F := exitChart e c o)
    (z0 := l.z) (α := fun v => exitArg e c o D v + j * fullTurn) (βe := βe) (β1 := β1)
    (χ := chi k) (W := W) hWo hWM (hlift.1.mono hMO)
    ((exit_chart_injOn he hu).mono hMO) hfU hβe hΔU hβ1 hlW hid (E := exitBall qe)
    (hqeW.trans (image_mono hWS |>.trans hfSΔ)) hqeW x.2
  have hhit' : AreaHit R (restrictField (exitBall qe) (exitTarget p l Δ j x.2))
      (Curve.ofFun G2) := by
    have h3 : EqOn (invFunOn f W) (invFunOn f M) (points (exitBall qe)) := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := hqeW hy
      rw [(hfi.mono hWM).leftInvOn_invFunOn hv, hgf v (hWM hv)]
    rw [hshift, hpull, ← hfield]
    rw [N4_6FieldRead.pullAdd_congr_on (U := D.middle.inside) (V := exitBall qe) y1.2 h3
      (b := fun y => chi k * (exitArg e c o D (invFunOn f M y) + j * fullTurn))
      (fun y hy => by
        change chi k * (exitArg e c o D (invFunOn f W y) + j * fullTurn) = _
        rw [h3 hy])]
    exact htr1
  -- locality
  have hηc' : ContinuousOn x.1.η (Iic (x.1.exitTime V)) := hgeo.2.2.1
  have htI2 : ∀ z ∈ unitInterval, (a : ℝ) + ((b : ℝ) - a) * z ∈ Icc c w := by
    intro z hz
    have h3 := htI z hz
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hG2c : ContinuousOn G2 unitInterval := by
    refine OnePoint.continuous_coe.comp_continuousOn (ContinuousOn.add ?_ continuousOn_const)
    exact hηc'.comp (by fun_prop) fun z hz => (htI2 z hz).2.trans hwT.le
  have hG2i : InjOn G2 unitInterval := by
    intro y hy z hz hyz
    have h3 := hinj (htI2 y hy) (htI2 z hz) (add_right_cancel (OnePoint.coe_injective hyz))
    exact mul_left_cancel₀ (sub_ne_zero.2 hab.ne') (add_left_cancel h3)
  have hG01 : G2 0 ≠ G2 1 := fun h3 =>
    zero_ne_one (hG2i unitInterval.zero_mem unitInterval.one_mem h3)
  have hG2t : (Curve.ofFun G2).trace ⊆ onSphere (exitBall qe) := by
    rw [N5_2.trace_ofFun hG2c]
    rintro _ ⟨z, hz, rfl⟩
    set t := ((a : ℝ) - c) + ((b : ℝ) - a) * z with htdef
    have ht := htI z hz
    have ht0 : 0 ≤ t := (hsub ht).1
    have htτ : t ≤ τ := by linarith [ht.2]
    set v : unitInterval := ⟨t / τ, div_nonneg ht0 hτ0.le, (div_le_one hτ0).2 htτ⟩ with hvdef
    have hv1 : (u1 : ℝ) ≤ v := div_le_div_of_nonneg_right ht.1 hτ0.le
    have hv2 : (v : ℝ) ≤ u2 := div_le_div_of_nonneg_right ht.2 hτ0.le
    have h3 : y1.1.run (Phi P v) ∈ onSphere (exitBall qa) := by
      have h4 := hnear v hv1 hv2
      exact hmaps ⟨h4.1.le, h4.2.le⟩
    have h5 : F v = pt (γ t) := by
      change pt (γ (τ * (t / τ))) = _
      rw [mul_div_cancel₀ _ hτ0.ne']
    rw [hrun, h5] at h3
    obtain ⟨y, hy, hyt⟩ := h3
    have h6 : γ t ∈ points (exitBall qb) := by
      rw [← OnePoint.coe_injective hyt, hqbb]
      rw [hqab] at hy
      exact ball_subset_ball (by linarith) hy
    have h7 := hfqb h6
    rw [hfγ t (hsub ht)] at h7
    have h8 : c + t = a + ((b : ℝ) - a) * z := by
      rw [htdef]
      ring
    rw [h8] at h7
    exact mem_image_of_mem _ h7
  obtain ⟨u'', v'', hu0'', huv'', hv1'', hpart2⟩ :=
    exit_exists_part hG2c le_rfl zero_lt_one le_rfl hG01
  have hfinal := hloc qe qm hqz hqeqm hqmΔ (Curve.ofFun G2) (exit_simple_ofFun hG2c hG2i)
    (exit_nontrivial_ofFun hG2c unitInterval.zero_mem unitInterval.one_mem hG01) hG2t hhit'
    u'' v'' hu0'' huv'' hv1''
  rw [hpart2] at hfinal
  have h9 : (fun z => G2 (0 + (1 - 0) * z)) = G2 := by
    funext z
    rw [zero_add, sub_zero, one_mul]
  rw [h9] at hfinal
  exact ⟨a, b, ham, hac, ha2, hb1, hbw, hfinal⟩

end IGBlueprint.Lib.N27_5
