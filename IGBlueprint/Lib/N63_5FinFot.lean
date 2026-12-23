import IGBlueprint.Lib.N63_5FinEnc

/-!
# Node 63.5: the foot of a stopped arm and the turn behind it

`par_of`: each bank of a clean host in the logarithmic coordinate, cut at its first stop. `foot_at`: this stop is a foot in the sense of node 68.3, at the
switch of the common disk. `rest_turn`: behind the foot the bank is in the lifted common disk, which is simply connected; so its turn about a point off the
closed common disk is that of the fresh shore.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (up up_cont up_ne up_inj)
open IGBlueprint.Lib.N7_3Fin (realPt_mem)
open IGBlueprint.Lib.N60_4Fin (map_comp map_congr)
open IGBlueprint.Lib.N56_9Fin (Ban ban_of arm_eq stopSet zero_nmem)
open IGBlueprint.Lib.N68_2Fin (Lft path)
open IGBlueprint.Lib.N68_3Fin (Foot low_lft)
open IGBlueprint.Lib.N5_3Fin (toRound ofRound)

variable {d : Host} {s : Side} {F : Sph → ℂ} {ρ : ℝ → ℝ} {T e : ℝ}

/-- **The banks of a clean host in the logarithmic coordinate**, cut at the first stop. -/
theorem par_of (h : Hs d) (hF : Lif d F) (h2 : N63_1Fin.twoShores d s) (R : Rd d s) (St : Stp d.K d.q d.g) :
    ∃ ρ T e, Par d s F (geometricBanks d.K .bare d.q d.g s) ρ T e ∧ T < 1 ∧
      stoppedArm d.K .bare d.q d.g s = ((geometricBanks d.K .bare d.q d.g s).part 0 T).map (coverIn d.q) := by
  have hq := h.S.q_mem
  obtain ⟨⟨A, a1, a2, a3, a4, a5, a6⟩, -, hrs⟩ := h2
  set Z := geometricBanks d.K .bare d.q d.g s with hZ
  have hB : Ban d.q Z := ban_of St.shape hq s
  have hsh := St.shape.2.2.2.2
  have z1 : Z.Simple := (hsh.1.1.1 s).1
  have z4 : Z.trace ⊆ closure half := fun x hx => hsh.1.2.2.1 (.inr (by cases s; exacts [.inl hx, .inr hx]))
  have e1 : actualArm d s = Z.map (Ch d) := by
    show (Z.map (coverOut d.q)).map d.outC = _
    have c1 : ContinuousOn (coverOut d.q) Z.trace := N17_2Rev.continuous_exchange.comp_continuousOn hB.cont
    have c2 : MapsTo (coverOut d.q) Z.trace (closure half) := fun x hx => N63_1Fin.exch_cl (cov_cl h (z4 hx))
    rw [map_comp c1 ((N63_1Fin.outC_cont h.X).mono (image_subset_iff.2 c2))]
    refine map_congr fun x _ => ?_
    show d.inC (exchange (exchange (coverIn d.q x))) = _
    rw [N63_1Fin.exch_exch]; rfl
  obtain ⟨ρ, T, e, P⟩ := exists_par h hF z1 hB.start hB.finish z4 hB.cont hrs.1 hrs.2.1 (final_cl hrs) a3 a2 a5 a4 (e1.symm.trans a6)
  obtain ⟨l1, -⟩ := law_time St.law s
  have hT := first_eq h hF P R l1
  refine ⟨ρ, T, e, P, ?_, ?_⟩
  · obtain ⟨t, ht, hst⟩ := l1
    exact (not_lt.1 fun h1 => no_early h hF P R ⟨ht.1, h1⟩ hst).trans_lt ht.2
  · rw [arm_eq hq hB St.law]
    show (Z.part 0 (Z.firstTime _)).map (coverIn d.q) = _
    rw [hT]

/-- **The first stop is a foot at the switch.** -/
theorem foot_at (h : Hs d) (hF : Lif d F) (P : Par d s F (geometricBanks d.K .bare d.q d.g s) ρ T e) (hT : T < 1)
    (ha : stoppedArm d.K .bare d.q d.g s = ((geometricBanks d.K .bare d.q d.g s).part 0 T).map (coverIn d.q)) :
    foot d s ≠ pole ∧ ∃ x, Cmd d (foot d s) = realPt x ∧ Foot d.K .bare d.q d.g s T (F (foot d s)).im x := by
  have hq := h.S.q_mem
  have mT : T ∈ Ioc (0 : ℝ) 1 := ⟨P.T0, P.T1⟩
  have hs : foot d s ≠ pole := fun h0 => by
    have h1 := P.top
    rw [h0, hF.inf, ← lg_pole, ← show (geometricBanks d.K .bare d.q d.g s).run 1 = pole from P.finish] at h1
    exact hT.ne (P.lg_inj mT ⟨zero_lt_one, le_rfl⟩ h1)
  have hJ := hF.foot_J h s
  have hr := hF.foot_line h hs
  obtain ⟨x, hx, hv⟩ := cov_ray hq hJ hr
  have hw : N57_2Fin.wp ((F (foot d s)).im : ℂ) = up ((F (foot d s)).im * Complex.I) := by rw [N57_2Fin.wp_up, mul_comm]
  obtain ⟨a1, a2⟩ := argH hq
  refine ⟨hs, x, ?_, ⟨P.T0, hT⟩, ha, ?_, ?_, hw ▸ hv, hx⟩
  · rw [← hv]; exact (hF.over_im (foot_cl d s) (hF.foot_re h s)).symm
  · rw [hw, ← P.lg_run mT, P.top, Lif.eq_im (hF.foot_re h s)]; simp
  · have h1 : 0 < s.opp.sign * (F (foot d s)).im := hr
    refine ⟨h1, ?_⟩
    have h2 := hJ.1
    have h3 := hJ.2
    cases s
    · simp only [Side.opp, Side.sign] at h1 ⊢; linarith
    · simp only [Side.opp, Side.sign] at h1 ⊢; linarith

/-- **An argument on the closed half-plane** of a function without zeros. -/
theorem arg_cl {G : Sph → ℂ} (hG : ContinuousOn G (closure half)) (h0 : ∀ x ∈ closure half, G x ≠ 0) :
    ∃ A : Sph → ℝ, ContinuousOn A (closure half) ∧ ∀ x ∈ closure half, ArgOf (A x) (G x) := by
  have hcl : closure (D : Set ℂ) = closedBall 0 1 := closure_ball _ one_ne_zero
  have m1 : MapsTo ofRound (closure (D : Set ℂ)) (closure half) := fun z hz => N5_3Fin.ofRound_mem (mem_closedBall_zero_iff.1 (hcl ▸ hz))
  have m2 : MapsTo toRound (closure half) (closure (D : Set ℂ)) := fun x hx => hcl ▸ mem_closedBall_zero_iff.2 (N5_3Fin.norm_toRound hx)
  have z0 : (0 : ℂ) ∈ closure (D : Set ℂ) := hcl ▸ mem_closedBall_self zero_le_one
  obtain ⟨L, l1, -, l3⟩ := N23_1.exists_log_closedDisk (F := G ∘ ofRound) (hG.comp (hcl ▸ N5_3Fin.continuousOn_ofRound) m1) (fun z hz => h0 _ (m1 hz))
    (Complex.exp_log (h0 _ (m1 z0)))
  refine ⟨fun x => (L (toRound x)).im, Complex.continuous_im.comp_continuousOn (l1.comp N5_3Fin.continuousOn_toRound m2), fun x hx => ?_⟩
  have h1 := l3 _ (m2 hx)
  rw [Function.comp_apply, N5_3Fin.ofRound_toRound hx] at h1
  exact N31_7Fin.argOf_im h1

/-- **The turn of the bank behind its foot** is that of the fresh shore. -/
theorem rest_turn (h : Hs d) (hF : Lif d F) (P : Par d s F (geometricBanks d.K .bare d.q d.g s) ρ T e) (hs : foot d s ≠ pole) {x : ℝ}
    (hx : Cmd d (foot d s) = realPt x) {p : ℂ} (hp : p ∈ H) (hoff : ∀ y ∈ closure half, Cmd d y ≠ pt p) {a : ℝ → ℝ}
    (ha : Lft (path (geometricBanks d.K .bare d.q d.g) d.q s) p T 1 a) : a 1 - a T = N68_3Fin.low p (pt 0) - N68_3Fin.low p (realPt x) := by
  set Z := geometricBanks d.K .bare d.q d.g with hZ
  have hc := cmd_cont h
  have hv : ∀ y ∈ closure half, pt (value (Cmd d y)) = Cmd d y := fun y hy => N47_2Fin.pt_value (cmd_pole h hy)
  obtain ⟨A, A1, A2⟩ := arg_cl (G := fun y => value (Cmd d y) - p)
    (fun y hy => ((WindSwap.continuousAt_value (cmd_pole h hy)).comp_continuousWithinAt (hc y hy)).sub continuousWithinAt_const)
    fun y hy e => hoff y hy (by rw [← hv y hy, sub_eq_zero.1 e])
  have T1 := P.T1
  have hsub : ∀ t ∈ Icc T 1, t ∈ Ioc (0 : ℝ) 1 := fun t ht => ⟨P.T0.trans_le ht.1, ht.2⟩
  -- the point of the common disk
  have f1 : ContinuousOn (fun y => pt (F y)) (closure half) := OnePoint.continuous_coe.comp_continuousOn hF.cont
  have f2 : InjOn (fun y => pt (F y)) (closure half) := fun y hy z hz e => hF.inj hy hz (OnePoint.coe_injective e)
  set Q : ℝ → Sph := fun t => InverseOn (fun y => pt (F y)) (closure half) (pt (lg ((Z s).run t))) with hQ
  have q1 : ∀ t ∈ Icc T 1, Q t ∈ closure half ∧ F (Q t) = lg ((Z s).run t) := fun t ht => by
    obtain ⟨y, hy, e⟩ := P.aft t ht
    have h1 := Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ pt (F x) = pt (lg ((Z s).run t))) ⟨y, hy, congrArg pt e.symm⟩
    exact ⟨h1.1, OnePoint.coe_injective h1.2⟩
  have q2 : ContinuousOn Q (Icc T 1) := by
    refine (N14_1.continuousOn_inverseOn N63_1Fin.compact_cl f1 f2).comp (OnePoint.continuous_coe.comp_continuousOn (P.lg_cont.mono hsub)) fun t ht => ?_
    exact ⟨Q t, (q1 t ht).1, congrArg pt (q1 t ht).2⟩
  have q3 : ∀ t ∈ Icc T 1, path Z d.q s t = value (Cmd d (Q t)) := fun t ht => by
    show value (coverIn d.q ((Z s).run t)) = _
    rw [← P.lg_run (hsub t ht), ← (q1 t ht).2, hF.ovr _ (q1 t ht).1]; rfl
  have q4 : Q T = foot d s := hF.inj (q1 T ⟨le_rfl, T1⟩).1 (foot_cl d s) ((q1 T ⟨le_rfl, T1⟩).2.trans P.top)
  have q5 : Q 1 = pole := hF.inj (q1 1 ⟨T1, le_rfl⟩).1 N17_2Chart.pole_mem (by
    rw [(q1 1 ⟨T1, le_rfl⟩).2, hF.inf, show (Z s).run 1 = pole from P.finish, lg_pole])
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const isPreconnected_Icc ⟨T, le_rfl, T1⟩ ha.1 (A1.comp q2 fun t ht => (q1 t ht).1) ha.2 fun t ht => by
    rw [q3 t ht]; exact A2 _ (q1 t ht).1
  -- the shore
  obtain ⟨w, w1, w2, w3, w4, w5, -⟩ := shore_path h hs
  have hreal : ∀ t ∈ Icc (0 : ℝ) 1, ∃ y : ℝ, Cmd d (w t) = realPt y := fun t ht => by
    rcases ht.1.eq_or_lt with h0 | h0
    · exact ⟨x, by rw [← h0, w2, hx]⟩
    rcases ht.2.eq_or_lt with h1 | h1
    · refine ⟨0, ?_⟩
      show exchange (common d (w t)) = _
      rw [h1, w3, show common d pole = pole from N63_1Fin.com_pole h.X h.hc h.R, N17_2Ends.exchange_pole]; exact N7_3Fin.realPt_zero.symm
    · obtain ⟨y, hy, e⟩ := h.ray s (w4 t ⟨h0, h1⟩)
      refine ⟨-y⁻¹, ?_⟩
      show exchange (common d (w t)) = _
      rw [← e, N9_4Fin.exch_real (N56_9Fin.ray_ne hy)]
  have hl := low_lft hp (f := fun t => Cmd d (w t)) (hc.comp w1.continuousOn fun t _ => w5 t) fun t ht => by
    obtain ⟨y, hy⟩ := hreal t ht
    rw [hy]; exact ⟨N7_3Fin.realPt_not_half y, N67_2Fin.real_pole y⟩
  obtain ⟨m, hm⟩ := N29_13Fin.lift_const isPreconnected_Icc ⟨0, le_rfl, zero_le_one⟩ hl.1 (A1.comp w1.continuousOn fun t _ => w5 t) hl.2
    fun t _ => A2 _ (w5 t)
  have e1 := hk 1 ⟨T1, le_rfl⟩
  have e2 := hk T ⟨le_rfl, T1⟩
  have e3 := hm 1 ⟨zero_le_one, le_rfl⟩
  have e4 := hm 0 ⟨le_rfl, zero_le_one⟩
  have e5 : Cmd d pole = pt 0 := by
    show exchange (common d pole) = _
    rw [show common d pole = pole from N63_1Fin.com_pole h.X h.hc h.R, N17_2Ends.exchange_pole]
  simp only [Function.comp_apply, q5, q4, w3, w2, hx, e5] at e1 e2 e3 e4
  rw [e1, e2, e3, e4]; ring

end IGBlueprint.Lib.N63_5Fin
