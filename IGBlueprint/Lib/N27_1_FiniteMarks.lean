import IGBlueprint.Lib.N27_1_CarryTurn
import IGBlueprint.Lib.N27_1_CoverExit
import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N6_3Cut

/-!
Piece 12k of node 27.1: under the coupling given by the final turn, the physical and wall books
agree on every finite stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items

namespace Transfer

variable {k : ℝ} {e : Side}
variable {U : Window} {z : ℂ} {θ : ℝ} {g : ℂ → ℂ} {a : ℂ → ℝ}
  {L : ℂ → ℂ → ℝ} {V : ℕ → Window} {P Q : Measure Ray} {b d' : Book}

theorem zero_of_turns {α : Type*} [TopologicalSpace α] {S : Set α} {F : α → ℝ}
    (hS : IsPreconnected S) (hF : ContinuousOn F S)
    (hint : ∀ p ∈ S, ∃ n : ℤ, F p = n * (2*π)) {p0 : α} (hp0 : p0 ∈ S) (hF0 : F p0 = 0) :
    ∀ p ∈ S, F p = 0 := by
  intro p hp
  obtain ⟨n, hn⟩ := hint p hp
  by_contra hcon
  have hn0 : n ≠ 0 := fun h0 => hcon (by rw [hn, h0]; simp)
  have h1 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  have hpi := Real.pi_pos
  have h2 : 2*π ≤ |F p| := by
    rw [hn, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*π)]
    nlinarith
  have h3 : π ∈ F '' S ∨ -π ∈ F '' S := by
    rcases le_abs.1 h2 with h4 | h4
    · left
      refine hS.intermediate_value hp0 hp hF ⟨?_, ?_⟩
      · rw [hF0]; positivity
      · linarith
    · right
      refine hS.intermediate_value hp hp0 hF ⟨?_, ?_⟩
      · linarith
      · rw [hF0]; linarith
  have h5 : ∀ q ∈ S, |F q| ≠ π := by
    intro q hq hc
    obtain ⟨m, hm⟩ := hint q hq
    rw [hm, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*π)] at hc
    have h6 : |(m:ℝ)| * 2 = 1 := by
      have h7 : |(m:ℝ)| * 2 * π = 1 * π := by linarith
      exact mul_right_cancel₀ hpi.ne' h7
    have h8 : |m| * 2 = 1 := by exact_mod_cast h6
    omega
  rcases h3 with ⟨q, hq, hq'⟩ | ⟨q, hq, hq'⟩
  · exact h5 q hq (by rw [hq', abs_of_pos hpi])
  · exact h5 q hq (by rw [hq', abs_neg, abs_of_pos hpi])

theorem secantDomain_convex {J : Set ℝ} (hJ : Convex ℝ J) : Convex ℝ (secantDomain J) := by
  have h1 : secantDomain J = (J ×ˢ J) ∩ {p : ℝ × ℝ | p.1 - p.2 < 0} := by
    ext p
    simp only [secantDomain, mem_setOf_eq, mem_inter_iff, mem_prod, sub_neg, and_assoc]
  rw [h1]
  exact (hJ.prod hJ).inter
    (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear 0)

theorem argOf_turns {x y : ℝ} {w : ℂ} (hx : ArgOf x w) (hy : ArgOf y w) :
    ∃ n : ℤ, x - y = n * (2*π) := by
  have h1 : cis x = cis y := by
    have h2 : (‖w‖ : ℂ) * cis x = (‖w‖ : ℂ) * cis y := hx.2.symm.trans hy.2
    exact mul_left_cancel₀ (by simpa using hx.1) h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨n, ?_⟩
  have h3 := congrArg Complex.im hn
  simp at h3
  linarith

/-- The normalized log secants of a stopped traversal are those of the whole traversal. -/
theorem secants_stop {J : Set ℝ} {v w : ℝ → ℂ}
    (ha : liftedSecants J v (logSecants J v))
    (hb : ∀ t ∈ J, ∀ᶠ s in atBot, logSecants J v s t = (v t - v s).arg)
    {T : ℝ} (hJ : Iic T ⊆ J) (hw : EqOn w v (Iic T)) :
    ∀ p ∈ secantDomain (Iic T), logSecants (Iic T) w p.1 p.2 = logSecants J v p.1 p.2 := by
  have hsub : secantDomain (Iic T) ⊆ secantDomain J := fun p hp =>
    ⟨hJ hp.1, hJ hp.2.1, hp.2.2⟩
  have h1 : liftedSecants (Iic T) w (logSecants J v) ∧
      ∀ t ∈ Iic T, ∀ᶠ s in atBot, logSecants J v s t = (w t - w s).arg := by
    refine ⟨⟨ha.1.mono hsub, fun p hp => ?_⟩, fun t ht => ?_⟩
    · rw [hw hp.1, hw hp.2.1]
      exact ha.2 p (hsub hp)
    · filter_upwards [hb t (hJ ht), eventually_le_atBot T] with s hs hsT
      rw [hs, hw ht, hw hsT]
  have h2 : liftedSecants (Iic T) w (logSecants (Iic T) w) ∧
      ∀ t ∈ Iic T, ∀ᶠ s in atBot, logSecants (Iic T) w s t = (w t - w s).arg :=
    Classical.epsilon_spec (p := fun a => liftedSecants (Iic T) w a ∧
      ∀ t ∈ Iic T, ∀ᶠ s in atBot, a s t = (w t - w s).arg) ⟨_, h1⟩
  intro p hp
  have hmem : ∀ s ∈ Iio p.2, (s, p.2) ∈ secantDomain (Iic T) := fun s hs =>
    ⟨show s ≤ T from le_trans (le_of_lt (show s < p.2 from hs)) hp.2.1, hp.2.1, hs⟩
  set F : ℝ → ℝ := fun s => logSecants (Iic T) w s p.2 - logSecants J v s p.2 with hF
  have hFc : ContinuousOn F (Iio p.2) := by
    have h3 : MapsTo (fun s : ℝ => (s, p.2)) (Iio p.2) (secantDomain (Iic T)) := hmem
    exact (h2.1.1.comp (Continuous.prodMk_left p.2).continuousOn h3).sub
      (h1.1.1.comp (Continuous.prodMk_left p.2).continuousOn h3)
  obtain ⟨s0, hs0⟩ : ∃ s0, F s0 = 0 ∧ s0 < p.2 := by
    obtain ⟨s0, hs0, hlt⟩ := (((h2.2 p.2 hp.2.1).and (h1.2 p.2 hp.2.1)).and
      (eventually_lt_atBot p.2)).exists
    exact ⟨s0, by simp only [hF]; rw [hs0.1, hs0.2, sub_self], hlt⟩
  have h4 := zero_of_turns isPreconnected_Iio hFc
    (fun s hs => argOf_turns (h2.1.2 _ (hmem s hs)) (h1.1.2 _ (hmem s hs))) hs0.2 hs0.1
    p.1 hp.2.2
  simpa only [hF, sub_eq_zero] using h4

/-- The first exit of a stage of a regular ray from a window inside that stage. -/
theorem stage_exit {γ : Ray} (h : regular U z γ) (W : Window) (n : ℕ)
    (hW : closure (points W) ⊆ points (exhauster (around U z) n))
    (h0 : (0:ℂ) ∈ points W) :
    (γ n).η ((γ n).exitTime W) ∉ points W ∧
    (∀ s < (γ n).exitTime W, (γ n).η s ∈ points W) ∧
    (γ n).exitTime W ≤ Ray.endTime (around U z) γ n ∧
    ((γ n).exitRay W).exitTime W = (γ n).exitTime W := by
  obtain ⟨hex, hc, hr, -, -⟩ := h
  have hcont : Continuous (γ n).η := (hr n).1.1.2
  set S : Set ℝ := {s | (γ n).η s ∉ points W} with hS
  have hScl : IsClosed S := W.isOpen.isClosed_compl.preimage hcont
  have hE : Ray.endTime (around U z) γ n ∈ S := fun hm =>
    (hc n).1.1 (hW (subset_closure hm))
  have hbdd : BddBelow S := by
    have h1 : ∀ᶠ s in atBot, (γ n).η s ∈ points W := (hr n).2 (W.isOpen.mem_nhds h0)
    obtain ⟨c, hc'⟩ := eventually_atBot.1 h1
    refine ⟨c, fun s hs => ?_⟩
    by_contra hcon
    exact hs (hc' s (not_le.1 hcon).le)
  have hT : (γ n).exitTime W ∈ S := hScl.csInf_mem ⟨_, hE⟩ hbdd
  have hlt : ∀ s < (γ n).exitTime W, (γ n).η s ∈ points W := by
    intro s hs
    by_contra hcon
    exact absurd (csInf_le hbdd (show s ∈ S from hcon)) (not_le.2 hs)
  refine ⟨hT, hlt, csInf_le hbdd hE, ?_⟩
  set T := (γ n).exitTime W with hTd
  set S' : Set ℝ := {s | ((γ n).exitRay W).η s ∉ points W} with hS'
  have hη : ∀ s, ((γ n).exitRay W).η s = (γ n).η (min T s) := fun s => rfl
  have h1 : T ∈ S' := by
    show ((γ n).exitRay W).η T ∉ points W
    rw [hη, min_self]
    exact hT
  have h2 : ∀ s ∈ S', T ≤ s := by
    intro s hs
    by_contra hcon
    have h3 := (not_le.1 hcon)
    apply hs
    rw [hη, min_eq_right h3.le]
    exact hlt s h3
  exact le_antisymm (csInf_le ⟨T, h2⟩ h1) (le_csInf ⟨T, h1⟩ h2)

/-- Up to the stop time the stopped tip log, the passage position and the passage arguments are
those of the live ray. -/
theorem stage_read {γ : Ray} (h : regular U z γ) (k θ : ℝ) (n : ℕ) {T : ℝ}
    (hT : T ≤ Ray.endTime (around U z) γ n) :
    Iic T ⊆ (Passage.ray U z γ k θ).I ∧
    (∀ s ≤ T, Complex.exp (((γ n).absolute T).tipLog s) =
      (Passage.ray U z γ k θ).pos s - z) ∧
    ∀ p ∈ secantDomain (Iic T),
      (oldLine ((γ n).absolute T) T).arg p.1 p.2 = (Passage.ray U z γ k θ).arg p.1 p.2 := by
  have h' := h
  obtain ⟨hex, hc, hr, -, hreg⟩ := h'
  have hord := fun m => StageOrder hex hc hr m
  have hJ : Iic T ⊆ {t | Ray.live (around U z) γ t} := fun s hs => ⟨n, le_trans hs hT⟩
  have htip : EqOn ((γ n).absolute T).tipLog (Ray.logPath (around U z) γ) (Iic T) := by
    intro s hs
    have h1 := (ReadLogStage hord (n := n) (t := s) (le_trans hs hT)).1
    rw [h1]
    unfold PlaneRay.tipLog
    rw [StopAgree.inv_absolute hs, StopAgree.absolute_U_of_le hs]
  unfold regularLog at hreg
  obtain ⟨ho, hne, hd, hcl, hi, hbot, hexp⟩ := hreg
  have hLL := LiveLift (I := {t | Ray.live (around U z) γ t})
    (v := Ray.logPath (around U z) γ) ho hne hd hcl hi hbot
  have hdk : deck 0 ∘ Ray.logPath (around U z) γ = Ray.logPath (around U z) γ := by
    funext t
    simp [deck]
  refine ⟨hJ, fun s hs => ?_, fun p hp => ?_⟩
  · rw [htip hs, passage_pos h (hJ hs)]
    show _ = (Ray.atClock (around U z) γ s).η s + z - z
    rw [add_sub_cancel_right]
    exact hexp s (hJ hs)
  · have h1 := secants_stop hLL.1 hLL.2 hJ htip p hp
    show logSecants (Iic T) ((γ n).absolute T).tipLog p.1 p.2 +
        expTurn (((γ n).absolute T).tipLog p.1) (((γ n).absolute T).tipLog p.2) =
      logSecants {t | Ray.live (around U z) γ t} (deck 0 ∘ Ray.logPath (around U z) γ) p.1 p.2 +
        expTurn ((deck 0 ∘ Ray.logPath (around U z) γ) p.1)
          ((deck 0 ∘ Ray.logPath (around U z) γ) p.2)
    rw [hdk, h1, htip hp.1, htip hp.2.1]

theorem first_unique {I : Set ℝ} (hI : ∀ t ∈ I, Iic t ⊆ I) {F : ℝ → Prop} {p q : ℝ}
    (hp : p ∈ I) (hq : q ∈ I) (hp1 : ¬ F p) (hp2 : ∀ r ∈ I, r < p → F r)
    (hq1 : ¬ F q) (hq2 : ∀ r ∈ I, r < q → F r) : p = q := by
  rcases lt_trichotomy p q with h | h | h
  · exact absurd (hq2 p (hI q hq h.le) h) hp1
  · exact h
  · exact absurd (hp2 q (hI p hp h.le) h) hq1

/-- An increasing time matching identifies the two exit curves. -/
theorem front_match {v w : Ray} (hv : regular U z v) (hw : regular hWin Complex.I w)
    (hg : ContinuousOn g (closure trialDisk)) (hi : InjOn g (closure trialDisk))
    (hgI : g Complex.I = z) {tb : ℝ} (htb : tb ∈ (Passage.ray U z v k θ).I) (σ : ℝ ≃o ℝ)
    (htc : σ tb ∈ (Passage.ray hWin Complex.I w k 0).I)
    (hR : ∀ r ≤ tb, (Passage.ray hWin Complex.I w k 0).pos (σ r) =
      back g ((Passage.ray U z v k θ).pos r))
    (hin : ∀ r ≤ tb, (Passage.ray U z v k θ).pos r ∈ g '' trialDisk) :
    (Ray.front U z v tb).map (atInfinity (back g)) =
      (Ray.front hWin Complex.I w (σ tb)).map (atInfinity id) := by
  obtain ⟨hbc, hbs, hbi⟩ := back_continuousOn hg hi
  obtain ⟨hFb, hfb⟩ := front_read hv htb
  obtain ⟨hFc, hfc⟩ := front_read hw htc
  set B := Passage.ray U z v k θ with hB
  set C := Passage.ray hWin Complex.I w k 0 with hC
  set Fb : ℝ → Sph := fun s => if s ≤ 0 then pt z else pt (B.pos (tb + Real.log s)) with hFbd
  set Fc : ℝ → Sph := fun s =>
    if s ≤ 0 then pt Complex.I else pt (C.pos (σ tb + Real.log s)) with hFcd
  change Ray.front U z v tb = Curve.ofFun Fb at hfb
  change Ray.front hWin Complex.I w (σ tb) = Curve.ofFun Fc at hfc
  have hle : ∀ (t : ℝ) (u : unitInterval), t + Real.log u ≤ t := fun t u => by
    have := Real.log_nonpos u.2.1 u.2.2
    linarith
  have hDc : IsCompact (closure trialDisk) := TrialDisk.2.2.2.1
  have hIc : Complex.I ∈ closure trialDisk := subset_closure TrialDisk.2.2.1
  set K : Set Sph := pt '' (g '' closure trialDisk) with hK
  have hKc : IsCompact K := (hDc.image_of_continuousOn hg).image OnePoint.continuous_coe
  have hbcont : ContinuousOn (atInfinity (back g)) K := by
    refine (OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.continuousOn_image_iff).2 ?_
    exact OnePoint.continuous_coe.comp_continuousOn hbc
  have hFbK : MapsTo Fb unitInterval K := by
    intro s hs
    by_cases h0 : s ≤ 0
    · rw [show Fb s = pt z from if_pos h0]
      exact ⟨z, ⟨Complex.I, hIc, hgI⟩, rfl⟩
    · rw [show Fb s = pt (B.pos (tb + Real.log s)) from if_neg h0]
      exact ⟨_, image_mono subset_closure (hin _ (hle tb ⟨s, hs⟩)), rfl⟩
  have hmb : ContinuousOn (atInfinity (back g) ∘ Fb) unitInterval := hbcont.comp hFb hFbK
  set p1 : RawCurve := ⟨unitInterval.restrict (atInfinity (back g) ∘ Fb),
    continuousOn_iff_continuous_restrict.1 hmb⟩ with hp1
  set p2 : RawCurve := ⟨unitInterval.restrict Fc,
    continuousOn_iff_continuous_restrict.1 hFc⟩ with hp2
  have hid : atInfinity (id : ℂ → ℂ) = id := by
    funext x
    cases x using OnePoint.rec <;> rfl
  have h1 : (Ray.front U z v tb).map (atInfinity (back g)) = Curve.ofRaw p1 := by
    rw [hfb, N4_1.map_ofFun_closed hKc hbcont hFb hFbK]
    exact N17_2Chart.ofFun_eq fun _ => rfl
  have h2 : (Ray.front hWin Complex.I w (σ tb)).map (atInfinity id) = Curve.ofRaw p2 := by
    rw [hfc, hid, N4_1.map_ofFun_closed isCompact_univ continuousOn_id hFc (mapsTo_univ _ _)]
    exact N17_2Chart.ofFun_eq fun _ => rfl
  rw [h1, h2]
  set f : ℝ → ℝ := fun s => if 0 < s then Real.exp (σ (tb + Real.log s) - σ tb) else 0 with hf
  have hfmem : ∀ s ∈ unitInterval, f s ∈ unitInterval := by
    intro s hs
    by_cases h0 : 0 < s
    · rw [show f s = Real.exp (σ (tb + Real.log s) - σ tb) from if_pos h0]
      refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩
      have := σ.monotone (hle tb ⟨s, hs⟩)
      change σ (tb + Real.log s) ≤ σ tb at this
      linarith
    · rw [show f s = 0 from if_neg h0]
      exact ⟨le_rfl, zero_le_one⟩
  set φ : unitInterval → unitInterval := fun s => ⟨f s, hfmem s s.2⟩ with hφ
  have hφpos : ∀ s : unitInterval, 0 < (s:ℝ) →
      (φ s : ℝ) = Real.exp (σ (tb + Real.log s) - σ tb) := fun s hs => if_pos hs
  have hφ0 : ∀ s : unitInterval, ¬ 0 < (s:ℝ) → (φ s : ℝ) = 0 := fun s hs => if_neg hs
  have hφm : StrictMono φ := by
    intro s s' hss
    have hss' : (s:ℝ) < s' := hss
    have h0' : 0 < (s':ℝ) := s.2.1.trans_lt hss'
    show (φ s : ℝ) < φ s'
    rw [hφpos s' h0']
    by_cases h0 : 0 < (s:ℝ)
    · rw [hφpos s h0]
      refine Real.exp_lt_exp.2 (sub_lt_sub_right (σ.strictMono ?_) _)
      have := Real.log_lt_log h0 hss'
      linarith
    · rw [hφ0 s h0]
      exact Real.exp_pos _
  have hφs : Function.Surjective φ := by
    intro y
    rcases y.2.1.lt_or_eq with hy | hy
    · set r := σ.symm (σ tb + Real.log y) with hr
      have hσr : σ r = σ tb + Real.log y := σ.apply_symm_apply _
      have hrt : r ≤ tb := by
        refine σ.le_iff_le.1 ?_
        rw [hσr]
        have := Real.log_nonpos y.2.1 y.2.2
        linarith
      set s : unitInterval := ⟨Real.exp (r - tb), (Real.exp_pos _).le,
        Real.exp_le_one_iff.2 (by linarith)⟩ with hs
      have hs0 : 0 < (s:ℝ) := Real.exp_pos _
      refine ⟨s, Subtype.ext ?_⟩
      have h3 : tb + Real.log (s:ℝ) = r := by
        show tb + Real.log (Real.exp (r - tb)) = r
        rw [Real.log_exp]
        ring
      rw [hφpos s hs0, h3, hσr, add_sub_cancel_left, Real.exp_log hy]
    · refine ⟨0, Subtype.ext ?_⟩
      rw [hφ0 0 (lt_irrefl _)]
      exact hy
  set Φ : unitInterval ≃o unitInterval := hφm.orderIsoOfSurjective φ hφs with hΦ
  have hΦc : Continuous φ := Φ.continuous
  refine N6_3.ofRaw_comp_mono hΦc hφm.monotone Φ.map_bot Φ.map_top fun u => ?_
  show atInfinity (back g) (Fb u) = Fc (φ u)
  by_cases h0 : 0 < (u:ℝ)
  · have h3 : 0 < (φ u : ℝ) := by
      rw [hφpos u h0]
      exact Real.exp_pos _
    rw [show Fb u = pt (B.pos (tb + Real.log u)) from if_neg (not_le.2 h0),
      show Fc (φ u) = pt (C.pos (σ tb + Real.log (φ u))) from if_neg (not_le.2 h3),
      hφpos u h0, Real.log_exp, add_sub_cancel, hR _ (hle tb u)]
    rfl
  · have h3 : (φ u : ℝ) ≤ 0 := (hφ0 u h0).le
    rw [show Fb u = pt z from if_pos (not_lt.1 h0),
      show Fc (φ u) = pt Complex.I from if_pos h3]
    show pt (back g z) = pt Complex.I
    rw [← hgI, hbi _ hIc]

theorem finiteMarks (h : capOK U k e z g a L) (hn : nestAt V z (g '' trialDisk))
    (ht : through U z g L V P Q)
    (hb : reads b P U z k θ V id (back g) L)
    (hd : reads d' Q hWin Complex.I k 0 V g id (fun _ _ => 0))
    (i m : ℕ) (hi : i + 1 < m) :
    ∃ M, Coupling M P Q ∧ ∀ᵐ u ∂M, finiteMatch b d' i m u.1 u.2 := by
  obtain ⟨hg, hgi, hmaps, hgI, -, hL, -⟩ := h
  obtain ⟨-, hP, hQ, hM⟩ := ht
  obtain ⟨M, hMc, hfin⟩ := hM m
  refine ⟨M, hMc, ?_⟩
  have h1 : ∀ᵐ u ∂M, regular U z u.1 ∧ ∀ i,
      exitCode U z u.1 k θ V id (back g) L i (b.X i u.1) (u.1 ∈ b.tail i) ∧
      let a := Passage.ray U z u.1 k θ
      ∀ t : ℕ → ℝ, (∀ m, t m ∈ a.I ∧ id (a.pos (t m)) ∉ points (V m) ∧
        ∀ s ∈ a.I, s < t m → id (a.pos s) ∈ points (V m)) →
        ∀ m q, let S := a.pos '' Icc (t i) (t (max i m))
          (u.1 ∈ b.F i m q ↔ encloses q.1 (id z) (id '' S) ∧
            encloses q.2 Complex.I (back g '' S)) := by
    have hms : Measure.QuasiMeasurePreserving Prod.fst M P :=
      ⟨measurable_fst, by rw [show M.map Prod.fst = P from hMc.1]⟩
    exact hms.ae (hP.and hb.2)
  have h2 : ∀ᵐ u ∂M, regular hWin Complex.I u.2 ∧ ∀ i,
      exitCode hWin Complex.I u.2 k 0 V g id (fun _ _ => 0) i (d'.X i u.2) (u.2 ∈ d'.tail i) ∧
      let a := Passage.ray hWin Complex.I u.2 k 0
      ∀ t : ℕ → ℝ, (∀ m, t m ∈ a.I ∧ g (a.pos (t m)) ∉ points (V m) ∧
        ∀ s ∈ a.I, s < t m → g (a.pos s) ∈ points (V m)) →
        ∀ m q, let S := a.pos '' Icc (t i) (t (max i m))
          (u.2 ∈ d'.F i m q ↔ encloses q.1 (g Complex.I) (g '' S) ∧
            encloses q.2 Complex.I (id '' S)) := by
    have hms : Measure.QuasiMeasurePreserving Prod.snd M Q :=
      ⟨measurable_snd, by rw [show M.map Prod.snd = Q from hMc.2]⟩
    exact hms.ae (hQ.and hd.2)
  filter_upwards [hfin, h1, h2] with u hu hu1 hu2
  obtain ⟨v, w⟩ := u
  obtain ⟨hv, hvb⟩ := hu1
  obtain ⟨hw, hwd⟩ := hu2
  change finalTurn (capChart z g (fun _ => 0)) (around (V m) z) (centerL L)
    (exitRead U z (around (V m) z) v)
    (exitRead hWin Complex.I ((capChart z g (fun _ => 0)).image (around (V m) z)) w) at hu
  obtain ⟨⟨tb, htbm, hbx, hbarg, -⟩, hbF⟩ := hvb i
  obtain ⟨⟨tc, htcm, hcx, hcarg, -⟩, hcF⟩ := hwd i
  set B := Passage.ray U z v k θ with hB
  set C := Passage.ray hWin Complex.I w k 0 with hC
  obtain ⟨hBl, -⟩ := ArcSample hv.2.2.2.2 k θ
  obtain ⟨hCl, -⟩ := ArcSample hw.2.2.2.2 k 0
  have hBIic := hBl.2.2.1
  have hCIic := hCl.2.2.1
  obtain ⟨hbcont, hbs, hbi⟩ := back_continuousOn hg hgi
  have hDc : IsCompact (closure trialDisk) := TrialDisk.2.2.2.1
  have hVsub : ∀ m, points (V m) ⊆ g '' trialDisk := fun m => by
    rw [← hn.2]
    exact subset_iUnion (fun m => points (V m)) m
  have hVcl : ∀ m, closure (points (V m)) ⊆ points (V (m+1)) := fun m => (hn.1 m).2.2.2.2
  have hzV : ∀ m, z ∈ points (V m) := fun m => (hn.1 m).2.1
  have hclg : closure (points (V m)) ⊆ g '' trialDisk := (hVcl m).trans (hVsub (m+1))
  have hbmem : ∀ x ∈ trialDisk, back g (g x) = x := fun x hx => hbi x (subset_closure hx)
  -- the physical exit window
  set W1 := around (V m) z with hW1
  have hW1p : ∀ y, y ∈ points W1 ↔ y + z ∈ points (V m) := fun y =>
    N30_1SelectedCut.mem_around_iff
  obtain ⟨n1, hn1⟩ : ∃ n, closure (points W1) ⊆ points (exhauster (around U z) n) := by
    have hcK : IsCompact (closure (points (V m))) := (hn.1 m).2.2.2.1
    have hKU : closure (points (V m)) ⊆ points U :=
      hclg.trans (image_subset_iff.2 fun x hx => hmaps (subset_closure hx))
    obtain ⟨n, hn'⟩ := CoverExit (z := z) hv.1 hcK hKU
    refine ⟨n, fun y hy => hn' y ?_⟩
    refine map_mem_closure (f := fun y => y + z) (by fun_prop) hy fun x hx => (hW1p x).1 hx
  set m1 := sInf {j | closure (points W1) ⊆ points (exhauster (around U z) j)} with hm1
  have hm1s : closure (points W1) ⊆ points (exhauster (around U z) m1) :=
    Nat.sInf_mem (s := {j | closure (points W1) ⊆ points (exhauster (around U z) j)}) ⟨n1, hn1⟩
  obtain ⟨hTout, hTin, hTE, hTx⟩ := stage_exit hv W1 m1 hm1s
    ((hW1p 0).2 (by rw [zero_add]; exact hzV m))
  set t := (v m1).exitTime W1 with htd
  have hxr : exitRead U z W1 v = (v m1).absolute t := rfl
  have hxt : (exitRead U z W1 v).exitTime W1 = t := hTx
  -- the wall exit window
  set c := capChart z g (fun _ => 0) with hc
  set S : Set ℂ := {y | y + Complex.I ∈ trialDisk ∧ g (y + Complex.I) ∈ points (V m)} with hS
  have hSimg : c.f '' points W1 = S := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hxy⟩ := hVsub m ((hW1p y).1 hy)
      have h3 : c.f y = x - Complex.I := by
        show back g (y + z) - Complex.I = _
        rw [← hxy, hbmem x hx]
      rw [h3]
      refine ⟨by rwa [sub_add_cancel], ?_⟩
      rw [sub_add_cancel, hxy]
      exact (hW1p y).1 hy
    · intro y hy
      refine ⟨g (y + Complex.I) - z, (hW1p _).2 (by rw [sub_add_cancel]; exact hy.2), ?_⟩
      show back g (g (y + Complex.I) - z + z) - Complex.I = y
      rw [sub_add_cancel, hbmem _ hy.1, add_sub_cancel_right]
  have hSo : IsOpen S := by
    have h3 : IsOpen (trialDisk ∩ g ⁻¹' points (V m)) :=
      (hg.mono subset_closure).isOpen_inter_preimage TrialDisk.1 (V m).isOpen
    exact h3.preimage (continuous_id.add continuous_const)
  set W2 := c.image W1 with hW2
  have hW2p : points W2 = S := by
    show interior (c.f '' points W1) = S
    rw [hSimg, hSo.interior_eq]
  set K : Set ℂ := back g '' closure (points (V m)) with hKd
  have hKc : IsCompact K :=
    (hn.1 m).2.2.2.1.image_of_continuousOn
      (hbcont.mono (hclg.trans (image_mono subset_closure)))
  have hKT : K ⊆ trialDisk := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hclg hy
    rwa [hbmem x hx]
  obtain ⟨n2, hn2⟩ : ∃ n, closure (points W2) ⊆
      points (exhauster (around hWin Complex.I) n) := by
    obtain ⟨n, hn'⟩ := CoverExit (z := Complex.I) hw.1 hKc (fun x hx => (hKT hx).1)
    refine ⟨n, fun y hy => hn' y ?_⟩
    rw [← hKc.isClosed.closure_eq]
    refine map_mem_closure (f := fun y => y + Complex.I) (by fun_prop) hy fun x hx => ?_
    rw [hW2p] at hx
    exact ⟨g (x + Complex.I), subset_closure hx.2, hbmem _ hx.1⟩
  set m2 := sInf {j | closure (points W2) ⊆ points (exhauster (around hWin Complex.I) j)}
    with hm2
  have hm2s : closure (points W2) ⊆ points (exhauster (around hWin Complex.I) m2) :=
    Nat.sInf_mem (s := {j | closure (points W2) ⊆
      points (exhauster (around hWin Complex.I) j)}) ⟨n2, hn2⟩
  have h0W2 : (0:ℂ) ∈ points W2 := by
    rw [hW2p]
    refine ⟨by rw [zero_add]; exact TrialDisk.2.2.1, ?_⟩
    rw [zero_add, hgI]
    exact hzV m
  obtain ⟨-, -, hUE, hUx⟩ := stage_exit hw W2 m2 hm2s h0W2
  set u := (w m2).exitTime W2 with hud
  have hyr : exitRead hWin Complex.I W2 w = (w m2).absolute u := rfl
  have hyt : (exitRead hWin Complex.I W2 w).exitTime W2 = u := hUx
  -- the final turn
  unfold finalTurn at hu
  rw [← hW2] at hu
  simp only [hxt, hyt] at hu
  rw [hxr, hyr] at hu
  obtain ⟨σ, hσt, hσf, r, hr, hσarg⟩ := hu
  obtain ⟨hBJ, hBexp, hBarg⟩ := stage_read hv k θ m1 hTE
  obtain ⟨hCJ, hCexp, hCarg⟩ := stage_read hw k 0 m2 hUE
  change Iic t ⊆ B.I at hBJ
  change Iic u ⊆ C.I at hCJ
  have hXpos : ∀ s, (oldLine ((v m1).absolute t) t).pos s =
      Complex.exp (((v m1).absolute t).tipLog s) := fun s => add_zero _
  have hYpos : ∀ s, (oldLine ((w m2).absolute u) u).pos s =
      Complex.exp (((w m2).absolute u).tipLog s) := fun s => add_zero _
  have hσle : ∀ s ≤ t, σ s ≤ u := fun s hs => hσt ▸ σ.monotone hs
  have hCB : ∀ s ≤ t, C.pos (σ s) = back g (B.pos s) := by
    intro s hs
    have h3 := hσf s hs
    rw [hXpos, hYpos, hBexp s hs, hCexp _ (hσle s hs)] at h3
    change back g (B.pos s - z + z) - Complex.I = C.pos (σ s) - Complex.I at h3
    rw [sub_add_cancel] at h3
    exact (sub_left_injective h3).symm
  -- the physical exit from the window `V m` is the stop time
  have hin_t : ∀ s < t, B.pos s ∈ points (V m) := by
    intro s hs
    have h3 := (hW1p _).1 (hTin s hs)
    have h4 : (v m1).η s + z = B.pos s := by
      rw [passage_pos hv (hBJ hs.le), atPoint_stage hv (hs.le.trans hTE)]
    rwa [h4] at h3
  have htm : tb m = t := by
    refine first_unique hBIic (F := fun s => B.pos s ∈ points (V m)) (hbx m).1 (hBJ (mem_Iic.2 le_rfl))
      (hbx m).2.1 (hbx m).2.2.1 ?_ (fun s _ hs => hin_t s hs)
    intro h3
    have h4 : (v m1).η t + z = B.pos t := by
      rw [passage_pos hv (hBJ (mem_Iic.2 le_rfl)), atPoint_stage hv hTE]
    exact hTout ((hW1p _).2 (by rw [h4]; exact h3))
  have htl : ∀ l ≤ m, tb l ≤ t := fun l hl => htm ▸ htbm.monotone hl
  have hBin : ∀ s ≤ t, B.pos s ∈ g '' trialDisk := by
    intro s hs
    rcases hs.lt_or_eq with h3 | h3
    · exact hVsub m (hin_t s h3)
    · rw [h3]
      apply hclg
      have hcat : ContinuousAt B.pos t :=
        hBl.2.2.2.1.continuousAt (hBl.1.mem_nhds (hBJ (mem_Iic.2 le_rfl)))
      refine mem_closure_of_tendsto
        (hcat.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))) ?_
      filter_upwards [self_mem_nhdsWithin] with s' hs'
      exact hin_t s' hs'
  have hgC : ∀ s ≤ t, g (C.pos (σ s)) = B.pos s ∧ C.pos (σ s) ∈ trialDisk := by
    intro s hs
    obtain ⟨x, hx, hxs⟩ := hBin s hs
    rw [hCB s hs, ← hxs, hbmem x hx]
    exact ⟨rfl, hx⟩
  have hσI : ∀ s ≤ t, σ s ∈ C.I := fun s hs => hCJ (hσle s hs)
  have hcl : ∀ l ≤ m, σ (tb l) = tc l := by
    intro l hl
    refine first_unique hCIic (F := fun s => g (C.pos s) ∈ points (V l)) (hσI _ (htl l hl))
      (hcx l).1 ?_ ?_ (hcx l).2.1 (hcx l).2.2.1
    · rw [(hgC _ (htl l hl)).1]
      exact (hbx l).2.1
    · intro s _ hs
      have h3 : σ.symm s < tb l := by
        refine σ.lt_iff_lt.1 ?_
        rwa [σ.apply_symm_apply]
      have h4 := (hgC _ (h3.le.trans (htl l hl))).1
      rw [σ.apply_symm_apply] at h4
      rw [h4]
      exact (hbx l).2.2.1 _ (hBJ (h3.le.trans (htl l hl))) h3
  have hfront : ∀ l ≤ m, (Ray.front U z v (tb l)).map (atInfinity (back g)) =
      (Ray.front hWin Complex.I w (tc l)).map (atInfinity id) := by
    intro l hl
    rw [← hcl l hl]
    exact front_match hv hw hg hgi hgI (hbx l).1 σ (hσI _ (htl l hl))
      (fun r' hr' => hCB r' (hr'.trans (htl l hl))) (fun r' hr' => hBin r' (hr'.trans (htl l hl)))
  have him : i < m := (Nat.lt_succ_self i).trans hi
  set Jb : Set ℝ := Icc (tb i) t with hJb
  set Jc : Set ℝ := Icc (σ (tb i)) (σ t) with hJc
  have hJσ : σ '' Jb = Jc := σ.image_Icc _ _
  have hSc : C.pos '' Icc (tc i) (tc (max i m)) = back g '' (B.pos '' Jb) := by
    rw [max_eq_right him.le, ← hcl i him.le, ← hcl m le_rfl, htm, ← hJc, ← hJσ, image_image,
      image_image]
    exact image_congr fun s hs => hCB s hs.2
  have hSb : g '' (C.pos '' Icc (tc i) (tc (max i m))) = B.pos '' Jb := by
    rw [hSc, image_image, image_image]
    refine image_congr fun s hs => ?_
    rw [← hCB s hs.2]
    exact (hgC s hs.2).1
  have hSb' : B.pos '' Icc (tb i) (tb (max i m)) = B.pos '' Jb := by
    rw [max_eq_right him.le, htm]
  have hFb := hbF tb (fun l => ⟨(hbx l).1, (hbx l).2.1, (hbx l).2.2.1⟩) m
  have hFc := hcF tc (fun l => ⟨(hcx l).1, (hcx l).2.1, (hcx l).2.2.1⟩) m
  have hF : ∀ q, v ∈ b.F i m q ↔ w ∈ d'.F i m q := by
    intro q
    have e1 := hFb q
    have e2 := hFc q
    simp only [id_eq, image_id'] at e1 e2
    rw [e1, e2, hSb, hSc, hSb', hgI]
  refine ⟨hF, fun l hl => ?_, ?_⟩
  · rw [(hbx l).2.2.2, (hcx l).2.2.2]
    exact hfront l hl
  · rintro ⟨q, hq⟩
    have e1 := (hFb q).1 hq
    simp only [id_eq, image_id'] at e1
    rw [hSb'] at e1
    have hBsec := short_secants (k := k) (θ := θ) hv (J := Jb) (fun s hs => hBJ hs.2)
      ordConnected_Icc ⟨q.1.1, q.1.2.1, q.1.2.2, e1.1.1, e1.1.2.1, e1.1.2.2⟩
    have hCsec := short_secants (k := k) (θ := 0) hw (J := Jc) (fun s hs => hCJ (hσt ▸ hs.2))
      ordConnected_Icc (by
        have h3 : C.pos '' Jc = back g '' (B.pos '' Jb) := by
          rw [← hSc, max_eq_right him.le, ← hcl i him.le, ← hcl m le_rfl, htm]
        show smallTail Complex.I (C.pos '' Jc)
        rw [h3]
        exact ⟨q.2.1, q.2.2.1, q.2.2.2, e1.2.1, e1.2.2.1, e1.2.2.2⟩)
    set Tb : Set (ℝ × ℝ) := secantDomain Jb with hTb
    have hTbc : IsPreconnected Tb := (secantDomain_convex (convex_Icc _ _)).isPreconnected
    have hσm : ∀ s ∈ Jb, σ s ∈ Jc := fun s hs => ⟨σ.monotone hs.1, σ.monotone hs.2⟩
    have hσT : ∀ p ∈ Tb, (σ p.1, σ p.2) ∈ secantDomain Jc := fun p hp =>
      ⟨hσm _ hp.1, hσm _ hp.2.1, σ.strictMono hp.2.2⟩
    have hσc : Continuous (σ : ℝ → ℝ) := σ.continuous
    have hne : ∀ p ∈ Tb, C.pos (σ p.1) ≠ C.pos (σ p.2) := by
      intro p hp h3
      have h4 := congrArg g h3
      rw [(hgC _ hp.1.2).1, (hgC _ hp.2.1.2).1] at h4
      exact hp.2.2.ne (hBsec.2 hp.1 hp.2.1 h4)
    have hCσc : ContinuousOn (fun s => C.pos (σ s)) (Iic t) :=
      hCl.2.2.2.1.comp hσc.continuousOn fun s hs => hσI s hs
    set G : ℝ × ℝ → ℝ := fun p => B.arg p.1 p.2 - C.arg (σ p.1) (σ p.2) -
      L (C.pos (σ p.1)) (C.pos (σ p.2)) with hG
    have hGc : ContinuousOn G Tb := by
      have h3 : ContinuousOn (fun p : ℝ × ℝ => (σ p.1, σ p.2)) Tb :=
        ((hσc.comp continuous_fst).prodMk (hσc.comp continuous_snd)).continuousOn
      refine (hBsec.1.1.sub (hCsec.1.1.comp h3 hσT)).sub ?_
      refine hL.1.comp (f := fun p : ℝ × ℝ => (C.pos (σ p.1), C.pos (σ p.2))) ?_
        fun p hp => ⟨subset_closure (hgC _ hp.1.2).2, subset_closure (hgC _ hp.2.1.2).2,
          hne p hp⟩
      exact (hCσc.comp continuous_fst.continuousOn fun p hp => hp.1.2).prodMk
        (hCσc.comp continuous_snd.continuousOn fun p hp => hp.2.1.2)
    have hGint : ∀ p ∈ Tb, ∃ n : ℤ, G p = n * (2*π) := by
      intro p hp
      have h1 := hBsec.1.2 p hp
      have h2 := hCsec.1.2 _ (hσT p hp)
      have h3 := (hL.2 _ (subset_closure (hgC _ hp.1.2).2) _ (subset_closure (hgC _ hp.2.1.2).2)
        (hne p hp)).1
      rw [(hgC _ hp.1.2).1, (hgC _ hp.2.1.2).1] at h3
      have h4 : ArgOf (L (C.pos (σ p.1)) (C.pos (σ p.2)) + C.arg (σ p.1) (σ p.2))
          (B.pos p.2 - B.pos p.1) := by
        have hC0 : C.pos (σ p.2) - C.pos (σ p.1) ≠ 0 := h2.1
        refine ⟨h1.1, ?_⟩
        have h6 : B.pos p.2 - B.pos p.1 =
            ((B.pos p.2 - B.pos p.1) / (C.pos (σ p.2) - C.pos (σ p.1))) *
              (C.pos (σ p.2) - C.pos (σ p.1)) := (div_mul_cancel₀ _ hC0).symm
        have h7 : ‖B.pos p.2 - B.pos p.1‖ =
            ‖(B.pos p.2 - B.pos p.1) / (C.pos (σ p.2) - C.pos (σ p.1))‖ *
              ‖C.pos (σ p.2) - C.pos (σ p.1)‖ := by
          rw [← norm_mul, ← h6]
        have h8 : ∀ x y : ℝ, cis (x + y) = cis x * cis y := by
          intro x y
          simp only [cis]
          rw [← Complex.exp_add]
          push_cast
          ring_nf
        rw [h7]
        have key : ∀ N M : ℝ, (B.pos p.2 - B.pos p.1) / (C.pos (σ p.2) - C.pos (σ p.1)) =
              (N : ℂ) * cis (L (C.pos (σ p.1)) (C.pos (σ p.2))) →
            C.pos (σ p.2) - C.pos (σ p.1) = (M : ℂ) * cis (C.arg (σ p.1) (σ p.2)) →
            B.pos p.2 - B.pos p.1 = ((N * M : ℝ) : ℂ) *
              cis (L (C.pos (σ p.1)) (C.pos (σ p.2)) + C.arg (σ p.1) (σ p.2)) := by
          intro N M e1 e2
          calc B.pos p.2 - B.pos p.1
              = (B.pos p.2 - B.pos p.1) / (C.pos (σ p.2) - C.pos (σ p.1)) *
                  (C.pos (σ p.2) - C.pos (σ p.1)) := h6
            _ = ((N : ℂ) * cis (L (C.pos (σ p.1)) (C.pos (σ p.2)))) *
                  ((M : ℂ) * cis (C.arg (σ p.1) (σ p.2))) := congrArg₂ (· * ·) e1 e2
            _ = _ := by rw [h8]; push_cast; ring
        exact key _ _ h3.2 h2.2
      obtain ⟨n, hn'⟩ := argOf_turns h1 h4
      exact ⟨n, by simp only [hG]; linarith⟩
    -- the two lifts agree on the final triangle
    have htit : tb i < t := htm ▸ htbm him
    set v1 := (max r (tb i) + t)/2 with hv1
    set v2 := (v1 + t)/2 with hv2
    have hmx : max r (tb i) < t := max_lt hr htit
    have hv1a : max r (tb i) < v1 := by rw [hv1]; linarith
    have hv1b : v1 < t := by rw [hv1]; linarith
    have hv2a : v1 < v2 := by rw [hv2]; linarith
    have hv2b : v2 < t := by rw [hv2]; linarith
    have hp0 : (v1, v2) ∈ Tb :=
      ⟨⟨(le_max_right _ _).trans hv1a.le, hv1b.le⟩,
        ⟨(le_max_right _ _).trans (hv1a.trans hv2a).le, hv2b.le⟩, hv2a⟩
    have hG0 : G (v1, v2) = 0 := by
      have h3 := hσarg v1 ⟨(le_max_left _ _).trans_lt hv1a, hv1b⟩ v2 ⟨hv2a, hv2b⟩
      have h4 : (v1, v2) ∈ secantDomain (Iic t) := ⟨hv1b.le, hv2b.le, hv2a⟩
      have h5 : (σ v1, σ v2) ∈ secantDomain (Iic u) :=
        ⟨hσle _ hv1b.le, hσle _ hv2b.le, σ.strictMono hv2a⟩
      rw [hBarg _ h4, hCarg _ h5, hYpos, hYpos, hCexp _ (hσle _ hv1b.le),
        hCexp _ (hσle _ hv2b.le)] at h3
      change B.arg v1 v2 = C.arg (σ v1) (σ v2) +
        L (C.pos (σ v1) - Complex.I + Complex.I) (C.pos (σ v2) - Complex.I + Complex.I) at h3
      rw [sub_add_cancel, sub_add_cancel] at h3
      simp only [hG]
      linarith
    have hGz := zero_of_turns hTbc hGc hGint hp0 hG0
    have hi1 : tb (i+1) < t := htm ▸ htbm hi
    have hpi : (tb i, tb (i+1)) ∈ Tb :=
      ⟨⟨le_rfl, htit.le⟩, ⟨(htbm (Nat.lt_succ_self i)).le, hi1.le⟩, htbm (Nat.lt_succ_self i)⟩
    have h3 := hGz _ hpi
    simp only [hG] at h3
    have e3 : (b.X i v).2 = B.arg (tb i) (tb (i+1)) -
        L (back g (B.pos (tb i))) (back g (B.pos (tb (i+1)))) := hbarg
    have e4 : (d'.X i w).2 = C.arg (tc i) (tc (i+1)) - 0 := hcarg
    rw [e3, e4, ← hcl i him.le, ← hcl (i+1) hi.le, ← hCB _ htit.le, ← hCB _ hi1.le]
    linarith

end Transfer

end Items

end IGBlueprint.Lib.N27_1.Q025
