import IGBlueprint.Lib.N27_1ShortTail
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1_ExitWitness
import IGBlueprint.Lib.N4_1ClosedCurveMap
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N24_5I
import IGBlueprint.Lib.N30_2Trace

/-!
Piece 12o of node 27.1: equal exit output of a physical ray and a successful wall ray carries
the successful turn to the physical ray.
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

/-- The exit front of a regular ray is its passage read along the exponential clock. -/
theorem front_read {γ : Ray} (h : regular U z γ) {k θ t : ℝ}
    (ht : t ∈ (Passage.ray U z γ k θ).I) :
    let F : ℝ → Sph := fun s =>
      if s ≤ 0 then pt z else pt ((Passage.ray U z γ k θ).pos (t + Real.log s))
    ContinuousOn F unitInterval ∧ Ray.front U z γ t = Curve.ofFun F := by
  intro F
  obtain ⟨hl, -⟩ := ArcSample h.2.2.2.2 k θ
  obtain ⟨ho, -, hIic, hc, hlim, -⟩ := hl
  have hle : ∀ s ∈ unitInterval, t + Real.log s ≤ t := fun s hs => by
    have := Real.log_nonpos hs.1 hs.2
    linarith
  have hF : ContinuousOn F unitInterval := by
    intro s hs
    rcases hs.1.lt_or_eq with h0 | h0
    · have hr : t + Real.log s ∈ (Passage.ray U z γ k θ).I := hIic t ht (hle s hs)
      have h2 : ContinuousAt (fun s => t + Real.log s) s :=
        continuousAt_const.add (Real.continuousAt_log h0.ne')
      have h3 : ContinuousAt (Passage.ray U z γ k θ).pos (t + Real.log s) :=
        hc.continuousAt (ho.mem_nhds hr)
      have h1 : ContinuousAt (fun s => pt ((Passage.ray U z γ k θ).pos (t + Real.log s))) s :=
        (OnePoint.continuous_coe.tendsto _).comp (h3.tendsto.comp h2.tendsto)
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [lt_mem_nhds h0] with x hx
      exact (if_neg (not_le.2 hx)).symm
    · have hF0 : F s = pt z := if_pos h0.symm.le
      have h1 : Tendsto F (𝓝[Ici 0] 0) (𝓝 (pt z)) := by
        have hu : Ici (0:ℝ) = {0} ∪ Ioi 0 := by
          rw [singleton_union, Ioi_insert]
        rw [hu, nhdsWithin_union, tendsto_sup]
        constructor
        · rw [nhdsWithin_singleton, tendsto_pure_left]
          intro W hW
          show F 0 ∈ W
          rw [show F 0 = pt z from if_pos le_rfl]
          exact mem_of_mem_nhds hW
        · have h2 : Tendsto (fun s => t + Real.log s) (𝓝[>] 0) atBot :=
            tendsto_atBot_add_const_left _ t Real.tendsto_log_nhdsGT_zero
          refine ((OnePoint.continuous_coe.tendsto z).comp (hlim.comp h2)).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with x hx
          exact (if_neg (not_le.2 hx)).symm
      rw [← h0]
      show Tendsto F (𝓝[unitInterval] 0) (𝓝 (F 0))
      rw [show F 0 = pt z from if_pos le_rfl]
      exact h1.mono_left (nhdsWithin_mono _ fun x hx => hx.1)
  refine ⟨hF, ?_⟩
  set f : ℝ → Sph := fun s =>
    if s ≤ 0 then pt 0 else pt ((Ray.atClock (around U z) γ t).η (t + Real.log s)) with hf
  have hfront : Ray.front U z γ t = (Curve.ofFun f).map (translate z) := rfl
  have hfF : EqOn (translate z ∘ f) F unitInterval := by
    intro s hs
    by_cases h0 : s ≤ 0
    · show translate z (f s) = F s
      rw [show f s = pt 0 from if_pos h0, show F s = pt z from if_pos h0]
      show pt (0 + z) = pt z
      rw [zero_add]
    · show translate z (f s) = F s
      rw [show f s = pt ((Ray.atClock (around U z) γ t).η (t + Real.log s)) from if_neg h0,
        show F s = pt ((Passage.ray U z γ k θ).pos (t + Real.log s)) from if_neg h0]
      have hr : t + Real.log s ∈ (Passage.ray U z γ k θ).I := hIic t ht (hle s hs)
      obtain ⟨n, hn⟩ : Ray.live (around U z) γ t := ht
      have h' := h
      obtain ⟨hex, hcons, hreg, -, -⟩ := h'
      have h1 := (ReadLogStage (fun m => StageOrder hex hcons hreg m) (n := n) (t := t) hn).2
      have h2 : (Ray.atClock (around U z) γ t).η (t + Real.log s) =
          (γ n).η (t + Real.log s) := by
        rw [h1]
        show (γ n).η (min t (t + Real.log s)) = _
        rw [min_eq_right (hle s hs)]
      show pt ((Ray.atClock (around U z) γ t).η (t + Real.log s) + z) = _
      rw [h2, passage_pos h hr, atPoint_stage h ((hle s hs).trans hn)]
  have hfc : ContinuousOn f unitInterval := by
    have h1 : ContinuousOn (translate (-z) ∘ F) unitInterval :=
      (N30_2Trace.continuous_translate (-z)).comp_continuousOn hF
    refine h1.congr fun s hs => ?_
    have h2 := hfF hs
    show f s = translate (-z) (F s)
    rw [← h2]
    show f s = translate (-z) (translate z (f s))
    cases h3 : f s using OnePoint.rec with
    | infty => rfl
    | coe w =>
      show pt w = pt (w + z + -z)
      rw [add_neg_cancel_right]
  rw [hfront, N4_1.map_ofFun_closed isCompact_univ
    (N30_2Trace.continuous_translate z).continuousOn hfc (mapsTo_univ _ _)]
  unfold Curve.ofFun
  congr 2
  funext p
  exact propext (forall_congr' fun u => by rw [hfF u.2])

/-- The wall positions of a regular ray with bounded range lie in the trial disk. -/
theorem wall_trialDisk {w : Ray} (hw : regular hWin Complex.I w) {k θ : ℝ}
    (hR : Ray.rangeAt hWin Complex.I w ⊆ ball 0 2) :
    ∀ s ∈ (Passage.ray hWin Complex.I w k θ).I,
      (Passage.ray hWin Complex.I w k θ).pos s ∈ trialDisk := by
  intro s hs
  have h1 := passage_mem hw hs
  have h2 := passage_norm_lt hw hR hs
  refine ⟨h1, ?_⟩
  rw [mem_ball_zero_iff]
  linarith

/-- The inverse read of `g` is continuous on the image of the closed disk. -/
theorem back_continuousOn (hg : ContinuousOn g (closure trialDisk))
    (hi : InjOn g (closure trialDisk)) :
    ContinuousOn (back g) (g '' closure trialDisk) ∧
    (∀ y ∈ g '' closure trialDisk, back g y ∈ closure trialDisk ∧ g (back g y) = y) ∧
    ∀ x ∈ closure trialDisk, back g (g x) = x := by
  have hspec : ∀ y ∈ g '' closure trialDisk,
      back g y ∈ closure trialDisk ∧ g (back g y) = y := by
    intro y hy
    exact Classical.epsilon_spec (p := fun w => w ∈ closure trialDisk ∧ g w = y) hy
  have hinv : ∀ x ∈ closure trialDisk, back g (g x) = x := fun x hx =>
    hi (hspec _ (mem_image_of_mem g hx)).1 hx (hspec _ (mem_image_of_mem g hx)).2
  refine ⟨?_, hspec, hinv⟩
  have hK : IsCompact (closure trialDisk) := TrialDisk.2.2.2.1
  haveI : CompactSpace (closure trialDisk) := isCompact_iff_compactSpace.1 hK
  set f := Equiv.Set.imageOfInjOn g (closure trialDisk) hi with hf
  have hfc : Continuous f :=
    Continuous.subtype_mk (continuousOn_iff_continuous_restrict.1 hg) _
  set H := hfc.homeoOfEquivCompactToT2 with hH
  rw [continuousOn_iff_continuous_restrict]
  have h1 : (g '' closure trialDisk).restrict (back g) =
      fun y => ((H.symm y : closure trialDisk) : ℂ) := by
    funext y
    have h2 : g ((H.symm y : closure trialDisk) : ℂ) = y := by
      have h3 := H.apply_symm_apply y
      exact congrArg Subtype.val h3
    show back g y = _
    rw [← h2]
    exact hinv _ (H.symm y).2
  exact (continuous_subtype_val.comp H.symm.continuous).congr fun y => (congrFun h1 y).symm

/-- One exit prefix: equal exit curves give an increasing time matching of the two passages. -/
theorem match_prefix {v w : Ray} (hv : regular U z v) (hw : regular hWin Complex.I w)
    (hg : ContinuousOn g (closure trialDisk)) (hi : InjOn g (closure trialDisk))
    (hgI : g Complex.I = z) {tb tc : ℝ}
    (htb : tb ∈ (Passage.ray U z v k θ).I)
    (htc : tc ∈ (Passage.ray hWin Complex.I w k 0).I)
    (hR : Ray.rangeAt hWin Complex.I w ⊆ ball 0 2)
    (hin : ∀ r ≤ tb, (Passage.ray U z v k θ).pos r ∈ g '' trialDisk)
    (heq : (Ray.front U z v tb).map (atInfinity (back g)) =
      (Ray.front hWin Complex.I w tc).map (atInfinity id)) :
    ∃ τ : ℝ → ℝ, StrictMonoOn τ (Iic tb) ∧ ContinuousOn τ (Iic tb) ∧ τ tb = tc ∧
      (∀ r ≤ tb, g ((Passage.ray hWin Complex.I w k 0).pos (τ r)) =
        (Passage.ray U z v k θ).pos r) ∧
      MapsTo τ (Iic tb) (Iic tc) ∧ Iic tc ⊆ τ '' Iic tb := by
  set B := Passage.ray U z v k θ with hB
  set C := Passage.ray hWin Complex.I w k 0 with hC
  obtain ⟨hBl, -⟩ := ArcSample hv.2.2.2.2 k θ
  obtain ⟨hCl, -⟩ := ArcSample hw.2.2.2.2 k 0
  have hBIic := hBl.2.2.1
  have hCIic := hCl.2.2.1
  have hCT : ∀ s ∈ C.I, C.pos s ∈ trialDisk := wall_trialDisk hw hR
  obtain ⟨hbc, hbs, hbi⟩ := back_continuousOn hg hi
  obtain ⟨hFb, hfb⟩ := front_read hv htb
  obtain ⟨hFc, hfc⟩ := front_read hw htc
  set Fb : ℝ → Sph := fun s => if s ≤ 0 then pt z else pt (B.pos (tb + Real.log s)) with hFbd
  set Fc : ℝ → Sph := fun s =>
    if s ≤ 0 then pt Complex.I else pt (C.pos (tc + Real.log s)) with hFcd
  change Ray.front U z v tb = Curve.ofFun Fb at hfb
  change Ray.front hWin Complex.I w tc = Curve.ofFun Fc at hfc
  have hle : ∀ (t : ℝ) (u : unitInterval), t + Real.log u ≤ t := fun t u => by
    have := Real.log_nonpos u.2.1 u.2.2
    linarith
  have hDc : IsCompact (closure trialDisk) := TrialDisk.2.2.2.1
  have hIc : Complex.I ∈ closure trialDisk := subset_closure TrialDisk.2.2.1
  set K : Set Sph := pt '' (g '' closure trialDisk) with hK
  have hKc : IsCompact K := (hDc.image_of_continuousOn hg).image OnePoint.continuous_coe
  set K' : Set Sph := pt '' closure trialDisk with hK'
  have hK'c : IsCompact K' := hDc.image OnePoint.continuous_coe
  have hbcont : ContinuousOn (atInfinity (back g)) K := by
    refine (OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.continuousOn_image_iff).2 ?_
    exact OnePoint.continuous_coe.comp_continuousOn hbc
  have hgcont : ContinuousOn (atInfinity g) K' := by
    refine (OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.continuousOn_image_iff).2 ?_
    exact OnePoint.continuous_coe.comp_continuousOn hg
  have hFbK : MapsTo Fb unitInterval K := by
    intro s hs
    by_cases h0 : s ≤ 0
    · rw [show Fb s = pt z from if_pos h0]
      exact ⟨z, ⟨Complex.I, hIc, hgI⟩, rfl⟩
    · rw [show Fb s = pt (B.pos (tb + Real.log s)) from if_neg h0]
      exact ⟨_, image_mono subset_closure (hin _ (hle tb ⟨s, hs⟩)), rfl⟩
  have hFcK : MapsTo Fc unitInterval K' := by
    intro s hs
    by_cases h0 : s ≤ 0
    · rw [show Fc s = pt Complex.I from if_pos h0]
      exact ⟨_, hIc, rfl⟩
    · rw [show Fc s = pt (C.pos (tc + Real.log s)) from if_neg h0]
      exact ⟨_, subset_closure (hCT _ (hCIic tc htc (hle tc ⟨s, hs⟩))), rfl⟩
  have hmb : ContinuousOn (atInfinity (back g) ∘ Fb) unitInterval := hbcont.comp hFb hFbK
  set p1 : RawCurve := ⟨unitInterval.restrict (atInfinity (back g) ∘ Fb),
    continuousOn_iff_continuous_restrict.1 hmb⟩ with hp1
  set p2 : RawCurve := ⟨unitInterval.restrict Fc,
    continuousOn_iff_continuous_restrict.1 hFc⟩ with hp2
  have hid : atInfinity (id : ℂ → ℂ) = id := by
    funext x
    cases x using OnePoint.rec <;> rfl
  have hraw : Curve.ofRaw p1 = Curve.ofRaw p2 := by
    have h1 : (Ray.front U z v tb).map (atInfinity (back g)) = Curve.ofRaw p1 := by
      rw [hfb, N4_1.map_ofFun_closed hKc hbcont hFb hFbK]
      exact N17_2Chart.ofFun_eq fun _ => rfl
    have h2 : (Ray.front hWin Complex.I w tc).map (atInfinity id) = Curve.ofRaw p2 := by
      rw [hfc, hid, N4_1.map_ofFun_closed isCompact_univ continuousOn_id hFc (mapsTo_univ _ _)]
      exact N17_2Chart.ofFun_eq fun _ => rfl
    rw [← h1, ← h2, heq]
  have h0 := N24_5.matchCost_zero_of_eq hraw
  have hp1K : ∀ u, p1 u ∈ K' := by
    intro u
    have h1 := hFbK u.2
    obtain ⟨y, hy, hyu⟩ := h1
    show atInfinity (back g) (Fb u) ∈ K'
    rw [← hyu]
    exact ⟨back g y, (hbs y hy).1, rfl⟩
  have hp2K : ∀ u, p2 u ∈ K' := fun u => hFcK u.2
  have h0' := N17_2Chart.matchCost_comp_eq_zero hK'c hgcont hp1K hp2K h0
  set q1 := N17_2Chart.comp (atInfinity g) p1 hgcont hp1K with hq1
  set q2 := N17_2Chart.comp (atInfinity g) p2 hgcont hp2K with hq2
  have hq1v : ∀ u : unitInterval, q1 u = Fb u := by
    intro u
    obtain ⟨y, hy, hyu⟩ := hFbK u.2
    show atInfinity g (atInfinity (back g) (Fb u)) = Fb u
    rw [← hyu]
    show pt (g (back g y)) = pt y
    rw [(hbs y hy).2]
  have hq1p : ∀ u : unitInterval, 0 < (u:ℝ) → q1 u = pt (B.pos (tb + Real.log u)) :=
    fun u hu => by
      rw [hq1v]
      exact if_neg (not_le.2 hu)
  have hq2p : ∀ u : unitInterval, 0 < (u:ℝ) → q2 u = pt (g (C.pos (tc + Real.log u))) :=
    fun u hu => by
      show atInfinity g (Fc u) = _
      rw [show Fc u = pt (C.pos (tc + Real.log u)) from if_neg (not_le.2 hu)]
      rfl
  have n1 := nowhere_const (p := q1) (f := B.pos) (t := tb) hq1p fun r hr => by
    obtain ⟨d, hd, -, -, hinj, -⟩ := (hBl.2.2.2.2.2 r (hBIic tb htb hr)).2
    exact ⟨d, hd, hinj⟩
  have n2 := nowhere_const (p := q2) (f := fun r => g (C.pos r)) (t := tc) hq2p fun r hr => by
    obtain ⟨d, hd, hsub, -, hinj, -⟩ := (hCl.2.2.2.2.2 r (hCIic tc htc hr)).2
    refine ⟨d, hd, fun x hx y hy hxy => hinj hx hy (hi ?_ ?_ hxy)⟩
    · exact subset_closure (hCT _ (hsub hx))
    · exact subset_closure (hCT _ (hsub hy))
  obtain ⟨φ, hφ⟩ := exists_orderIso_of_matchCost h0' n1 n2
  have hφ0 : φ 0 = 0 := φ.map_bot
  have hφ1 : φ 1 = 1 := φ.map_top
  have hφpos : ∀ u : unitInterval, 0 < (u:ℝ) → 0 < ((φ u : unitInterval) : ℝ) := by
    intro u hu
    have h1 : φ 0 < φ u := φ.strictMono hu
    rw [hφ0] at h1
    exact h1
  set s : ℝ → unitInterval := fun r => projIcc 0 1 zero_le_one (Real.exp (r - tb)) with hs
  have hsv : ∀ r ≤ tb, ((s r : unitInterval) : ℝ) = Real.exp (r - tb) := by
    intro r hr
    show ((projIcc 0 1 zero_le_one (Real.exp (r - tb)) : unitInterval) : ℝ) = _
    rw [projIcc_of_mem zero_le_one
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩]
  have hspos : ∀ r ≤ tb, 0 < ((s r : unitInterval) : ℝ) := fun r hr => by
    rw [hsv r hr]
    exact Real.exp_pos _
  have hsm : ∀ r ≤ tb, ∀ r' ≤ tb, r < r' → s r < s r' := by
    intro r hr r' hr' h
    show ((s r : unitInterval) : ℝ) < (s r' : unitInterval)
    rw [hsv r hr, hsv r' hr']
    exact Real.exp_lt_exp.2 (by linarith)
  set τ : ℝ → ℝ := fun r => tc + Real.log (φ (s r)) with hτ
  have hmono : StrictMonoOn τ (Iic tb) := by
    intro r hr r' hr' h
    have h1 := φ.strictMono (hsm r hr r' hr' h)
    have h2 := Real.log_lt_log (hφpos _ (hspos r hr)) h1
    simp only [hτ]
    linarith
  have hcont : ContinuousOn τ (Iic tb) := by
    have h1 : Continuous fun r => ((φ (s r) : unitInterval) : ℝ) :=
      continuous_subtype_val.comp (φ.continuous.comp
        (continuous_projIcc.comp (by fun_prop)))
    exact continuousOn_const.add
      (h1.continuousOn.log fun r hr => (hφpos _ (hspos r hr)).ne')
  have htop : τ tb = tc := by
    have h1 : s tb = 1 := by
      apply Subtype.ext
      rw [hsv tb le_rfl]
      simp
    simp only [hτ, h1, hφ1]
    simp
  have hmaps : MapsTo τ (Iic tb) (Iic tc) := fun r _ => hle tc (φ (s r))
  refine ⟨τ, hmono, hcont, htop, fun r hr => ?_, hmaps, fun x hx => ?_⟩
  · have h1 := hφ (s r)
    rw [hq2p _ (hφpos _ (hspos r hr)), hq1p _ (hspos r hr)] at h1
    have h2 : tb + Real.log (s r) = r := by
      rw [hsv r hr, Real.log_exp]
      ring
    rw [h2] at h1
    exact OnePoint.coe_injective h1
  · set u : unitInterval := ⟨Real.exp (x - tc), (Real.exp_pos _).le,
      Real.exp_le_one_iff.2 (by have : x ≤ tc := hx; linarith)⟩ with hu
    have hu0 : 0 < (u:ℝ) := Real.exp_pos _
    have hv0 : 0 < ((φ.symm u : unitInterval) : ℝ) := by
      have h1 : φ.symm 0 < φ.symm u := φ.symm.strictMono hu0
      have h2 : φ.symm 0 = 0 := φ.symm.map_bot
      rw [h2] at h1
      exact h1
    set r := tb + Real.log (φ.symm u) with hr
    have hrt : r ≤ tb := hle tb (φ.symm u)
    refine ⟨r, hrt, ?_⟩
    have h1 : s r = φ.symm u := by
      apply Subtype.ext
      rw [hsv r hrt, hr, add_sub_cancel_left, Real.exp_log hv0]
    have h2 : Real.log (u:ℝ) = x - tc := Real.log_exp _
    simp only [hτ, h1, φ.apply_symm_apply, h2]
    ring

theorem carryTurn (h : capOK U k e z g a L) (hn : nestAt V z (g '' trialDisk))
    {v w : Ray} (hv : regular U z v) (hw : regular hWin Complex.I w)
    {i : ℕ} {out : Code}
    (hp : exitCode U z v k θ V id (back g) L i out True)
    (hq : exitCode hWin Complex.I w k 0 V g id (fun _ _ => 0) i out True)
    (hs : won k e w) :
    markedSuccess (Passage.ray U z v k θ) k e g L := by
  obtain ⟨hg, hi, hmaps, hgI, -, hL, -⟩ := h
  obtain ⟨T, hR, -, x, -, hx2, hland, hgap⟩ := hs
  have hCoff : (Passage.ray hWin Complex.I w k 0).offset = 0 := by
    simp [Passage.ray, Passage.fromRay, Passage.logLine, Passage.project]
  set B := Passage.ray U z v k θ with hB
  set C := Passage.ray hWin Complex.I w k 0 with hC
  obtain ⟨hBl, -⟩ := ArcSample hv.2.2.2.2 k θ
  obtain ⟨hCl, -⟩ := ArcSample hw.2.2.2.2 k 0
  have hBo := hBl.1
  have hBIic := hBl.2.2.1
  have hBc := hBl.2.2.2.1
  have hCo := hCl.1
  have hCIic := hCl.2.2.1
  have hCc := hCl.2.2.2.1
  have hCT : ∀ s ∈ C.I, C.pos s ∈ trialDisk := wall_trialDisk hw hR
  obtain ⟨-, hbs, hbi⟩ := back_continuousOn hg hi
  obtain ⟨tb, htbm, hbx, hbarg, hbshort⟩ := hp
  obtain ⟨tc, htcm, hcx, hcarg, hcshort⟩ := hq
  have hsb := hbshort.1 trivial
  have hsc := hcshort.1 trivial
  have hVsub : ∀ m, points (V m) ⊆ g '' trialDisk := fun m => by
    rw [← hn.2]
    exact subset_iUnion (fun m => points (V m)) m
  have hVcl : ∀ m, closure (points (V m)) ⊆ points (V (m+1)) := fun m => (hn.1 m).2.2.2.2
  -- positions up to an exit stay in the image of the disk
  have hin : ∀ m, ∀ r ≤ tb m, B.pos r ∈ g '' trialDisk := by
    intro m r hr
    rcases hr.lt_or_eq with h1 | h1
    · exact hVsub m ((hbx m).2.2.1 r (hBIic _ (hbx m).1 h1.le) h1)
    · rw [h1]
      apply hVsub (m+1)
      apply hVcl m
      have hcat : ContinuousAt B.pos (tb m) := hBc.continuousAt (hBo.mem_nhds (hbx m).1)
      refine mem_closure_of_tendsto (hcat.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (tb m))))
        ?_
      filter_upwards [self_mem_nhdsWithin] with r' hr'
      exact (hbx m).2.2.1 r' (hBIic _ (hbx m).1 (show r' ≤ tb m from le_of_lt hr')) hr'
  have heq : ∀ m, (Ray.front U z v (tb m)).map (atInfinity (back g)) =
      (Ray.front hWin Complex.I w (tc m)).map (atInfinity id) := fun m =>
    ((hbx m).2.2.2.symm).trans (hcx m).2.2.2
  have hmatch := fun m => match_prefix hv hw hg hi hgI (hbx m).1 (hcx m).1 hR (hin m) (heq m)
  choose τm hτmono hτcont hτtop hτg hτmaps hτsurj using hmatch
  -- the live time reached by the exits
  obtain ⟨rs, hrs, hrsout⟩ : ∃ r ∈ B.I, B.pos r ∉ g '' closure trialDisk := by
    obtain ⟨hex, hc, hr, -, hrl⟩ := hv
    have h1 := ExitWitness (k := k) (θ := θ) hex hc hr hrl
    exact h1 (g '' closure trialDisk) (image_subset_iff.2 hmaps)
      (TrialDisk.2.2.2.1.image_of_continuousOn hg)
  have htbrs : ∀ m, tb m < rs := by
    intro m
    by_contra hc
    exact hrsout (image_mono subset_closure (hin m rs (not_lt.1 hc)))
  have hbdd : BddAbove (range tb) := ⟨rs, by
    rintro _ ⟨m, rfl⟩
    exact (htbrs m).le⟩
  set t := ⨆ m, tb m with ht
  have htI : t ∈ B.I := hBIic rs hrs (ciSup_le fun m => (htbrs m).le)
  have htbt : ∀ m, tb m < t := fun m =>
    (htbm (Nat.lt_succ_self m)).trans_le (le_ciSup hbdd (m+1))
  have hcof : ∀ r < t, ∃ m, r ≤ tb m := by
    intro r hr
    obtain ⟨m, hm⟩ := exists_lt_of_lt_ciSup hr
    exact ⟨m, hm.le⟩
  have htbI : ∀ m, ∀ r ≤ tb m, r ∈ B.I := fun m r hr => hBIic _ (hbx m).1 hr
  have htcI : ∀ m, ∀ r ≤ tc m, r ∈ C.I := fun m r hr => hCIic _ (hcx m).1 hr
  -- the matchings agree on their common pasts
  have hagree : ∀ m n, m ≤ n → ∀ r ≤ tb m, τm n r = τm m r := by
    intro m n hmn r hr
    have hmn' : tb m ≤ tb n := htbm.monotone hmn
    have htopn : τm n (tb m) = tc m := by
      rcases lt_trichotomy (τm n (tb m)) (tc m) with h1 | h1 | h1
      · have h2 := (hcx m).2.2.1 _ (htcI m _ h1.le) h1
        rw [hτg n _ hmn'] at h2
        exact absurd h2 (hbx m).2.1
      · exact h1
      · have h2 : tc m ∈ Iic (tc n) := h1.le.trans (hτmaps n (mem_Iic.2 hmn'))
        obtain ⟨r', hr', h3⟩ := hτsurj n h2
        have h4 : r' < tb m := by
          refine (hτmono n).lt_iff_lt hr' hmn' |>.1 ?_
          rw [h3]
          exact h1
        have h5 := (hbx m).2.2.1 r' (htbI m r' h4.le) h4
        have h6 : g (C.pos (tc m)) = B.pos r' := by
          rw [← h3]
          exact hτg n r' hr'
        change B.pos r' ∈ points (V m) at h5
        rw [← h6] at h5
        exact absurd h5 (hcx m).2.1
    have hsubI : Iic (tb m) ⊆ Iic (tb n) := Iic_subset_Iic.2 hmn'
    set S : Set (Iic (tb m)) := {p | τm n p = τm m p} with hS
    have hScl : IsClosed S :=
      isClosed_eq (continuousOn_iff_continuous_restrict.1 ((hτcont n).mono hsubI))
        (continuousOn_iff_continuous_restrict.1 (hτcont m))
    have hSop : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      rintro ⟨r0, hr0⟩ h0
      change τm n r0 = τm m r0 at h0
      set w0 := τm m r0 with hw0
      have hw0I : w0 ∈ C.I := htcI m _ (hτmaps m hr0)
      obtain ⟨d, hd, hsub, -, hinj, -⟩ := (hCl.2.2.2.2.2 w0 hw0I).2
      have h1 : ∀ᶠ p : Iic (tb m) in 𝓝 ⟨r0, hr0⟩, τm n p.1 ∈ Ioo (w0 - d) (w0 + d) := by
        have h2 := (continuousOn_iff_continuous_restrict.1
          ((hτcont n).mono hsubI)).tendsto ⟨r0, hr0⟩
        refine h2.eventually (Ioo_mem_nhds ?_ ?_)
        · show w0 - d < τm n r0
          rw [h0]
          linarith
        · show τm n r0 < w0 + d
          rw [h0]
          linarith
      have h3 : ∀ᶠ p : Iic (tb m) in 𝓝 ⟨r0, hr0⟩, τm m p.1 ∈ Ioo (w0 - d) (w0 + d) := by
        have h2 := (continuousOn_iff_continuous_restrict.1 (hτcont m)).tendsto ⟨r0, hr0⟩
        refine h2.eventually (Ioo_mem_nhds ?_ ?_)
        · show w0 - d < τm m r0
          linarith
        · show τm m r0 < w0 + d
          linarith
      filter_upwards [h1, h3] with p hp1 hp2
      have hp1' := Ioo_subset_Icc_self hp1
      have hp2' := Ioo_subset_Icc_self hp2
      refine hinj hp1' hp2' (hi (subset_closure (hCT _ (hsub hp1')))
        (subset_closure (hCT _ (hsub hp2'))) ?_)
      rw [hτg n _ (hsubI p.2), hτg m _ p.2]
    haveI : PreconnectedSpace (Iic (tb m)) := Subtype.preconnectedSpace isPreconnected_Iic
    have hSne : S.Nonempty := by
      refine ⟨⟨tb m, mem_Iic.2 le_rfl⟩, ?_⟩
      show τm n (tb m) = τm m (tb m)
      rw [htopn, hτtop m]
    have hSu := IsClopen.eq_univ ⟨hScl, hSop⟩ hSne
    have h1 : (⟨r, hr⟩ : Iic (tb m)) ∈ S := by
      rw [hSu]
      exact mem_univ _
    exact h1
  set τ : ℝ → ℝ := fun r => if h : ∃ m, r ≤ tb m then τm (Nat.find h) r else 0 with hτ
  have hττ : ∀ m, ∀ r ≤ tb m, τ r = τm m r := by
    intro m r hr
    have h1 : ∃ m, r ≤ tb m := ⟨m, hr⟩
    simp only [hτ, dif_pos h1]
    exact (hagree _ m (Nat.find_min' h1 hr) r (Nat.find_spec h1)).symm
  have hτg' : ∀ r < t, g (C.pos (τ r)) = B.pos r := by
    intro r hr
    obtain ⟨m, hm⟩ := hcof r hr
    rw [hττ m r hm]
    exact hτg m r hm
  have hτC : ∀ r < t, τ r ∈ C.I := by
    intro r hr
    obtain ⟨m, hm⟩ := hcof r hr
    rw [hττ m r hm]
    exact htcI m _ (hτmaps m hm)
  have hτsm : StrictMonoOn τ (Iio t) := by
    intro r hr r' hr' hlt
    obtain ⟨m, hm⟩ := hcof r' hr'
    rw [hττ m r' hm, hττ m r (hlt.le.trans hm)]
    exact hτmono m (mem_Iic.2 (hlt.le.trans hm)) hm hlt
  have hτco : ContinuousOn τ (Iio t) := by
    intro r hr
    obtain ⟨m, hm⟩ := exists_lt_of_lt_ciSup (show r < ⨆ m, tb m from hr)
    have h1 : ContinuousAt (τm m) r := (hτcont m).continuousAt (Iic_mem_nhds hm)
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds hm] with x hx
    exact (hττ m x (le_of_lt hx)).symm
  have hτtop' : ∀ m, τ (tb m) = tc m := fun m => by rw [hττ m _ le_rfl, hτtop m]
  have hCpos : ∀ r < t, C.pos (τ r) ∈ closure trialDisk := fun r hr =>
    subset_closure (hCT _ (hτC r hr))
  have hback : ∀ r < t, back g (B.pos r) = C.pos (τ r) := fun r hr => by
    rw [← hτg' r hr]
    exact hbi _ (hCpos r hr)
  -- the short tails carry lifted secants
  set Jb : Set ℝ := Ico (tb i) t with hJb
  have hJbI : Jb ⊆ B.I := fun r hr => hBIic t htI hr.2.le
  set Jc : Set ℝ := {y | tc i ≤ y ∧ ∃ m, y ≤ tc m} with hJc
  have hJcI : Jc ⊆ C.I := by
    rintro y ⟨-, m, hm⟩
    exact htcI m y hm
  have hsmall : ∀ (q : ℂ) (S S' : Set ℂ), S ⊆ S' → smallTail q S' → smallTail q S := by
    rintro q S S' hSS ⟨a', b', r', hr', hfar, hsub⟩
    exact ⟨a', b', r', hr', hfar, hSS.trans hsub⟩
  have hBsec := short_secants (k := k) (θ := θ) hv (J := Jb) hJbI ordConnected_Ico (by
    refine hsmall _ _ _ ?_ hsb.1
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨m, hm⟩ := hcof r hr.2
    exact ⟨B.pos r, ⟨r, ⟨⟨hJbI hr, hr.1⟩, mem_iUnion.2 ⟨m, hm⟩⟩, rfl⟩, rfl⟩)
  have hCsec := short_secants (k := k) (θ := 0) hw (J := Jc) hJcI (by
    refine ⟨fun y hy y' hy' s hs => ?_⟩
    obtain ⟨m, hm⟩ := hy'.2
    exact ⟨hy.1.trans hs.1, m, hs.2.trans hm⟩) (by
    refine hsmall _ _ _ ?_ hsc.2
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨m, hm⟩ := hy.2
    exact ⟨C.pos y, ⟨y, ⟨⟨hJcI hy, hy.1⟩, mem_iUnion.2 ⟨m, hm⟩⟩, rfl⟩, rfl⟩)
  have hτJ : ∀ r ∈ Jb, τ r ∈ Jc := by
    intro r hr
    obtain ⟨m, hm⟩ := hcof r hr.2
    refine ⟨?_, m, ?_⟩
    · rw [← hτtop' i]
      exact (hτsm.monotoneOn (htbt i) hr.2 hr.1)
    · rw [hττ m r hm]
      exact hτmaps m hm
  set Tb : Set (ℝ × ℝ) := secantDomain Jb with hTb
  have hTbc : Convex ℝ Tb := by
    have h1 : Tb = (Jb ×ˢ Jb) ∩ {p : ℝ × ℝ | p.1 - p.2 < 0} := by
      ext p
      simp only [hTb, secantDomain, mem_setOf_eq, mem_inter_iff, mem_prod, sub_neg, and_assoc]
    rw [h1]
    exact ((convex_Ico _ _).prod (convex_Ico _ _)).inter
      (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear 0)
  have hττT : ∀ p ∈ Tb, (τ p.1, τ p.2) ∈ secantDomain Jc := fun p hp =>
    ⟨hτJ _ hp.1, hτJ _ hp.2.1, hτsm hp.1.2 hp.2.1.2 hp.2.2⟩
  have hττc : ContinuousOn (fun p : ℝ × ℝ => (τ p.1, τ p.2)) Tb :=
    (hτco.comp continuous_fst.continuousOn fun p hp => hp.1.2).prodMk
      (hτco.comp continuous_snd.continuousOn fun p hp => hp.2.1.2)
  have hne : ∀ p ∈ Tb, C.pos (τ p.1) ≠ C.pos (τ p.2) := by
    intro p hp hc
    have h1 := congrArg g hc
    rw [hτg' _ hp.1.2, hτg' _ hp.2.1.2] at h1
    exact hp.2.2.ne (hBsec.2 hp.1 hp.2.1 h1)
  have hCτc : ContinuousOn (fun r => C.pos (τ r)) (Iio t) :=
    hCc.comp hτco fun r hr => hτC r hr
  set F : ℝ × ℝ → ℝ := fun p => B.arg p.1 p.2 - C.arg (τ p.1) (τ p.2) -
    L (C.pos (τ p.1)) (C.pos (τ p.2)) with hF
  have hFc : ContinuousOn F Tb := by
    refine ((hBsec.1.1).sub (hCsec.1.1.comp hττc hττT)).sub ?_
    refine hL.1.comp (f := fun p : ℝ × ℝ => (C.pos (τ p.1), C.pos (τ p.2))) ?_
      fun p hp => ⟨hCpos _ hp.1.2, hCpos _ hp.2.1.2, hne p hp⟩
    exact (hCτc.comp continuous_fst.continuousOn fun p hp => hp.1.2).prodMk
      (hCτc.comp continuous_snd.continuousOn fun p hp => hp.2.1.2)
  have hFint : ∀ p ∈ Tb, ∃ n : ℤ, F p = n * (2*π) := by
    intro p hp
    have h1 := (hBsec.1.2 p hp).2
    have h2 := (hCsec.1.2 _ (hττT p hp)).2
    have h3 := (hL.2 _ (hCpos _ hp.1.2) _ (hCpos _ hp.2.1.2) (hne p hp)).1.2
    have hB0 : B.pos p.2 - B.pos p.1 ≠ 0 := (hBsec.1.2 p hp).1
    have hC0 : C.pos (τ p.2) - C.pos (τ p.1) ≠ 0 := sub_ne_zero.2 (hne p hp).symm
    set δB := B.pos p.2 - B.pos p.1 with hδB
    set δC := C.pos (τ p.2) - C.pos (τ p.1) with hδC
    set α := B.arg p.1 p.2 with hα
    set β := C.arg (τ p.1) (τ p.2) with hβ
    set γ' := L (C.pos (τ p.1)) (C.pos (τ p.2)) with hγ
    have h4 : (g (C.pos (τ p.2)) - g (C.pos (τ p.1))) / δC = δB / δC := by
      rw [hτg' _ hp.1.2, hτg' _ hp.2.1.2]
    rw [h4] at h3
    have h5 : δB = ((‖δB / δC‖ * ‖δC‖ : ℝ) : ℂ) * cis (γ' + β) := by
      have key : ∀ N M : ℝ, δB / δC = (N : ℂ) * cis γ' → δC = (M : ℂ) * cis β →
          δB = ((N * M : ℝ) : ℂ) * cis (γ' + β) := by
        intro N M e1 e2
        have h6 : δB = (δB / δC) * δC := (div_mul_cancel₀ _ hC0).symm
        have hcis : cis (γ' + β) = cis γ' * cis β := by
          simp only [cis]
          rw [← Complex.exp_add]
          push_cast
          ring_nf
        calc δB = (δB / δC) * δC := h6
          _ = ((N : ℂ) * cis γ') * ((M : ℂ) * cis β) := congrArg₂ (· * ·) e1 e2
          _ = ((N * M : ℝ) : ℂ) * cis (γ' + β) := by rw [hcis]; push_cast; ring
      exact key _ _ h3 h2
    have h7 : ‖δB / δC‖ * ‖δC‖ = ‖δB‖ := by
      rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hC0)]
    rw [h7] at h5
    have h8 : cis α = cis (γ' + β) := by
      have h9 : (‖δB‖ : ℂ) * cis α = (‖δB‖ : ℂ) * cis (γ' + β) := h1.symm.trans h5
      exact mul_left_cancel₀ (by simpa using hB0) h9
    obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 h8
    refine ⟨n, ?_⟩
    have h10 := congrArg Complex.im hn'
    simp at h10
    show α - β - γ' = _
    linarith
  have hp0 : (tb i, tb (i+1)) ∈ Tb :=
    ⟨⟨le_rfl, htbt i⟩, ⟨(htbm (Nat.lt_succ_self i)).le, htbt (i+1)⟩, htbm (Nat.lt_succ_self i)⟩
  have hF0 : F (tb i, tb (i+1)) = 0 := by
    have h1 := hbarg.symm.trans hcarg
    simp only [sub_zero] at h1
    rw [hback _ (htbt i), hback _ (htbt (i+1))] at h1
    show B.arg (tb i) (tb (i+1)) - C.arg (τ (tb i)) (τ (tb (i+1))) -
      L (C.pos (τ (tb i))) (C.pos (τ (tb (i+1)))) = 0
    rw [hτtop' i, hτtop' (i+1)] at h1 ⊢
    linarith
  have hFz : ∀ p ∈ Tb, F p = 0 := by
    intro p hp
    obtain ⟨n, hn'⟩ := hFint p hp
    by_contra hcon
    have hn0 : n ≠ 0 := fun h0 => hcon (by rw [hn', h0]; simp)
    have h1 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have hpi := Real.pi_pos
    have h2 : 2*π ≤ |F p| := by
      rw [hn', abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*π)]
      nlinarith
    have h3 : π ∈ F '' Tb ∨ -π ∈ F '' Tb := by
      rcases le_abs.1 h2 with h4 | h4
      · left
        refine hTbc.isPreconnected.intermediate_value hp0 hp hFc ⟨?_, ?_⟩
        · rw [hF0]; positivity
        · linarith
      · right
        refine hTbc.isPreconnected.intermediate_value hp hp0 hFc ⟨?_, ?_⟩
        · linarith
        · rw [hF0]; linarith
    have h5 : ∀ q ∈ Tb, |F q| ≠ π := by
      intro q hq hc
      obtain ⟨m, hm⟩ := hFint q hq
      rw [hm, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*π)] at hc
      have h6 : |(m:ℝ)| * 2 = 1 := by
        have h7 : |(m:ℝ)| * 2 * π = 1 * π := by linarith
        exact mul_right_cancel₀ hpi.ne' h7
      have h8 : |m| * 2 = 1 := by exact_mod_cast h6
      omega
    rcases h3 with ⟨q, hq, hq'⟩ | ⟨q, hq, hq'⟩
    · exact h5 q hq (by rw [hq', abs_of_pos hpi])
    · exact h5 q hq (by rw [hq', abs_neg, abs_of_pos hpi])
  have hlate : Tendsto τ (𝓝[<] t) (late C.I) := by
    unfold late
    refine tendsto_iInf.2 fun s => tendsto_iInf.2 fun hsC => tendsto_principal.2 ?_
    obtain ⟨m0, hm0⟩ := exit_cofinal hw (hg.mono subset_closure) TrialDisk.2.2.1 hn hCT hsC
    have h1 : s < tc m0 := hm0 m0 le_rfl (tc m0) (hcx m0).1 (hcx m0).2.1
    filter_upwards [Ioo_mem_nhdsLT (htbt m0)] with r hr
    refine ⟨hτC r hr.2, h1.trans ?_⟩
    rw [← hτtop' m0]
    exact hτsm (htbt m0) hr.2 hr.1
  refine ⟨C, τ, t, x, hx2, hCoff, hgap, hlate, ?_, ?_, ?_⟩
  · rintro _ ⟨r, ⟨-, hr⟩, rfl⟩
    exact ⟨C.pos (τ r), hCT _ (hτC r hr), hτg' r hr⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ⟨hCpos r hr, hτg' r hr⟩
  · filter_upwards [Ioo_mem_nhdsLT (htbt i)] with r hr
    filter_upwards [Ioo_mem_nhdsLT hr.2] with u hu
    have h1 : (r, u) ∈ Tb := ⟨⟨hr.1.le, hr.2⟩, ⟨(hr.1.trans hu.1).le, hu.2⟩, hu.1⟩
    have h2 := hFz _ h1
    simp only [hF] at h2
    linarith

end Transfer

end Items

end IGBlueprint.Lib.N27_1.Q025
