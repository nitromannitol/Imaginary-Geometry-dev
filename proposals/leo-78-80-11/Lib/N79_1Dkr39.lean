import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1DkfCrs
import IGBlueprint.Lib.N79_1RingCode
import IGBlueprint.Lib.N80_4MapAnalytic
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr31
import IGBlueprint.Lib.N79_1Dkr32
import IGBlueprint.Lib.N79_1Dkr33
import IGBlueprint.Lib.N79_1Dkr35
import IGBlueprint.Lib.N79_1Dkr37
import IGBlueprint.Lib.N79_1Dkr38

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 37721 to 38296. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from CutRefTurn.lean -/
section
set_option autoImplicit false

/- The angles of the grown cut against the angles of the old one (field half of `RestPart`).

`J` is grown from `I` along the radial path `r` up to `t`, `g = radialInv r.W t`, `Φ` reads the strip of `J` in the
strip of `I`, `ζ_K = stubMap K`.  Then `ζ_I ∘ Φ = g ∘ ζ_J`; the arguments of `ζ_I ∘ Φ` and of its derivative differ
from those of `J` by the logarithms of `g(z)/z` and `g'(z)`, the turning of `Φ`, and `m` whole turns. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.CutRoute IGBlueprint.CutRefDriver
  IGBlueprint.RefRoot IGBlueprint.Root79Transport IGBlueprint.CutRefRot
open IGBlueprint.Lib.RadGen IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N23_1

namespace IGBlueprint.CutRefTurn
open IGBlueprint.CutRefLine IGBlueprint.CutRefEdge
variable {K : AnnularCut} {α : ℝ → ℝ}
variable {I J : AnnularCut} {r : Radial} {t : ℝ≥0} {A : Curve} {m : ℤ}

/-- **The angles of the grown cut.** -/
theorem angle_data (G : TurnGrown I J r t A m) : ∃ Φ : ℂ → ℂ, ∀ w ∈ J.openStrip,
    Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w ∧ stubMap J w ∈ D ∧
      stubMap I (Φ w) = radialInv r.W t (stubMap J w) ∧ I.diskLift (Φ w) = J.diskLift w ∧
      refArg I (Φ w) =
        refArg J w + (logRatio D (radialInv r.W t) (-(t : ℝ)) (stubMap J w)).im - turn m ∧
      refTurn I (Φ w) = refTurn J w + (logDeriv D (radialInv r.W t) (-(t : ℝ)) (stubMap J w)).im -
        (J.diskTurn w - I.diskTurn (Φ w)) - turn m := by
  obtain ⟨αI, FI⟩ := cutFacts G.hI
  obtain ⟨αJ, FJ⟩ := cutFacts G.hJ
  obtain ⟨hgt, hgen, hread⟩ := disk_read G
  obtain ⟨Φ, hR⟩ := (grownAlong_iff I A J).1 G.grown
  have hΦc : ContinuousOn Φ J.openStrip := hR.1
  have hΦ := hR.2.1
  have hΦm := hR.2.2.1
  have hΦd := hR.2.2.2.1
  set g := radialInv r.W t with hg
  set ℓ := logRatio D g (-(t : ℝ)) with hℓ
  set d := logDeriv D g (-(t : ℝ)) with hd
  have hWc : ContinuousOn (fun x : ℝ => r.W x.toNNReal) (Icc 0 (t : ℝ)) :=
    (G.W.comp continuous_real_toNNReal).continuousOn
  obtain ⟨hℓd, hℓ0, hℓe⟩ := logRatio_radialInv hWc
  obtain ⟨hdd, hd0, hde⟩ := IGBlueprint.Lib.N21_1Pair.radialInv_logDeriv_spec hWc
  rw [← hg, ← hℓ] at hℓd hℓ0 hℓe
  rw [← hg, ← hd] at hdd hd0 hde
  have hgd : DifferentiableOn ℂ g D := hgt.2.1
  have hginj : InjOn g D := hgt.2.2.1.injOn
  have hDo : IsOpen D := isOpen_ball
  have hD0 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hstripJ : J.openStrip = strip J.modulus := rfl
  have hstripI : I.openStrip = strip I.modulus := rfl
  have hmJ := FJ.hm
  have hmI := FI.hm
  have hΦmaps : MapsTo Φ (strip J.modulus) (strip I.modulus) := fun w hw => (hΦ w hw).1
  have hζD : ∀ w ∈ strip J.modulus, stubMap J w ∈ D := fun w hw =>
    (hread w hw _ (hΦ w hw).1 (hΦ w hw).2).1
  have hζg : ∀ w ∈ strip J.modulus, stubMap I (Φ w) = g (stubMap J w) := fun w hw =>
    (hread w hw _ (hΦ w hw).1 (hΦ w hw).2).2
  have hζmaps : MapsTo (stubMap J) (strip J.modulus) D := hζD
  have hℓg : ∀ z ∈ D, z ≠ 0 → Complex.exp (ℓ z) * z = g z := fun z hz hz0 => by
    rw [hℓe z hz, if_neg hz0, div_mul_cancel₀ _ hz0]
  -- the difference of the arguments
  set Fd : ℂ → ℝ := fun w => refArg I (Φ w) - refArg J w - (ℓ (stubMap J w)).im with hFd
  have hFc : ContinuousOn Fd (strip J.modulus) :=
    ((FI.argc.comp hΦc hΦmaps).sub FJ.argc).sub
      (Complex.continuous_im.comp_continuousOn (hℓd.continuousOn.comp FJ.diff.continuousOn hζmaps))
  have hFn : ∀ w ∈ strip J.modulus, ∃ n : ℤ, Fd w - 0 = n * (2 * π) := fun w hw => by
    have a1 : ArgOf (refArg I (Φ w)) (g (stubMap J w)) := hζg w hw ▸ FI.arg _ (hΦmaps hw)
    have a2 := argOf_mul (FJ.arg w hw) (argOf_exp (ℓ (stubMap J w)))
    rw [hℓg _ (hζD w hw) (FJ.ne w hw)] at a2
    obtain ⟨n, hn⟩ := IGBlueprint.CutRefRot.argOf_sub a1 a2
    exact ⟨n, by rw [hFd]; dsimp only; linarith⟩
  have hFconst : ∀ w ∈ strip J.modulus, Fd w = -turn m := by
    intro w0 hw0
    set F0 := 𝓝[strip J.modulus] ((J.driver : ℂ) * Complex.I) with hF0
    have hNB : F0.NeBot := neBot_left hmJ J.driver
    obtain ⟨P, hP, -, hPlim⟩ := end_limit G FI
    have hΦP : Tendsto Φ F0 (𝓝[I.openStrip] P) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hP ▸ hΦd, ?_⟩
      exact eventually_mem_nhdsWithin.mono fun w hw => hΦmaps hw
    have l1 : Tendsto (fun w => refArg I (Φ w)) F0 (𝓝 (radialCoverTip r.W t).re) := hPlim.comp hΦP
    have l2 : Tendsto (refArg J) F0 (𝓝 (r.W t + turn m)) := by
      have h := FJ.argedge J.driver
      rwa [FJ.αdriver, G.word] at h
    have hcis : cis (r.W t + turn m) = cis (r.W t) := by
      rw [cis_add']
      have : cis (turn m) = 1 := by
        unfold cis turn
        rw [show (((m : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I = (m : ℂ) * (2 * π * Complex.I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I m
      rw [this, mul_one]
    have l3 : Tendsto (stubMap J) F0 (𝓝[closure D] (cis (r.W t))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := FJ.tip
        rwa [G.word, hcis] at h
      · exact eventually_mem_nhdsWithin.mono fun w hw => subset_closure (hζD w hw)
    obtain ⟨hRc, hR0, hRe⟩ := radialCoverLog_spec G.W hgt
    rw [← hg] at hRe
    have hcircle : cis (r.W t) ∈ closure D := by
      rw [show closure D = closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero,
        mem_closedBall_zero_iff]
      unfold cis; rw [Complex.norm_exp_ofReal_mul_I]
    have hEq : ∀ z ∈ D, radialCoverLog r.W t z = ℓ z := by
      intro z hz
      refine exp_logs_const (convex_ball (0 : ℂ) 1).isPreconnected (hRc.mono subset_closure)
        hℓd.continuousOn (fun x hx => ?_) hD0 hz (by rw [hR0, hℓ0]; push_cast; ring)
      rw [hRe x (subset_closure hx), hℓe x hx]
    have l4 : Tendsto (fun w => (ℓ (stubMap J w)).im) F0
        (𝓝 (radialCoverLog r.W t (cis (r.W t))).im) := by
      have h := (Complex.continuous_im.tendsto _).comp ((hRc _ hcircle).tendsto.comp l3)
      refine h.congr' (eventually_mem_nhdsWithin.mono fun w hw => ?_)
      show (radialCoverLog r.W t (stubMap J w)).im = (ℓ (stubMap J w)).im
      rw [hEq _ (hζD w hw)]
    have htip : (radialCoverTip r.W t).re = r.W t + (radialCoverLog r.W t (cis (r.W t))).im := by
      unfold radialCoverTip radialCoverInv
      have e : Complex.exp (Complex.I * (r.W t : ℂ)) = cis (r.W t) := by unfold cis; rw [mul_comm]
      rw [e]; simp
    have lF : Tendsto Fd F0 (𝓝 ((radialCoverTip r.W t).re - (r.W t + turn m) -
        (radialCoverLog r.W t (cis (r.W t))).im)) := (l1.sub l2).sub l4
    have e : (radialCoverTip r.W t).re - (r.W t + turn m) - (radialCoverLog r.W t (cis (r.W t))).im
        = -turn m := by rw [htip]; ring
    rw [e] at lF
    have lC : Tendsto Fd F0 (𝓝 (Fd w0)) := by
      refine tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun w hw => ?_)
      exact const_of_turns (strip_conn _) hFc hFn hw0 hw
    exact tendsto_nhds_unique lC lF
  have hArg : ∀ w ∈ strip J.modulus, refArg I (Φ w) = refArg J w + (ℓ (stubMap J w)).im - turn m := by
    intro w hw
    have h := hFconst w hw
    rw [hFd] at h; dsimp only at h
    linarith
  -- `Φ` turns once, is injective, and keeps the disk logarithm
  obtain ⟨k, hk⟩ := IGBlueprint.CutRefDepth.turning G.hI G.hJ hΦc hΦ
  have hk1 : k = 1 := by
    have hm2 : ((J.modulus / 2 : ℝ) : ℂ) ∈ strip J.modulus := by
      show _ ∈ Ioo 0 J.modulus
      rw [Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩
    have h1 := hArg _ (shift_mem hm2 (2 * π))
    have h2 := hArg _ hm2
    rw [hk _ hm2, per_int (f := refArg I) (c := -(2 * π)) (fun v hv => by rw [FI.argper v hv]; ring)
      (hΦmaps hm2) k, FJ.per _ hm2, FJ.argper _ hm2] at h1
    have h3 : (k : ℝ) * (2 * π) = 1 * (2 * π) := by rw [mul_neg] at h1; linarith
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' h3
  have hΦper : ∀ w ∈ strip J.modulus, Φ (w + (2 * π : ℝ) * Complex.I) = Φ w + (2 * π : ℝ) * Complex.I := by
    intro w hw
    have h := hk w hw
    rwa [hk1, Int.cast_one, one_mul] at h
  have hΦd' : DifferentiableOn ℂ Φ (strip J.modulus) := IGBlueprint.CutRefDepth.holo G.hI G.hJ hΦc hΦ
  have hcl := cut_lift G.hJ
  have hclI := cut_lift G.hI
  have hdL : ∀ w ∈ strip J.modulus, I.diskLift (Φ w) = J.diskLift w := by
    set a : ℂ → ℂ := fun w => I.diskLift (Φ w) with ha
    set b : ℂ → ℂ := J.diskLift with hb
    have hac : ContinuousOn a (strip J.modulus) := hclI.1.1.continuousOn.comp hΦc hΦmaps
    have hbc : ContinuousOn b (strip J.modulus) := hcl.1.1.continuousOn
    have hexp : ∀ z ∈ strip J.modulus, Complex.exp (a z) = Complex.exp (b z) := by
      intro z hz
      rw [ha, hb]; dsimp only
      rw [hclI.1.2.1 _ (hΦmaps hz), hcl.1.2.1 _ hz]
      unfold AnnularCut.diskLog
      rw [G.outer, (hΦ z hz).2]
    intro w hw
    have hn : ∀ z ∈ strip J.modulus, ∃ n : ℤ, a z - b z = n * (2 * π * Complex.I) := fun z hz => by
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hexp z hz)
      exact ⟨n, by rw [hn]; ring⟩
    have him : ∀ z ∈ strip J.modulus, (a z - b z).im = (a w - b w).im := fun z hz => by
      refine const_of_turns (strip_conn _) (f := fun x => (a x - b x).im)
        (Complex.continuous_im.comp_continuousOn (hac.sub hbc)) (x₀ := 0) (fun x hx => ?_) hz hw
      obtain ⟨n, hn⟩ := hn x hx
      exact ⟨n, by rw [hn]; simp⟩
    set F1 := 𝓝[strip J.modulus] ((J.modulus : ℂ)) with hF1
    have hNB : F1.NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      have h1 : (J.modulus : ℂ) ∈ closure (Ioo 0 J.modulus ×ℂ univ) := by
        rw [Complex.closure_reProdIm, closure_Ioo hmJ.ne, closure_univ]
        exact ⟨by simpa using hmJ.le, mem_univ _⟩
      refine closure_mono ?_ h1
      intro z hz
      exact hz.1
    have l1 : Tendsto a F1 (𝓝 0) := by
      have h : Tendsto Φ F1 (𝓝[strip I.modulus] (I.modulus : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨hΦm, eventually_mem_nhdsWithin.mono fun w hw => hΦmaps hw⟩
      exact hclI.1.2.2.comp h
    have l2 : Tendsto b F1 (𝓝 0) := hcl.1.2.2
    have l3 : Tendsto (fun z => (a z - b z).im) F1 (𝓝 0) := by
      have h := (Complex.continuous_im.tendsto _).comp (l1.sub l2)
      rw [sub_zero, Complex.zero_im] at h
      exact h
    have l4 : Tendsto (fun z => (a z - b z).im) F1 (𝓝 (a w - b w).im) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun z hz => (him z hz).symm)
    have h0 := tendsto_nhds_unique l4 l3
    obtain ⟨n, hn⟩ := hn w hw
    rw [hn] at h0
    have hn0 : (n : ℝ) * (2 * π) = 0 := by simpa using h0
    have : n = 0 := by
      rcases mul_eq_zero.1 hn0 with h | h
      · exact_mod_cast h
      · exact absurd h Real.two_pi_pos.ne'
    rw [this, Int.cast_zero, zero_mul, sub_eq_zero] at hn
    exact hn
  -- the turning of `Φ`
  set θ : ℂ → ℝ := fun w => J.diskTurn w - I.diskTurn (Φ w) with hθ
  have hLJ : Lift (strip J.modulus) J.diskLift J.diskTurn := hcl.2.2.2.1
  have hLI : Lift (strip I.modulus) I.diskLift I.diskTurn := hclI.2.2.2.1
  have hΦat : ∀ w ∈ strip J.modulus, HasDerivAt Φ (deriv Φ w) w := fun w hw =>
    (hΦd'.differentiableAt ((strip_open _).mem_nhds hw)).hasDerivAt
  have hθarg : ∀ w ∈ strip J.modulus, ArgOf (θ w) (deriv Φ w) := by
    intro w hw
    have h1 : HasDerivAt (fun x => I.diskLift (Φ x)) (deriv I.diskLift (Φ w) * deriv Φ w) w :=
      (hclI.1.1.differentiableAt ((strip_open _).mem_nhds (hΦmaps hw))).hasDerivAt.comp w (hΦat w hw)
    have h2 : (fun x => I.diskLift (Φ x)) =ᶠ[𝓝 w] J.diskLift :=
      Filter.eventuallyEq_of_mem ((strip_open _).mem_nhds hw) hdL
    have h3 : deriv J.diskLift w = deriv I.diskLift (Φ w) * deriv Φ w := by
      rw [← h2.deriv_eq]; exact h1.deriv
    have aI := hLI.2 _ (hΦmaps hw)
    have aJ := hLJ.2 _ hw
    have e : deriv Φ w = deriv J.diskLift w / deriv I.diskLift (Φ w) := by
      rw [h3, mul_div_cancel_left₀ _ aI.1]
    rw [e]
    exact argOf_div aJ aI
  have hθc : ContinuousOn θ (strip J.modulus) := hLJ.1.sub (hLI.1.comp hΦc hΦmaps)
  -- the difference of the turnings
  set Gd : ℂ → ℝ := fun w => refTurn I (Φ w) - refTurn J w - (d (stubMap J w)).im + θ w with hGd
  have hGc : ContinuousOn Gd (strip J.modulus) :=
    (((FI.lift.1.comp hΦc hΦmaps).sub FJ.lift.1).sub
      (Complex.continuous_im.comp_continuousOn (hdd.continuousOn.comp FJ.diff.continuousOn hζmaps))).add hθc
  have hchain : ∀ w ∈ strip J.modulus,
      deriv (stubMap I) (Φ w) * deriv Φ w = deriv g (stubMap J w) * deriv (stubMap J) w := by
    intro w hw
    have h1 : HasDerivAt (fun x => stubMap I (Φ x)) (deriv (stubMap I) (Φ w) * deriv Φ w) w :=
      (stub_hasDerivAt FI (hΦmaps hw)).comp w (hΦat w hw)
    have h2 : HasDerivAt (fun x => g (stubMap J x)) (deriv g (stubMap J w) * deriv (stubMap J) w) w :=
      (hgd.differentiableAt (hDo.mem_nhds (hζD w hw))).hasDerivAt.comp w (stub_hasDerivAt FJ hw)
    have h3 : (fun x => stubMap I (Φ x)) =ᶠ[𝓝 w] fun x => g (stubMap J x) :=
      Filter.eventuallyEq_of_mem ((strip_open _).mem_nhds hw) hζg
    rw [← h1.deriv, h3.deriv_eq, h2.deriv]
  have hGn : ∀ w ∈ strip J.modulus, ∃ n : ℤ, Gd w - 0 = n * (2 * π) := fun w hw => by
    have a1 := argOf_mul (hθarg w hw) (FI.lift.2 _ (hΦmaps hw))
    rw [hchain w hw] at a1
    have a2 := argOf_mul (FJ.lift.2 w hw) (argOf_exp (d (stubMap J w)))
    rw [hde _ (hζD w hw)] at a2
    obtain ⟨n, hn⟩ := IGBlueprint.CutRefRot.argOf_sub a1 a2
    exact ⟨n, by rw [hGd]; dsimp only; linarith⟩
  -- one point where the difference of the turnings is that of the arguments
  have hGone : ∃ σ : ℝ, (σ : ℂ) ∈ strip J.modulus ∧ Gd σ = Fd σ := by
    obtain ⟨xJ, hxJ, hTJ⟩ := IGBlueprint.CutRefEdge.edge_turn G.hJ (ε := 1 / 2) (by norm_num)
    obtain ⟨xI, hxI, hTI⟩ := IGBlueprint.CutRefEdge.edge_turn G.hI (ε := 1 / 2) (by norm_num)
    obtain ⟨Kc, hKc, hKO, hKm⟩ := IGBlueprint.CutRefDepth.inner_compact I G.hI (σ := max xI 0)
      (max_lt hxI hmI)
    obtain ⟨x, hx, hxa⟩ := IGBlueprint.CutRefDepth.away J G.hJ hKc (G.outer.symm ▸ hKO)
    set σ := (max (max x xJ) 0 + J.modulus) / 2 with hσ
    have hmax : max (max x xJ) 0 < J.modulus := max_lt (max_lt hx hxJ) hmJ
    have h0σ : (0 : ℝ) ≤ max (max x xJ) 0 := le_max_right _ _
    have hσx : x < σ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _))
      (by rw [hσ]; linarith)
    have hσJ : xJ < σ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _))
      (by rw [hσ]; linarith)
    have hσm : σ ∈ Ioo 0 J.modulus := ⟨by rw [hσ]; linarith, by rw [hσ]; linarith⟩
    obtain ⟨δ, hδ, hδJ⟩ := uniform_inner hmJ (g := fun w => refTurn J w - refArg J w) (c := π)
      (fun w hw => by rw [FJ.turnper w hw, FJ.argper w hw]; ring) FJ.turnedge (ε := 1) one_pos
    set σ0 := δ / 2 with hσ0
    have hσ0m : σ0 ∈ Ioo 0 J.modulus := ⟨by rw [hσ0]; linarith [hδ.1], by rw [hσ0]; linarith [hδ.1, hδ.2]⟩
    obtain ⟨δI, hδI, hδII⟩ := uniform_inner hmI (g := fun w => refTurn I w - refArg I w) (c := π)
      (fun w hw => by rw [FI.turnper w hw, FI.argper w hw]; ring) FI.turnedge (ε := 1) one_pos
    have hline : ∀ (s y : ℝ), s ∈ Ioo 0 J.modulus → (s : ℂ) - (y : ℂ) * Complex.I ∈ strip J.modulus := by
      intro s y hs
      show ((s : ℂ) - (y : ℂ) * Complex.I).re ∈ Ioo 0 J.modulus
      have e : ((s : ℂ) - (y : ℂ) * Complex.I).re = s := by simp
      rw [e]; exact hs
    have hreal : ∀ s ∈ Ioo 0 J.modulus, (s : ℂ) ∈ strip J.modulus := fun s hs => by
      have h := hline s 0 hs
      rwa [Complex.ofReal_zero, zero_mul, sub_zero] at h
    have hsub : uIcc σ0 σ ⊆ Ioo 0 J.modulus := ordConnected_Ioo.uIcc_subset hσ0m hσm
    have hvert : ∀ (s y : ℝ), HasDerivAt (fun y : ℝ => (s : ℂ) - (y : ℂ) * Complex.I) (-Complex.I) y := by
      intro s y
      have h := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_sub (s : ℂ)
      simpa using h
    have hperI : ∀ s : ℝ, s ∈ Ioo 0 J.modulus →
        (s : ℂ) - ((2 * π : ℝ) : ℂ) * Complex.I + ((2 * π : ℝ) : ℂ) * Complex.I = (s : ℂ) - ((0 : ℝ) : ℂ) * Complex.I := by
      intro s _; push_cast; ring
    -- the disk side
    set HD : ℂ → ℂ := fun v => v + ℓ (Complex.exp v) with hHD
    set HD' : ℂ → ℂ := fun v =>
      deriv g (Complex.exp v) * Complex.exp v / g (Complex.exp v) with hHD'
    set βD : ℂ → ℝ := fun v => (d (Complex.exp v) - ℓ (Complex.exp v)).im with hβD
    have hexpD : ∀ v : ℂ, v.re ∈ Iio 0 → Complex.exp v ∈ D := fun v hv => by
      unfold D
      rw [mem_ball_zero_iff, Complex.norm_exp]
      exact Real.exp_lt_one_iff.2 hv
    have hOD : IsOpen (Complex.re ⁻¹' Iio (0 : ℝ)) := isOpen_Iio.preimage Complex.continuous_re
    have hexpmaps : MapsTo Complex.exp (Complex.re ⁻¹' Iio (0 : ℝ)) D := fun v hv => hexpD v hv
    have hHDc : ContinuousOn HD (Complex.re ⁻¹' Iio (0 : ℝ)) :=
      continuousOn_id.add (hℓd.continuousOn.comp Complex.continuous_exp.continuousOn hexpmaps)
    have hHDexp : ∀ v ∈ Complex.re ⁻¹' Iio (0 : ℝ), Complex.exp (HD v) = g (Complex.exp v) := fun v hv => by
      rw [hHD]; dsimp only
      rw [Complex.exp_add, mul_comm]
      exact hℓg _ (hexpD v hv) (Complex.exp_ne_zero _)
    have hgne : ∀ v : ℂ, v.re ∈ Iio 0 → g (Complex.exp v) ≠ 0 := fun v hv => by
      rw [← hHDexp v hv]; exact Complex.exp_ne_zero _
    have hgat : ∀ v : ℂ, v.re ∈ Iio 0 → HasDerivAt g (deriv g (Complex.exp v)) (Complex.exp v) := fun v hv =>
      (hgd.differentiableAt (hDo.mem_nhds (hexpD v hv))).hasDerivAt
    have hgdc : ContinuousOn (deriv g) D := (hgd.deriv hDo).continuousOn
    have SD : Strip (Iio 0) HD HD' βD := by
      refine ⟨ordConnected_Iio, isOpen_Iio, fun v hv => ?_, ?_, ?_, ?_, fun v hv => ?_, ?_⟩
      · exact hasDerivAt_log_of_exp hOD hHDc hHDexp hv
          ((hgat v hv).comp v (Complex.hasDerivAt_exp v))
      · exact ((hgdc.comp Complex.continuous_exp.continuousOn hexpmaps).mul
          Complex.continuous_exp.continuousOn).div
          (hgd.continuousOn.comp Complex.continuous_exp.continuousOn hexpmaps) hgne
      · intro a ha b hb h
        have h1 : g (Complex.exp a) = g (Complex.exp b) := by rw [← hHDexp a ha, ← hHDexp b hb, h]
        have h2 := hginj (hexpD a ha) (hexpD b hb) h1
        rw [hHD] at h; dsimp only at h
        rw [h2] at h
        exact add_right_cancel h
      · intro v _
        rw [hHD]; dsimp only
        have e : Complex.exp (v + (2 * π : ℝ) * Complex.I) = Complex.exp v := by
          rw [Complex.exp_add, show (((2 * π : ℝ)) : ℂ) * Complex.I = 2 * π * Complex.I by push_cast; ring,
            Complex.exp_two_pi_mul_I, mul_one]
        rw [e]; ring
      · have hz := hexpD v hv
        have ad : ArgOf (d (Complex.exp v)).im (deriv g (Complex.exp v)) :=
          hde _ hz ▸ argOf_exp (d (Complex.exp v))
        have a1 := argOf_mul (argOf_exp v) ad
        have a2 : ArgOf (HD v).im (g (Complex.exp v)) := hHDexp v hv ▸ argOf_exp (HD v)
        have a3 := argOf_div a1 a2
        have e : βD v = ((d (Complex.exp v)).im + v.im) - (HD v).im := by
          rw [hβD, hHD]; dsimp only
          rw [Complex.sub_im, Complex.add_im]; ring
        rw [e]
        exact a3
      · exact Complex.continuous_im.comp_continuousOn
          ((hdd.continuousOn.comp Complex.continuous_exp.continuousOn hexpmaps).sub
            (hℓd.continuousOn.comp Complex.continuous_exp.continuousOn hexpmaps))
    obtain ⟨x0D, hx0D, hβ0D⟩ : ∃ x0 ∈ Iio (0 : ℝ), ∀ y : ℝ, |βD (x0 + y * Complex.I)| < 1 := by
      have hc : ContinuousAt (fun z => (d z - ℓ z).im) 0 :=
        (Complex.continuous_im.comp_continuousOn (hdd.continuousOn.sub hℓd.continuousOn)).continuousAt
          (hDo.mem_nhds hD0)
      have h0 : (d 0 - ℓ 0).im = 0 := by rw [hd0, hℓ0]; simp
      obtain ⟨ε, hε, h⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
      refine ⟨min (-1) (Real.log ε - 1), mem_Iio.2 (lt_of_le_of_lt (min_le_left _ _)
        (by norm_num : (-1 : ℝ) < 0)), fun y => ?_⟩
      have hn : ‖Complex.exp ((min (-1) (Real.log ε - 1) : ℝ) + y * Complex.I)‖ < ε := by
        rw [Complex.norm_exp]
        have e : (((min (-1) (Real.log ε - 1) : ℝ) : ℂ) + y * Complex.I).re = min (-1) (Real.log ε - 1) := by
          simp
        rw [e]
        calc Real.exp (min (-1) (Real.log ε - 1)) < Real.exp (Real.log ε) :=
              Real.exp_lt_exp.2 ((min_le_right _ _).trans_lt (by linarith))
          _ = ε := Real.exp_log hε
      have := h (by rwa [dist_zero_right])
      rw [h0, Real.dist_eq, sub_zero] at this
      exact this
    set γD : ℝ → ℝ → ℂ := fun s y => logStub J ((s : ℂ) - (y : ℂ) * Complex.I) with hγD
    set γD' : ℝ → ℝ → ℂ := fun s y => deriv (stubMap J) ((s : ℂ) - (y : ℂ) * Complex.I) /
      stubMap J ((s : ℂ) - (y : ℂ) * Complex.I) * (-Complex.I) with hγD'
    set ΘD : ℝ → ℝ := fun s => refTurn J s - refArg J s - π / 2 with hΘD
    have hLD : ∀ s ∈ Ioo 0 J.modulus, Loop (Iio 0) (γD s) (γD' s) := by
      intro s hs
      refine ⟨fun y => logStub_re FJ (hline s y hs), fun y => ?_, ?_, ?_, ?_, fun y => ?_⟩
      · exact (logStub_hasDerivAt FJ (hline s y hs)).comp y (hvert s y)
      · have hc : Continuous fun y : ℝ => (s : ℂ) - (y : ℂ) * Complex.I := by fun_prop
        exact (((stub_deriv_cont FJ).comp_continuous hc fun y => hline s y hs).div
          (FJ.diff.continuousOn.comp_continuous hc fun y => hline s y hs)
          fun y => FJ.ne _ (hline s y hs)).mul continuous_const
      · have h := logStub_per FJ (hline s (2 * π) hs)
        rw [hperI s hs] at h
        rw [hγD]; dsimp only
        rw [h]; ring
      · intro a b h
        have h1 := logStub_inj FJ (hline s a hs) (hline s b hs) h
        have h2 := congrArg Complex.im h1
        simpa using h2
      · exact mul_ne_zero (div_ne_zero (deriv_stub_ne FJ (hline s y hs)) (FJ.ne _ (hline s y hs)))
          (neg_ne_zero.2 Complex.I_ne_zero)
    have hjoint : ContinuousOn (fun q : ℝ × ℝ => (q.1 : ℂ) - (q.2 : ℂ) * Complex.I) (uIcc σ0 σ ×ˢ univ) := by
      fun_prop
    have hjmaps : MapsTo (fun q : ℝ × ℝ => (q.1 : ℂ) - (q.2 : ℂ) * Complex.I) (uIcc σ0 σ ×ˢ univ)
        (strip J.modulus) := fun q hq => hline q.1 q.2 (hsub hq.1)
    have hΘc : ContinuousOn ΘD (uIcc σ0 σ) := by
      have hc : MapsTo (fun s : ℝ => (s : ℂ)) (uIcc σ0 σ) (strip J.modulus) := fun s hs => hreal s (hsub hs)
      exact ((FJ.lift.1.comp Complex.continuous_ofReal.continuousOn hc).sub
        (FJ.argc.comp Complex.continuous_ofReal.continuousOn hc)).sub continuousOn_const
    have hΘarg : ∀ s ∈ Ioo 0 J.modulus, ArgOf (ΘD s) (γD' s 0) := by
      intro s hs
      have hz := hreal s hs
      have e : (s : ℂ) - ((0 : ℝ) : ℂ) * Complex.I = (s : ℂ) := by simp
      have a1 := argOf_div (FJ.lift.2 _ hz) (FJ.arg _ hz)
      have a2 : ArgOf (-(π / 2)) (-Complex.I) := by
        have h := argOf_inv argOf_I
        rwa [Complex.inv_I] at h
      have a3 := argOf_mul a2 a1
      rw [hγD', hΘD]; dsimp only
      rw [e]
      rwa [← sub_eq_add_neg] at a3
    have hU0 : Upright (fun y => HD' (γD σ0 y) * γD' σ0 y) (ΘD σ0 + βD (γD σ0 0)) := by
      have hsmall : ∀ y : ℝ, |refTurn J ((σ0 : ℂ) - (y : ℂ) * Complex.I) - refArg J ((σ0 : ℂ) - (y : ℂ) * Complex.I) - π| < 1 := by
        intro y
        refine hδJ _ (hline σ0 y hσ0m) ?_
        have e : ((σ0 : ℂ) - (y : ℂ) * Complex.I).re = σ0 := by simp
        rw [e, hσ0]; linarith [hδ.1]
      have him : ∀ y, 0 < (γD' σ0 y).im := by
        intro y
        have hz := hline σ0 y hσ0m
        have a1 := argOf_div (FJ.lift.2 _ hz) (FJ.arg _ hz)
        have h := abs_lt.1 (hsmall y)
        have hcos : Real.cos (refTurn J ((σ0 : ℂ) - (y : ℂ) * Complex.I) - refArg J ((σ0 : ℂ) - (y : ℂ) * Complex.I)) < 0 := by
          have h1 := Real.pi_gt_three
          exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [h.1]) (by linarith [h.2])
        rw [hγD']; dsimp only
        set q := deriv (stubMap J) ((σ0 : ℂ) - (y : ℂ) * Complex.I) / stubMap J ((σ0 : ℂ) - (y : ℂ) * Complex.I) with hq
        have e : (q * -Complex.I).im = -q.re := by simp
        have hre : q.re < 0 := by
          have e2 := congrArg Complex.re a1.2
          rw [Complex.re_ofReal_mul] at e2
          unfold cis at e2
          rw [Complex.exp_ofReal_mul_I_re] at e2
          rw [e2]
          exact mul_neg_of_pos_of_neg (norm_pos_iff.2 a1.1) hcos
        rw [e]; linarith
      have h := upright_graph SD hx0D hβ0D (hLD σ0 hσ0m) him
      have harg : (γD' σ0 0).arg = ΘD σ0 := by
        refine arg_eq_of_argOf (hΘarg σ0 hσ0m) ?_
        have h0 := abs_lt.1 (hsmall 0)
        rw [Complex.ofReal_zero, zero_mul, sub_zero] at h0
        have h1 := Real.pi_gt_three
        rw [hΘD]; dsimp only
        exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
      rwa [harg] at h
    have hUD : Upright (fun y => HD' (γD σ y) * γD' σ y) (ΘD σ + βD (γD σ 0)) := by
      refine comp_family SD (p := σ0) (q := σ) (γ := γD) (γ' := γD') (Θ := ΘD)
        (fun s hs => hLD s (hsub hs)) ?_ ?_ hΘc (fun s hs => hΘarg s (hsub hs)) hU0
      · exact (logStub_cont FJ).comp hjoint hjmaps
      · exact (((stub_deriv_cont FJ).comp hjoint hjmaps).div (FJ.diff.continuousOn.comp hjoint hjmaps)
          fun q hq => FJ.ne _ (hjmaps hq)).mul continuousOn_const
    -- the side of the old cut
    set HI : ℂ → ℂ := fun v => logStub I (-v) with hHI
    set HI' : ℂ → ℂ := fun v => -(deriv (stubMap I) (-v) / stubMap I (-v)) with hHI'
    set βI : ℂ → ℝ := fun v => refTurn I (-v) - refArg I (-v) - π with hβI
    have hneg : ∀ v : ℂ, v.re ∈ Ioo (-I.modulus) 0 → -v ∈ strip I.modulus := fun v hv => by
      show (-v).re ∈ Ioo 0 I.modulus
      rw [Complex.neg_re]
      exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hnmaps : MapsTo (fun v : ℂ => -v) (Complex.re ⁻¹' Ioo (-I.modulus) 0) (strip I.modulus) :=
      fun v hv => hneg v hv
    have SI : Strip (Ioo (-I.modulus) 0) HI HI' βI := by
      refine ⟨ordConnected_Ioo, isOpen_Ioo, fun v hv => ?_, ?_, ?_, fun v hv => ?_, fun v hv => ?_, ?_⟩
      · have h := (logStub_hasDerivAt FI (hneg v hv)).comp v (hasDerivAt_neg v)
        rw [hHI']; dsimp only
        rw [mul_neg_one] at h
        exact h
      · exact (((stub_deriv_cont FI).comp continuous_neg.continuousOn hnmaps).div
          (FI.diff.continuousOn.comp continuous_neg.continuousOn hnmaps)
          fun v hv => FI.ne _ (hneg v hv)).neg
      · intro a ha b hb h
        exact neg_injective (logStub_inj FI (hneg a ha) (hneg b hb) h)
      · have h1 : -(v + (2 * π : ℝ) * Complex.I) ∈ strip I.modulus := by
          have h := shift_mem (hneg v hv) (-(2 * π))
          have e : -v + ((-(2 * π) : ℝ) : ℂ) * Complex.I = -(v + (2 * π : ℝ) * Complex.I) := by push_cast; ring
          rwa [e] at h
        have h := logStub_per FI h1
        have e : -(v + (2 * π : ℝ) * Complex.I) + (2 * π : ℝ) * Complex.I = -v := by ring
        rw [e] at h
        rw [hHI]; dsimp only
        rw [h]; push_cast; ring
      · have hz := hneg v hv
        exact argOf_neg (argOf_div (FI.lift.2 _ hz) (FI.arg _ hz))
      · exact (((FI.lift.1.comp continuous_neg.continuousOn hnmaps).sub
          (FI.argc.comp continuous_neg.continuousOn hnmaps)).sub continuousOn_const)
    obtain ⟨x0I, hx0I, hβ0I⟩ : ∃ x0 ∈ Ioo (-I.modulus) 0, ∀ y : ℝ, |βI (x0 + y * Complex.I)| < 1 := by
      refine ⟨-(δI / 2), ⟨by linarith [hδI.1, hδI.2], by linarith [hδI.1]⟩, fun y => ?_⟩
      have hz : -(((-(δI / 2) : ℝ) : ℂ) + y * Complex.I) ∈ strip I.modulus := by
        refine hneg _ ?_
        have e : (((-(δI / 2) : ℝ) : ℂ) + y * Complex.I).re = -(δI / 2) := by simp
        rw [e]; exact ⟨by linarith [hδI.1, hδI.2], by linarith [hδI.1]⟩
      refine hδII _ hz ?_
      have e : (-(((-(δI / 2) : ℝ) : ℂ) + y * Complex.I)).re = δI / 2 := by simp
      rw [e]; linarith [hδI.1]
    have hθsmall : ∀ y : ℝ, |θ ((σ : ℂ) - (y : ℂ) * Complex.I)| < 1 := by
      intro y
      have hz := hline σ y hσm
      have ere : ((σ : ℂ) - (y : ℂ) * Complex.I).re = σ := by simp
      have h1 : |J.diskTurn ((σ : ℂ) - (y : ℂ) * Complex.I)| < 1 / 2 := hTJ _ hz (by rw [ere]; exact hσJ)
      have h2 : |I.diskTurn (Φ ((σ : ℂ) - (y : ℂ) * Complex.I))| < 1 / 2 := by
        refine hTI _ (hΦmaps hz) ?_
        refine lt_of_le_of_lt (le_max_left xI 0) (lt_of_not_ge fun hle => ?_)
        have hmem : (Φ ((σ : ℂ) - (y : ℂ) * Complex.I)).re ∈ Icc 0 (max xI 0) := ⟨(hΦmaps hz).1.le, hle⟩
        have h3 := hKm _ hmem
        rw [(hΦ _ hz).2] at h3
        have h4 := hxa _ ⟨by rw [ere]; exact hσm.1.le, by rw [ere]; exact hσm.2.le⟩ h3
        rw [ere] at h4
        linarith
      rw [hθ]; dsimp only
      rw [abs_lt] at h1 h2 ⊢
      exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    set γI : ℝ → ℂ := fun y => -Φ ((σ : ℂ) - (y : ℂ) * Complex.I) with hγI
    set γI' : ℝ → ℂ := fun y => deriv Φ ((σ : ℂ) - (y : ℂ) * Complex.I) * Complex.I with hγI'
    have hΦinj : InjOn Φ (strip J.modulus) := by
      intro a ha b hb h
      have h1 : J.logPoint a = J.logPoint b := by rw [← (hΦ a ha).2, ← (hΦ b hb).2, h]
      obtain ⟨n, hn⟩ := IGBlueprint.CutRefDepth.inj_shift J G.hJ ha hb h1
      have h2 := shift_int (m := J.modulus) (f := Φ) (c := (2 * π : ℝ) * Complex.I) hΦper ha n
      rw [← hn, ← h] at h2
      have h3 : (n : ℂ) * (((2 * π : ℝ)) * Complex.I) = 0 := by linear_combination -h2
      have h4 : (((2 * π : ℝ)) : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne') Complex.I_ne_zero
      have h5 : n = 0 := by exact_mod_cast (mul_eq_zero.1 h3).resolve_right h4
      rw [hn, h5]; simp
    have hLoopI : Loop (Ioo (-I.modulus) 0) γI γI' := by
      refine ⟨fun y => ?_, fun y => ?_, ?_, ?_, ?_, fun y => ?_⟩
      · have h := hΦmaps (hline σ y hσm)
        rw [hγI]; dsimp only
        rw [Complex.neg_re]
        exact ⟨by linarith [h.2], by linarith [h.1]⟩
      · have h := ((hΦat _ (hline σ y hσm)).comp y (hvert σ y)).neg
        rw [mul_neg, neg_neg] at h
        exact h
      · have hc : Continuous fun y : ℝ => (σ : ℂ) - (y : ℂ) * Complex.I := by fun_prop
        exact (((hΦd'.deriv (strip_open _)).continuousOn).comp_continuous hc
          fun y => hline σ y hσm).mul continuous_const
      · have hm2 : (σ : ℂ) - ((2 * π : ℝ) : ℂ) * Complex.I ∈ strip J.modulus := hline σ _ hσm
        have h := hΦper _ hm2
        rw [hperI σ hσm] at h
        rw [hγI]; dsimp only
        rw [h]; ring
      · intro a b h
        have h1 := hΦinj (hline σ a hσm) (hline σ b hσm) (neg_injective h)
        have h2 := congrArg Complex.im h1
        simpa using h2
      · exact mul_ne_zero (hθarg _ (hline σ y hσm)).1 Complex.I_ne_zero
    have himI : ∀ y, 0 < (γI' y).im := by
      intro y
      have a1 := hθarg _ (hline σ y hσm)
      have h := abs_lt.1 (hθsmall y)
      have h1 := Real.pi_gt_three
      have hcos : 0 < Real.cos (θ ((σ : ℂ) - (y : ℂ) * Complex.I)) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1], by linarith [h.2]⟩
      have e : (γI' y).im = (deriv Φ ((σ : ℂ) - (y : ℂ) * Complex.I)).re := by
        rw [hγI']; simp
      rw [e]
      have e2 := congrArg Complex.re a1.2
      rw [Complex.re_ofReal_mul] at e2
      unfold cis at e2
      rw [Complex.exp_ofReal_mul_I_re] at e2
      rw [e2]
      exact mul_pos (norm_pos_iff.2 a1.1) hcos
    have hUI := upright_graph SI hx0I hβ0I hLoopI himI
    have hσz := hreal σ hσm
    have e0 : (σ : ℂ) - ((0 : ℝ) : ℂ) * Complex.I = (σ : ℂ) := by simp
    have hargI : (γI' 0).arg = θ σ + π / 2 := by
      have a1 : ArgOf (θ σ + π / 2) (γI' 0) := by
        have h := argOf_mul argOf_I (hθarg _ hσz)
        rw [hγI']; dsimp only
        rw [e0]; exact h
      refine arg_eq_of_argOf a1 ?_
      have h0 := abs_lt.1 (hθsmall 0)
      rw [e0] at h0
      have h1 := Real.pi_gt_three
      exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
    have hsame : (fun y => HI' (γI y) * γI' y) = fun y => HD' (γD σ y) * γD' σ y := by
      funext y
      have hz := hline σ y hσm
      set w := (σ : ℂ) - (y : ℂ) * Complex.I with hw
      have h1 : HI' (γI y) = -(deriv (stubMap I) (Φ w) / stubMap I (Φ w)) := by
        rw [hHI', hγI]; dsimp only; rw [neg_neg]
      have h2 : HD' (γD σ y) = deriv g (stubMap J w) * stubMap J w / g (stubMap J w) := by
        rw [hHD', hγD]; dsimp only; rw [← hw, exp_logStub FJ hz]
      rw [h1, h2, hγI', hγD']; dsimp only
      rw [← hw, hζg w hz]
      have hζ0 := FJ.ne w hz
      have hg0 : g (stubMap J w) ≠ 0 := hζg w hz ▸ FI.ne _ (hΦmaps hz)
      have hc := hchain w hz
      field_simp
      linear_combination -hc
    rw [hsame, hargI] at hUI
    have huniq := upright_unique hUI hUD
    have e1 : γI 0 = -Φ σ := by rw [hγI]; dsimp only; rw [e0]
    have e2 : γD σ 0 = logStub J σ := by rw [hγD]; dsimp only; rw [e0]
    have e3 : βI (γI 0) = refTurn I (Φ σ) - refArg I (Φ σ) - π := by
      rw [e1, hβI]; dsimp only; rw [neg_neg]
    have e4 : βD (γD σ 0) = (d (stubMap J σ)).im - (ℓ (stubMap J σ)).im := by
      rw [e2, hβD]; dsimp only; rw [exp_logStub FJ hσz, Complex.sub_im]
    rw [e3, e4, hΘD] at huniq
    dsimp only at huniq
    refine ⟨σ, hσz, ?_⟩
    rw [hGd, hFd]; dsimp only
    linarith
  obtain ⟨σ, hσz, hσ⟩ := hGone
  refine ⟨Φ, fun w hw => ⟨hΦmaps hw, (hΦ w hw).2, hζD w hw, hζg w hw, hdL w hw, hArg w hw, ?_⟩⟩
  have h1 : Gd w = Gd σ := const_of_turns (strip_conn _) hGc hGn hw hσz
  rw [hσ, hFconst _ hσz] at h1
  rw [hGd] at h1; dsimp only at h1
  change refTurn I (Φ w) = refTurn J w + (d (stubMap J w)).im - θ w - turn m
  linarith

end IGBlueprint.CutRefTurn

end

end
