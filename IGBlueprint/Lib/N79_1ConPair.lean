import IGBlueprint.Lib.N79_1ConMain
import IGBlueprint.Lib.N67_1FinImg
import IGBlueprint.Lib.N42_2FinSeg

/-! # The pair lemma: the stopped line 2 of `I`, read in `J`, begins along an edge line of `J` from its force mark -/

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Lib
  IGBlueprint.Lib.HalfDiscLine IGBlueprint.Lib.N79Transfer IGBlueprint.Lib.N79_1EdgeLaunch IGBlueprint.Lib.N5_2
  MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.StartFree

/-! ## Curves with a finite trace -/

theorem contOn_fin {F : ℂ → ℂ} (hF : Continuous F) {S : Set Sph} (hS : S ⊆ range fun z : ℂ => pt z) :
    ContinuousOn (atInfinity F) S := by
  intro q hq
  obtain ⟨z, rfl⟩ := hS hq
  have : ContinuousAt (atInfinity F) (pt z) :=
    OnePoint.continuousAt_coe.2 (by exact (OnePoint.continuous_coe.comp hF).continuousAt)
  exact this.continuousWithinAt

theorem trace_fin_map {c : Curve} {F : ℂ → ℂ} (hF : Continuous F) (hc : c.trace ⊆ range fun z : ℂ => pt z) :
    (c.map (atInfinity F)).trace = atInfinity F '' c.trace ∧
      (c.map (atInfinity F)).trace ⊆ range fun z : ℂ => pt z := by
  have h := IGBlueprint.Lib.N67_1Fin.trace_map' (contOn_fin hF hc)
  refine ⟨h, ?_⟩
  rw [h]
  rintro q ⟨x, hx, rfl⟩
  obtain ⟨z, rfl⟩ := hc hx
  exact ⟨F z, rfl⟩

theorem map_fin_fin {c : Curve} {F G : ℂ → ℂ} (hF : Continuous F) (hG : Continuous G)
    (hc : c.trace ⊆ range fun z : ℂ => pt z) :
    (c.map (atInfinity F)).map (atInfinity G) = c.map (atInfinity (G ∘ F)) := by
  have h1 := trace_fin_map hF hc
  rw [IGBlueprint.Lib.N67_1Fin.map_map' (contOn_fin hF hc) (contOn_fin hG (h1.1 ▸ h1.2))]
  congr 1
  funext x
  induction x using OnePoint.rec <;> rfl

theorem map_id_curve (c : Curve) : c.map id = c := by
  have h1 : c.map id = Curve.ofFun fun t => id (c.run t) := by
    conv_lhs => rw [← IGBlueprint.Lib.N62_7Fin.ofFun_run c]
    exact IGBlueprint.Lib.N62_7Fin.map_ofFun (IGBlueprint.Lib.N17_2Window.continuous_run c).continuousOn
      (IGBlueprint.Lib.N17_2Window.continuous_run c).continuousOn
  rw [h1]; exact IGBlueprint.Lib.N62_7Fin.ofFun_run c

theorem through_prefix (c : Curve) (A : Set Sph) : (c.through A).Prefix c :=
  ⟨c.firstTime A, IGBlueprint.Lib.N15_3G1Cut.firstTime_mem c A, rfl⟩

theorem through_cap_nontrivial {c : Curve} (hn : c.trace.Nontrivial) {a r : ℝ}
    (hc : c.trace ⊆ pt '' {ζ : ℂ | 0 ≤ ζ.im}) (h0 : c.start ∈ openCap a r) :
    (c.through (openCap a r)ᶜ).trace.Nontrivial := by
  have hset : {t ∈ unitInterval | c.run t ∈ (openCap a r)ᶜ} =
      {t ∈ unitInterval | c.run t ∈ (pt '' ball (-(a:ℂ)) r)ᶜ} := by
    ext t
    refine and_congr_right fun ht => not_congr ?_
    obtain ⟨ζ, hζ, e⟩ := hc ⟨t, ht, rfl⟩
    constructor
    · rintro ⟨ξ, hξ, e'⟩
      exact ⟨ξ, by rw [mem_ball, dist_eq_norm, sub_neg_eq_add]; exact hξ.2, e'⟩
    · rintro ⟨ξ, hξ, e'⟩
      have : ξ = ζ := OnePoint.coe_injective (e'.trans e.symm)
      subst this
      exact ⟨ξ, ⟨hζ, by rwa [mem_ball, dist_eq_norm, sub_neg_eq_add] at hξ⟩, e'⟩
  have e : c.through (openCap a r)ᶜ = c.through (pt '' ball (-(a:ℂ)) r)ᶜ := by
    unfold Curve.through Curve.firstTime
    rw [hset]
  rw [e]
  refine (through_nontrivial hn (OnePoint.isOpen_image_coe.2 isOpen_ball).isClosed_compl ?_).2
  obtain ⟨ζ, hζ, e0⟩ := h0
  exact fun h => h ⟨ζ, by rw [mem_ball, dist_eq_norm, sub_neg_eq_add]; exact hζ.2, e0⟩

theorem nontrivial_of_map {c : Curve} {F : ℂ → ℂ} (hF : Continuous F) (hc : c.trace ⊆ range fun z : ℂ => pt z)
    (h : (c.map (atInfinity F)).trace.Nontrivial) : c.trace.Nontrivial := by
  rw [(trace_fin_map hF hc).1] at h
  obtain ⟨x, ⟨a, ha, rfl⟩, y, ⟨b, hb, rfl⟩, hxy⟩ := h
  exact ⟨a, ha, b, hb, fun e => hxy (e ▸ rfl)⟩

/-! ## The force mark -/

theorem word_left (p : PairParameters) (i) : (word p).xL i = 0 := by
  obtain ⟨i, hi⟩ := i
  have : i = 0 := Nat.lt_one_iff.1 hi
  subst this
  rfl

theorem word_right (p : PairParameters) (i) : (word p).xR i = 0 := by
  obtain ⟨i, hi⟩ := i
  have : i = 0 := Nat.lt_one_iff.1 hi
  subst this
  rfl

theorem word_mem_marks (p : PairParameters) (x : ℝ) : x ∈ (word p).marks ↔ x = 0 := by
  unfold Word.marks InteractingSLE.forceJumpSet
  constructor
  · rintro (h | ⟨i, h⟩ | ⟨i, h⟩)
    · exact h
    · rw [← h, word_left]
    · rw [← h, word_right]
  · exact fun h => Or.inl h

theorem word_heights (p : PairParameters) (q : ℝ) {x y : ℝ} (h1 : x < 0 ↔ y < 0) (h2 : 0 ≤ x ↔ 0 ≤ y) :
    (word p).heights q x = (word p).heights q y := by
  unfold Word.heights InteractingSLE.forceBoundaryData
  simp only [word_left, word_right, h1, h2]

theorem mem_closure_disc {r : ℝ} {z : ℂ} (hz : ‖z‖ < r) (him : 0 ≤ z.im) : z ∈ closure (IGBlueprint.Lib.HalfDiscLine.disc 0 r) := by
  refine Metric.mem_closure_iff.2 fun e he => ?_
  set t : ℝ := min (e/2) ((r - ‖z‖)/2) with ht
  have t0 : 0 < t := lt_min (half_pos he) (half_pos (sub_pos.2 hz))
  have hn : ‖(t:ℂ)*Complex.I‖ = t := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos t0]
  refine ⟨z + (t:ℂ)*Complex.I, ⟨?_, ?_⟩, ?_⟩
  · show 0 < (z + (t:ℂ)*Complex.I).im
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]
    linarith
  · rw [mem_ball, Complex.ofReal_zero, dist_zero_right]
    have h1 := norm_add_le z ((t:ℂ)*Complex.I)
    have h2 := min_le_right (e/2) ((r - ‖z‖)/2)
    rw [hn] at h1
    linarith
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hn]
    exact (min_le_left _ _).trans_lt (half_lt_self he)

/-! ## The pair lemma -/

set_option maxHeartbeats 2000000 in
theorem start_pair (p : PairParameters) (hp : p.good) (I J : AnnularCut) (hI : I.marked) (hsI : I.separated)
    (hJ : J.marked) (hsJ : J.separated) (ho : J.outer = I.outer) (hpre : I.stub.Prefix J.stub)
    (hw : (word p).ready) (R : ∀ m : ℕ, Fld (halfDisc I.force (rad m)) → Curve)
    (hR : ∀ m, ∀ᵐ h ∂(canon p (-I.force)).law, R m (restrictField (halfDisc I.force (rad m)) h) =
        ((canon p (-I.force)).line p.q (-I.force) (pathAngle p true) h).through (openCap I.force (rad m))ᶜ)
    {Φ0 Φc0 : ℂ → ℂ} {A0 : Curve} (hΦ0 : Reads I A0 J Φ0) (hc0 : IGBlueprint.Root79Tail.Closes I J Φ0 Φc0)
    (hf : Φc0 ((J.force:ℂ)*Complex.I) = (I.force:ℂ)*Complex.I) {ρ : ℝ} (hρ : 0 < ρ)
    (hre : ∀ y : ℝ, |y - J.force| < ρ → (Φc0 (y*Complex.I)).re = 0) :
    ∀ᵐ g ∂J.gaussian p, ∀ h : Fld I.window, restrictField J.window h = g → ForceRead p I R h →
      (∀ c ε : ℚ, EdgeOk p I true (c,ε,I.force) →
        (Classical.epsilon (I.EdgeVersion p true c ε I.force) (I.edgeField p h c ε)).trace ⊆
          pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + ((c:ℝ):ℂ)‖ ≤ (ε:ℝ)}) →
      ∀ Φ Φc : ℂ → ℂ, ∀ A1, Reads I A1 J Φ → IGBlueprint.Root79Tail.Closes I J Φ Φc →
        ∀ A, I.lineBefore p h true A → ∀ H, IsStoppedTail I J Φc A H → StartsOnEdge p J g H := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hk0 : 0 < p.q := hp.1.1
  have hmI : 0 < I.modulus := hI.2.2.2.1
  have hmJ : 0 < J.modulus := hJ.2.2.2.1
  have hgJ : 0 < gapOf J := gap_pos hsJ
  obtain ⟨ε, hε0, hε1⟩ := exists_rat_btwn (show (0:ℝ) < min (gapOf J/4) (min (π/4) (J.modulus/4)) from
    lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hεg : 4*(ε:ℝ) ≤ gapOf J := by have := hε1.trans_le (min_le_left _ _); linarith
  have hεπ : 2*(ε:ℝ) < min π J.modulus := by
    have h1 := hε1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := hε1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact lt_min (by linarith [Real.pi_pos]) (by linarith)
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show J.force - ε/2 < J.force + ε/2 by linarith)
  have hfc : |J.force - c| < ε := by rw [abs_lt]; constructor <;> linarith
  have hwJ : (J.edgeSteps p c ε).word p.q (-J.force) (pathAngle p true) = word p :=
    word_jump (fun t ht => steps_far p J hε0 hεg hfc ht)
  have hokJ : EdgeOk p J true (c,ε,J.force) :=
    ⟨by exact_mod_cast hε0, hεπ, hfc, Or.inl rfl, by rw [hwJ]; exact hw⟩
  -- the chart of `J` at its force mark in the plane of `I`
  obtain ⟨r0, G, a, hG0, haL, haz, hup, hlow, hreal, hdL⟩ :=
    chart I J hI hJ ho hΦ0.1 hΦ0.2.1 hΦ0.2.2.1 hc0 hf hρ hre
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min r0 (ε - |J.force - c|) := ⟨_, rfl⟩
  have hr0 : 0 < r := hrdef ▸ lt_min hG0.pos (sub_pos.2 hfc)
  have hle : r ≤ r0 := hrdef ▸ min_le_left _ _
  have hle2 : r ≤ ε - |J.force - c| := hrdef ▸ min_le_right _ _
  have hsub0 : ball (0:ℂ) r ⊆ ball 0 r0 := ball_subset_ball hle
  have hG : RealChart G r := ⟨hr0, hG0.diff.mono hsub0, hG0.inj.mono hsub0, hG0.zero,
    fun z hz h => hG0.up z (hsub0 hz) h, fun x hx => hG0.real x (hx.trans_le hle),
    fun x hx => hG0.deriv_pos x (hx.trans_le hle)⟩
  have ha : Lift (ball 0 r) G a := ⟨haL.1.mono hsub0, fun z hz => haL.2 z (hsub0 hz)⟩
  obtain ⟨N, hNdef⟩ : ∃ N : Nest, N = ⟨cap 0 (r/8), cap 0 (r/4), cap 0 (r/2)⟩ := ⟨_, rfl⟩
  have h8 : |(0:ℝ)| < r/8 := by rw [abs_zero]; linarith
  have h4 : |(0:ℝ)| < r/4 := by rw [abs_zero]; linarith
  have h2 : |(0:ℝ)| < r/2 := by rw [abs_zero]; linarith
  have hN : N.valid := by
    rw [hNdef]
    exact ⟨cap_valid h8, cap_valid h4, cap_valid h2, cap_within h8 (by linarith), cap_within h4 (by linarith)⟩
  have hpin : points N.inner.inside = IGBlueprint.Lib.HalfDiscLine.disc 0 (r/8) := by rw [hNdef]; exact points_cap _ _
  have hpmid : points N.middle.inside = IGBlueprint.Lib.HalfDiscLine.disc 0 (r/4) := by rw [hNdef]; exact points_cap _ _
  have hpout : points N.outer.inside = IGBlueprint.Lib.HalfDiscLine.disc 0 (r/2) := by rw [hNdef]; exact points_cap _ _
  have hsub : points N.outer.inside ⊆ ball 0 (3*r/4) := by
    rw [hpout]
    refine fun z hz => ?_
    have := hz.2
    rw [Complex.ofReal_zero] at this
    exact ball_subset_ball (by linarith) this
  have hB := launch_valid hG (show 3*r/4 < r by linarith) ha hN hsub hw
  obtain ⟨B, hBdef⟩ : ∃ B : Launch, B = ⟨word p, atInfinity G, a⟩ := ⟨_, rfl⟩
  rw [← hBdef] at hB
  have hBw : B.word = word p := by rw [hBdef]
  have hBe : B.embed = atInfinity G := by rw [hBdef]
  have hBa : B.arg = a := by rw [hBdef]
  have hA := IGBlueprint.Lib.N37_3.idLaunch_valid hN hw
  have hmono : StrictMonoOn B.wall N.outer.flat := hB.2.2.2.2.2.2.2.2.1
  have hwall : ∀ x : ℝ, B.wall x = (G x).re := fun x => by
    show (value (B.embed (realPt x))).re = _
    rw [hBe]; rfl
  have hmatch : (IGBlueprint.Lib.N37_3.idLaunch (word p)).matchesOn N p.q B := by
    intro x hx
    have hxf : x ∈ N.outer.flat := Ioo_subset_Icc_self hx
    have h0f : (0:ℝ) ∈ N.outer.flat := by
      rw [hNdef]
      show (0:ℝ) ∈ Icc (0 - r/2) (0 + r/2)
      constructor <;> linarith
    have hxr : |x| < r := by
      rw [hNdef] at hx
      have h1 : (0:ℝ) - r/2 < x := hx.1
      have h2 : x < 0 + r/2 := hx.2
      rw [abs_lt]; constructor <;> linarith
    have w0 : B.wall 0 = 0 := by rw [hwall, Complex.ofReal_zero, hG.zero, Complex.zero_re]
    have hlt : x < 0 ↔ B.wall x < 0 := by
      rw [← hmono.lt_iff_lt hxf h0f, w0]
    have hge : 0 ≤ x ↔ 0 ≤ B.wall x := by
      rw [← hmono.le_iff_le h0f hxf, w0]
    have heq : x = 0 ↔ B.wall x = 0 := by
      rw [← hmono.injOn.eq_iff hxf h0f, w0]
    have hid : (IGBlueprint.Lib.N37_3.idLaunch (word p)).wall x = x := rfl
    have hIw : (IGBlueprint.Lib.N37_3.idLaunch (word p)).word = word p := rfl
    refine ⟨?_, ⟨0, tendsto_const_nhds, ?_⟩, fun _ => ?_⟩
    · rw [hid, hIw, hBw, word_mem_marks, word_mem_marks]
      exact heq
    · rw [hBa]
      have hxb : (x:ℂ) ∈ ball (0:ℂ) r := ofReal_mem hxr
      have hca : ContinuousAt a x := ha.1.continuousAt (isOpen_ball.mem_nhds hxb)
      rw [← haz x (hxr.trans_le hle)]
      exact hca.tendsto.mono_left nhdsWithin_le_nhds
    · rw [hid, hIw, hBw]
      exact word_heights p _ hlt hge
  obtain ⟨hequiv, Gm, hGm, hagA, hagB⟩ := (IGBlueprint.n4_1 p.q hk0).1 N _ B hN hA hB hmatch
  -- the inverse of `G` near `0`
  have hball8 : ball (0:ℂ) (r/8) ⊆ ball 0 r := ball_subset_ball (by linarith)
  obtain ⟨δ, hδ, himg⟩ : ∃ δ > 0, ball (0:ℂ) δ ⊆ G '' ball 0 (r/8) := by
    have h0 : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self hr0
    have han := hG.diff.analyticAt (isOpen_ball.mem_nhds h0)
    have hn : ball (0:ℂ) (r/8) ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ (by linarith)
    rcases han.eventually_constant_or_nhds_le_map_nhds with hc | hm
    · exfalso
      have h1 : ∀ᶠ z in 𝓝[≠] (0:ℂ), G z = G 0 ∧ z ∈ ball (0:ℂ) r ∧ z ≠ 0 :=
        ((hc.and (isOpen_ball.mem_nhds h0)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
          |>.mono fun z hz => ⟨hz.1.1, hz.1.2, hz.2⟩
      obtain ⟨z, e, hz, hz0⟩ := h1.exists
      exact hz0 (hG.inj hz h0 e)
    · rw [hG.zero] at hm
      exact Metric.mem_nhds_iff.1 (hm (image_mem_map hn))
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ℂ → ℂ, ψ = fun ζ => Function.invFunOn G (ball 0 (r/8)) (ζ + (I.force:ℂ)) := ⟨_, rfl⟩
  have hψ : ∀ ζ : ℂ, ‖ζ + (I.force:ℂ)‖ < δ → ψ ζ ∈ ball (0:ℂ) (r/8) ∧ G (ψ ζ) = ζ + (I.force:ℂ) := by
    intro ζ hζ
    have h1 : ζ + (I.force:ℂ) ∈ G '' ball 0 (r/8) := himg (by rwa [mem_ball, dist_zero_right])
    rw [hψdef]
    exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩
  have imup : ∀ z ∈ ball (0:ℂ) r, 0 < (G z).im → 0 < z.im := by
    intro z hz h
    rcases lt_trichotomy z.im 0 with k | k | k
    · exact absurd (hlow z (hsub0 hz) k) (not_lt.2 h.le)
    · have ez : z = (z.re:ℂ) := Complex.ext rfl (by rw [k, Complex.ofReal_im])
      have hx : |z.re| < r := by
        rw [mem_ball, dist_zero_right] at hz
        exact (Complex.abs_re_le_norm z).trans_lt hz
      rw [ez, hG.real _ hx] at h
      exact absurd h (lt_irrefl 0)
    · exact k
  have imup' : ∀ z ∈ ball (0:ℂ) r, 0 ≤ (G z).im → 0 ≤ z.im := by
    intro z hz h
    refine not_lt.1 fun k => ?_
    exact absurd (hlow z (hsub0 hz) k) (not_lt.2 h)
  have hDpt : ∀ m, rad m < δ → ∀ ζ ∈ points (halfDisc I.force (rad m)),
      ψ ζ ∈ ball (0:ℂ) (r/8) ∧ 0 < (ψ ζ).im ∧ G (ψ ζ) = ζ + (I.force:ℂ) := by
    intro m hm ζ hζ
    rw [points_halfDisc] at hζ
    have h1 := hψ ζ (hζ.2.trans hm)
    refine ⟨h1.1, imup _ (hball8 h1.1) ?_, h1.2⟩
    rw [h1.2, Complex.add_im, Complex.ofReal_im, add_zero]
    exact hζ.1
  have hψd : ∀ m, rad m < δ → DifferentiableOn ℂ ψ (points (halfDisc I.force (rad m))) := by
    intro m hm ζ hζ
    have h1 := hDpt m hm ζ hζ
    have hy : ζ + (I.force:ℂ) ∈ G '' ball 0 (r/8) := ⟨ψ ζ, h1.1, h1.2.2⟩
    have hd := SmallGammaGeodesics.CC.hasDerivAt_leftInv (W := ball (0:ℂ) (r/8)) (ϕ := G)
      (ψ := Function.invFunOn G (ball 0 (r/8))) isOpen_ball (hG.diff.mono hball8) (hG.inj.mono hball8)
      (fun z hz => (hG.inj.mono hball8).leftInvOn_invFunOn hz) hy
    rw [hψdef]
    exact (hd.differentiableAt.comp ζ (differentiableAt_id.add_const _)).differentiableWithinAt
  have hψi : ∀ m, rad m < δ → InjOn ψ (points (halfDisc I.force (rad m))) := by
    intro m hm x hx y hy e
    have h1 := (hDpt m hm x hx).2.2
    have h2 := (hDpt m hm y hy).2.2
    rw [e, h2] at h1
    exact (add_right_cancel h1).symm
  have hψm : ∀ m, rad m < δ → MapsTo ψ (points (halfDisc I.force (rad m))) (points N.middle.inside) := by
    intro m hm ζ hζ
    have h1 := hDpt m hm ζ hζ
    rw [hpmid]
    refine ⟨h1.2.1, ?_⟩
    rw [Complex.ofReal_zero]
    exact ball_subset_ball (by linarith) h1.1
  have hmidr : points N.middle.inside ⊆ ball (0:ℂ) r := by
    rw [hpmid]
    intro z hz
    have := hz.2
    rw [Complex.ofReal_zero] at this
    exact ball_subset_ball (by linarith) this
  have hψa : ∀ m, rad m < δ → ContinuousOn (fun ζ => a (ψ ζ)) (points (halfDisc I.force (rad m))) := by
    intro m hm
    exact ha.1.comp (hψd m hm).continuousOn fun ζ hζ => hmidr (hψm m hm hζ)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = pathAngle p true := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ∀ m, Fld N.middle.inside → Fld (halfDisc I.force (rad m)),
      Ψ = fun m x => pullAdd (halfDisc I.force (rad m)) ψ (fun ζ => -(θ*chi p.q - chi p.q*a (ψ ζ))) x := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ PB : Fld N.middle.inside → Prop, PB = fun x => ∀ m, rad m < δ →
      (R m (Ψ m x)).trace.Nontrivial → Together (Gm x)
        (((R m (Ψ m x)).map (translate (I.force:ℂ))).map (InverseOn B.embed (closure (onSphere N.outer.inside)))) :=
    ⟨_, rfl⟩
  have hmidW : points N.middle.inside ⊆ points hWin := IGBlueprint.Lib.N37_3.inside_le_hWin hN.2.1
  have hGmid : MapsTo G (points N.middle.inside) (points hWin) := by
    intro z hz
    have hz' := hz
    rw [hpmid] at hz'
    exact hG.up z (hmidr hz) hz'.1
  have hGdm : DifferentiableOn ℂ G (points N.middle.inside) := hG.diff.mono hmidr
  have hGim : InjOn G (points N.middle.inside) := hG.inj.mono hmidr
  have ham : ContinuousOn a (points N.middle.inside) := ha.1.mono hmidr
  have hloc : localCoord B.embed = G := by rw [hBe]; rfl
  have hlocal : ∀ H : HField, B.localField N p.q H =
      pullAdd N.middle.inside G (fun z => -chi p.q * a z) H := fun H => by
    show pullAdd N.middle.inside (localCoord B.embed) (fun z => -chi p.q * B.arg z) H = _
    rw [hloc, hBa]
  have hDW : ∀ m, points (halfDisc I.force (rad m)) ⊆ points hWin := by
    intro m ζ hζ
    rw [points_halfDisc] at hζ
    exact hζ.1
  -- the `B` side: from the field of `I`
  have hfl1 := field_law hk0 (canon_valid p (-I.force)) (-I.force) θ (by rw [hθ, canon_word]; exact hw)
  have hw1 : (canon p (-I.force)).word p.q (-I.force) θ = word p := by rw [hθ]; exact canon_word p _
  rw [hw1] at hfl1
  have hprob1 := prob_steps (canon_valid p (-I.force))
  have hBside : ∀ᵐ y ∂(canon p (-I.force)).law,
      PB (B.localField N p.q (N79Transfer.shift p.q (-I.force) θ y)) := by
    have h1 := ae_line (k := p.q) (x := -I.force) (θ := θ) hk0 (canon_valid p (-I.force))
      (by rw [hw1]; exact hw)
    rw [hw1] at h1
    have h2 := read_launch hk0 B (hBw ▸ hw) hagB
    rw [hBw, ← hfl1.1.2] at h2
    have h3 := ae_of_ae_map hfl1.1.1 h2
    have h4 := ae_all_iff.2 hR
    filter_upwards [h1, h3, h4] with y e1 e2 e3
    obtain ⟨c2, hc2⟩ : ∃ c2 : Curve, c2 = graphPath p.q (word p) (N79Transfer.shift p.q (-I.force) θ y) := ⟨_, rfl⟩
    rw [← hc2] at e1 e2
    obtain ⟨s0, cl, el⟩ := e1
    rw [hPB]
    intro m hm hnt
    have hΨy : Ψ m (B.localField N p.q (N79Transfer.shift p.q (-I.force) θ y)) =
        restrictField (halfDisc I.force (rad m)) y := by
      have hs1 : DifferentiableOn ℂ (fun z : ℂ => z + ((-I.force : ℝ) : ℂ)) (points hWin) :=
        (differentiable_id.add_const _).differentiableOn
      have hs2 : InjOn (fun z : ℂ => z + ((-I.force : ℝ) : ℂ)) (points hWin) := (add_left_injective _).injOn
      have hcomp : B.localField N p.q (N79Transfer.shift p.q (-I.force) θ y) =
          pullAdd N.middle.inside (fun z => G z + ((-I.force : ℝ) : ℂ))
            (fun z => θ*chi p.q + -chi p.q * a z) y := by
        rw [hlocal]
        exact IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp hs1 hs2 (mapsTo_shift _) continuousOn_const
          hGdm hGim hGmid (continuousOn_const.mul ham) y
      rw [hΨ, hcomp]
      dsimp only
      rw [IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (U := hWin) (V := N.middle.inside)
          (W := halfDisc I.force (rad m)) (f := fun z => G z + ((-I.force : ℝ) : ℂ))
          (a := fun z => θ*chi p.q + -chi p.q * a z) (g := ψ)
          (b := fun ζ => -(θ*chi p.q - chi p.q*a (ψ ζ)))
          (hGdm.add_const _) (fun u hu v hv e => hGim hu hv (add_right_cancel e))
          (fun z hz => mapsTo_shift (-I.force) (hGmid hz))
          (continuousOn_const.add (continuousOn_const.mul ham)) (hψd m hm) (hψi m hm) (hψm m hm)
          (continuousOn_const.sub (continuousOn_const.mul (hψa m hm))).neg y,
        ← IGBlueprint.Lib.N21_2.pullAdd_id_restrict (U := hWin) (V := halfDisc I.force (rad m))
          (fun z hz => hDW m hz) y]
      refine IGBlueprint.Lib.N14_1.pullAdd_congrOn (fun ζ hζ => ?_) (fun ζ _ => ?_) y
      · show G (ψ ζ) + ((-I.force : ℝ) : ℂ) = ζ
        rw [(hDpt m hm ζ hζ).2.2]; push_cast; ring
      · show θ*chi p.q + -chi p.q * a (ψ ζ) + -(θ*chi p.q - chi p.q*a (ψ ζ)) = 0
        ring
    rw [hΨy] at hnt ⊢
    rw [e3 m, ← hθ, el] at hnt ⊢
    obtain ⟨RI, hRI⟩ : ∃ RI : Curve, RI = (c2.map (translate ((-I.force : ℝ) : ℂ))).through
        (openCap I.force (rad m))ᶜ := ⟨_, rfl⟩
    rw [← hRI] at hnt ⊢
    have htr := IGBlueprint.Lib.N5_2.continuous_translate
    have hGm2 : Gm (B.localField N p.q (N79Transfer.shift p.q (-I.force) θ y)) = B.segment N c2 := e2
    have hE : IsClosed (B.embed '' N.inner.edge.trace) := IGBlueprint.Lib.N4_1.isClosed_E hN hB
    have h0E : c2.start ∉ B.embed '' N.inner.edge.trace := by
      rw [s0]
      rintro ⟨x, hx, e⟩
      rw [hNdef] at hx
      change x ∈ (cap 0 (r/8)).edge.trace at hx
      rw [trace_cap] at hx
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨s, -, rfl⟩ := IGBlueprint.Lib.N6_3Nest.mem_arc_trace (ρ := r/8) hx'
      rw [hBe, translate_pt] at e
      have e' : G (IGBlueprint.Lib.N6_3Nest.arcF (r/8) s + ((0:ℝ):ℂ)) = 0 := OnePoint.coe_injective e
      rw [Complex.ofReal_zero, add_zero] at e'
      have hn : ‖IGBlueprint.Lib.N6_3Nest.arcF (r/8) s‖ = r/8 := by
        unfold IGBlueprint.Lib.N6_3Nest.arcF
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
      have hm8 : IGBlueprint.Lib.N6_3Nest.arcF (r/8) s ∈ ball (0:ℂ) r := by
        rw [mem_ball, dist_zero_right, hn]; linarith
      have z0 := hG.inj hm8 (mem_ball_self hr0) (e'.trans hG.zero.symm)
      rw [z0, norm_zero] at hn
      linarith
    have hfin2 : (c2.map (translate ((-I.force : ℝ) : ℂ))).map (translate (I.force:ℂ)) = c2 := by
      have hc2t : ContinuousOn (translate ((-I.force : ℝ) : ℂ)) c2.trace := (htr _).continuousOn
      rw [IGBlueprint.Lib.N67_1Fin.map_map' hc2t (htr _).continuousOn]
      have : translate (I.force:ℂ) ∘ translate ((-I.force : ℝ) : ℂ) = id := funext fun x => translate_neg _ x
      rw [this, map_id_curve]
    have hYpre : (RI.map (translate (I.force:ℂ))).Prefix c2 := by
      have := IGBlueprint.Lib.N42_2.map_prefix (F := translate (I.force:ℂ)) (htr _).continuousOn
        (hRI ▸ through_prefix (c2.map (translate ((-I.force : ℝ) : ℂ))) (openCap I.force (rad m))ᶜ)
      rwa [hfin2] at this
    have hYn : (RI.map (translate (I.force:ℂ))).trace.Nontrivial := by
      rw [IGBlueprint.Lib.N67_1Fin.trace_map' (htr _).continuousOn]
      exact hnt.image (translate_inj _)
    have hc2n : c2.trace.Nontrivial := hYn.mono (prefix_trace hYpre)
    have hZ := through_nontrivial hc2n hE h0E
    have hT := of_prefixes hZ.1 hYpre hZ.2 hYn
    have hZK : (c2.through (B.embed '' N.inner.edge.trace)).trace ⊆
        B.embed '' closure (onSphere N.inner.inside) := IGBlueprint.Lib.N4_1.segment_trace_subset hN hB s0 cl
    have hYK : (RI.map (translate (I.force:ℂ))).trace ⊆ B.embed '' closure (onSphere N.inner.inside) := by
      rw [IGBlueprint.Lib.N67_1Fin.trace_map' (htr _).continuousOn]
      rintro q ⟨x, hx, rfl⟩
      rw [hRI] at hx
      obtain ⟨ζ, hζ, rfl⟩ := through_cap_trace s0 (x := -I.force) (a := I.force) (r := rad m)
        (by rw [neg_add_cancel, abs_zero]; exact (rad_pos m).le) hx
      have hm' : ζ + (I.force:ℂ) ∈ ball (0:ℂ) δ := by rw [mem_ball, dist_zero_right]; exact hζ.2.trans_lt hm
      obtain ⟨z, hz, ez⟩ := himg hm'
      have zim : 0 ≤ z.im := imup' z (hball8 hz) (by
        rw [ez, Complex.add_im, Complex.ofReal_im, add_zero]; exact hζ.1)
      refine ⟨pt z, ?_, ?_⟩
      · refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, ?_, rfl⟩
        rw [hpin]
        exact mem_closure_disc (by rwa [mem_ball, dist_zero_right] at hz) zim
      · rw [hBe]
        show pt (G z) = pt (ζ + (I.force:ℂ))
        rw [ez]
    have hinv := IGBlueprint.Lib.N4_1.continuousOn_inverseOn hN hB
    have hinj : InjOn (InverseOn B.embed (closure (onSphere N.outer.inside)))
        (B.embed '' closure (onSphere N.inner.inside)) := by
      have key : ∀ q ∈ B.embed '' closure (onSphere N.inner.inside),
          B.embed (InverseOn B.embed (closure (onSphere N.outer.inside)) q) = q := by
        rintro q ⟨x, hx, rfl⟩
        have hx' : x ∈ closure (onSphere N.outer.inside) := by
          have := IGBlueprint.Lib.N4_1.onSphere_inner_subset hN
          exact closure_mono this hx
        exact (Classical.epsilon_spec (p := fun u => u ∈ closure (onSphere N.outer.inside) ∧ B.embed u = B.embed x)
          ⟨x, hx', rfl⟩).2
      intro x hx y hy e
      rw [← key x hx, ← key y hy, e]
    have := hT.map (hinv.mono hZK) (hinv.mono hYK) (hinj.mono hZK)
    rw [hGm2]
    exact this
  -- the transfer to the unforced side
  have hGdmeas : Measurable fun H : HField => B.localField N p.q (N79Transfer.shift p.q (-I.force) θ H) := by
    have h1 : Measurable (B.localField N p.q) := by
      rw [show B.localField N p.q = fun H => pullAdd N.middle.inside G (fun z => -chi p.q * a z) H from
        funext hlocal]
      exact measurable_pull hGdm hGim hGmid (continuousOn_const.mul ham)
    exact h1.comp (measurable_shift _ _ _)
  have hBae := IGBlueprint.Lib.N79_1Angle.ae_map_of_ae (μ := (canon p (-I.force)).law) hGdmeas hBside
  have hlm : Measurable (B.localField N p.q) := by
    rw [show B.localField N p.q = fun H => pullAdd N.middle.inside G (fun z => -chi p.q * a z) H from
      funext hlocal]
    exact measurable_pull hGdm hGim hGmid (continuousOn_const.mul ham)
  have eB : (B.experiment N p.q).map Prod.snd =
      (canon p (-I.force)).law.map fun H => B.localField N p.q (N79Transfer.shift p.q (-I.force) θ H) := by
    rw [exp_snd hk0 B (hBw ▸ hw) hlm hGm hagB, hBw, ← hfl1.1.2,
      AEMeasurable.map_map_of_aemeasurable hlm.aemeasurable hfl1.1.1]
    rfl
  have hfl0 := field_law hk0 (canon_valid p (-J.force)) (-J.force) θ (by rw [hθ, canon_word]; exact hw)
  have hw0 : (canon p (-J.force)).word p.q (-J.force) θ = word p := by rw [hθ]; exact canon_word p _
  rw [hw0] at hfl0
  have hmidR : Measurable (restrictField N.middle.inside : HField → Fld N.middle.inside) :=
    measurable_restrict (IGBlueprint.Lib.N37_3.inside_le_hWin hN.2.1)
  have eA := IGBlueprint.Lib.N79Transfer.experiment_snd hN hk0 hw hGm hagA
  have hPBa : ∀ᵐ y ∂(canon p (-J.force)).law,
      PB (restrictField N.middle.inside (N79Transfer.shift p.q (-J.force) θ y)) := by
    have h1 : ∀ᵐ x ∂((IGBlueprint.Lib.N37_3.idLaunch (word p)).experiment N p.q).map Prod.snd, PB x := by
      have h2 := hequiv.1.map measurable_snd
      rw [← eB] at hBae
      exact h2.ae_le hBae
    rw [eA, ← hfl0.1.2, AEMeasurable.map_map_of_aemeasurable hmidR.aemeasurable hfl0.1.1] at h1
    exact ae_of_ae_map (hmidR.comp_aemeasurable hfl0.1.1) h1
  -- the unforced side in the half disc of `J`
  have hJpt : ∀ ζ ∈ points (halfDisc c ε), 0 < ζ.im ∧ ‖ζ + ((c:ℝ):ℂ)‖ < ε := fun ζ hζ => by
    rwa [points_halfDisc] at hζ
  have hDJ : points (halfDisc c ε) ⊆ points hWin := fun ζ hζ => (hJpt ζ hζ).1
  have hsmid : MapsTo (fun z : ℂ => z + ((-J.force : ℝ) : ℂ)) (points N.middle.inside) (points (halfDisc c ε)) := by
    intro z hz
    rw [hpmid] at hz
    have h1 := hz.2
    rw [Complex.ofReal_zero, mem_ball, dist_zero_right] at h1
    have h1' : 0 < z.im := hz.1
    rw [points_halfDisc]
    refine ⟨by simpa using h1', ?_⟩
    have e : z + ((-J.force : ℝ) : ℂ) + ((c:ℝ):ℂ) = z + (((c:ℝ) - J.force : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    linarith
  have hsd : DifferentiableOn ℂ (fun z : ℂ => z + ((-J.force : ℝ) : ℂ)) (points N.middle.inside) :=
    (differentiable_id.add_const _).differentiableOn
  have hsi : InjOn (fun z : ℂ => z + ((-J.force : ℝ) : ℂ)) (points N.middle.inside) := (add_left_injective _).injOn
  obtain ⟨Tr, hTr⟩ : ∃ Tr : Fld (halfDisc c ε) → Fld N.middle.inside, Tr = fun y =>
      pullAdd N.middle.inside (fun z : ℂ => z + ((-J.force : ℝ) : ℂ)) (fun _ => θ*chi p.q) y := ⟨_, rfl⟩
  have hTry : ∀ y : HField, Tr (restrictField (halfDisc c ε) y) =
      restrictField N.middle.inside (N79Transfer.shift p.q (-J.force) θ y) := by
    intro y
    rw [hTr]
    dsimp only
    rw [pull_restrict (U := hWin) (D := halfDisc c ε) (V := N.middle.inside) hDJ hsd hsi hsmid continuousOn_const]
    exact (restrict_pull (U := hWin) (V := N.middle.inside) (W := hWin) hmidW
      (differentiable_id.add_const _).differentiableOn (add_left_injective _).injOn
      (mapsTo_shift _) continuousOn_const y).symm
  have hokc : EdgeOk p J true (c,ε,J.force) := hokJ
  have hmem := (edgeWords p J hp true).member c ε J.force hokc
  have hV : J.EdgeVersion p true c ε J.force (Classical.epsilon (J.EdgeVersion p true c ε J.force)) :=
    Classical.epsilon_spec hmem
  obtain ⟨FJ, hFJ⟩ : ∃ FJ : Fld (halfDisc c ε) → Curve,
      FJ = Classical.epsilon (J.EdgeVersion p true c ε J.force) := ⟨_, rfl⟩
  rw [← hFJ] at hV
  have hε' : (0:ℝ) < ε := hε0
  have hbv := (edgeSteps_spec p J c hε').1
  have htr := stopped_line_transfer hk (b := J.edgeSteps p c ε) (b' := canon p (-J.force)) hbv
    (canon_valid p _) (x := -J.force) (θ := θ) (c := (c:ℝ)) (ε := (ε:ℝ))
    (fun t _ ht _ => steps_far p J hε' hεg hfc ht) (by rw [hθ, hwJ]; exact hw)
    (by rw [neg_add_eq_sub, abs_sub_comm]; exact hfc) hV.1 (by rw [hθ]; exact hV.2)
  obtain ⟨Q, hQdef⟩ : ∃ Q : Fld (halfDisc c ε) → Prop, Q = fun y =>
      (FJ y).trace ⊆ pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + ((c:ℝ):ℂ)‖ ≤ (ε:ℝ)} ∧
      ((FJ y).trace.Nontrivial → Together (Gm (Tr y)) ((FJ y).map (translate (J.force:ℂ)))) ∧ PB (Tr y) := ⟨_, rfl⟩
  have hQ : ∀ᵐ y ∂(canon p (-J.force)).law, Q (restrictField (halfDisc c ε) y) := by
    have h1 := ae_line (k := p.q) (x := -J.force) (θ := θ) hk0 (canon_valid p (-J.force))
      (by rw [hw0]; exact hw)
    rw [hw0] at h1
    have h2 := IGBlueprint.Lib.N79Transfer.read_of_agreement hN hk0 hw hagA
    rw [← hfl0.1.2] at h2
    have h3 := ae_of_ae_map hfl0.1.1 h2
    filter_upwards [h1, h3, htr, hPBa] with y e1 e2 e3 e4
    obtain ⟨c1, hc1'⟩ : ∃ c1 : Curve, c1 = graphPath p.q (word p) (N79Transfer.shift p.q (-J.force) θ y) := ⟨_, rfl⟩
    rw [← hc1'] at e1 e2
    obtain ⟨s0, cl, el⟩ := e1
    have htrc := IGBlueprint.Lib.N5_2.continuous_translate
    have eX : FJ (restrictField (halfDisc c ε) y) =
        (c1.map (translate ((-J.force : ℝ) : ℂ))).through (openCap c ε)ᶜ := by
      have e3' : FJ (restrictField (halfDisc c ε) y) =
          ((canon p (-J.force)).line p.q (-J.force) θ y).through (openCap c ε)ᶜ := e3
      rw [e3', el]
    rw [hQdef]
    refine ⟨?_, fun hnt => ?_, by rw [hTry]; exact e4⟩
    · rw [eX]
      exact through_cap_trace s0 (x := -J.force) (a := (c:ℝ)) (r := (ε:ℝ))
        (by rw [neg_add_eq_sub, abs_sub_comm]; exact hfc.le)
    · have hfin2 : (c1.map (translate ((-J.force : ℝ) : ℂ))).map (translate (J.force:ℂ)) = c1 := by
        rw [IGBlueprint.Lib.N67_1Fin.map_map' (htrc _).continuousOn (htrc _).continuousOn]
        have : translate (J.force:ℂ) ∘ translate ((-J.force : ℝ) : ℂ) = id := funext fun x => translate_neg _ x
        rw [this, map_id_curve]
      have hXpre : ((FJ (restrictField (halfDisc c ε) y)).map (translate (J.force:ℂ))).Prefix c1 := by
        have := IGBlueprint.Lib.N42_2.map_prefix (F := translate (J.force:ℂ)) (htrc _).continuousOn
          (through_prefix (c1.map (translate ((-J.force : ℝ) : ℂ))) (openCap c ε)ᶜ)
        rwa [hfin2, ← eX] at this
      have hXn : ((FJ (restrictField (halfDisc c ε) y)).map (translate (J.force:ℂ))).trace.Nontrivial := by
        rw [IGBlueprint.Lib.N67_1Fin.trace_map' (htrc _).continuousOn]
        exact hnt.image (translate_inj _)
      have hc1n : c1.trace.Nontrivial := hXn.mono (prefix_trace hXpre)
      have h0E : c1.start ∉ N.inner.edge.trace := by
        rw [s0, hNdef]
        change pt 0 ∉ (cap 0 (r/8)).edge.trace
        rw [trace_cap]
        rintro ⟨x', hx', e⟩
        obtain ⟨s, -, rfl⟩ := IGBlueprint.Lib.N6_3Nest.mem_arc_trace (ρ := r/8) hx'
        rw [translate_pt] at e
        have e' : IGBlueprint.Lib.N6_3Nest.arcF (r/8) s + ((0:ℝ):ℂ) = 0 := OnePoint.coe_injective e
        rw [Complex.ofReal_zero, add_zero] at e'
        have hn : ‖IGBlueprint.Lib.N6_3Nest.arcF (r/8) s‖ = r/8 := by
          unfold IGBlueprint.Lib.N6_3Nest.arcF
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by linarith)]
        rw [e', norm_zero] at hn
        linarith
      have hZ := through_nontrivial hc1n (IGBlueprint.Lib.N4_1.isCompact_trace _).isClosed h0E
      rw [hTry, e2.1]
      exact of_prefixes hZ.1 hXpre hZ.2 hXn
  -- to the Gaussian field of `J`
  have hFJf := edgeFacts_marked p J hJ
  have hQJ := edge_ae p J hFJf (m := (c:ℝ)) (R := (ε:ℝ)) (ρ := 2*ε) hε' (by linarith) hεπ.le
    (canon p (-J.force)) (canon_valid p _) (G := ((J.edgeSteps p c ε).changes : Set ℝ))
    (J.edgeSteps p c ε).changes.finite_toSet (fun t ht htc => by
      rw [← steps_far p J hε' hεg hfc htc, (edgeSteps_spec p J c hε').2 t htc]
      have h3 := abs_lt.1 ht
      have e : max ((c:ℝ)-2*ε) (min ((c:ℝ)+2*ε) (-t)) = -t := by
        rw [min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2])]
      rw [e]) (Q := Q) hQ
  have hlinesJ := lines_ae_of_facts p J hp hFJf true
  filter_upwards [hQJ, hlinesJ] with g hQg hlg
  intro h hgh hFR hXI Φ Φc A1 hΦ hc A hA' H hH
  -- the two cuts
  have hwin : J.window ≤ I.window := window_le ho hpre
  have hPhiEq : EqOn Φ Φ0 J.openStrip := reads_unique hI hJ hΦ hΦ0
  have hcl : closure J.openStrip = IGBlueprint.Root79Tail.closedStrip J.modulus := by
    change closure (Complex.re ⁻¹' Ioo 0 J.modulus) = Complex.re ⁻¹' Icc 0 J.modulus
    rw [Complex.closure_preimage_re, closure_Ioo hmJ.ne]
  have hΦc : EqOn Φc Φc0 (IGBlueprint.Root79Tail.closedStrip J.modulus) := by
    have h1 : EqOn Φc Φc0 J.openStrip := fun w hw' => by rw [hc.eq hw', hc0.eq hw', hPhiEq hw']
    refine h1.of_subset_closure hc.cont hc0.cont ?_ hcl.symm.subset
    rw [← hcl]; exact subset_closure
  obtain ⟨htail, hHs, hH0, -, hHtr⟩ := hH
  have hHcl : H.trace ⊆ pt '' IGBlueprint.Root79Tail.closedStrip J.modulus := hHtr.trans (strip_base_closed J hmJ)
  obtain ⟨f, hfdef⟩ : ∃ f : SphereMap, f = fun q => pt (Φc (value q)) := ⟨_, rfl⟩
  have hfc' : ContinuousOn f H.trace := hfdef ▸ (cont_read hc).mono hHcl
  have hAsimple : A.Simple := hA'.1
  have hA0 : A.run 0 = I.start true := hA'.2.1
  have hforceJ : (J.force:ℂ)*Complex.I ∈ IGBlueprint.Root79Tail.closedStrip J.modulus := by
    show ((J.force:ℂ)*Complex.I).re ∈ Icc 0 J.modulus
    simp [hmJ.le]
  have hfstart : f (J.start true) = I.start true := by
    rw [hfdef]
    show pt (Φc ((J.force:ℂ)*Complex.I)) = pt ((I.force:ℂ)*Complex.I)
    rw [hΦc hforceJ, hf]
  have hAH : A = H.map f := by
    obtain ⟨T0, hT0, e⟩ := htail
    rw [← hfdef] at e
    have h1 : A.run T0 = A.run 0 := by
      have h2 := congrArg Curve.start e
      rw [IGBlueprint.Lib.N1_1J.part_start, IGBlueprint.Lib.N62_6Fin.start_map' hfc', hH0, hfstart] at h2
      rw [h2, hA0]
    have h3 : T0 = 0 := hAsimple ⟨hT0.1, hT0.2.le⟩ ⟨le_rfl, zero_le_one⟩ h1
    rw [h3, IGBlueprint.Lib.N1_1.part_zero_one] at e
    exact e
  -- the edge line of `I` at the start of `A`
  have hbase : A.run 0 ∈ I.base := by
    rw [hA0]
    refine ⟨(I.force:ℂ)*Complex.I, ?_, rfl⟩
    show ((I.force:ℂ)*Complex.I).re = 0
    simp
  obtain ⟨c1, ε1, y, a1, b1, hε1p, hε1π, hyc, hcase, hready, hab, hb1, hsubarc⟩ :=
    hA'.2.2.2.2.2 0 ⟨le_rfl, zero_lt_one⟩ hbase
  obtain ⟨ha1, hy⟩ : a1 = 0 ∧ y = I.force := by
    rcases hcase with ⟨-, e1, e2⟩ | ⟨h1, h2, -⟩
    · exact ⟨e1, by simpa using e2⟩
    · linarith
  rw [ha1] at hsubarc
  rw [hy] at hyc hready hsubarc
  have hok1 : EdgeOk p I true (c1,ε1,I.force) := ⟨hε1p, hε1π, hyc, Or.inl rfl, hready⟩
  obtain ⟨hEs, hE0, hRead⟩ := hFR c1 ε1 hok1
  have hXIt := hXI c1 ε1 hok1
  obtain ⟨M, hM⟩ := exists_rad_lt (show 0 < min δ (min ((ε1:ℝ) - |I.force - c1|) (gapOf I) / 2) from
    lt_min hδ (half_pos (lt_min (sub_pos.2 hyc) (by
      have h1 : A.run 0 = I.start true := hA0
      exact gap_pos (I := I) hsI))))
  have hmδ : rad M < δ := (hM M le_rfl).trans_le (min_le_left _ _)
  have hm2 : 2*rad M ≤ min ((ε1:ℝ) - |I.force - c1|) (gapOf I) := by
    have := (hM M le_rfl).trans_le (min_le_right _ _)
    linarith
  have hRd := hRead M hm2
  obtain ⟨XI, hXIdef⟩ : ∃ X : Curve, X = Classical.epsilon (I.EdgeVersion p true c1 ε1 I.force)
      (I.edgeField p h c1 ε1) := ⟨_, rfl⟩
  rw [← hXIdef] at hRd hXIt
  obtain ⟨XJ, hXJdef⟩ : ∃ X : Curve, X = FJ (J.edgeField p g c ε) := ⟨_, rfl⟩
  have hfinI : XI.trace ⊆ range fun z : ℂ => pt z := fun q hq => by
    obtain ⟨ζ, -, rfl⟩ := hXIt hq
    exact ⟨ζ, rfl⟩
  rw [hQdef] at hQg
  obtain ⟨hXJt, hXJT, hPBJ⟩ := hQg
  rw [← hXJdef] at hXJt hXJT
  have hfinJ : XJ.trace ⊆ range fun z : ℂ => pt z := fun q hq => by
    obtain ⟨ζ, -, rfl⟩ := hXJt hq
    exact ⟨ζ, rfl⟩
  have cturn : Continuous fun ζ : ℂ => -Complex.I*ζ := continuous_const.mul continuous_id
  have cin : ∀ t : ℝ, Continuous fun w : ℂ => Complex.I*w + (t:ℂ) := fun t =>
    (continuous_const.mul continuous_id).add continuous_const
  have eEI : I.edgeLine p true c1 ε1 I.force h = XI.map (atInfinity fun ζ => -Complex.I*ζ) := by
    unfold AnnularCut.edgeLine
    rw [← hXIdef]
    refine (IGBlueprint.Lib.N67_1Fin.map_congr' (contOn_fin cturn hfinI) fun q hq => ?_).symm
    obtain ⟨z, rfl⟩ := hfinI hq
    rfl
  have eEJ : J.edgeLine p true c ε J.force g = XJ.map (atInfinity fun ζ => -Complex.I*ζ) := by
    unfold AnnularCut.edgeLine
    rw [← hFJ, ← hXJdef]
    refine (IGBlueprint.Lib.N67_1Fin.map_congr' (contOn_fin cturn hfinJ) fun q hq => ?_).symm
    obtain ⟨z, rfl⟩ := hfinJ hq
    rfl
  have hback : ∀ (X : Curve) (t : ℝ), X.trace ⊆ (range fun z : ℂ => pt z) →
      (X.map (atInfinity fun ζ => -Complex.I*ζ)).map (atInfinity fun w => Complex.I*w + (t:ℂ)) =
        X.map (translate (t:ℂ)) := by
    intro X t hX
    rw [map_fin_fin cturn (cin t) hX]
    congr 1
    show atInfinity _ = atInfinity _
    congr 1
    funext z
    show Complex.I*(-Complex.I*z) + (t:ℂ) = z + t
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have htrc := IGBlueprint.Lib.N5_2.continuous_translate
  -- nontrivial lines
  have hEIn : (I.edgeLine p true c1 ε1 I.force h).trace.Nontrivial := simple_nontrivial hEs
  have hXIn : XI.trace.Nontrivial := nontrivial_of_map cturn hfinI (eEI ▸ hEIn)
  have hEJs : (J.edgeLine p true c ε J.force g).Simple := by
    have hy : J.startHeight true = J.force := rfl
    have hr : J.refOk p true (.inr (c,ε,J.startHeight true)) := by rw [hy]; exact hokJ
    have h1 := hlg.1 _ hr
    rw [hy] at h1
    exact h1
  have hXJn : XJ.trace.Nontrivial := nontrivial_of_map cturn hfinJ (eEJ ▸ simple_nontrivial hEJs)
  have hXIstart : XI.start = pt (-(I.force:ℂ)) := by
    obtain ⟨z, hz⟩ := hfinI (start_mem XI)
    have h1 : (I.edgeLine p true c1 ε1 I.force h).start = I.start true := hE0
    rw [eEI, IGBlueprint.Lib.N62_6Fin.start_map' (contOn_fin cturn hfinI), ← hz] at h1
    have h2 : -Complex.I*z = (I.force:ℂ)*Complex.I := OnePoint.coe_injective h1
    have h3 : z = -(I.force:ℂ) := by
      have h4 := congrArg (fun u => Complex.I*u) h2
      simp only [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul] at h4
      rw [h4, mul_comm, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
    rw [← hz, h3]
  obtain ⟨RI, hRIdef⟩ : ∃ RI : Curve, RI = XI.through (openCap I.force (rad M))ᶜ := ⟨_, rfl⟩
  rw [← hRIdef] at hRd
  have hRIn : RI.trace.Nontrivial := by
    rw [hRIdef]
    refine through_cap_nontrivial hXIn (fun q hq => ?_) ?_
    · obtain ⟨ζ, hζ, rfl⟩ := hXIt hq
      exact ⟨ζ, hζ.1, rfl⟩
    · rw [hXIstart]
      refine ⟨-(I.force:ℂ), ⟨by simp, ?_⟩, rfl⟩
      rw [neg_add_cancel, norm_zero]
      exact rad_pos M
  -- the field identity
  have hJW : points J.window ⊆ points I.window := fun z hz => hwin hz
  have edJ := edge_data p J hJ (W := halfDisc c ε) (c := (c:ℝ)) (ε := (ε:ℝ)) hεπ hJpt
  have hD1 : ∀ ζ ∈ points (halfDisc c1 ε1), 0 < ζ.im ∧ ‖ζ + ((c1:ℝ):ℂ)‖ < ε1 := fun ζ hζ => by
    rwa [points_halfDisc] at hζ
  have edI := edge_data p I hI (W := halfDisc c1 ε1) (c := (c1:ℝ)) (ε := (ε1:ℝ)) hε1π hD1
  have hD1m : points (halfDisc I.force (rad M)) ⊆ points (halfDisc c1 ε1) := by
    intro ζ hζ
    rw [points_halfDisc] at hζ ⊢
    refine ⟨hζ.1, ?_⟩
    have e : ζ + ((c1:ℝ):ℂ) = (ζ + (I.force:ℂ)) + (((c1:ℝ) - I.force : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have h1 := hm2.trans (min_le_left _ _)
    have h2 := hζ.2
    linarith [rad_pos M]
  have hfield : Ψ M (Tr (J.edgeField p g c ε)) =
      restrictField (halfDisc I.force (rad M)) (I.edgeField p h c1 ε1) := by
    obtain ⟨kJ, hkJ⟩ : ∃ k : ℂ → ℂ, k = fun ζ => localCoord (J.logPoint ∘ value) (-Complex.I*ζ) := ⟨_, rfl⟩
    obtain ⟨bJ, hbJ⟩ : ∃ k : ℂ → ℝ, k = fun ζ => -γ p*(J.diskLift (-Complex.I*ζ)).im
        - chi p.q*J.diskTurn (-Complex.I*ζ) + π*chi p.q/2 := ⟨_, rfl⟩
    obtain ⟨kI, hkI⟩ : ∃ k : ℂ → ℂ, k = fun ζ => localCoord (I.logPoint ∘ value) (-Complex.I*ζ) := ⟨_, rfl⟩
    obtain ⟨bI, hbI⟩ : ∃ k : ℂ → ℝ, k = fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im
        - chi p.q*I.diskTurn (-Complex.I*ζ) + π*chi p.q/2 := ⟨_, rfl⟩
    have eJ : J.edgeField p g c ε = pullAdd (halfDisc c ε) kJ bJ g := by rw [hkJ, hbJ]; rfl
    have eI : I.edgeField p h c1 ε1 = pullAdd (halfDisc c1 ε1) kI bI h := by rw [hkI, hbI]; rfl
    rw [← hkJ, ← hbJ] at edJ
    rw [← hkI, ← hbI] at edI
    obtain ⟨jd, ji, jm, jb⟩ := edJ
    obtain ⟨id1, ii, im, ib⟩ := edI
    have e1 : Tr (J.edgeField p g c ε) = pullAdd N.middle.inside (kJ ∘ fun z => z + ((-J.force : ℝ) : ℂ))
        (fun z => bJ (z + ((-J.force : ℝ) : ℂ)) + θ*chi p.q) g := by
      rw [hTr, eJ]
      exact IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp jd ji jm jb hsd hsi hsmid continuousOn_const g
    have cJd : DifferentiableOn ℂ (kJ ∘ fun z => z + ((-J.force : ℝ) : ℂ)) (points N.middle.inside) :=
      jd.comp hsd hsmid
    have cJi : InjOn (kJ ∘ fun z => z + ((-J.force : ℝ) : ℂ)) (points N.middle.inside) := ji.comp hsi hsmid
    have cJm : MapsTo (kJ ∘ fun z => z + ((-J.force : ℝ) : ℂ)) (points N.middle.inside) (points J.window) :=
      jm.comp hsmid
    have cJb : ContinuousOn (fun z => bJ (z + ((-J.force : ℝ) : ℂ)) + θ*chi p.q) (points N.middle.inside) :=
      (jb.comp hsd.continuousOn hsmid).add continuousOn_const
    have e2 : Ψ M (Tr (J.edgeField p g c ε)) = pullAdd (halfDisc I.force (rad M))
        ((kJ ∘ fun z => z + ((-J.force : ℝ) : ℂ)) ∘ ψ)
        (fun ζ => (bJ (ψ ζ + ((-J.force : ℝ) : ℂ)) + θ*chi p.q) + -(θ*chi p.q - chi p.q*a (ψ ζ))) g := by
      rw [e1, hΨ]
      exact IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp cJd cJi cJm cJb (hψd M hmδ) (hψi M hmδ)
        (hψm M hmδ) (continuousOn_const.sub (continuousOn_const.mul (hψa M hmδ))).neg g
    have key : ∀ ζ ∈ points (halfDisc I.force (rad M)),
        kJ (ψ ζ + ((-J.force : ℝ) : ℂ)) = kI ζ ∧
          (bJ (ψ ζ + ((-J.force : ℝ) : ℂ)) + θ*chi p.q) + -(θ*chi p.q - chi p.q*a (ψ ζ)) = bI ζ := by
      intro ζ hζ
      obtain ⟨z8, zim, zG⟩ := hDpt M hmδ ζ hζ
      have hz0 : ψ ζ ∈ ball (0:ℂ) r0 := hsub0 (hball8 z8)
      obtain ⟨hwS, hGz, haz'⟩ := hup (ψ ζ) hz0 zim
      have ew : -Complex.I*(ψ ζ + ((-J.force : ℝ) : ℂ)) = -Complex.I*(ψ ζ - (J.force:ℂ)) := by
        push_cast; ring
      obtain ⟨w, hwdef⟩ : ∃ w : ℂ, w = -Complex.I*(ψ ζ - (J.force:ℂ)) := ⟨_, rfl⟩
      rw [← hwdef] at hwS hGz haz' ew
      have hΦw : Φ0 w = -Complex.I*ζ := by
        rw [zG] at hGz
        have h1 : ζ = Complex.I*Φ0 w := add_right_cancel hGz
        rw [h1, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      constructor
      · rw [hkJ, hkI]
        show localCoord (J.logPoint ∘ value) (-Complex.I*(ψ ζ + ((-J.force : ℝ) : ℂ))) =
          localCoord (I.logPoint ∘ value) (-Complex.I*ζ)
        rw [ew, ← hΦw]
        show value (J.logPoint w) = value (I.logPoint (Φ0 w))
        rw [(hΦ0.2.1 w hwS).2]
      · rw [hbJ, hbI]
        dsimp only
        rw [ew, ← hΦw, hdL w hwS, haz']
        ring
    rw [e2, eI, restrict_pull (U := I.window) (V := halfDisc I.force (rad M)) (W := halfDisc c1 ε1) hD1m
      id1 ii im ib h]
    have imJ : MapsTo kI (points (halfDisc I.force (rad M))) (points J.window) := by
      intro ζ hζ
      rw [← (key ζ hζ).1]
      exact cJm (hψm M hmδ hζ)
    rw [← pull_restrict (U := I.window) (D := J.window) (V := halfDisc I.force (rad M)) hJW
      (id1.mono hD1m) (ii.mono hD1m) imJ (ib.mono hD1m) h, hgh]
    exact IGBlueprint.Lib.N14_1.pullAdd_congrOn (fun ζ hζ => (key ζ hζ).1) (fun ζ hζ => (key ζ hζ).2) g
  -- the two readings of the line of `Gm`
  have hT1 := hXJT hXJn
  have hPB1 : PB (Tr (J.edgeField p g c ε)) := hPBJ
  rw [hPB] at hPB1
  have hT2 := hPB1 M hmδ
  rw [hfield, hRd] at hT2
  have hT3 := (hT2 hRIn).symm.trans hT1
  -- the start of `H`
  obtain ⟨h0, h0n, h0U, h0H, -⟩ := (of_prefix (prefix_refl H) (simple_nontrivial hHs)).shrink hHs
    (U := pt '' ball ((J.force:ℂ)*Complex.I) (r/8)) (OnePoint.isOpen_image_coe.2 isOpen_ball) (by
      rw [hH0]
      exact ⟨(J.force:ℂ)*Complex.I, mem_ball_self (by linarith), rfl⟩)
  have h0fin : h0.trace ⊆ range fun z : ℂ => pt z := fun q hq => by
    obtain ⟨w, -, rfl⟩ := h0U hq
    exact ⟨w, rfl⟩
  have h0t : h0.trace ⊆ H.trace := prefix_trace h0H
  have hpt : ∀ q ∈ h0.trace, ∃ w : ℂ, q = pt w ∧ ∃ z : ℂ, z = Complex.I*w + (J.force:ℂ) ∧ ‖z‖ < r/8 ∧ 0 ≤ z.im ∧
      Complex.I*Φc w + (I.force:ℂ) = G z := by
    intro q hq
    obtain ⟨w, hwb, rfl⟩ := h0U hq
    obtain ⟨w', hw', e⟩ := hHcl (h0t hq)
    have : w' = w := OnePoint.coe_injective e
    subst this
    obtain ⟨z, hzdef⟩ : ∃ z : ℂ, z = Complex.I*w' + (J.force:ℂ) := ⟨_, rfl⟩
    have ez : z = Complex.I*(w' - (J.force:ℂ)*Complex.I) := by
      rw [hzdef, mul_sub, mul_comm (J.force:ℂ), ← mul_assoc, Complex.I_mul_I]; ring
    have zn : ‖z‖ < r/8 := by
      rw [ez, norm_mul, Complex.norm_I, one_mul, ← dist_eq_norm]
      exact hwb
    have zim : z.im = w'.re := by rw [hzdef]; simp
    have zim0 : 0 ≤ z.im := zim ▸ hw'.1
    have ew : -Complex.I*(z - (J.force:ℂ)) = w' := by
      rw [hzdef, add_sub_cancel_right, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    have zr : z ∈ ball (0:ℂ) r := by rw [mem_ball, dist_zero_right]; linarith
    refine ⟨w', rfl, z, hzdef, zn, zim0, ?_⟩
    rcases zim0.lt_or_eq with hpos | hzero
    · obtain ⟨hwS, hGz, -⟩ := hup z (hsub0 zr) hpos
      rw [ew] at hwS hGz
      rw [hGz, hc.eq hwS, hPhiEq hwS]
    · have ex : z = (z.re:ℂ) := Complex.ext rfl (by rw [← hzero, Complex.ofReal_im])
      have hx : |z.re| < r0 := by
        have := (Complex.abs_re_le_norm z).trans_lt zn
        linarith
      have h1 := hreal z.re hx
      rw [← ex, ew] at h1
      rw [h1, hΦc hw']
  -- everything in the half plane of `J`
  obtain ⟨mI, hmI'⟩ : ∃ m : SphereMap, m = atInfinity fun w => Complex.I*w + (I.force:ℂ) := ⟨_, rfl⟩
  obtain ⟨mJ, hmJ'⟩ : ∃ m : SphereMap, m = atInfinity fun w => Complex.I*w + (J.force:ℂ) := ⟨_, rfl⟩
  have hAcl : A.trace ⊆ pt '' IGBlueprint.Root79Tail.closedStrip I.modulus :=
    hA'.2.2.2.1.trans (strip_base_closed I hmI)
  have hAfin : A.trace ⊆ range fun z : ℂ => pt z := fun q hq => by
    obtain ⟨w, -, rfl⟩ := hAcl hq
    exact ⟨w, rfl⟩
  have mIA : ContinuousOn mI A.trace := hmI' ▸ contOn_fin (cin I.force) hAfin
  have h0f : ContinuousOn f h0.trace := hfc'.mono h0t
  have h0fpre : (h0.map f).Prefix A := hAH ▸ IGBlueprint.Lib.N42_2.map_prefix hfc' h0H
  have h0ftr : (h0.map f).trace = f '' h0.trace := IGBlueprint.Lib.N67_1Fin.trace_map' h0f
  have h0ffin : (h0.map f).trace ⊆ range fun z : ℂ => pt z := (prefix_trace h0fpre).trans hAfin
  have mJh0 : ContinuousOn mJ h0.trace := hmJ' ▸ contOn_fin (cin J.force) h0fin
  have htrJ : (h0.map mJ).trace = mJ '' h0.trace := IGBlueprint.Lib.N67_1Fin.trace_map' mJh0
  have hQin : (h0.map mJ).trace ⊆ closure (onSphere N.inner.inside) := by
    rw [htrJ]
    rintro q ⟨x, hx, rfl⟩
    obtain ⟨w, rfl, z, hz, zn, zim, -⟩ := hpt x hx
    refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, ?_, ?_⟩
    · rw [hpin]; exact mem_closure_disc zn zim
    · rw [hmJ', hz]; rfl
  have hGin : ContinuousOn (atInfinity G) (h0.map mJ).trace := by
    refine hB.2.2.1.mono ?_ |>.congr ?_
    · refine hQin.trans (closure_mono ?_)
      exact IGBlueprint.Lib.N4_1.onSphere_inner_subset hN
    · intro q _
      rw [hBe]
  have eT : (h0.map f).map mI = (h0.map mJ).map (atInfinity G) := by
    rw [IGBlueprint.Lib.N67_1Fin.map_map' h0f (mIA.mono (h0ftr ▸ prefix_trace h0fpre)),
      IGBlueprint.Lib.N67_1Fin.map_map' mJh0 (htrJ ▸ hGin)]
    have hcont : ContinuousOn (mI ∘ f) h0.trace :=
      (mIA.mono (prefix_trace h0fpre)).comp h0f (h0ftr ▸ mapsTo_image _ _)
    refine IGBlueprint.Lib.N67_1Fin.map_congr' hcont fun q hq => ?_
    obtain ⟨w, rfl, z, hz, -, -, hGz⟩ := hpt q hq
    rw [Function.comp_apply, Function.comp_apply, hmI', hmJ', hfdef]
    show pt (Complex.I*Φc w + (I.force:ℂ)) = pt (G (Complex.I*w + (J.force:ℂ)))
    rw [hGz, hz]
  have hTn : ((h0.map mJ).map (atInfinity G)).trace.Nontrivial := by
    rw [IGBlueprint.Lib.N67_1Fin.trace_map' hGin, htrJ, image_image]
    obtain ⟨x, hx, x', hx', hne⟩ := h0n
    refine ⟨_, ⟨x, hx, rfl⟩, _, ⟨x', hx', rfl⟩, fun e => hne ?_⟩
    obtain ⟨w, rfl, z, hz, zn, -, -⟩ := hpt x hx
    obtain ⟨w', rfl, z', hz', zn', -, -⟩ := hpt x' hx'
    rw [hmJ'] at e
    change pt (G (Complex.I*w + (J.force:ℂ))) = pt (G (Complex.I*w' + (J.force:ℂ))) at e
    rw [← hz, ← hz'] at e
    have zz := hG.inj (by rw [mem_ball, dist_zero_right]; linarith : z ∈ ball (0:ℂ) r)
      (by rw [mem_ball, dist_zero_right]; linarith : z' ∈ ball (0:ℂ) r) (OnePoint.coe_injective e)
    rw [hz, hz'] at zz
    rw [mul_left_cancel₀ Complex.I_ne_zero (add_right_cancel zz)]
  have hsub1 : (A.part 0 b1).subarc (I.edgeLine p true c1 ε1 I.force h) := hsubarc
  obtain ⟨p1, hp1, q1, hq1, e1⟩ := hsub1
  have hp10 : p1 = 0 := by
    have h1 := congrArg Curve.start e1
    rw [IGBlueprint.Lib.N1_1J.part_start, IGBlueprint.Lib.N1_1J.part_start, hA0] at h1
    refine hEs hp1 ⟨le_rfl, zero_le_one⟩ (h1.trans ?_)
    exact hE0.symm
  rw [hp10] at e1 hq1
  have hPpre : (A.part 0 b1).Prefix (I.edgeLine p true c1 ε1 I.force h) := ⟨q1, ⟨hq1.1, hq1.2⟩, e1⟩
  have hAn : (A.part 0 b1).trace.Nontrivial := by
    have b10 : 0 < b1 := hab
    rw [IGBlueprint.Lib.N15_1.trace_part A le_rfl b10.le hb1.le]
    refine ⟨A.run 0, ⟨0, ⟨le_rfl, b10.le⟩, rfl⟩, A.run b1, ⟨b1, ⟨b10.le, le_rfl⟩, rfl⟩, fun e => ?_⟩
    exact b10.ne (hAsimple ⟨le_rfl, zero_le_one⟩ ⟨b10.le, hb1.le⟩ e)
  have hEIfin : (I.edgeLine p true c1 ε1 I.force h).trace ⊆ range fun z : ℂ => pt z := by
    rw [eEI]; exact (trace_fin_map cturn hfinI).2
  have mIE : ContinuousOn mI (I.edgeLine p true c1 ε1 I.force h).trace := hmI' ▸ contOn_fin (cin I.force) hEIfin
  have eEm : (I.edgeLine p true c1 ε1 I.force h).map mI = XI.map (translate (I.force:ℂ)) := by
    rw [eEI, hmI']; exact hback XI I.force hfinI
  have hPm : ((A.part 0 b1).map mI).Prefix (XI.map (translate (I.force:ℂ))) :=
    eEm ▸ IGBlueprint.Lib.N42_2.map_prefix mIE hPpre
  have hRm : (RI.map (translate (I.force:ℂ))).Prefix (XI.map (translate (I.force:ℂ))) :=
    IGBlueprint.Lib.N42_2.map_prefix (htrc _).continuousOn (hRIdef ▸ through_prefix XI _)
  have hPmn : ((A.part 0 b1).map mI).trace.Nontrivial := by
    have hsubA : (A.part 0 b1).trace ⊆ range fun z : ℂ => pt z := (prefix_trace hPpre).trans hEIfin
    have hi : InjOn mI (A.part 0 b1).trace := by
      intro x hx x' hx' e
      obtain ⟨u, rfl⟩ := hsubA hx
      obtain ⟨u', rfl⟩ := hsubA hx'
      rw [hmI'] at e
      have e' : Complex.I*u + (I.force:ℂ) = Complex.I*u' + (I.force:ℂ) := OnePoint.coe_injective e
      rw [mul_left_cancel₀ Complex.I_ne_zero (add_right_cancel e')]
    rw [IGBlueprint.Lib.N67_1Fin.trace_map' (mIE.mono (prefix_trace hPpre))]
    obtain ⟨x, hx, x', hx', hne⟩ := hAn
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨x', hx', rfl⟩, fun e => hne (hi hx hx' e)⟩
  have hRmn : (RI.map (translate (I.force:ℂ))).trace.Nontrivial := by
    rw [IGBlueprint.Lib.N67_1Fin.trace_map' (htrc _).continuousOn]
    exact hRIn.image (translate_inj _)
  have hTP : Together ((h0.map mJ).map (atInfinity G)) ((A.part 0 b1).map mI) := by
    have h1 : ((h0.map mJ).map (atInfinity G)).Prefix (A.map mI) :=
      eT ▸ IGBlueprint.Lib.N42_2.map_prefix mIA h0fpre
    have h2 : ((A.part 0 b1).map mI).Prefix (A.map mI) :=
      IGBlueprint.Lib.N42_2.map_prefix mIA (show (A.part 0 b1).Prefix A from ⟨b1, ⟨hab.le, hb1.le⟩, rfl⟩)
    exact of_prefixes h1 h2 hTn hPmn
  have hTR := hTP.trans (of_prefixes hPm hRm hPmn hRmn)
  -- back through the chart
  have hinv := IGBlueprint.Lib.N4_1.continuousOn_inverseOn hN hB
  have key : ∀ x ∈ closure (onSphere N.inner.inside),
      InverseOn B.embed (closure (onSphere N.outer.inside)) (atInfinity G x) = x := by
    intro x hx
    have hx' : x ∈ closure (onSphere N.outer.inside) :=
      closure_mono (IGBlueprint.Lib.N4_1.onSphere_inner_subset hN) hx
    have h1 := Classical.epsilon_spec (p := fun u => u ∈ closure (onSphere N.outer.inside) ∧
      B.embed u = atInfinity G x) ⟨x, hx', by rw [hBe]⟩
    refine hB.2.2.2.1 h1.1 hx' (h1.2.trans ?_)
    rw [hBe]
  have hTK : ((h0.map mJ).map (atInfinity G)).trace ⊆ B.embed '' closure (onSphere N.inner.inside) := by
    rw [IGBlueprint.Lib.N67_1Fin.trace_map' hGin, hBe]
    exact image_mono hQin
  have hRK : (RI.map (translate (I.force:ℂ))).trace ⊆ B.embed '' closure (onSphere N.inner.inside) := by
    rw [IGBlueprint.Lib.N67_1Fin.trace_map' (htrc _).continuousOn]
    rintro q ⟨x, hx, rfl⟩
    have hx2 : x ∈ (XI.through (openCap I.force (rad M))ᶜ).trace := hRIdef ▸ hx
    have hsubcap : x ∈ pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + (I.force:ℂ)‖ ≤ rad M} := by
      have hXIc : IsClosed (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + (I.force:ℂ)‖ ≤ rad M}) := by
        have hK : IsCompact {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + (I.force : ℂ)‖ ≤ rad M} := by
          refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le continuous_const Complex.continuous_im).inter
            (isClosed_le (continuous_id.add continuous_const).norm continuous_const)) ?_
          refine (Metric.isBounded_closedBall (x := (-I.force : ℂ)) (r := rad M)).subset fun ζ hζ => ?_
          rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
          exact hζ.2
        exact (hK.image OnePoint.continuous_coe).isClosed
      refine through_trace_sub hXIc ?_ ?_ hx2
      · rw [hXIstart]
        refine ⟨-(I.force:ℂ), ⟨by simp, ?_⟩, rfl⟩
        rw [neg_add_cancel, norm_zero]
        exact (rad_pos M).le
      · rintro y ⟨hy1, hy2⟩
        rw [compl_compl] at hy2
        obtain ⟨ζ, hζ, rfl⟩ := hy2
        exact ⟨ζ, ⟨hζ.1, hζ.2.le⟩, rfl⟩
    obtain ⟨ζ, hζ, rfl⟩ := hsubcap
    have hm' : ζ + (I.force:ℂ) ∈ ball (0:ℂ) δ := by rw [mem_ball, dist_zero_right]; exact hζ.2.trans_lt hmδ
    obtain ⟨z, hz, ez⟩ := himg hm'
    have zim : 0 ≤ z.im := imup' z (hball8 hz) (by
      rw [ez, Complex.add_im, Complex.ofReal_im, add_zero]; exact hζ.1)
    refine ⟨pt z, ?_, ?_⟩
    · refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, ?_, rfl⟩
      rw [hpin]
      exact mem_closure_disc (by rwa [mem_ball, dist_zero_right] at hz) zim
    · rw [hBe]
      show pt (G z) = pt (ζ + (I.force:ℂ))
      rw [ez]
  have hinj : InjOn (InverseOn B.embed (closure (onSphere N.outer.inside)))
      ((h0.map mJ).map (atInfinity G)).trace := by
    intro x hx y hy e
    rw [IGBlueprint.Lib.N67_1Fin.trace_map' hGin] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    rw [key u (hQin hu), key v (hQin hv)] at e
    rw [e]
  have hTR2 := hTR.map (hinv.mono hTK) (hinv.mono hRK) hinj
  have eback : ((h0.map mJ).map (atInfinity G)).map (InverseOn B.embed (closure (onSphere N.outer.inside))) =
      h0.map mJ := by
    have c1' := hinv.mono hTK
    rw [IGBlueprint.Lib.N67_1Fin.trace_map' hGin] at c1'
    rw [IGBlueprint.Lib.N67_1Fin.map_map' hGin c1']
    have hcont := c1'.comp hGin (mapsTo_image _ _)
    rw [IGBlueprint.Lib.N67_1Fin.map_congr' hcont (G := id) (fun q hq => key q (hQin hq)), map_id_curve]
  rw [eback] at hTR2
  have hTJ := hTR2.trans hT3
  have eEJm : (J.edgeLine p true c ε J.force g).map mJ = XJ.map (translate (J.force:ℂ)) := by
    rw [eEJ, hmJ']; exact hback XJ J.force hfinJ
  rw [← eEJm] at hTJ
  -- and back to the strip
  obtain ⟨mB, hmB⟩ : ∃ m : SphereMap, m = atInfinity fun ξ => -Complex.I*(ξ - (J.force:ℂ)) := ⟨_, rfl⟩
  have cB : Continuous fun ξ : ℂ => -Complex.I*(ξ - (J.force:ℂ)) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have hEJfin : (J.edgeLine p true c ε J.force g).trace ⊆ range fun z : ℂ => pt z := by
    rw [eEJ]; exact (trace_fin_map cturn hfinJ).2
  have hbj : ∀ (X : Curve), X.trace ⊆ (range fun z : ℂ => pt z) → (X.map mJ).map mB = X := by
    intro X hX
    rw [hmJ', hmB, map_fin_fin (cin J.force) cB hX]
    have : atInfinity ((fun ξ => -Complex.I*(ξ - (J.force:ℂ))) ∘ fun w => Complex.I*w + (J.force:ℂ)) = id := by
      funext x
      induction x using OnePoint.rec with
      | infty => rfl
      | coe w =>
          show pt (-Complex.I*(Complex.I*w + (J.force:ℂ) - (J.force:ℂ))) = pt w
          rw [add_sub_cancel_right, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    rw [this, map_id_curve]
  have hfinm : ∀ (X : Curve), X.trace ⊆ (range fun z : ℂ => pt z) →
      ContinuousOn mB (X.map mJ).trace ∧ InjOn mB (X.map mJ).trace := by
    intro X hX
    have h1 := trace_fin_map (cin J.force) hX
    rw [← hmJ'] at h1
    refine ⟨hmB ▸ contOn_fin cB h1.2, ?_⟩
    intro x hx y hy e
    obtain ⟨u, rfl⟩ := h1.2 hx
    obtain ⟨v, rfl⟩ := h1.2 hy
    rw [hmB] at e
    have e' : -Complex.I*(u - (J.force:ℂ)) = -Complex.I*(v - (J.force:ℂ)) := OnePoint.coe_injective e
    rw [sub_left_injective (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) e')]
  have hfin := hTJ.map (hfinm h0 h0fin).1 (hfinm _ hEJfin).1 (hfinm h0 h0fin).2
  rw [hbj h0 h0fin, hbj _ hEJfin] at hfin
  obtain ⟨e, en, e_h0, e_E⟩ := hfin
  obtain ⟨b', hb', eb⟩ := prefix_trans e_h0 h0H
  obtain ⟨q2, hq2, eq2⟩ := e_E
  have hb0 : 0 < b' := by
    refine lt_of_le_of_ne hb'.1 fun k => ?_
    rw [← eb, ← k, IGBlueprint.Lib.N15_1.trace_part H le_rfl le_rfl zero_le_one, Icc_self, image_singleton] at en
    exact not_nontrivial_singleton en
  refine ⟨c, ε, b', hokJ, hb0, hb'.2, ?_⟩
  rw [eb]
  exact ⟨0, ⟨le_rfl, zero_le_one⟩, q2, ⟨hq2.1, hq2.2⟩, eq2⟩

/-- The force mark of `J` is still the force mark of `I`: line 1 has not touched the force arc before the cut. -/
def OldForce (I J : AnnularCut) (Φ : ℂ → ℂ) : Prop :=
  ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → Φc ((J.force:ℂ)*Complex.I) = (I.force:ℂ)*Complex.I ∧
    ∃ ρ > 0, ∀ y : ℝ, |y - J.force| < ρ → (Φc (y*Complex.I)).re = 0

/-- What is left of `StartFreeStopped`: the cuts whose force mark is a contact point of line 1 with the force arc. -/
def StartHit (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ¬ OldForce I J Φ → ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc →
    ∀ A, I.lineBefore p h true A → ∀ H, IsStoppedTail I J Φc A H → phys J H = phys I A →
      StartsOnEdge p J (restrictField J.window h) H

/-- **`StartFreeStopped`**, from its case where line 1 has touched the force arc. -/
theorem startFree_of (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) (h1 : StartHit p) : StartFreeStopped p := by
  intro I good s hs K hK
  by_cases hw : (word p).ready
  swap
  · refine Filter.Eventually.of_forall fun J _ _ _ _ => Filter.Eventually.of_forall fun h => ?_
    intro A1 T _ _ Φ _ _ _ Φc _ A hA H _ _
    exfalso
    have hbase : A.run 0 ∈ I.base := by
      rw [show A.run 0 = I.start true from hA.2.1]
      refine ⟨(I.force:ℂ)*Complex.I, ?_, rfl⟩
      show ((I.force:ℂ)*Complex.I).re = 0
      simp
    obtain ⟨c1, ε1, y, a1, b1, hε1p, -, hyc, hcase, hready, hab, -, -⟩ :=
      hA.2.2.2.2.2 0 ⟨le_rfl, zero_lt_one⟩ hbase
    have hy : y = I.force := by
      rcases hcase with ⟨-, -, e2⟩ | ⟨h1, h2, -⟩
      · simpa using e2
      · linarith
    rw [hy] at hyc hready
    exact hw (word_ready p hp.1.1 I good.2.1 (show (0:ℝ) < ε1 by exact_mod_cast hε1p) hyc hready)
  obtain ⟨R, -, hR, hFR⟩ := read_I p hp I good.1 good.2.1 hw
  have lI := hL I good.1 good.2.1
  have grows : I.grows p s (I.unselectedGrowth p s) := lI.2.2.2.2.2 s hs
  haveI : Nonempty AnnularCut := ⟨I⟩
  have prob : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), IsProbabilityMeasure (K J) := hK.2.2.2.1
  filter_upwards [prob, fiber_given hK, ae_given hK grows.2.1, ae_given hK hFR,
    ae_given hK (ae_trace p hp I good.1), h1 I good s hs K hK] with J hprob feq fgrow f1 f2 e1
  intro hm hs' hlaw hsep
  haveI := hprob
  have fib : ∀ᵐ h ∂K J, I.grownIn p h s J := by
    filter_upwards [feq, fgrow] with h e g
    rwa [e] at g
  obtain ⟨houter, hpre⟩ : J.outer = I.outer ∧ I.stub.Prefix J.stub := by
    obtain ⟨h, A, -, hc⟩ := fib.exists
    exact ⟨hc.1, hc.2.2.2.2.1.1⟩
  have old := e1 hm hs' hlaw hsep
  by_cases hex : ∃ (Φ0 Φc0 : ℂ → ℂ) (A0 : Curve), Reads I A0 J Φ0 ∧ IGBlueprint.Root79Tail.Closes I J Φ0 Φc0 ∧
      Φc0 ((J.force:ℂ)*Complex.I) = (I.force:ℂ)*Complex.I ∧
      ∃ ρ > 0, ∀ y : ℝ, |y - J.force| < ρ → (Φc0 (y*Complex.I)).re = 0
  swap
  · filter_upwards [old] with h o
    intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH hph
    exact o A1 T hA1 hg Φ hΦ l0 l1 (fun hO => hex ⟨Φ, Φc, _, hΦ, hc, (hO Φc hc).1, (hO Φc hc).2⟩) Φc hc A hA H hH hph
  obtain ⟨Φ0, Φc0, A0, hΦ0, hc0, hfm, ρ, hρ, hre⟩ := hex
  have base := start_pair p hp I J good.1 good.2.1 hm hsep houter hpre hw R hR hΦ0 hc0 hfm hρ hre
  rw [← hlaw.2] at base
  have pulled := ae_of_ae_map hlaw.1 base
  filter_upwards [pulled, f1, f2] with h u v1 v2
  intro A1 T hA1 hg Φ hΦ _ _ Φc hc A hA H hH _
  exact u h rfl v1 v2 Φ Φc _ hΦ hc A hA H hH

end IGBlueprint.StartFree
