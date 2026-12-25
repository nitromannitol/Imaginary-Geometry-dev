import IGBlueprint.Lib.PrintedP5A4Bank
import IGBlueprint.Lib.PrintedP5A4Local
import IGBlueprint.Lib.PrintedP5A4Disc
import IGBlueprint.Lib.PrintedP5A4Rcd
import IGBlueprint.Lib.PrintedP5A4Transfer
import IGBlueprint.Lib.PrintedP5A4Fixed
import IGBlueprint.Lib.PrintedP5A4Pair
import IGBlueprint.Lib.PrintedP5A4Germ
import IGBlueprint.Lib.PrintedP5A4Glue
import IGBlueprint.Lib.PrintedP5A4Split
import IGBlueprint.Lib.PrintedP5A4Side
import IGBlueprint.Lib.PrintedP5A4Help
import IGBlueprint.Lib.PrintedP5A4Borel
import IGBlueprint.Lib.PrintedP5A4Disint
import IGBlueprint.Lib.PrintedP5A4Factor
import IGBlueprint.Lib.PrintedP5A4RayMean
import IGBlueprint.Lib.PrintedP5A4Odd
import IGBlueprint.Lib.PrintedP5Local
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.N22_1FinCongr
import IGBlueprint.Lib.N22_1FinGround
import IGBlueprint.Lib.N24_5Closed
import IGBlueprint.Lib.N26_1FinIndex
import IGBlueprint.Lib.N26_2Hvalue
import IGBlueprint.Lib.N21_3Adm
import IGBlueprint.Lib.N27_1StoppedRead
import IGBlueprint.Lib.N27_3_MeanRecover
import IGBlueprint.Lib.N29_7TerminalSetup
import IGBlueprint.Lib.N29_8NameRay
import IGBlueprint.Lib.N30_2FinCell
import IGBlueprint.Lib.N34_4CofinalPair

/-!
# The mean beside a stopped ray

A ray is stopped in a disk inside the window of the background field. Given what is read at the stopped curve and at
the circle of radius `3ρ/2`, the field in the disk off the curve is a mean plus a grounded Gaussian field. This file
shows that near the curve the mean behaves like the mean of the ray on its banks, up to a whole number of turns.

The grounded part of the field at the circle splits off and is independent of the rest. The stopped ray is read from
the rest and from that part. For fixed values of the rest, a ray of the background field on the disk is a sample of
this pair, and there the behaviour at the banks is known. It is a measurable property, so it holds for the law of the
pair, hence for the field of the background.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric

open scoped Real

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin LQGMetric

open IGBlueprint.Lib.N27_3Fin (Rcd rcdAt)

namespace IGBlueprint.PrintedP5.PrintedP5A4Beside

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {b : Background}

/-! ### Windows -/

private theorem sub_win (U D : Window) (T : Set ℂ) :
    points (win (points U \ (points U \ (points D \ T))) ⊓ D) ⊆ points (win (points U \ T)) := by
  intro x hx
  have hx' : x ∈ interior (points U \ (points U \ (points D \ T))) ∩ points D := hx
  have hsub : points U \ (points U \ (points D \ T)) ⊆ points U \ T :=
    fun y hy => ⟨hy.1, fun hyT => hy.2 ⟨hy.1, fun hyD => hyD.2 hyT⟩⟩
  exact interior_mono hsub hx'.1

private theorem sub_win' (U D : Window) (T : Set ℂ) :
    points (win (points U \ (points U \ (points D \ T))) ⊓ D ⊓ U) ⊆ points (win (points U \ T)) :=
  fun x hx => sub_win U D T
    (show x ∈ points (win (points U \ (points U \ (points D \ T))) ⊓ D) ∩ points U from hx).1

private theorem win_sub (U D : Window) {T : Set ℂ} (hT : IsClosed T) (hDU : points D ⊆ points U) :
    points D \ T ⊆ points (win (points U \ (points U \ (points D \ T))) ⊓ D) := by
  intro x hx
  show x ∈ interior (points U \ (points U \ (points D \ T))) ∩ points D
  refine ⟨?_, hx.1⟩
  have ho : IsOpen (points D \ T) := D.isOpen.sdiff hT
  rw [Set.sdiff_sdiff_cancel_left (Set.sdiff_subset.trans hDU), ho.interior_eq]
  exact hx

private theorem win_eq (U D : Window) {T : Set ℂ} (hT : IsClosed T) (hDU : points D ⊆ points U) :
    points (win (points U \ (points U \ (points D \ T))) ⊓ D) = points D \ T := by
  refine Set.Subset.antisymm (fun x hx => ?_) (win_sub U D hT hDU)
  have hx' : x ∈ interior (points U \ (points U \ (points D \ T))) ∩ points D := hx
  have h1 := interior_subset hx'.1
  by_contra hc
  exact h1.2 ⟨h1.1, hc⟩

/-! ### Tests and distributions -/

private theorem coe_asTest {U V : Window} (hVU : V ≤ U) (φ : Test V) : (⇑(asTest U φ) : ℂ → ℝ) = ⇑φ :=
  funext (N4_7.asTest_apply hVU φ)

private theorem int_test {U : Window} {A : Set ℂ} {m : ℂ → ℝ} (hm : ContinuousOn m A) (φ : Test U)
    (hφ : tsupport φ ⊆ A) : Integrable fun z => m z * φ z :=
  (integrableOn_iff_integrable_of_support_subset (s := tsupport φ)
    (fun _ hz => subset_tsupport _ (right_ne_zero_of_mul hz))).1
    (((hm.mono hφ).mul φ.contDiff.continuous.continuousOn).integrableOn_compact φ.hasCompactSupport.isCompact)

private theorem rep_move {U V : Window} (hVU : V ≤ U) {M : Fld U} {A : Set ℂ} {m : ℂ → ℝ} (_hAV : A ⊆ points V)
    (hm : ContinuousOn m A) (h : Represents M A m) (c : ℝ) :
    Represents (restrictField V (shift M c)) A (fun z => m z + c) := by
  intro φ hφ
  have hφ' : tsupport (asTest U φ : Test U) ⊆ A := by rwa [coe_asTest hVU φ]
  have h1 := int_test hm φ hφ
  have h2 : Integrable fun z => c * φ z :=
    (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul c
  rw [N2_3R.restrictField_apply hVU, N25_2Pin.shift_apply, h (asTest U φ) hφ', N21_2.mass_asTest hVU]
  simp only [N4_7.asTest_apply hVU]
  rw [show (fun z => (m z + c) * φ z) = fun z => m z * φ z + c * φ z from funext fun z => by ring,
    integral_add h1 h2, integral_const_mul]
  rfl

private theorem rep_reg {U : Window} {M : Fld U} {A : Set ℂ} {m f : ℂ → ℝ} (hf : LocallyIntegrableOn f (points U))
    (hfc : ContinuousOn f A) (hm : ContinuousOn m A) (h : Represents (M + regular U f) A m) :
    Represents M A (fun z => m z - f z) := by
  intro φ hφ
  have h1 := h φ hφ
  rw [add_apply, N25_2.regular_apply hf] at h1
  rw [show (fun z => (m z - f z) * φ z) = fun z => m z * φ z - f z * φ z from funext fun z => by ring,
    integral_sub (int_test hm φ hφ) (int_test hfc φ hφ)]
  linarith

private theorem cont_harm {f : ℂ → ℝ} {A : Set ℂ} (hf : Harmonic A f) : ContinuousOn f A :=
  fun x hx => (hf x hx).1.continuousAt.continuousWithinAt

private theorem meas_sub {X : Type} [MeasurableSpace X] {U : Window} {f g : X → Fld U} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => f x - g x := by
  refine (@LQGMetric.measurable_distOn_iff _ _ _ _).2 fun φ => ?_
  change Measurable fun x => f x φ - g x φ
  exact ((N25_2.measurable_eval φ).comp hf).sub ((N25_2.measurable_eval φ).comp hg)

private theorem meas_add {X : Type} [MeasurableSpace X] {U : Window} {f g : X → Fld U} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => f x + g x := by
  refine (@LQGMetric.measurable_distOn_iff _ _ _ _).2 fun φ => ?_
  change Measurable fun x => f x φ + g x φ
  exact ((N25_2.measurable_eval φ).comp hf).add ((N25_2.measurable_eval φ).comp hg)

private theorem pin_mul (hb : offCoreFits b p) (hk : flowing p.q) (g : Fld b.U) :
    ∃ k : ℤ, b.gauge.pin g = shift g ((k : ℝ) * (sd p.q).r) := by
  rcases hb with ⟨hf, hU⟩ | h
  · rcases hf.1 with ⟨-, -, -, hg⟩ | ⟨h, -⟩
    · refine ⟨0, ?_⟩
      rw [hg]
      show g = shift g (((0 : ℤ) : ℝ) * (sd p.q).r)
      exact DFunLike.ext _ _ fun φ => by rw [N25_2Pin.shift_apply]; simp
    · exact absurd h hU
  · subst h
    have hr : (sd p.q).r = period p.q := N34_4.flow_r_period hk.1
    have h0 : 0 < period p.q := by rw [← hr]; exact N21_2.seed_r_pos (PlaneTurn.flow_good hk)
    have hV : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
    rw [hr]
    exact ⟨_, N25_2Pin.pin_turns (V := ⊤) hV h0 g⟩

/-! ### Rays and records -/

private theorem cg_planeCont : MeasurableSpace.CountablyGenerated ↥N20_0.planeCont := by
  let ev := fun (a : ↥N20_0.planeCont) (s : ℚ) => (a.1.U s, a.1.X s, a.1.η s)
  have h : (inferInstance : MeasurableSpace ↥N20_0.planeCont) = MeasurableSpace.comap ev inferInstance := by
    have hev : Measurable ev := measurable_pi_iff.2 fun s =>
      ((measurable_pi_apply (s : ℝ)).comp (N20_0.measurable_planeU.comp measurable_subtype_coe)).prodMk
        (((measurable_pi_apply (s : ℝ)).comp (N20_0.measurable_planeX.comp measurable_subtype_coe)).prodMk
          ((measurable_pi_apply (s : ℝ)).comp (N20_0.measurable_planeη.comp measurable_subtype_coe)))
    refine le_antisymm ?_ hev.comap_le
    let m : MeasurableSpace ↥N20_0.planeCont := MeasurableSpace.comap ev inferInstance
    have hm : Measurable ev := comap_measurable ev
    have hval : Measurable (Subtype.val : ↥N20_0.planeCont → PlaneRay) := by
      choose u _ _ hu using fun t : ℝ => Real.exists_seq_rat_strictAnti_tendsto t
      have hU : Measurable fun a : ↥N20_0.planeCont => a.1.U := measurable_pi_iff.2 fun t =>
        measurable_of_tendsto_metrizable (fun n => measurable_fst.comp ((measurable_pi_apply (u t n)).comp hm))
          (tendsto_pi_nhds.2 fun a => (a.2.1.1.tendsto t).comp (hu t))
      have hX : Measurable fun a : ↥N20_0.planeCont => a.1.X := measurable_pi_iff.2 fun t =>
        measurable_of_tendsto_metrizable
          (fun n => (measurable_fst.comp measurable_snd).comp ((measurable_pi_apply (u t n)).comp hm))
          (tendsto_pi_nhds.2 fun a => (a.2.2.tendsto t).comp (hu t))
      have hη : Measurable fun a : ↥N20_0.planeCont => a.1.η := measurable_pi_iff.2 fun t =>
        measurable_of_tendsto_metrizable
          (fun n => (measurable_snd.comp measurable_snd).comp ((measurable_pi_apply (u t n)).comp hm))
          (tendsto_pi_nhds.2 fun a => (a.2.1.2.tendsto t).comp (hu t))
      refine measurable_comap_iff.2 ?_
      refine Measurable.prodMk hU (Measurable.prodMk hX (Measurable.prodMk hη (Measurable.prodMk ?_ ?_)))
      · exact measurable_const' fun a c => decide_eq_decide.2 (iff_of_true a.2.1 c.2.1)
      · exact measurable_const' fun a c => decide_eq_decide.2 (iff_of_true a.2.2 c.2.2)
    exact hval.comap_le
  exact (congrArg (fun m => @MeasurableSpace.CountablyGenerated _ m) h).mpr
    (MeasurableSpace.CountablyGenerated.comap ev)

private theorem abs_cont {a : PlaneRay} (ha : a ∈ N20_0.planeCont) (T : ℝ) : a.absolute T ∈ N20_0.planeCont :=
  ⟨⟨ha.1.1.comp (continuous_const.min continuous_id), ha.1.2.comp (continuous_const.min continuous_id)⟩,
    ha.2.comp (continuous_const.min continuous_id)⟩

private theorem agrees_abs (e : PlaneRay) (T : ℝ) : Agrees (e.absolute T) e T :=
  ⟨fun _ hs => congrArg e.U (min_eq_right hs), fun _ hs => congrArg e.X (min_eq_right hs),
    fun _ hs => congrArg e.η (min_eq_right hs)⟩

private theorem abs_trace (e : PlaneRay) (T : ℝ) : (e.absolute T).trace T = e.trace T :=
  congrArg (insert 0) (image_congr (agrees_abs e T).eta)

private theorem comap_sub {α : Type} (f : α → ℝ × PlaneRay) (h : ∀ a, (f a).2 ∈ N20_0.planeCont) :
    MeasurableSpace.comap (fun a => ((f a).1, (⟨(f a).2, h a⟩ : ↥N20_0.planeCont))) inferInstance =
      MeasurableSpace.comap f inferInstance := by
  refine le_antisymm ?_ ?_
  · let : MeasurableSpace α := MeasurableSpace.comap f inferInstance
    have hf : Measurable f := comap_measurable f
    exact ((measurable_fst.comp hf).prodMk ((measurable_snd.comp hf).subtype_mk)).comap_le
  · let : MeasurableSpace α :=
      MeasurableSpace.comap (fun a => ((f a).1, (⟨(f a).2, h a⟩ : ↥N20_0.planeCont))) inferInstance
    have hf : Measurable fun a => ((f a).1, (⟨(f a).2, h a⟩ : ↥N20_0.planeCont)) := comap_measurable _
    have h' : Measurable f :=
      (measurable_fst.comp hf).prodMk (measurable_subtype_coe.comp (measurable_snd.comp hf))
    exact h'.comap_le

private theorem disj_move (a z : ℂ) (t : ℝ) (S : Set ℂ) :
    Disjoint (closedBall a t) ((fun v => v + z) '' S) ↔ Disjoint (closedBall (a - z) t) S := by
  rw [Set.disjoint_left, Set.disjoint_left]
  have e : ∀ x : ℂ, dist (x + z) a = dist x (a - z) := fun x => by
    rw [dist_eq_norm, dist_eq_norm]; congr 1; ring
  constructor
  · intro h x hx hxS
    exact h (show x + z ∈ closedBall a t by rw [mem_closedBall, e]; exact hx) ⟨x, hxS, rfl⟩
  · rintro h _ hv ⟨x, hxS, rfl⟩
    exact h (show x ∈ closedBall (a - z) t by rw [mem_closedBall, ← e]; exact hv) hxS

private theorem preconn_trace {e : PlaneRay} (he : e.generated) (T : ℝ) : IsPreconnected (e.trace T) := by
  have h0 : (0 : ℂ) ∈ closure (e.η '' Iic T) :=
    mem_closure_of_tendsto (he T).1 (eventually_atBot.2 ⟨T, fun a ha => mem_image_of_mem _ ha⟩)
  exact (isPreconnected_Iic.image _ (he T).2.2.1).subset_closure (subset_insert _ _)
    (insert_subset h0 subset_closure)

private theorem cg_zero (v : ℝ) : charGaussian 0 v = (Real.exp (-v / 2) : ℂ) := by
  unfold charGaussian
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

private theorem norm_cis' (a : ℝ) : ‖cis a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

private theorem cont_cis : Continuous cis := by
  unfold cis
  fun_prop

/-! ### The mean beside the curve -/

/-- **The mean beside the curve is the mean of the ray on its banks**, given that the stopped curve is compact inside
the closed disk of radius `ρ` and that the ray has banks up to its stop. -/
theorem beside (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    (hF : PlaneVersion (sd p.q) F) (φ : ℝ) (w : ℂ) (i : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ)
    (hL : (cl q ρ N).ok b.U) (hz : sk w i ∈ points (TravelDisk.inside ⟨ratC q, ρ⟩)) (o : Option ℝ)
    {C : Fld b.U → Curve}
    (hf : ∀ᵐ h ∂b.law, Follows hk hG F φ w i q ρ N o h (C h)) {M : Fld b.U → Fld b.U}
    (hM : LocalRecord b C (fun h => win (points b.U \ (C h).finiteTrace)) M)
    (hwall : ∀ᵐ h ∂b.law, IsCompact (C h).finiteTrace ∧ (C h).finiteTrace ⊆ closedBall (ratC q) ρ)
    (hban : ∀ᵐ h ∂b.law, ∀ g : PlaneField, Gd hk hG F φ w g → Fits p.q p h (cl q ρ N) g →
      (ray F φ (sk w i) g).hasBanks (sd p.q) (seedStop q ρ (sk w i) o (ray F φ (sk w i) g))) :
    ∃ (G : Iic (inferInstance : MeasurableSpace (Fld b.U))) (A : Fld b.U → Window) (M' : Fld b.U → Fld b.U),
      (readSigma b.law fun h => (C h, b.gauge.pin (M h))) ≤ G.1 ∧ SplitMean b b.law G.1 id A M' ∧
      (∀ h, points (A h) ⊆ points (win (points b.U \ (C h).finiteTrace))) ∧
      ∀ᵐ h ∂b.law, points (rayDisc q ρ) \ (C h).finiteTrace ⊆ points (A h) ∧
        ∀ g : PlaneField, Gd hk hG F φ w g → Gr F φ w g → Fits p.q p h (cl q ρ N) g →
          let e := ray F φ (sk w i) g
          let T := seedStop q ρ (sk w i) o e
          ∃ j : ℤ, ∀ (f : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart f R →
            (∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ (C h).finiteTrace) →
            MapsTo f (halfDisk R) (points (A h)) → ∀ y ∈ Ioo (-R) R,
              Tendsto (fun x => hvalue (M' h) (f x) -
                  (e.mean (sd p.q) T (f x - sk w i) - φ * (sd p.q).σ - (cl q ρ N).sh.insertion p (f x) +
                    j * (sd p.q).r)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) := by
  classical
  have hbv : b.valid := valid_core hb hk
  have hpl := plane_core hb hk
  have : IsProbabilityMeasure b.law := prob_core hb hp hk
  have hr0 : 0 < (sd p.q).r := N21_2.seed_r_pos (PlaneTurn.flow_good hk)
  have hq0 : 0 < (sd p.q).q := hk.1
  have hzρ : sk w i ∈ Metric.ball (ratC q) (ρ : ℝ) := by
    have h1 : sk w i ∈ points (ballWin (ratC q) (ρ : ℝ)) := hz
    rwa [N28_2Fin.points_ball] at h1
  have hρ : 0 < (ρ : ℝ) := Metric.pos_of_mem_ball hzρ
  have h2ρ : ((2 * ρ : ℚ) : ℝ) = 2 * (ρ : ℝ) := by push_cast; ring
  have hDp : points (rayDisc q ρ) = Metric.ball (ratC q) (3 / 2 * (ρ : ℝ)) := N28_2Fin.points_ball _ _
  have hOp : points (readDisc q ρ) = Metric.ball (ratC q) (5 / 4 * (ρ : ℝ)) := N28_2Fin.points_ball _ _
  have hWp : points (cl q ρ N).win = Metric.ball (ratC q) (2 * (ρ : ℝ)) := by
    rw [Lab.points_win]
    exact congrArg (Metric.ball (ratC q)) h2ρ
  -- the closed disk with radius `2ρ` lies in the window of the background
  have hBU : Metric.closedBall (ratC q) (2 * (ρ : ℝ)) ⊆ points b.U := fun x hx => by
    have hx' : x ∈ Metric.closedBall (ratC q) ((2 * ρ : ℚ) : ℝ) := by rwa [h2ρ]
    exact (hL.2 hx').1
  have hDU' : points (rayDisc q ρ) ⊆ points b.U := fun x hx => by
    rw [hDp] at hx
    exact hBU (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hx))
  have hDU : rayDisc q ρ ≤ b.U := hDU'
  have hDal : b.allowed (rayDisc q ρ) := allowed_disc (rayDisc q ρ) (ratC q) (by linarith) hDU hDp
  have hDne : (b.wall (rayDisc q ρ)).Nonempty := by
    have hr : ‖(((3 / 2 * (ρ : ℝ) : ℝ)) : ℂ)‖ = 3 / 2 * (ρ : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 3 / 2 * (ρ : ℝ) by linarith)]
    refine ⟨ratC q + ((3 / 2 * (ρ : ℝ) : ℝ) : ℂ), ?_⟩
    show _ ∈ points b.U ∧ _ ∉ points (rayDisc q ρ)
    refine ⟨hBU ?_, fun hx => ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hr]
      linarith
    · rw [hDp, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hr] at hx
      exact lt_irrefl _ hx
  have hDW : rayDisc q ρ ≤ (cl q ρ N).win := fun x hx => by
    have hx' : x ∈ points (rayDisc q ρ) := hx
    rw [hDp] at hx'
    show x ∈ points (cl q ρ N).win
    rw [hWp]
    exact Metric.ball_subset_ball (by linarith) hx'
  have hOD : readDisc q ρ ≤ rayDisc q ρ := fun x hx => by
    have hx' : x ∈ points (readDisc q ρ) := hx
    rw [hOp] at hx'
    show x ∈ points (rayDisc q ρ)
    rw [hDp]
    exact Metric.ball_subset_ball (by linarith) hx'
  have hOW : readDisc q ρ ≤ (cl q ρ N).win := hOD.trans hDW
  have hWU : (cl q ρ N).win ≤ b.U := fun x hx => by
    have hx' : x ∈ points (cl q ρ N).win := hx
    rw [hWp] at hx'
    exact hBU (Metric.ball_subset_closedBall hx')
  have hAW : annWin q ρ ≤ (cl q ρ N).win := fun x hx => by
    have hx' : x ∈ points (annWin q ρ) := hx
    rw [points_annWin] at hx'
    show x ∈ points (cl q ρ N).win
    rw [hWp]
    exact Metric.ball_subset_ball (by linarith) hx'.1
  have hD2Z : ZBAdmissible (rayDisc q ρ) :=
    (N28_2Fin.disc_facts (q := ratC q) (show (0 : ℝ) < 3 / 2 * (ρ : ℝ) by linarith)).1.2
  have hWZ : ZBAdmissible (cl q ρ N).win :=
    (N28_2Fin.disc_facts (q := ratC q) (show (0 : ℝ) < ((2 * ρ : ℚ) : ℝ) by rw [h2ρ]; linarith)).1.2
  obtain ⟨T0, ψ0, Gs0, hm1, hT0m, hT0s, hT0d, hR, hlast⟩ :=
    pair_record hb hp hk hG hF φ w i q ρ N hL hz o hf hM.reads.1
  obtain ⟨MZ, mZ⟩ := hR.exists_mean hbv hpl
  have cZ := hR.containment hbv
  obtain ⟨MD, mD⟩ := fixed_local hbv hpl hDal hDne
  have cD := fixed_containment (b := b) (rayDisc q ρ)
  obtain ⟨G, M', hgerm, hreadZ, hreadD, hS⟩ := joint_mean_germ hb hp hk mZ mD
    (hR.ae.mono fun f hf => ⟨hR.allowed f hf, by rw [hR.wall f hf]; exact hR.nonempty f hf⟩)
    (ae_of_all _ fun _ => ⟨hDal, hDne⟩) cZ cD
  obtain ⟨-, fC, hfC, efC⟩ := hM.reads
  have hle : (readSigma b.law fun h => (C h, b.gauge.pin (M h))) ≤ G.1 := by
    refine (germ_contains hbv hpl hM _ _ (Prod.fst ∘ Prod.fst) fC ?_ hfC ?_ ?_ ?_).trans hgerm
    · exact measurable_fst.comp measurable_fst
    · exact fun _ => rfl
    · exact efC.mono fun _ hh => hh.symm
    · intro f
      show points b.U \ _ ⊆ points b.U \ _
      exact Set.sdiff_subset_sdiff_right (sub_win' b.U (rayDisc q ρ) (C f).finiteTrace)
  -- the objects which are read from the field
  obtain ⟨e0, he0⟩ : ∃ e0 : Fld b.U → PlaneRay, e0 = fun f => T0 (restrictField (readDisc q ρ)
      (normAt (sd p.q).r (asTest (cl q ρ N).win ψ0) ((cl q ρ N).sh.field (cl q ρ N).win p f))) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Fld b.U → Curve × Rcd,
      Z = fun f => (C f, rcdAt (seedStop q ρ (sk w i) o) (e0 f)) := ⟨_, rfl⟩
  have hreadZ' : (readSigma b.law fun h => (Z h, b.gauge.pin (MZ h))) ≤ G.1 := by
    subst hZ he0
    exact hreadZ
  have hstdU : StandardBorelSpace (Fld b.U) := LQGMetric.standardBorelSpace_distOn b.U
  have hstdD : StandardBorelSpace (Fld (rayDisc q ρ)) := LQGMetric.standardBorelSpace_distOn (rayDisc q ρ)
  have hGD := hreadD.trans G.2
  obtain ⟨sD, hsDm, hsDe⟩ : ∃ sD : Fld b.U → Fld b.U,
      Measurable[readSigma b.law fun h => ((), b.gauge.pin (MD h))] sD ∧
      (fun h => b.gauge.pin (MD h)) =ᵐ[b.law] sD :=
    PrintedP5A4Borel.exists_version (P := b.law) _ (X := fun h => b.gauge.pin (MD h)) mD.mean.2.2.1.2
  obtain ⟨sM, hsMm, hsMe⟩ : ∃ sM : Fld b.U → Fld b.U, Measurable[G.1] sM ∧
      (fun h => b.gauge.pin (M' h)) =ᵐ[b.law] sM :=
    PrintedP5A4Borel.exists_version (P := b.law) G.1 (X := fun h => b.gauge.pin (M' h)) hS.2.2.1.2
  obtain ⟨MD', hMD'm, hMDe⟩ : ∃ MD' : Fld b.U → Fld b.U, Measurable MD' ∧ MD =ᵐ[b.law] MD' :=
    ⟨_, mD.mean.2.1.measurable_mk, mD.mean.2.1.ae_eq_mk⟩
  obtain ⟨M'', hM''m, hM''e⟩ : ∃ M'' : Fld b.U → Fld b.U, Measurable M'' ∧ M' =ᵐ[b.law] M'' :=
    ⟨_, hS.2.1.measurable_mk, hS.2.1.ae_eq_mk⟩
  have hsDm' : Measurable sD := hsDm.mono hGD le_rfl
  obtain ⟨ZD, hZD⟩ : ∃ ZD : Fld b.U → Fld b.U, ZD = fun h => h - MD' h := ⟨_, rfl⟩
  have hZDm : Measurable ZD := by
    rw [hZD]
    exact meas_sub measurable_id hMD'm
  obtain ⟨ψh, hψh⟩ : ∃ ψh : Test b.U, ψh = asTest b.U (asTest (cl q ρ N).win ψ0) := ⟨_, rfl⟩
  obtain ⟨yf, hyf⟩ : ∃ yf : Fld b.U → (Fld (rayDisc q ρ) × ℝ) × Fld (rayDisc q ρ),
      yf = fun h => ((restrictField (rayDisc q ρ) (sD h), sD h ψh), restrictField (rayDisc q ρ) (ZD h)) :=
    ⟨_, rfl⟩
  have hsGD : Measurable[readSigma b.law fun h => ((), b.gauge.pin (MD h))] fun h => (yf h).1 := by
    rw [hyf]
    exact ((N2_3R.measurable_restrictField hDU).comp hsDm).prodMk ((N25_2.measurable_eval ψh).comp hsDm)
  have hsm : Measurable fun h => (yf h).1 := hsGD.mono hGD le_rfl
  have hym : Measurable yf := by
    have h2 : Measurable fun h => (yf h).2 := by
      rw [hyf]
      exact (N2_3R.measurable_restrictField hDU).comp hZDm
    exact hsm.prodMk h2
  -- the law of the parts
  have hcisD : ∀ χ : Test b.U, b.law[fun h => cis (ZD h χ) | readSigma b.law fun h => ((), b.gauge.pin (MD h))]
      =ᵐ[b.law] fun _ => charGaussian 0 (greenCov (points (rayDisc q ρ)) χ χ) := by
    intro χ
    refine (condExp_congr_ae (hMDe.mono fun h hh => ?_)).trans
      ((mD.mean.2.2.2.2.2.2 χ).trans (ae_of_all _ fun _ => rfl))
    show cis (ZD h χ) = cis ((h - MD h) χ)
    rw [hZD, hh]
  obtain ⟨lam, hlam⟩ : ∃ lam : Measure (Fld (rayDisc q ρ) × ℝ), lam = b.law.map fun h => (yf h).1 := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Measure (Fld (rayDisc q ρ)), ν = gffLaw (rayDisc q ρ) fun _ => 0 := ⟨_, rfl⟩
  have : IsProbabilityMeasure lam := by
    rw [hlam]
    exact (Measure.isProbabilityMeasure_map_iff hsm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ν := by
    rw [hν]
    exact N25_2.isProbabilityMeasure_gffLaw hD2Z
      (continuousOn_const.locallyIntegrableOn (rayDisc q ρ).isOpen.measurableSet)
  have hlaw : b.law.map yf = lam.prod ν := by
    have h := map_pair (P := b.law) hGD hD2Z hDU hZDm hcisD (s := fun h => (yf h).1) hsGD
    rw [hlam, hν, ← h, hyf]
  -- the field at the circle vanishes on the test in the annulus
  have hψ0D : ∀ x ∈ points (rayDisc q ρ), (asTest (cl q ρ N).win ψ0 : Test (cl q ρ N).win) x = 0 := by
    intro x hx
    rw [N4_7.asTest_apply hAW]
    refine image_eq_zero_of_notMem_tsupport fun hc => ?_
    have h1 : x ∈ points (annWin q ρ) := ψ0.tsupport_subset hc
    rw [points_annWin] at h1
    rw [hDp] at hx
    exact h1.2 (Metric.ball_subset_closedBall hx)
  have hz1 : ∀ᵐ h ∂b.law, restrictField (cl q ρ N).win (ZD h) (asTest (cl q ρ N).win ψ0) = 0 := by
    refine out_zero_random (P := b.law) hGD hWZ (V := fun _ => rayDisc q ρ)
      (Z := fun h => restrictField (cl q ρ N).win (ZD h))
      ((N2_3R.measurable_restrictField hWU).comp hZDm) (fun χ => ?_) _ (ae_of_all _ fun _ => ⟨hDW, hψ0D⟩)
    have e1 : (fun h => cis (restrictField (cl q ρ N).win (ZD h) χ)) = fun h => cis (ZD h (asTest b.U χ)) :=
      funext fun h => by rw [N2_3R.restrictField_apply hWU]
    rw [e1]
    refine (hcisD (asTest b.U χ)).trans (ae_of_all _ fun _ => ?_)
    show charGaussian 0 (greenCov (points (rayDisc q ρ)) ⇑(asTest b.U χ) ⇑(asTest b.U χ)) = _
    rw [coe_asTest hWU χ]
  have hz2 : ∀ᵐ h ∂b.law, h ψh - MD' h ψh = 0 := hz1.mono fun h hh => by
    rw [N2_3R.restrictField_apply hWU, ← hψh, hZD] at hh
    exact hh
  -- the mean beside the curve, read in the disk
  have hmm := mean_moved (P := b.law) (G := G.1) G.2 (U := (cl q ρ N).win) (V := rayDisc q ρ) hWZ hDW
    (Z := fun h => restrictField (cl q ρ N).win (h - M'' h))
    (ZD := fun h => restrictField (cl q ρ N).win (ZD h))
    (M := fun h => restrictField (cl q ρ N).win (M'' h)) (MD := fun h => restrictField (cl q ρ N).win (MD' h))
    (pM := fun h => restrictField (cl q ρ N).win (sM h)) (pD := fun h => restrictField (cl q ρ N).win (sD h))
    (A := fun h => win (points b.U \ (points b.U \ (points (rayDisc q ρ) \ (Z h).1.finiteTrace))) ⊓ rayDisc q ρ)
    ((N2_3R.measurable_restrictField hWU).comp (meas_sub measurable_id hM''m))
    ((N2_3R.measurable_restrictField hWU).comp hZDm)
  have hS' : SplitMean b b.law G.1 id
      (fun h => win (points b.U \ (points b.U \ (points (rayDisc q ρ) \ (Z h).1.finiteTrace))) ⊓ rayDisc q ρ)
      M' := by
    subst hZ
    exact hS
  obtain ⟨Nf, hNm, hNe, hNc⟩ := hmm
    (ae_of_all _ fun h => by
      refine DFunLike.ext _ _ fun χ => ?_
      show restrictField (cl q ρ N).win (ZD h) χ = restrictField (cl q ρ N).win (h - M'' h) χ +
        (restrictField (cl q ρ N).win (M'' h) χ - restrictField (cl q ρ N).win (MD' h) χ)
      simp only [N2_3R.restrictField_apply hWU, hZD]
      show h _ - MD' h _ = (h _ - M'' h _) + (M'' h _ - MD' h _)
      ring)
    (fun χ => by
      refine (condExp_congr_ae (hM''e.mono fun h hh => ?_)).trans
        ((hS'.2.2.2.2.2.2 (asTest b.U χ)).trans (ae_of_all _ fun h => ?_))
      · show cis (restrictField (cl q ρ N).win (h - M'' h) χ) = cis ((h - M' h) (asTest b.U χ))
        rw [N2_3R.restrictField_apply hWU, hh]
      · show charGaussian 0 (greenCov _ ⇑(asTest b.U χ) ⇑(asTest b.U χ)) = _
        rw [coe_asTest hWU χ]
        rfl)
    (ae_of_all _ fun h => inf_le_right)
    (by
      filter_upwards [hsMe, hM''e] with h h1 h2
      obtain ⟨k, hk'⟩ := pin_mul hb hk (M' h)
      have h1' : b.gauge.pin (M' h) = sM h := h1
      exact ⟨(k : ℝ) * (sd p.q).r, by rw [← h1', hk', N21_2.restrict_shift hWU, h2]⟩)
    (by
      filter_upwards [hsDe, hMDe] with h h1 h2
      obtain ⟨k, hk'⟩ := pin_mul hb hk (MD h)
      have h1' : b.gauge.pin (MD h) = sD h := h1
      exact ⟨(k : ℝ) * (sd p.q).r, by rw [← h1', hk', N21_2.restrict_shift hWU, h2]⟩)
    ((N2_3R.measurable_restrictField hWU).comp hsMm)
    ((N2_3R.measurable_restrictField hWU).comp (hsDm.mono hreadD le_rfl))
    (asTest (cl q ρ N).win ψ0) (by rw [N21_2.mass_asTest hAW]; exact hm1) hψ0D hz1
  -- the insertion of the sheet
  obtain ⟨ins, hins0⟩ : ∃ ins : ℂ → ℝ, ins = (cl q ρ N).sh.insertion p := ⟨_, rfl⟩
  have hinsW : Harmonic (points (cl q ρ N).win) ins := by
    rw [hins0]
    exact PrintedP5A4Help.harmonic_insertion hL.over p subset_rfl
  have hins : Harmonic (points (rayDisc q ρ)) ins := fun x hx => hinsW x (hDW hx)
  have hinsL : LocallyIntegrableOn ins (points (cl q ρ N).win) :=
    (cont_harm hinsW).locallyIntegrableOn (cl q ρ N).win.isOpen.measurableSet
  have hinsD : LocallyIntegrableOn ins (points (rayDisc q ρ)) :=
    (cont_harm hins).locallyIntegrableOn (rayDisc q ρ).isOpen.measurableSet
  have hinsO : LocallyIntegrableOn ins (points (readDisc q ρ)) :=
    ((cont_harm hins).mono hOD).locallyIntegrableOn (readDisc q ρ).isOpen.measurableSet
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ∫ x, ins x * ψ0 x := ⟨_, rfl⟩
  -- the record read from the parts
  obtain ⟨Wρ, hWρ⟩ : ∃ Wρ : Window, Wρ = around (TravelDisk.inside ⟨ratC q, ρ⟩) (sk w i) := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ : ∃ L0 : (Fld (rayDisc q ρ) × ℝ) × Fld (rayDisc q ρ) → PlaneRay,
      L0 = PrintedP5A4Side.lift0 (sd p.q).r κ T0 ins := ⟨_, rfl⟩
  have hL0m : Measurable L0 := by
    have hadd : Measurable fun y : (Fld (rayDisc q ρ) × ℝ) × Fld (rayDisc q ρ) => y.2 + y.1.1 :=
      meas_add measurable_snd (measurable_fst.comp measurable_fst)
    have h1 : Measurable fun y : (Fld (rayDisc q ρ) × ℝ) × Fld (rayDisc q ρ) =>
        restrictField (readDisc q ρ) (y.2 + y.1.1) + regular (readDisc q ρ) ins :=
      meas_add ((N2_3R.measurable_restrictField hOD).comp hadd) measurable_const
    have h2 : Measurable fun y : (Fld (rayDisc q ρ) × ℝ) × Fld (rayDisc q ρ) =>
        -(⌊(y.1.2 + κ) / (sd p.q).r⌋ : ℝ) * (sd p.q).r :=
      (((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (Int.measurable_floor.comp
        (((measurable_snd.comp measurable_fst).add_const κ).div_const _))).neg).mul_const _
    rw [hL0]
    exact hT0m.comp (N25_2.measurable_shiftMap.comp (h1.prodMk h2))
  obtain ⟨Rr, hRm, hRd⟩ : ∃ Rr : (Fld (rayDisc q ρ) × ℝ) × Fld (rayDisc q ρ) → Rcd, Measurable Rr ∧
      ∀ v, Rr v = PrintedP5A4Side.rcd0 o Wρ (sd p.q).r κ T0 ins v :=
    ⟨_, PrintedP5A4Side.measurable_rcd0 o Wρ (sd p.q).r κ hOD hT0m ins, fun _ => rfl⟩
  have hRc : ∀ v, (Rr v).2 ∈ N20_0.planeCont := fun v => by
    rw [hRd]
    exact abs_cont (N20_0.planeContinuous_cont _) _
  have hcg := cg_planeCont
  obtain ⟨R', hR'⟩ : ∃ R' : (Fld (rayDisc q ρ) × ℝ) × Fld (rayDisc q ρ) → ℝ × ↥N20_0.planeCont,
      R' = fun v => ((Rr v).1, ⟨(Rr v).2, hRc v⟩) := ⟨_, rfl⟩
  have hR'm : Measurable R' := by
    rw [hR']
    exact (measurable_fst.comp hRm).prodMk ((measurable_snd.comp hRm).subtype_mk)
  obtain ⟨Q, hQ⟩ : ∃ Q : (Fld (rayDisc q ρ) × ℝ) × Fld (rayDisc q ρ) →
      (Fld (rayDisc q ρ) × ℝ) × (ℝ × ↥N20_0.planeCont), Q = fun v => (v.1, R' v) := ⟨_, rfl⟩
  have hQm : Measurable Q := by
    rw [hQ]
    exact measurable_fst.prodMk hR'm
  obtain ⟨cg, hcgd⟩ : ∃ cg : Test (rayDisc q ρ) → ℝ × ↥N20_0.planeCont → ℝ,
      cg = fun (χ : Test (rayDisc q ρ)) (t : ℝ × ↥N20_0.planeCont) =>
      Real.exp (-(greenCov (points (rayDisc q ρ) \ (· + sk w i) '' readTrace t.2.1 t.1) χ χ) / 2) := ⟨_, rfl⟩
  have hcgm : ∀ χ, Measurable (cg χ) := fun χ => by
    have h := PrintedP5A4Help.measurable_greenCov_diff (X := ℝ × ↥N20_0.planeCont)
      (K := fun t => readTrace t.2.1 t.1) (fun _ => isClosed_readTrace _ _)
      (fun a u => measurableSet_disjoint_readTrace (a := fun t : ℝ × ↥N20_0.planeCont => t.2.1)
        (measurable_subtype_coe.comp measurable_snd) measurable_fst a u) (rayDisc q ρ) (sk w i) χ χ
    rw [hcgd]
    exact Real.measurable_exp.comp (h.neg.div_const 2)
  have hcg0 : ∀ χ t, 0 < cg χ t := fun χ t => by
    rw [hcgd]
    exact Real.exp_pos _
  have hcg1 : ∀ χ t, cg χ t ≤ 1 := fun χ t => by
    have h := N22_1Fin.greenCov_nonneg hD2Z
      (show IsClosed ((· + sk w i) '' readTrace t.2.1 t.1) from
        (Homeomorph.addRight (sk w i)).isClosedMap _ (isClosed_readTrace _ _)) χ
    rw [hcgd]
    exact Real.exp_le_one_iff.2 (by linarith)
  -- conditioning on the record
  have hPhi : ∀ χ : Test (rayDisc q ρ), ∃ Φ : (Fld (rayDisc q ρ) × ℝ) × (ℝ × ↥N20_0.planeCont) → ℂ,
      Measurable Φ ∧ (∀ t, ‖Φ t‖ ≤ 1) ∧ (fun v => Φ (Q v)) =ᵐ[lam.prod ν]
        (lam.prod ν)[fun v => cis (v.2 χ) | MeasurableSpace.comap Q inferInstance] := by
    intro χ
    have hE : StronglyMeasurable[MeasurableSpace.comap Q inferInstance]
        ((lam.prod ν)[fun v => cis (v.2 χ) | MeasurableSpace.comap Q inferInstance]) := stronglyMeasurable_condExp
    obtain ⟨Φ0, hΦ0, hEq⟩ := hE.exists_eq_measurable_comp
    have hbd : ∀ᵐ v ∂lam.prod ν,
        ‖((lam.prod ν)[fun v => cis (v.2 χ) | MeasurableSpace.comap Q inferInstance]) v‖ ≤ 1 :=
      ae_bdd_norm_condExp_of_ae_bdd_norm (ae_of_all _ fun v => (norm_cis' _).le)
    refine ⟨fun t => if ‖Φ0 t‖ ≤ 1 then Φ0 t else 0,
      Measurable.ite (measurableSet_le hΦ0.measurable.norm measurable_const) hΦ0.measurable measurable_const,
      fun t => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact h
      · simp
    · filter_upwards [hbd] with v hv
      have h1 : Φ0 (Q v) = ((lam.prod ν)[fun v => cis (v.2 χ) | MeasurableSpace.comap Q inferInstance]) v :=
        (congrFun hEq v).symm
      simp [h1, hv]
  choose Φ hΦm hΦb hΦe using hPhi
  -- what holds for the field of the background
  have hbg : Bgd b p := hb.imp And.left id
  have hlift : ∀ᵐ h ∂b.law, ∃ g : PlaneField, Gd hk hG F φ w g ∧ Gr F φ w g ∧ Fits p.q p h (cl q ρ N) g := by
    filter_upwards [hbg.lift hp hk ((ae_gd frozen27_3 frozen27_5 N28_2Proof.n28_2 hk hG hF φ w).and
      (ae_gr hk hG hF φ w))] with h h1
    obtain ⟨g, ⟨hgd, hgr⟩, hfit⟩ := h1 (cl q ρ N) hL
    exact ⟨g, hgd, hgr, hfit⟩
  have hpin : ∀ᵐ h ∂b.law, ∃ k : ℤ, sD h = shift (MD' h) ((k : ℝ) * (sd p.q).r) := by
    filter_upwards [hsDe, hMDe] with h h1 h2
    obtain ⟨k, hk'⟩ := pin_mul hb hk (MD h)
    have h1' : b.gauge.pin (MD h) = sD h := h1
    exact ⟨k, by rw [← h1', hk', h2]⟩
  have hL0e : ∀ᵐ h ∂b.law, L0 (yf h) = e0 h := by
    filter_upwards [hpin, hz2] with h ⟨k, h1⟩ h2
    have hy1 : (yf h).2 + (yf h).1.1 = restrictField (rayDisc q ρ) (shift h ((k : ℝ) * (sd p.q).r)) := by
      rw [hyf]
      refine DFunLike.ext _ _ fun χ => ?_
      show restrictField (rayDisc q ρ) (ZD h) χ + restrictField (rayDisc q ρ) (sD h) χ = _
      simp only [N2_3R.restrictField_apply hDU, N25_2Pin.shift_apply, h1, hZD]
      show h _ - MD' h _ + (MD' h _ + _) = _
      ring
    have hy2 : (yf h).1.2 = h ψh + (k : ℝ) * (sd p.q).r := by
      have hm : mass ψh = 1 := by rw [hψh, N21_2.mass_asTest hWU, N21_2.mass_asTest hAW, hm1]
      rw [hyf]
      show sD h ψh = _
      rw [h1, N25_2Pin.shift_apply, hm, mul_one]
      linarith
    have hχ : (cl q ρ N).sh.field (cl q ρ N).win p h (asTest (cl q ρ N).win ψ0) = h ψh + κ := by
      show restrictField (cl q ρ N).win h (asTest (cl q ρ N).win ψ0) +
        regular (cl q ρ N).win ((cl q ρ N).sh.insertion p) (asTest (cl q ρ N).win ψ0) = _
      rw [← hins0, N2_3R.restrictField_apply hWU, N25_2.regular_apply hinsL, ← hψh, hκ]
      simp only [N4_7.asTest_apply hAW]
    rw [hL0, he0]
    show T0 _ = T0 _
    congr 1
    rw [hy1, hy2, normAt, hχ, N28_2Fin.restrict_restrict hOD hDU]
    have hfl : ⌊(h ψh + (k : ℝ) * (sd p.q).r + κ) / (sd p.q).r⌋ = ⌊(h ψh + κ) / (sd p.q).r⌋ + k := by
      rw [show (h ψh + (k : ℝ) * (sd p.q).r + κ) / (sd p.q).r = (h ψh + κ) / (sd p.q).r + k by
        field_simp; ring, Int.floor_add_intCast]
    rw [hfl]
    refine DFunLike.ext _ _ fun χ => ?_
    have hOU : readDisc q ρ ≤ b.U := hOD.trans hDU
    rw [N25_2Pin.shift_apply, N2_3R.restrictField_apply hOW, N25_2Pin.shift_apply, N21_2.mass_asTest hOW]
    show restrictField (readDisc q ρ) (shift h ((k : ℝ) * (sd p.q).r)) χ + regular (readDisc q ρ) ins χ + _ =
      restrictField (cl q ρ N).win h (asTest (cl q ρ N).win χ) +
        regular (cl q ρ N).win ((cl q ρ N).sh.insertion p) (asTest (cl q ρ N).win χ) + _
    rw [← hins0, N2_3R.restrictField_apply hOU, N25_2Pin.shift_apply, N21_2.mass_asTest hOU,
      N2_3R.restrictField_apply hWU, asTest_asTest hOW hWU, N25_2.regular_apply hinsO,
      N25_2.regular_apply hinsL]
    simp only [N4_7.asTest_apply hOW]
    push_cast
    ring
  -- the grounded value on the disk is harmonic
  have hlapm : ∀ᵐ h ∂b.law, (yf h).1.1 ∈ PrintedP5A4Help.lapSet (rayDisc q ρ) := by
    filter_upwards [hpin, hMDe, mD.mean.2.2.2.1] with h ⟨k, h1⟩ h2 h3
    obtain ⟨g, hg, hrep⟩ := h3
    rw [h2] at hrep
    have hg' : Harmonic (points (rayDisc q ρ)) g := hg
    have hrep' := rep_move hDU (subset_rfl) (cont_harm hg') hrep ((k : ℝ) * (sd p.q).r)
    rw [← h1] at hrep'
    rw [hyf]
    exact PrintedP5A4Help.mem_lapSet
      (hg'.add (InnerProductSpace.harmonicOnNhd_const ((k : ℝ) * (sd p.q).r))) hrep'
  have hlamg : ∀ᵐ s ∂lam, ∃ g : ℂ → ℝ, Harmonic (points (rayDisc q ρ)) g ∧ s.1 = regular (rayDisc q ρ) g := by
    have h : ∀ᵐ s ∂lam, s.1 ∈ PrintedP5A4Help.lapSet (rayDisc q ρ) := by
      rw [hlam]
      exact (ae_map_iff hsm.aemeasurable (measurable_fst (PrintedP5A4Help.measurableSet_lapSet _))).2 hlapm
    exact h.mono fun s hs => by
      obtain ⟨g, hg, -, h⟩ := PrintedP5A4Help.harmonic_of_mem_lapSet hs
      exact ⟨g, hg, h⟩
  -- the sample on the disk
  obtain ⟨G0, -, -, -, hex0⟩ := disc_ray hb hp hk hG hF φ w i q ρ N hL hz
  have hex : ∀ m : ℂ → ℝ, Harmonic (points (rayDisc q ρ)) m →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → Fld (rayDisc q ρ)) (γ : Ω → Ray),
        IsProbabilityMeasure P ∧ AEMeasurable h P ∧ HasLawOn P h (gffLaw (rayDisc q ρ) m) ∧
        RaySample (.proper (rayDisc q ρ) m) (sd p.q) P (sk w i) φ h γ := fun m hm => by
    obtain ⟨Ω, mΩ, P, h, γ, h1, h2, h3, h4, -⟩ := hex0 m hm
    exact ⟨Ω, mΩ, P, h, γ, h1, h2, h3, h4⟩
  have hT0d' : ∀ m : ℂ → ℝ, Harmonic (points (rayDisc q ρ)) m → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (h : Ω → Fld (rayDisc q ρ)) (γ : Ω → Ray), RaySample (.proper (rayDisc q ρ) m) (sd p.q) P (sk w i) φ h γ →
      ∀ᵐ x ∂P, T0 (restrictField (readDisc q ρ) (h x)) =
        Ray.stop (around (rayDisc q ρ) (sk w i)) (around (ballWin (ratC q) (9 / 8 * (ρ : ℝ))) (sk w i)) (γ x) := by
    intro m hm Ω _ P h γ hs
    obtain ⟨g1, g2, g3⟩ := N28_2Fin.disc_facts (q := ratC q) (show (0 : ℝ) < 3 / 2 * (ρ : ℝ) by linarith)
    have hfit : (Background.proper (rayDisc q ρ) m).fits (sd p.q) :=
      ⟨Or.inl ⟨g1, g2, hm, rfl⟩, g3, fun h => absurd h g2⟩
    exact hT0d (.proper (rayDisc q ρ) m) Ω P h γ hfit hs hOD
  have hdisk : ∀ᵐ s ∂lam, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (x Nd : Ω → Fld (rayDisc q ρ)), IsProbabilityMeasure P ∧ Measurable x ∧ P.map x = ν ∧
      (∀ χ : Test (rayDisc q ρ),
        P[fun ω => cis (x ω χ) | MeasurableSpace.comap (fun ω => Rr (s, x ω)) inferInstance] =ᵐ[P]
        fun ω => cis (Nd ω χ) * charGaussian 0 (greenCov (points (rayDisc q ρ) \ (· + sk w i) ''
          (Rr (s, x ω)).2.trace (Rr (s, x ω)).1) χ χ)) ∧
      ∀ᵐ ω ∂P, L0 (s, x ω) ∈ N20_0.planeCont ∧ ∃ e : PlaneRay, e.generated ∧ Continuous e.X ∧
        Rr (s, x ω) = rcdAt (N30_2Fin.stp o Wρ) e ∧
        HarmonicDist (s.1 + regular (rayDisc q ρ) ins + Nd ω)
          (points (rayDisc q ρ) \ (· + sk w i) '' e.trace (N30_2Fin.stp o Wρ e)) ∧
        PrintedP5.OwnAppr (rayDisc q ρ) (sk w i)
          (φ * (sd p.q).σ + ((-⌊(s.2 + κ) / (sd p.q).r⌋ : ℤ) : ℝ) * (sd p.q).r) (sd p.q) e
          (N30_2Fin.stp o Wρ e) (s.1 + regular (rayDisc q ρ) ins + Nd ω) := by
    refine hlamg.mono fun s ⟨g, hg, hs⟩ => ?_
    have h := PrintedP5A4Side.disk (p := p) hk hρ hzρ φ o hins hg hT0m hT0s hT0d' hex s hs κ
    simp only [← hRd, ← hWρ, ← hL0, ← hν] at h
    exact h
  have hprod : ∀ (lam' : Measure (Fld (rayDisc q ρ) × ℝ)) [IsProbabilityMeasure lam']
      (pr : (Fld (rayDisc q ρ) × ℝ) × Fld (rayDisc q ρ) → Prop), MeasurableSet {v | pr v} →
      (∀ᵐ s ∂lam', ∀ᵐ x ∂ν, pr (s, x)) → ∀ᵐ v ∂lam'.prod ν, pr v :=
    fun _ _ _ hm h => (Measure.ae_prod_iff_ae_ae hm).2 h
  -- the lifted ray has continuous parts
  have hplane : ∀ᵐ v ∂lam.prod ν, L0 v ∈ N20_0.planeCont := by
    refine hprod lam _ (hL0m N20_0.measurableSet_planeCont) (hdisk.mono fun s hs => ?_)
    obtain ⟨Ω, _, P, x, Nd, -, hx, hmap, -, hfacts⟩ := hs
    rw [← hmap]
    exact (ae_map_iff hx.aemeasurable
      ((hL0m.comp measurable_prodMk_left) N20_0.measurableSet_planeCont)).2 (hfacts.mono fun _ h => h.1)
  have hmain : ∀ pr : (Fld (rayDisc q ρ) × ℝ) × Fld (rayDisc q ρ) → Prop, (∀ᵐ v ∂lam.prod ν, pr v) →
      ∀ᵐ h ∂b.law, pr (yf h) := fun pr h => ae_of_ae_map hym.aemeasurable (by rw [hlaw]; exact h)
  have hRZ : ∀ᵐ h ∂b.law, Rr (yf h) = (Z h).2 := by
    filter_upwards [hL0e, hmain _ hplane] with h h1 h2
    rw [hRd]
    have h3 : PrintedP5A4Side.lift0 (sd p.q).r κ T0 ins (yf h) = e0 h := by rw [← hL0]; exact h1
    have h4 : e0 h ∈ N20_0.planeCont := h1 ▸ h2
    have h5 : N20_0.planeContinuous (e0 h) = e0 h := by simp [N20_0.planeContinuous, h4]
    rw [hZ, hWρ]
    show rcdAt _ (N20_0.planeContinuous _) = rcdAt _ (e0 h)
    rw [h3, h5]
    rfl
  have hrec : ∀ᵐ h ∂b.law, ∀ g : PlaneField, Gd hk hG F φ w g → Fits p.q p h (cl q ρ N) g →
      (C h).finiteTrace = (· + sk w i) '' (ray F φ (sk w i) g).trace
          (seedStop q ρ (sk w i) o (ray F φ (sk w i) g)) ∧
        ∃ n : ℤ, Rr (yf h) = rcdAt (seedStop q ρ (sk w i) o) ((ray F φ (sk w i) g).addIndex n) := by
    filter_upwards [hR.ae, hRZ] with h h1 h2 g hgd hfit
    obtain ⟨-, -, h3⟩ := hlast h h1
    obtain ⟨h4, n, h5⟩ := h3 g (hgd.rd i) hfit
    refine ⟨by rw [h4]; exact seedCut_trace (hgd.rd i).nice, n, ?_⟩
    rw [h2, hZ, he0]
    exact h5
  have hgen : ∀ g : PlaneField, Gd hk hG F φ w g → (ray F φ (sk w i) g).generated ∧
      Continuous (ray F φ (sk w i) g).X := fun g hgd => by
    have h := (hgd.rd i).nice
    have hc := h.full.can
    exact ⟨fun t => (hc.2 t).1,
      N27_1.ForceBarrier.continuous_X_of_admissible ⟨hc.1, fun t => ⟨(hc.2 t).1, (hc.2 t).2.1⟩⟩⟩
  have hstop : ∀ (e : PlaneRay) (n : ℤ),
      seedStop q ρ (sk w i) o (e.addIndex n) = seedStop q ρ (sk w i) o e :=
    fun _ _ => rfl
  have hread : ∀ e : PlaneRay, e.generated → ∀ n : ℤ,
      readTrace (rcdAt (seedStop q ρ (sk w i) o) (e.addIndex n)).2
        (rcdAt (seedStop q ρ (sk w i) o) (e.addIndex n)).1 = e.trace (seedStop q ρ (sk w i) o e) := by
    intro e he n
    show readTrace ((e.addIndex n).absolute (seedStop q ρ (sk w i) o (e.addIndex n)))
      (seedStop q ρ (sk w i) o (e.addIndex n)) = _
    rw [readTrace_eq (N29_8.generated_addIndex he n) (agrees_abs _ _), hstop]
    rfl
  have hKmain : ∀ᵐ h ∂b.law,
      (C h).finiteTrace = (· + sk w i) '' readTrace (Rr (yf h)).2 (Rr (yf h)).1 := by
    filter_upwards [hlift, hrec] with h ⟨g, hgd, _, hfit⟩ h2
    obtain ⟨h3, n, h4⟩ := h2 g hgd hfit
    rw [h4, hread _ (hgen g hgd).1, h3]
  -- the conditional law given the record, on the main space
  have hNm' : Measurable Nf := hNm.mono G.2 le_rfl
  have hHG : MeasurableSpace.comap (fun h => Q (yf h)) inferInstance ≤ G.1 := by
    have h1 : Measurable[G.1] fun h => (yf h).1 := hsGD.mono hreadD le_rfl
    have h2 : Measurable[G.1] fun h => R' (yf h) := by
      have h := measurable_readSigma (P := b.law) (F := fun h => (Z h, b.gauge.pin (MZ h)))
        (X := fun h => R' (yf h))
        (φ := fun t => (t.1.2.1, (⟨N20_0.planeContinuous t.1.2.2, N20_0.planeContinuous_cont _⟩ :
          ↥N20_0.planeCont))) (hR'm.comp hym)
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
          ((N20_0.measurable_planeContinuous.comp
            (measurable_snd.comp (measurable_snd.comp measurable_fst))).subtype_mk)) (by
          filter_upwards [hRZ] with h h1
          rw [hR']
          dsimp only
          refine Prod.ext (show (Rr (yf h)).1 = (Z h).2.1 by rw [h1]) (Subtype.ext ?_)
          show (Rr (yf h)).2 = N20_0.planeContinuous (Z h).2.2
          have h3 : (Z h).2.2 ∈ N20_0.planeCont := h1 ▸ hRc (yf h)
          rw [h1]
          simp [N20_0.planeContinuous, h3])
      exact h.mono hreadZ' le_rfl
    refine Measurable.comap_le ?_
    rw [hQ]
    exact h1.prodMk h2
  have hQy : Measurable fun h => Q (yf h) := hQm.comp hym
  have hKy : ∀ᵐ h ∂b.law, points (win (points b.U \ (points b.U \ (points (rayDisc q ρ) \ (Z h).1.finiteTrace))) ⊓
      rayDisc q ρ) = points (rayDisc q ρ) \ (· + sk w i) '' readTrace (R' (yf h)).2.1 (R' (yf h)).1 := by
    filter_upwards [hwall, hKmain] with h h1 h2
    have h3 : (Z h).1 = C h := by rw [hZ]
    rw [h3, win_eq b.U (rayDisc q ρ) h1.1.isClosed hDU', h2, hR']
  have hmainN : ∀ χ : Test (rayDisc q ρ),
      (∀ᵐ h ∂b.law, cis (Nf h χ) * (cg χ (R' (yf h)) : ℂ) = Φ χ (Q (yf h))) := by
    intro χ
    have h1 : b.law[fun h => cis ((yf h).2 χ) | G.1] =ᵐ[b.law]
        fun h => (cg χ (R' (yf h)) : ℂ) * cis (Nf h χ) := by
      have e1 : (fun h => cis ((yf h).2 χ)) =
          fun h => cis (restrictField (rayDisc q ρ) (restrictField (cl q ρ N).win (ZD h)) χ) := by
        funext h
        rw [hyf, N28_2Fin.restrict_restrict hDW hWU]
      rw [e1]
      refine (hNc χ).trans ?_
      filter_upwards [hKy] with h h2
      rw [coe_asTest hDW χ, h2, cg_zero, mul_comm, hcgd]
    have hG2 : G.1 ≤ (inferInstance : MeasurableSpace (Fld b.U)) := G.2
    have hfin : IsFiniteMeasure (b.law.trim hG2) := isFiniteMeasure_trim hG2
    have h2 : b.law[fun h => cis ((yf h).2 χ) | MeasurableSpace.comap (fun h => Q (yf h)) inferInstance]
        =ᵐ[b.law] b.law[fun h => (cg χ (R' (yf h)) : ℂ) * cis (Nf h χ) |
          MeasurableSpace.comap (fun h => Q (yf h)) inferInstance] :=
      (condExp_condExp_of_le (μ := b.law) (f := fun h => cis ((yf h).2 χ)) hHG hG2).symm.trans
        (condExp_congr_ae h1)
    have hcm : Measurable fun v : (Fld (rayDisc q ρ) × ℝ) × Fld (rayDisc q ρ) => cis (v.2 χ) :=
      cont_cis.measurable.comp ((N25_2.measurable_eval χ).comp measurable_snd)
    have h3 := PrintedP5A4Help.condExp_comp (P := b.law) (x := yf) hym (T := Q) hQm
      (F := fun v => cis (v.2 χ))
      (Integrable.of_bound hcm.aestronglyMeasurable 1 (ae_of_all _ fun _ => (norm_cis' _).le))
    rw [hlaw] at h3
    have h4 : (fun h => Φ χ (Q (yf h))) =ᵐ[b.law]
        b.law[fun h => (cg χ (R' (yf h)) : ℂ) * cis (Nf h χ) |
          MeasurableSpace.comap (fun h => Q (yf h)) inferInstance] := by
      have h5 : (fun h => Φ χ (Q (yf h))) =ᵐ[b.law] fun h =>
          ((lam.prod ν)[fun v => cis (v.2 χ) | MeasurableSpace.comap Q inferInstance]) (yf h) :=
        hmain _ (hΦe χ)
      exact h5.trans (h3.trans h2)
    have h6 := unit_mod (P := b.law) (H := MeasurableSpace.comap (fun h => Q (yf h)) inferInstance)
      (hHG.trans G.2) (u := fun h => cis (Nf h χ)) (Φ := fun h => Φ χ (Q (yf h)))
      (r := fun h => cg χ (R' (yf h)))
      (cont_cis.measurable.comp ((N25_2.measurable_eval χ).comp hNm')).aestronglyMeasurable
      (ae_of_all _ fun _ => norm_cis' _)
      (by
        have h7 : Measurable[MeasurableSpace.comap (fun h => Q (yf h)) inferInstance]
            fun h => cg χ (R' (yf h)) := by
          have e1 : (fun h => cg χ (R' (yf h))) = (fun t => cg χ t.2) ∘ fun h => Q (yf h) := by
            funext h
            rw [hQ]
            rfl
          rw [e1]
          exact ((hcgm χ).comp measurable_snd).comp (comap_measurable _)
        exact h7.stronglyMeasurable.aestronglyMeasurable)
      (ae_of_all _ fun _ => hcg0 _ _) (ae_of_all _ fun _ => hcg1 _ _) h4
    have hmod : ∀ᵐ v ∂lam.prod ν, ‖Φ χ (Q v)‖ = cg χ (R' v) := by
      refine hprod lam _ (measurableSet_eq_fun ((hΦm χ).comp hQm).norm ((hcgm χ).comp hR'm)) ?_
      have h7 := prod_cond lam ν (R := R') hR'm (F := fun v => cis (v.2 χ)) hcm (fun _ => (norm_cis' _).le)
        (Φ := Φ χ) (hΦm χ) (hΦb χ) (by
          have h8 := hΦe χ
          rw [hQ] at h8
          exact h8)
      filter_upwards [hdisk, h7] with s hs hs7
      obtain ⟨Ω, _, P, x, Nd, _, hx, hmap, hcond, hf'⟩ := hs
      have hsm' : Measurable fun x' => R' (s, x') := hR'm.comp measurable_prodMk_left
      have hcm' : Measurable fun x' : Fld (rayDisc q ρ) => cis (x' χ) :=
        cont_cis.measurable.comp (N25_2.measurable_eval χ)
      have h9 := PrintedP5A4Help.condExp_comp (P := P) (x := x) hx (T := fun x' => R' (s, x')) hsm'
        (F := fun x' => cis (x' χ))
        (Integrable.of_bound hcm'.aestronglyMeasurable 1 (ae_of_all _ fun _ => (norm_cis' _).le))
      have e2 : MeasurableSpace.comap (fun ω => R' (s, x ω)) inferInstance =
          MeasurableSpace.comap (fun ω => Rr (s, x ω)) inferInstance := by
        rw [hR']
        exact comap_sub (fun ω => Rr (s, x ω)) (fun ω => hRc _)
      rw [hmap, e2] at h9
      have h10 : ∀ᵐ ω ∂P, Φ χ (s, R' (s, x ω)) = (ν[fun x' => cis (x' χ) |
          MeasurableSpace.comap (fun x' => R' (s, x')) inferInstance]) (x ω) :=
        ae_of_ae_map hx.aemeasurable (by rw [hmap]; exact hs7)
      have h11 : ∀ᵐ ω ∂P, ‖Φ χ (s, R' (s, x ω))‖ = cg χ (R' (s, x ω)) := by
        have hfacts : ∀ᵐ ω ∂P, (Rr (s, x ω)).2.trace (Rr (s, x ω)).1 =
            readTrace (Rr (s, x ω)).2 (Rr (s, x ω)).1 := by
          filter_upwards [hf'] with ω a5
          obtain ⟨-, e, heg', -, heq, -⟩ := a5
          rw [heq]
          show (e.absolute (N30_2Fin.stp o Wρ e)).trace (N30_2Fin.stp o Wρ e) =
            readTrace (e.absolute (N30_2Fin.stp o Wρ e)) (N30_2Fin.stp o Wρ e)
          rw [abs_trace, readTrace_eq heg' (agrees_abs _ _)]
        filter_upwards [h10, h9, hcond χ, hfacts] with ω a1 a2 a3 a4
        rw [a1, a2, a3, a4, norm_mul, norm_cis', one_mul, cg_zero, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), hcgd, hR']
      rw [← hmap]
      have hQs : Measurable fun x' => Q (s, x') := hQm.comp (measurable_const.prodMk measurable_id)
      have hRs : Measurable fun x' => R' (s, x') := hR'm.comp (measurable_const.prodMk measurable_id)
      refine (ae_map_iff (p := fun x' => ‖Φ χ (Q (s, x'))‖ = cg χ (R' (s, x'))) hx.aemeasurable
        (measurableSet_eq_fun ((hΦm χ).comp hQs).norm ((hcgm χ).comp hRs))).2 ?_
      filter_upwards [h11] with ω h12
      rw [hQ]
      exact h12
    filter_upwards [h6 (hmain _ hmod)] with h a1
    rw [a1, mul_comm]
  -- the mean is a function of the parts
  have hcg' : ∀ χ t, (cg χ t : ℂ) ≠ 0 := fun χ t => Complex.ofReal_ne_zero.2 (hcg0 χ t).ne'
  obtain ⟨Nh0, hNh0m, hNh0e⟩ := factor_of_cis (P := b.law) (y := fun h => Q (yf h)) (N := Nf) fun χ n => by
    refine ⟨fun t => Φ ((1 / ((n : ℝ) + 1)) • χ) t / (cg ((1 / ((n : ℝ) + 1)) • χ) t.2 : ℂ),
      (hΦm _).div (Complex.measurable_ofReal.comp ((hcgm _).comp measurable_snd)), ?_⟩
    filter_upwards [hmainN ((1 / ((n : ℝ) + 1)) • χ)] with h a1
    have e1 : (Q (yf h)).2 = R' (yf h) := by rw [hQ]
    rw [e1, eq_div_iff (hcg' _ _)]
    exact a1
  obtain ⟨Nh, hNh⟩ : ∃ Nh : (Fld (rayDisc q ρ) × ℝ) × Fld (rayDisc q ρ) → Fld (rayDisc q ρ),
      Nh = fun v => Nh0 (Q v) := ⟨_, rfl⟩
  have hNhm : Measurable Nh := by
    rw [hNh]
    exact hNh0m.comp hQm
  have hkey : ∀ (j : ℕ × ℕ) (n : ℕ), ∀ᵐ v ∂lam.prod ν,
      cis (Nh v ((1 / ((n : ℝ) + 1)) • distGen (rayDisc q ρ) j)) *
          (cg ((1 / ((n : ℝ) + 1)) • distGen (rayDisc q ρ) j) (R' v) : ℂ) =
        Φ ((1 / ((n : ℝ) + 1)) • distGen (rayDisc q ρ) j) (Q v) := by
    intro j n
    rw [← hlaw]
    refine (ae_map_iff hym.aemeasurable (measurableSet_eq_fun ?_ ((hΦm _).comp hQm))).2 ?_
    · exact (cont_cis.measurable.comp ((N25_2.measurable_eval _).comp hNhm)).mul
        (Complex.measurable_ofReal.comp ((hcgm _).comp hR'm))
    · filter_upwards [hmainN ((1 / ((n : ℝ) + 1)) • distGen (rayDisc q ρ) j), hNh0e] with h a1 a2
      have e : Nh (yf h) = Nf h := by
        rw [hNh]
        exact a2.symm
      rw [e]
      exact a1
  have hNd : ∀ᵐ s ∂lam, ∀ᵐ x ∂ν, ∀ (j : ℕ × ℕ) (n : ℕ),
      cis (Nh (s, x) ((1 / ((n : ℝ) + 1)) • distGen (rayDisc q ρ) j)) *
          (cg ((1 / ((n : ℝ) + 1)) • distGen (rayDisc q ρ) j) (R' (s, x)) : ℂ) =
        Φ ((1 / ((n : ℝ) + 1)) • distGen (rayDisc q ρ) j) (Q (s, x)) := by
    have h := ae_all_iff.2 fun j => ae_all_iff.2 fun n => hkey j n
    exact Measure.ae_ae_of_ae_prod h
  have hcondD : ∀ χ : Test (rayDisc q ρ), ∀ᵐ s ∂lam, (fun x => Φ χ (s, R' (s, x))) =ᵐ[ν]
      ν[fun x => cis (x χ) | MeasurableSpace.comap (fun x => R' (s, x)) inferInstance] := fun χ => by
    have hcm : Measurable fun v : (Fld (rayDisc q ρ) × ℝ) × Fld (rayDisc q ρ) => cis (v.2 χ) :=
      cont_cis.measurable.comp ((N25_2.measurable_eval χ).comp measurable_snd)
    exact prod_cond lam ν (R := R') hR'm (F := fun v => cis (v.2 χ)) hcm (fun _ => (norm_cis' _).le)
      (Φ := Φ χ) (hΦm χ) (hΦb χ) (by
        have h8 := hΦe χ
        rw [hQ] at h8
        exact h8)
  have hcondD' := ae_all_iff.2 fun j : ℕ × ℕ => ae_all_iff.2 fun n : ℕ =>
    hcondD ((1 / ((n : ℝ) + 1)) • distGen (rayDisc q ρ) j)
  -- the rays with banks, as a set of parts
  have hGood : ∀ᵐ h ∂b.law, ∃ e : PlaneRay, e.generated ∧ Continuous e.X ∧
      Agrees (Rr (yf h)).2 e (Rr (yf h)).1 ∧ e.hasBanks (sd p.q) (Rr (yf h)).1 := by
    filter_upwards [hlift, hrec, hban] with h ⟨g, hgd, _, hfit⟩ h2 h3
    obtain ⟨-, n, h4⟩ := h2 g hgd hfit
    have hg1 := (hgen g hgd).1
    have hg2 := N29_8.generated_addIndex hg1 n
    have hbk := h3 g hgd hfit
    have hopen : IsOpen ((ray F φ (sk w i) g).outside
        (seedStop q ρ (sk w i) o (ray F φ (sk w i) g))) := (isCompact_trace_gen hg1 _).isClosed.isOpen_compl
    refine ⟨(ray F φ (sk w i) g).addIndex n, hg2, (hgen g hgd).2, ?_, ?_⟩
    · rw [h4]
      exact agrees_abs _ _
    · rw [h4]
      show ((ray F φ (sk w i) g).addIndex n).hasBanks (sd p.q)
        (seedStop q ρ (sk w i) o ((ray F φ (sk w i) g).addIndex n))
      rw [hstop]
      exact N26_1Fin.hasBanks_addIndex (ray F φ (sk w i) g) n (sd p.q) hq0 hbk hopen
  obtain ⟨B, hBm, hBsub, hBae⟩ := PrintedP5A4Borel.exists_measurable_subset_image b.law hym
    (E := {h | ∃ e : PlaneRay, e.generated ∧ Continuous e.X ∧
      Agrees (Rr (yf h)).2 e (Rr (yf h)).1 ∧ e.hasBanks (sd p.q) (Rr (yf h)).1}) hGood
  rw [hlaw] at hBae
  have hch : ∀ v : ↥B, ∃ e : PlaneRay, e.generated ∧ Continuous e.X ∧
      Agrees (Rr v.1).2 e (Rr v.1).1 ∧ e.hasBanks (sd p.q) (Rr v.1).1 := fun v => by
    obtain ⟨h, hh, e⟩ := hBsub v.2
    rw [← e]
    exact hh
  choose eB heg heX heag heban using hch
  have hRBm : Measurable fun v : ↥B => Rr v.1 := hRm.comp measurable_subtype_coe
  obtain ⟨gm, hgmm, hgm⟩ := exists_ray_mean (sd p.q) hq0 (fun v : ↥B => (Rr v.1).2)
    (measurable_snd.comp hRBm) (fun v : ↥B => (Rr v.1).1) (measurable_fst.comp hRBm) eB heg heX heag heban
  obtain ⟨K, hK⟩ : ∃ K : ↥B → Set ℂ, K = fun (v : ↥B) =>
      (· + sk w i) '' readTrace (Rr v.1).2 (Rr v.1).1 := ⟨_, rfl⟩
  have hKe : ∀ v, K v = (· + sk w i) '' (eB v).trace (Rr v.1).1 := fun v => by
    rw [hK]
    exact congrArg _ (readTrace_eq (heg v) (heag v))
  have hKcl : ∀ v, IsClosed (K v) := fun v => by
    rw [hK]
    exact (Homeomorph.addRight (sk w i)).isClosedMap _ (isClosed_readTrace _ _)
  have hKp : ∀ v, IsPreconnected (K v) := fun v => by
    rw [hKe]
    exact (preconn_trace (heg v) _).image _ (continuous_add_const _).continuousOn
  have hKm : ∀ (a : ℂ) (t : ℝ), MeasurableSet {v | Disjoint (closedBall a t) (K v)} := fun a t => by
    have e1 : {v | Disjoint (closedBall a t) (K v)} =
        {v : ↥B | Disjoint (closedBall (a - sk w i) t) (readTrace (Rr v.1).2 (Rr v.1).1)} := by
      ext v
      rw [hK]
      exact disj_move _ _ _ _
    rw [e1]
    exact measurableSet_disjoint_readTrace (a := fun v : ↥B => (Rr v.1).2) (measurable_snd.comp hRBm)
      (measurable_fst.comp hRBm) _ _
  choose Fc hFm hFc using fun k c : ℕ =>
    N30_2Fin.exists_cell_map hKcl hKp hKm (InteractingSLE.ratDiscCenter k) (InteractingSLE.ratDiscRadius k)
      (InteractingSLE.ratDiscCenter c)
  obtain ⟨Gc, hGc⟩ : ∃ Gc : ↥B → ℕ → ℕ → ℂ → ℂ, Gc = fun (v : ↥B) (k c : ℕ) => Fc k c v := ⟨_, rfl⟩
  have hGcm : ∀ k c, ∀ z ∈ ball (0 : ℂ) 1, Measurable fun v => Gc v k c z := fun k c z hz => by
    rw [hGc]
    exact hFm k c z hz
  have hGcc : ∀ v, N30_2Fin.CellMaps (K v) (Gc v) := fun v k c h1 h2 => by
    rw [hGc]
    exact (hFc k c v ⟨h1, h2⟩).1
  -- the function which has to vanish at the banks
  have hinsm : Measurable ((points (rayDisc q ρ)).piecewise ins 0) :=
    (cont_harm hins).measurable_piecewise continuousOn_const (rayDisc q ρ).isOpen.measurableSet
  obtain ⟨gl, hgl⟩ : ∃ gl : ℤ → ↥B → ℂ → ℝ, gl = fun (l : ℤ) (v : ↥B) (x : ℂ) =>
      N27_3.pointRead (v.1.1.1 + Nh v.1) x + (points (rayDisc q ρ)).piecewise ins 0 x -
        (gm (v, x - sk w i) - (φ * (sd p.q).σ - l * (sd p.q).r)) := ⟨_, rfl⟩
  have hglm : ∀ l, Measurable fun t : ↥B × ℂ => gl l t.1 t.2 := fun l => by
    have h1 : Measurable fun t : ↥B × ℂ => t.1.1.1.1 + Nh t.1.1 :=
      meas_add (measurable_fst.comp (measurable_fst.comp (measurable_subtype_coe.comp measurable_fst)))
        (hNhm.comp (measurable_subtype_coe.comp measurable_fst))
    have h2 := N27_3.measurable_pointRead h1 (measurable_snd : Measurable fun t : ↥B × ℂ => t.2)
    rw [hgl]
    exact (h2.add (hinsm.comp measurable_snd)).sub
      ((hgmm.comp (measurable_fst.prodMk (measurable_snd.sub_const _))).sub_const _)
  choose S hSm hSi using fun l => measurableSet_bankOdd (rayDisc q ρ).isOpen hKcl hKm (Gs := Gc) hGcm hGcc
    (g := gl l) (hglm l)
  have hgh : ∀ (v : ↥B) (l : ℤ) (m : ℂ → ℝ), Harmonic (points (rayDisc q ρ) \ K v) m →
      (∀ x ∈ points (rayDisc q ρ) \ K v, N27_3.pointRead (v.1.1.1 + Nh v.1) x = m x) →
      (∀ x ∈ points (rayDisc q ρ) \ K v, gl l v x = m x + ins x -
        ((eB v).mean (sd p.q) (Rr v.1).1 (x - sk w i) - (φ * (sd p.q).σ - l * (sd p.q).r))) ∧
      Harmonic (points (rayDisc q ρ) \ K v) (gl l v) := by
    intro v l m hm hmp
    have hAo : IsOpen (points (rayDisc q ρ) \ K v) := (rayDisc q ρ).isOpen.sdiff (hKcl v)
    have hout : ∀ x ∈ points (rayDisc q ρ) \ K v, x - sk w i ∈ (eB v).outside (Rr v.1).1 := by
      intro x hx hc
      refine hx.2 ?_
      rw [hKe]
      exact ⟨_, hc, sub_add_cancel _ _⟩
    have he : ∀ x ∈ points (rayDisc q ρ) \ K v, gl l v x = m x + ins x -
        ((eB v).mean (sd p.q) (Rr v.1).1 (x - sk w i) - (φ * (sd p.q).σ - l * (sd p.q).r)) := by
      intro x hx
      rw [hgl]
      dsimp only
      rw [hmp x hx, hgm v _ (hout x hx), piecewise_eq_of_mem _ _ _ hx.1]
    refine ⟨he, fun x hx => ?_⟩
    have hev : gl l v =ᶠ[𝓝 x] fun x => m x + ins x -
        ((eB v).mean (sd p.q) (Rr v.1).1 (x - sk w i) - (φ * (sd p.q).σ - l * (sd p.q).r)) :=
      eventually_of_mem (hAo.mem_nhds hx) he
    refine (InnerProductSpace.harmonicAt_congr_nhds hev).2 ?_
    have h1 := N4_1.harmonicAt_comp (f := fun x => x - sk w i) (z := x)
      ((heban v).1 _ (hout x hx)) (analyticAt_id.sub analyticAt_const)
    exact ((hm x hx).add (hins x hx.1)).sub (h1.sub (InnerProductSpace.harmonicAt_const _))
  obtain ⟨Sf, hSf⟩ : ∃ Sf : Set ((Fld (rayDisc q ρ) × ℝ) × Fld (rayDisc q ρ)),
      Sf = ⋃ l : ℤ, Subtype.val '' (S l ∩ {v : ↥B | ⌊(v.1.1.2 + κ) / (sd p.q).r⌋ = l}) := ⟨_, rfl⟩
  have hSfm : MeasurableSet Sf := by
    rw [hSf]
    refine MeasurableSet.iUnion fun l => MeasurableSet.subtype_image hBm ((hSm l).inter ?_)
    exact measurableSet_eq_fun (Int.measurable_floor.comp (((measurable_snd.comp (measurable_fst.comp
      measurable_subtype_coe)).add_const κ).div_const _)) measurable_const
  -- on the disk the function vanishes at the banks
  have hSfull : ∀ᵐ v ∂lam.prod ν, v ∈ Sf := by
    refine hprod lam _ hSfm ?_
    filter_upwards [hdisk, hNd, hcondD', Measure.ae_ae_of_ae_prod hBae] with s hs hsN hsc hsB
    obtain ⟨Ω, _, P, x, Nd, _, hx, hmap, hcond, hfacts⟩ := hs
    rw [← hmap]
    refine (ae_map_iff hx.aemeasurable (measurable_prodMk_left hSfm)).2 ?_
    have hNeq : ∀ᵐ ω ∂P, ∀ (j : ℕ × ℕ) (n : ℕ),
        cis (Nh (s, x ω) ((1 / ((n : ℝ) + 1)) • distGen (rayDisc q ρ) j)) =
          cis (Nd ω ((1 / ((n : ℝ) + 1)) • distGen (rayDisc q ρ) j)) := by
      refine ae_all_iff.2 fun j => ae_all_iff.2 fun n => ?_
      obtain ⟨χ, hχ⟩ : ∃ χ : Test (rayDisc q ρ), χ = (1 / ((n : ℝ) + 1)) • distGen (rayDisc q ρ) j := ⟨_, rfl⟩
      rw [← hχ]
      have hsm' : Measurable fun x' => R' (s, x') := hR'm.comp measurable_prodMk_left
      have hcm' : Measurable fun x' : Fld (rayDisc q ρ) => cis (x' χ) :=
        cont_cis.measurable.comp (N25_2.measurable_eval χ)
      have h9 := PrintedP5A4Help.condExp_comp (P := P) (x := x) hx (T := fun x' => R' (s, x')) hsm'
        (F := fun x' => cis (x' χ))
        (Integrable.of_bound hcm'.aestronglyMeasurable 1 (ae_of_all _ fun _ => (norm_cis' _).le))
      have e2 : MeasurableSpace.comap (fun ω => R' (s, x ω)) inferInstance =
          MeasurableSpace.comap (fun ω => Rr (s, x ω)) inferInstance := by
        rw [hR']
        exact comap_sub (fun ω => Rr (s, x ω)) (fun ω => hRc _)
      rw [hmap, e2] at h9
      have h10 : ∀ᵐ ω ∂P, Φ χ (s, R' (s, x ω)) = (ν[fun x' => cis (x' χ) |
          MeasurableSpace.comap (fun x' => R' (s, x')) inferInstance]) (x ω) :=
        ae_of_ae_map (p := fun x' => Φ χ (s, R' (s, x')) = (ν[fun x'' => cis (x'' χ) |
            MeasurableSpace.comap (fun x'' => R' (s, x'')) inferInstance]) x')
          hx.aemeasurable (by rw [hmap, hχ]; exact hsc j n)
      have h12 : ∀ᵐ ω ∂P, cis (Nh (s, x ω) χ) * (cg χ (R' (s, x ω)) : ℂ) = Φ χ (Q (s, x ω)) := by
        refine ae_of_ae_map (p := fun x' => cis (Nh (s, x') χ) * (cg χ (R' (s, x')) : ℂ) = Φ χ (Q (s, x')))
          hx.aemeasurable ?_
        rw [hmap, hχ]
        exact hsN.mono fun _ h => h j n
      filter_upwards [h10, h9, hcond χ, h12, hfacts] with ω a1 a2 a3 a4 a5
      obtain ⟨-, e, heg', -, heq, -⟩ := a5
      have htr : (Rr (s, x ω)).2.trace (Rr (s, x ω)).1 = readTrace (Rr (s, x ω)).2 (Rr (s, x ω)).1 := by
        rw [heq]
        show (e.absolute (N30_2Fin.stp o Wρ e)).trace (N30_2Fin.stp o Wρ e) =
          readTrace (e.absolute (N30_2Fin.stp o Wρ e)) (N30_2Fin.stp o Wρ e)
        rw [abs_trace, readTrace_eq heg' (agrees_abs _ _)]
      have e3 : (cg χ (R' (s, x ω)) : ℂ) = charGaussian 0 (greenCov (points (rayDisc q ρ) \ (· + sk w i) ''
          (Rr (s, x ω)).2.trace (Rr (s, x ω)).1) χ χ) := by
        rw [htr, cg_zero, hcgd, hR']
      have e4 : (Q (s, x ω)) = (s, R' (s, x ω)) := by rw [hQ]
      rw [e4, a1, a2, a3, ← e3] at a4
      exact mul_right_cancel₀ (hcg' _ _) a4
    have hBω : ∀ᵐ ω ∂P, (s, x ω) ∈ B :=
      ae_of_ae_map (p := fun x' => (s, x') ∈ B) hx.aemeasurable (by rw [hmap]; exact hsB)
    filter_upwards [hNeq, hBω, hfacts] with ω a1 a2 a3
    obtain ⟨-, e, heg', -, heq, hdist, hown⟩ := a3
    have hNN : Nh (s, x ω) = Nd ω := PrintedP5A4Borel.fld_eq_of_cis a1
    obtain ⟨v, hv⟩ : ∃ v : ↥B, v = ⟨(s, x ω), a2⟩ := ⟨_, rfl⟩
    have hv1 : v.1 = (s, x ω) := by rw [hv]
    have hRv1 : (Rr v.1).1 = N30_2Fin.stp o Wρ e := by rw [hv1, heq]; rfl
    have hRv2 : (Rr v.1).2 = e.absolute (N30_2Fin.stp o Wρ e) := by rw [hv1, heq]; rfl
    have hKv : K v = (· + sk w i) '' e.trace (N30_2Fin.stp o Wρ e) := by
      rw [hK]
      dsimp only
      rw [hRv1, hRv2, readTrace_eq heg' (agrees_abs _ _)]
    have hag := heag v
    rw [hRv1, hRv2] at hag
    have hSP : N22_1Fin.SamePast (eB v) e (N30_2Fin.stp o Wρ e) :=
      ⟨fun t ht => (hag.U ht).symm.trans ((agrees_abs e _).U ht),
        fun t ht => (hag.X ht).symm.trans ((agrees_abs e _).X ht),
        fun t ht => (hag.eta ht).symm.trans ((agrees_abs e _).eta ht)⟩
    obtain ⟨hd, hhd, hrep⟩ := hdist
    rw [← hKv] at hhd hrep
    have hhd' : Harmonic (points (rayDisc q ρ) \ K v) hd := hhd
    have hAo : IsOpen (points (rayDisc q ρ) \ K v) := (rayDisc q ρ).isOpen.sdiff (hKcl v)
    have hrep1 : Represents (s.1 + Nd ω) (points (rayDisc q ρ) \ K v) (fun z => hd z - ins z) :=
      rep_reg hinsD ((cont_harm hins).mono sdiff_subset) (cont_harm hhd') (by rwa [add_right_comm] at hrep)
    have hm1' : Harmonic (points (rayDisc q ρ) \ K v) (fun z => hd z - ins z) :=
      hhd'.sub fun x hx => hins x hx.1
    have hmp : ∀ x' ∈ points (rayDisc q ρ) \ K v, N27_3.pointRead (v.1.1.1 + Nh v.1) x' = hd x' - ins x' := by
      intro x' hx'
      have e1 : v.1.1.1 + Nh v.1 = s.1 + Nd ω := by rw [hv1, hNN]
      rw [e1]
      exact N27_3.pointRead_eq hAo sdiff_subset hm1' hrep1 hx'
    obtain ⟨l, hl⟩ : ∃ l : ℤ, l = ⌊(s.2 + κ) / (sd p.q).r⌋ := ⟨_, rfl⟩
    obtain ⟨hgl1, hgl2⟩ := hgh v l _ hm1' hmp
    have hodd : BankOdd (points (rayDisc q ρ)) (K v) (Gc v) (gl l v) := by
      refine bankOdd_of_appr (rayDisc q ρ).isOpen (hKcl v) (hGcc v) hgl2 fun f R hf y hy => ?_
      have hf' : Appr (points (rayDisc q ρ)) ((· + sk w i) '' e.trace (N30_2Fin.stp o Wρ e)) f R := by
        rwa [hKv] at hf
      refine (hown.2 f R hf' y hy).congr' (eventually_of_mem (N30_2Fin.halfDisk_mem_nhdsWithin hy) fun z hz' => ?_)
      have hx := hf.maps hz'
      have h1 : hvalue (s.1 + regular (rayDisc q ρ) ins + Nd ω) (f z) = hd (f z) :=
        N26_2.hvalue_eq hAo sdiff_subset hhd' hrep hx
      have h2 : (eB v).mean (sd p.q) (Rr v.1).1 (f z - sk w i) =
          e.mean (sd p.q) (N30_2Fin.stp o Wρ e) (f z - sk w i) := by
        rw [hRv1]
        refine hSP.mean (heg v 0).1 le_rfl (sd p.q) fun h0 => hx.2 ?_
        rw [hKv]
        refine ⟨0, mem_insert _ _, ?_⟩
        show (0 : ℂ) + sk w i = f z
        rw [zero_add]
        exact (sub_eq_zero.1 h0).symm
      show hvalue _ (f z) - _ = gl l v (f z)
      rw [h1, hgl1 _ hx, h2, hl]
      push_cast
      ring
    have hmem : v ∈ S l := (hSi l v hgl2).2 hodd
    rw [hSf]
    refine mem_iUnion.2 ⟨l, v, ⟨hmem, ?_⟩, hv1⟩
    show ⌊(v.1.1.2 + κ) / (sd p.q).r⌋ = l
    rw [hv1, hl]
  -- the conclusion
  refine ⟨G, _, M', hle, hS', fun f => ?_, ?_⟩
  · have h3 : (Z f).1 = C f := by rw [hZ]
    have h := sub_win b.U (rayDisc q ρ) (C f).finiteTrace
    rw [h3]
    exact h
  filter_upwards [hwall, hrec, hpin, hz2, hKmain, hmain _ hSfull, hNh0e, hNe, hMDe, hM''e,
    hS'.2.2.2.1, hban] with h hw hrc ⟨kD, hkD⟩ hz3 hKm' hsf hNf hNf2 hMD1 hM1 hharm hbk
  have h3 : (Z h).1 = C h := by rw [hZ]
  have hAeq : points (win (points b.U \ (points b.U \ (points (rayDisc q ρ) \ (Z h).1.finiteTrace))) ⊓
      rayDisc q ρ) = points (rayDisc q ρ) \ (C h).finiteTrace := by
    rw [h3, win_eq b.U (rayDisc q ρ) hw.1.isClosed hDU']
  refine ⟨by rw [hAeq], fun g hgd hgr hfit => ?_⟩
  obtain ⟨hCt, n, hRr⟩ := hrc g hgd hfit
  have hg1 := (hgen g hgd).1
  rw [hSf] at hsf
  obtain ⟨l, v, ⟨hvS, hvl⟩, hv1⟩ := mem_iUnion.1 hsf
  intro e T
  refine ⟨n + l - kD, fun f R hfc hbank hT y hy => ?_⟩
  have hKv : K v = (C h).finiteTrace := by
    rw [hK]
    dsimp only
    rw [hv1, ← hKm']
  have hRv1 : (Rr v.1).1 = T := by
    rw [hv1, hRr]
    exact hstop e n
  have hRv2 : (Rr v.1).2 = (e.addIndex n).absolute T := by
    rw [hv1, hRr]
    rfl
  have hag := heag v
  rw [hRv1, hRv2] at hag
  have hSP : N22_1Fin.SamePast (eB v) (e.addIndex n) T :=
    ⟨fun t ht => (hag.U ht).symm.trans ((agrees_abs _ _).U ht),
      fun t ht => (hag.X ht).symm.trans ((agrees_abs _ _).X ht),
      fun t ht => (hag.eta ht).symm.trans ((agrees_abs _ _).eta ht)⟩
  have hAo : IsOpen (points (rayDisc q ρ) \ K v) := (rayDisc q ρ).isOpen.sdiff (hKcl v)
  have hE : points (win (points b.U \ (points b.U \ (points (rayDisc q ρ) \ (Z h).1.finiteTrace))) ⊓
      rayDisc q ρ) = points (rayDisc q ρ) \ K v := by rw [hAeq, hKv]
  have hTK : MapsTo f (halfDisk R) (points (rayDisc q ρ) \ K v) := by
    rw [← hE]
    exact hT
  have hharmK : HarmonicDist (M' h) (points (rayDisc q ρ) \ K v) := by
    rw [← hE]
    exact hharm
  obtain ⟨mh, hmh, hrep⟩ := hharmK
  have hmh' : Harmonic (points (rayDisc q ρ) \ K v) mh := hmh
  have hrep2 : Represents (restrictField (rayDisc q ρ) (shift (M'' h) ((kD : ℝ) * (sd p.q).r)))
      (points (rayDisc q ρ) \ K v) (fun z => mh z + (kD : ℝ) * (sd p.q).r) :=
    rep_move hDU sdiff_subset (cont_harm hmh') (hM1 ▸ hrep) _
  have hm2 : Harmonic (points (rayDisc q ρ) \ K v) (fun z => mh z + (kD : ℝ) * (sd p.q).r) :=
    hmh'.add (InnerProductSpace.harmonicOnNhd_const _)
  have hsum : v.1.1.1 + Nh v.1 =
      restrictField (rayDisc q ρ) (shift (M'' h) ((kD : ℝ) * (sd p.q).r)) := by
    have hN1 : Nh v.1 = Nf h := by rw [hv1, hNh, hNf]
    have hy1 : v.1.1.1 = restrictField (rayDisc q ρ) (sD h) := by rw [hv1, hyf]
    rw [hN1, hy1]
    refine DFunLike.ext _ _ fun χ => ?_
    show restrictField (rayDisc q ρ) (sD h) χ + Nf h χ = _
    rw [hNf2 χ]
    show _ + (restrictField (cl q ρ N).win (M'' h) (asTest (cl q ρ N).win χ) -
      restrictField (cl q ρ N).win (MD' h) (asTest (cl q ρ N).win χ)) = _
    simp only [N2_3R.restrictField_apply hDU, N2_3R.restrictField_apply hWU, asTest_asTest hDW hWU,
      N25_2Pin.shift_apply, hkD]
    ring
  have hmp : ∀ x' ∈ points (rayDisc q ρ) \ K v,
      N27_3.pointRead (v.1.1.1 + Nh v.1) x' = mh x' + (kD : ℝ) * (sd p.q).r := fun x' hx' => by
    rw [hsum]
    exact N27_3.pointRead_eq hAo sdiff_subset hm2 hrep2 hx'
  obtain ⟨hgl1, hgl2⟩ := hgh v l _ hm2 hmp
  have hodd := (hSi l v hgl2).1 hvS
  have hKO : K v ⊆ points (rayDisc q ρ) := by
    rw [hKv, hDp]
    exact hw.2.trans (closedBall_subset_ball (by linarith))
  have hlim := tendsto_of_bankOdd (B := points (rayDisc q ρ) \ K v) (rayDisc q ρ).isOpen hKO (hGcc v) hodd hfc
    (fun y hy => by rw [hKv]; exact hbank y hy) hTK disjoint_sdiff_left hy
  refine hlim.congr' (eventually_of_mem (N30_2Fin.halfDisk_mem_nhdsWithin hy) fun z hz' => ?_)
  have hx := hTK hz'
  have h1 : hvalue (M' h) (f z) = mh (f z) :=
    N26_2.hvalue_eq hAo (sdiff_subset.trans hDU') hmh' hrep hx
  have hout : f z - sk w i ∈ e.outside T := fun hc => hx.2 (by
    rw [hKv, hCt]
    exact ⟨_, hc, sub_add_cancel _ _⟩)
  have h2 : (eB v).mean (sd p.q) (Rr v.1).1 (f z - sk w i) =
      e.mean (sd p.q) T (f z - sk w i) + n * (sd p.q).r := by
    rw [hRv1, hSP.mean (heg v 0).1 le_rfl (sd p.q) fun h0 => hout (by rw [h0]; exact mem_insert _ _)]
    exact N26_1Fin.mean_addIndex e n (sd p.q) hq0 (hbk g hgd hfit) hout
  show gl l v (f z) = _
  dsimp only
  rw [hgl1 _ hx, h2, h1, ← hins0]
  push_cast
  ring

end IGBlueprint.PrintedP5.PrintedP5A4Beside
