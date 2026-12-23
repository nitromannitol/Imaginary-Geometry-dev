import IGBlueprint.Lib.N79_1TrwPul
import IGBlueprint.Lib.N79_1FedRepDsk
import IGBlueprint.Lib.N79_1FedSndPts

/-!
# Second line of node 79.1: `TransportStep` for either line

`transportS`: `N79_1Fed.transportStep` for the rays of the angle `pathAngle p j`. Same proof; both rays read their field with the constant
`pathAngle p j * χ`, which is put into the harmonic function `B` of the disk field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric InteractingSLE.GFF
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Trw

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedSnd

/-- `TransportStep` for the line `j`. -/
def TransportAt (j : Bool) : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x' ∈ Ioo 0 I.modulus,
    ∀ (c z c' : ℂ) (δ η ε δ' η' ε' : ℚ) (β : ℝ), δ < η → η < ε → (ε : ℝ) < π → z ∈ Metric.ball c δ →
    Metric.closedBall c ε ⊆ {u : ℂ | u.re ∈ Ioo 0 x'} → δ' < η' → η' < ε' → stubMap I z ∈ Metric.ball c' δ' →
    Metric.ball c' ε' ⊆ stubMap I '' Metric.ball c δ →
    (∀ u ∈ Metric.ball c ε, refArg I u = β + Complex.arg (stubMap I u * Complex.exp (-(β : ℂ) * Complex.I))) →
    ∀ᵐ φ ∂refLaw p I, ∀ h : Fld I.window, restrictField (collar I x') h = toCollar p I x' φ →
      ∃ R : ℝ → ℂ, ContinuousOn R unitInterval ∧ MapsTo R unitInterval (Metric.closedBall c ε) ∧
        I.localRay p j (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) z h =
          (Curve.ofFun fun u => pt (R u)) ∧
        ∃ σ ∈ Ioc (0 : ℝ) 1, diskRayAt j p ((refWord p I).strength p.q) β (win (Metric.ball c' δ'))
          (win (Metric.ball c' η')) (win (Metric.ball c' ε')) (stubMap I z) φ =
          Curve.ofFun fun u => pt (stubMap I (R (σ * u)))

/-- **The rays move with the chart**, without open inputs. -/
theorem transportS (j : Bool) : TransportAt j := by
  intro p I hp hI hs ht x' hx c z c' δ η ε δ' η' ε' β h1 h2 h3 hz hU h1' h2' hz' hU' hβ
  have hk : flowing p.q := hp.1
  have hPG := (IGBlueprint.n28_3 p.q 0 0 hk (N79_1.flow_zero hk)).2.2.1
  have h1r : (δ : ℝ) < η := by exact_mod_cast h1
  have h2r : (η : ℝ) < ε := by exact_mod_cast h2
  have h1r' : (δ' : ℝ) < η' := by exact_mod_cast h1'
  have h2r' : (η' : ℝ) < ε' := by exact_mod_cast h2'
  set G : ℂ → ℂ := stubMap I with hGd
  set w0 : ℂ := G z with hw0
  set s : ℝ := (refWord p I).strength p.q with hsd
  have hδ0 : (0 : ℝ) < δ := Metric.pos_of_mem_ball hz
  have hδ'0 : (0 : ℝ) < δ' := Metric.pos_of_mem_ball hz'
  -- the discs about the centres of the two charts
  have h0d : (0 : ℂ) ∈ ball (c - z) (δ : ℝ) := by
    rw [mem_ball, dist_eq_norm, zero_sub, neg_sub, ← dist_eq_norm]
    exact mem_ball.1 hz
  have h0d' : (0 : ℂ) ∈ ball (c' - w0) (δ' : ℝ) := by
    rw [mem_ball, dist_eq_norm, zero_sub, neg_sub, ← dist_eq_norm]
    exact mem_ball.1 hz'
  have hadd : ∀ (a b u : ℂ) (r : ℝ), u ∈ ball (a - b) r ↔ u + b ∈ ball a r := by
    intro a b u r
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, sub_sub_eq_add_sub]
  have hBU : ∀ u ∈ closedBall c (ε : ℝ), u ∈ strip I.modulus := fun u hu =>
    ⟨(hU hu).1, (hU hu).2.trans hx.2⟩
  have hBS : ball c (ε : ℝ) ⊆ strip I.modulus := fun u hu => hBU u (ball_subset_closedBall hu)
  have hBx : ∀ u ∈ ball c (ε : ℝ), u.re ∈ Ioo 0 x' := fun u hu => hU (ball_subset_closedBall hu)
  obtain ⟨hGd', hG1, -, hGinj, -⟩ := ref_read I hI ht
  obtain ⟨hLd, hLpt, hLinj⟩ := cut_chart I hI ht
  set L : ℂ → ℂ := fun w => value (I.logPoint w) with hL
  -- two points of the small disc do not differ by a period
  have hper : ∀ a ∈ ball c (ε : ℝ), ∀ b ∈ ball c (ε : ℝ), ∀ j : ℤ,
      b = a + (j * (2 * π) : ℝ) * Complex.I → a = b := by
    intro a ha b hb j hj
    have h4 : ‖b - a‖ < 2 * π := by
      have := dist_triangle_right b a c
      rw [dist_eq_norm] at this
      rw [mem_ball] at ha hb
      linarith
    have h5 : ‖b - a‖ = |(j : ℝ)| * (2 * π) := by
      rw [hj, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos Real.two_pi_pos]
    have h6 : |(j : ℝ)| < 1 := by
      rw [h5] at h4
      exact (mul_lt_iff_lt_one_left Real.two_pi_pos).1 h4
    have h7 : j = 0 := by
      have : |j| < 1 := by exact_mod_cast h6
      exact Int.abs_lt_one_iff.1 this
    rw [hj, h7]; simp
  have hGiB : InjOn G (ball c ε) := fun a ha b hb e => by
    obtain ⟨j, hj⟩ := hGinj a (hBS ha) b (hBS hb) e
    exact hper a ha b hb j hj
  have hLiB : InjOn L (ball c ε) := fun a ha b hb e => by
    obtain ⟨j, hj⟩ := hLinj a (hBS ha) b (hBS hb) e
    exact hper a ha b hb j hj
  -- the chart in the coordinates centred at `z` and at `w0`
  set g : ℂ → ℂ := fun u => G (u + z) - w0 with hg
  have hmapz : ∀ r : ℝ, r ≤ ε → MapsTo (fun u => u + z) (ball (c - z) r) (ball c ε) := fun r hr u hu =>
    ball_subset_ball hr ((hadd c z u r).1 hu)
  have hgd : DifferentiableOn ℂ g (ball (c - z) ε) :=
    ((hGd'.mono hBS).comp (differentiableOn_id.add_const z) (hmapz ε le_rfl)).sub_const w0
  have hgi : InjOn g (ball (c - z) ε) := fun a ha b hb e =>
    add_right_cancel (hGiB (hmapz ε le_rfl ha) (hmapz ε le_rfl hb) (sub_left_injective e))
  have hg0 : g 0 = 0 := by simp [g, hw0]
  have hsmall : ∀ r : ℝ, r ≤ ε → ball (c - z) r ⊆ ball (c - z) (ε : ℝ) := fun r hr => ball_subset_ball hr
  have hop : ∀ r : ℝ, r ≤ ε → IsOpen (g '' ball (c - z) r) := fun r hr =>
    isOpen_image_univalent isOpen_ball hgd hgi isOpen_ball (hsmall r hr)
  have hpts : ∀ r : ℝ, r ≤ ε → points (win (g '' ball (c - z) r)) = g '' ball (c - z) r := fun r hr =>
    (hop r hr).interior_eq
  have hg1 : ∀ u ∈ ball (c - z) (ε : ℝ), ‖g u + w0‖ < 1 := fun u hu => by
    simp only [g, sub_add_cancel]
    exact hG1 _ (hBS (hmapz ε le_rfl hu))
  have hw01 : ‖w0‖ < 1 := by
    have h := hg1 0 (hsmall δ (h1r.trans h2r).le h0d)
    rwa [hg0, zero_add] at h
  have hZB : ∀ V : Window, points V ⊆ g '' ball (c - z) (ε : ℝ) → ZBAdmissible V := by
    intro V hV
    refine IGBlueprint.Lib.N22_1.zbAdmissible_of_disjoint_ball (c := 5) one_pos (disjoint_left.2 fun y hy h5 => ?_)
    obtain ⟨u, hu, rfl⟩ := hV hy
    have h6 := hg1 u hu
    have h7 : ‖g u‖ < 2 := by
      have := norm_sub_le (g u + w0) w0
      rw [add_sub_cancel_right] at this
      linarith
    rw [mem_ball, dist_eq_norm] at h5
    have h8 := norm_sub_norm_le (5 : ℂ) (g u)
    rw [norm_sub_rev (5 : ℂ)] at h8
    have h9 : ‖(5 : ℂ)‖ = 5 := by norm_num
    linarith
  have hdisc : ∀ r : ℝ, r ≤ ε → ball (c' - w0) (ε' : ℝ) ⊆ g '' ball (c - z) (δ : ℝ) := by
    intro _ _ y hy
    obtain ⟨t, htm, hte⟩ := hU' ((hadd c' w0 y _).1 hy)
    refine ⟨t - z, (hadd c z _ _).2 (by rwa [sub_add_cancel]), ?_⟩
    simp only [g, sub_add_cancel, hte, add_sub_cancel_right]
  have hdiscδ := hdisc ε le_rfl
  have hdiscη : ball (c' - w0) (ε' : ℝ) ⊆ g '' ball (c - z) (η : ℝ) :=
    hdiscδ.trans (image_mono (ball_subset_ball h1r.le))
  have hdiscε : ball (c' - w0) (ε' : ℝ) ⊆ g '' ball (c - z) (ε : ℝ) :=
    hdiscδ.trans (image_mono (ball_subset_ball (h1r.trans h2r).le))
  set f : ℂ → ℂ := Function.invFunOn g (ball (c - z) ε) with hf
  have hfg : ∀ u ∈ ball (c - z) (ε : ℝ), f (g u) = u := fun u hu => hgi.leftInvOn_invFunOn hu
  -- the windows
  set DW : Window := win (g '' ball (c - z) (ε : ℝ)) with hDd
  have hpD : points DW = g '' ball (c - z) ε := hpts ε le_rfl
  have hpV : points (around (win (ball c δ)) z) = ball (c - z) δ := by rw [around_disc, points_disc]
  have hpO : points (around (win (ball c η)) z) = ball (c - z) η := by rw [around_disc, points_disc]
  have hpU : points (around (win (ball c ε)) z) = ball (c - z) ε := by rw [around_disc, points_disc]
  have hpV' : points (around (win (ball c' δ')) w0) = ball (c' - w0) δ' := by rw [around_disc, points_disc]
  have hpO' : points (around (win (ball c' η')) w0) = ball (c' - w0) η' := by rw [around_disc, points_disc]
  have hfD : MapsTo f (points DW) (points (around (win (ball c ε)) z)) := by
    rw [hpD, hpU]
    rintro _ ⟨u, hu, rfl⟩
    rw [hfg u hu]; exact hu
  have hfdiff : DifferentiableOn ℂ f (points DW) := by
    rw [hpD]; exact differentiableOn_inverse isOpen_ball hgd hgi
  have hgdU : DifferentiableOn ℂ g (points (around (win (ball c ε)) z)) := by rw [hpU]; exact hgd
  have h0U : (0 : ℂ) ∈ ball (c - z) (ε : ℝ) := hsmall δ (h1r.trans h2r).le h0d
  have hf0 : f 0 = 0 := by
    have := hfg 0 h0U
    rwa [hg0] at this
  have hbij : BijOn f (points DW) (points (around (win (ball c ε)) z)) := by
    refine ⟨hfD, fun a ha b hb e => ?_, fun u hu => ?_⟩
    · rw [hpD] at ha hb
      rw [← Function.invFunOn_eq ha, ← Function.invFunOn_eq hb]
      exact congrArg g e
    · rw [hpU] at hu
      exact ⟨g u, hpD ▸ mem_image_of_mem g hu, hfg u hu⟩
  have hinv : InvOn g f (points DW) (points (around (win (ball c ε)) z)) := by
    refine ⟨fun y hy => ?_, fun u hu => ?_⟩
    · rw [hpD] at hy; exact Function.invFunOn_eq hy
    · rw [hpU] at hu; exact hfg u hu
  -- the arguments
  obtain ⟨α, -, -, -, -, -, -, ⟨-, -, hah, -, -⟩, hbl, hbh, -, -⟩ := ref_data hI ht
  set a : ℂ → ℝ := fun u => refTurn I (u + z) with haa
  have hLift : Lift (points (around (win (ball c ε)) z)) g a := by
    rw [hpU]
    refine ⟨hbl.1.comp (continuous_add_const z).continuousOn fun u hu => hBS (hmapz ε le_rfl hu), fun u hu => ?_⟩
    have e : deriv g u = deriv G (u + z) := by
      simp only [g, deriv_sub_const]
      exact deriv_comp_add_const G z u
    rw [e]
    exact hbl.2 _ (hBS (hmapz ε le_rfl hu))
  have hDp : properData DW (fun w => chi p.q * a (f w)) := by
    refine ⟨⟨⟨0, ?_⟩, hZB DW hpD.le⟩, ?_, ?_, ?_,
      IGBlueprint.Lib.N79_1.harmonic_chart_mean p.q hfdiff hfD hgdU hLift⟩
    · exact hpD ▸ ⟨0, h0U, hg0⟩
    · rw [hpD]
      exact ((convex_ball _ _).isConnected ⟨0, h0U⟩).image g hgd.continuousOn
    · exact hpD ▸ ⟨0, h0U, hg0⟩
    · intro htop
      have h10 : (10 : ℂ) ∈ points DW := by rw [htop]; trivial
      rw [hpD] at h10
      obtain ⟨u, hu, e⟩ := h10
      have h6 := hg1 u hu
      rw [e] at h6
      have h8 := norm_sub_le ((10 : ℂ) + w0) w0
      rw [add_sub_cancel_right] at h8
      have h9 : ‖(10 : ℂ)‖ = 10 := by norm_num
      linarith
  have hUp : properData (around (win (ball c ε)) z) (fun _ => 0) := by
    rw [around_disc]; exact disc_properData h0U
  have hV : exitWindow (around (win (ball c δ)) z) (around (win (ball c ε)) z) := by
    rw [around_disc, around_disc]; exact disc_exitWindow h0d (h1r.trans h2r)
  have hO : around (win (ball c η)) z ≤ around (win (ball c ε)) z := by
    intro u hu
    change u ∈ points _ at hu ⊢
    rw [hpO] at hu; rw [hpU]; exact hsmall η h2r.le hu
  -- the two windows between the images
  set r1 : ℝ := η + (ε - η) / 3 with hr1
  set r2 : ℝ := η + 2 * ((ε - η) / 3) with hr2
  have hr1a : (η : ℝ) < r1 := by rw [hr1]; linarith
  have hr12 : r1 < r2 := by rw [hr1, hr2]; linarith
  have hr2e : r2 < ε := by rw [hr2]; linarith
  have hpE := hpts η h2r.le
  have hpE1 := hpts r1 (hr12.trans hr2e).le
  have hpE2 := hpts r2 hr2e.le
  have hcomp : ∀ r t : ℝ, 0 < r → r < t → t ≤ ε →
      insideCompactly (win (g '' ball (c - z) r)) (win (g '' ball (c - z) t)) := by
    intro r t hr hrt htε
    have hcl : closedBall (c - z) r ⊆ ball (c - z) (ε : ℝ) := closedBall_subset_ball (hrt.trans_le htε)
    have hK : IsCompact (g '' closedBall (c - z) r) :=
      (isCompact_closedBall _ _).image_of_continuousOn (hgd.continuousOn.mono hcl)
    have hsub : closure (g '' ball (c - z) r) ⊆ g '' closedBall (c - z) r :=
      closure_minimal (image_mono ball_subset_closedBall) hK.isClosed
    unfold insideCompactly
    rw [hpts r (hrt.le.trans htε), hpts t htε]
    exact ⟨hK.of_isClosed_subset isClosed_closure hsub,
      hsub.trans (image_mono (closedBall_subset_ball hrt))⟩
  have hη0 : (0 : ℝ) < η := hδ0.trans h1r
  set E : Window := win (g '' ball (c - z) (η : ℝ)) with hEd
  set E1 : Window := win (g '' ball (c - z) r1) with hE1d
  set E2 : Window := win (g '' ball (c - z) r2) with hE2d
  have hEO : points E = g '' points (around (win (ball c η)) z) := by rw [hpO]; exact hpE
  have hED : E2 ≤ DW := by
    intro y hy
    change y ∈ points _ at hy ⊢
    rw [hpE2] at hy; rw [hpD]; exact image_mono (hsmall r2 hr2e.le) hy
  have hEE : points E ⊆ points E2 := by
    rw [hpE, hpE2]; exact image_mono (ball_subset_ball (hr1a.trans hr12).le)
  have hne : (points E1).Nonempty := by
    rw [hpE1]; exact ⟨0, 0, ball_subset_ball (h1r.le.trans hr1a.le) h0d, hg0⟩
  -- the disk windows
  have hVd : exitWindow (around (win (ball c' δ')) w0) DW := by
    refine ⟨by rw [hpV']; exact h0d', ?_, ?_⟩
    · rw [hpV']; exact (convex_ball _ _).isConnected ⟨0, h0d'⟩
    · unfold insideCompactly
      rw [hpV', closure_ball _ hδ'0.ne', hpD]
      exact ⟨isCompact_closedBall _ _,
        (closedBall_subset_ball (h1r'.trans h2r')).trans hdiscε⟩
  have hVdB : points (around (win (ball c' δ')) w0) ⊆ g '' points (around (win (ball c δ)) z) := by
    rw [hpV', hpV]; exact (ball_subset_ball (h1r'.trans h2r').le).trans hdiscδ
  have hOdE : around (win (ball c' η')) w0 ≤ E := by
    intro y hy
    change y ∈ points _ at hy ⊢
    rw [hpO'] at hy; rw [hpE]; exact hdiscη (ball_subset_ball h2r'.le hy)
  -- the disk field
  set M : ℂ → ℝ := (refWord p I).harmonic p.q (π * chi p.q / 2 - p.ρ * lam p.q / 2) with hM
  have hMh : Harmonic (points dWin) M := by
    rw [IGBlueprint.Lib.N21_1Pair.points_diskWin]
    exact IGBlueprint.Lib.N21_1.harmonic_harmonic _ _ _
  set τ : ℂ → ℂ := fun u => u + w0 with hτ
  have hτm : MapsTo τ (points E2) (points dWin) := by
    intro y hy
    rw [hpE2] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    rw [IGBlueprint.Lib.N21_1Pair.points_diskWin]
    exact mem_ball_zero_iff.2 (hg1 u (hsmall r2 hr2e.le hu))
  set B : ℂ → ℝ := fun u => s * (β + Complex.arg ((u + w0) * Complex.exp (-(β : ℂ) * Complex.I))) with hB
  have hBg : ∀ u ∈ ball (c - z) (ε : ℝ), B (g u) = s * refArg I (u + z) := by
    intro u hu
    simp only [B, g, sub_add_cancel]
    rw [hβ _ (hmapz ε le_rfl hu)]
  have hBh : Harmonic (points E2) B := by
    intro y hy
    have hy' := hy
    rw [hpE2] at hy'
    obtain ⟨u, hu, rfl⟩ := hy'
    have huε := hsmall r2 hr2e.le hu
    have hyD : g u ∈ points DW := hpD ▸ mem_image_of_mem g huε
    have heq : B =ᶠ[𝓝 (g u)] fun v => s * refArg I (f v + z) := by
      filter_upwards [DW.isOpen.mem_nhds hyD] with v hv
      have hv' : v ∈ g '' ball (c - z) (ε : ℝ) := hpD ▸ hv
      have e : g (f v) = v := Function.invFunOn_eq hv'
      have hm : f v ∈ ball (c - z) (ε : ℝ) := Function.invFunOn_mem hv'
      calc B v = B (g (f v)) := by rw [e]
        _ = _ := hBg _ hm
    refine (InnerProductSpace.harmonicAt_congr_nhds heq).2 ?_
    have hfu : f (g u) = u := hfg u huε
    have h0 : InnerProductSpace.HarmonicAt (fun v => refArg I (v + z)) (f (g u)) := by
      rw [hfu]
      have hd : AnalyticAt ℂ (fun v => v + z) u := analyticAt_id.add analyticAt_const
      exact IGBlueprint.Lib.N4_1.harmonicAt_comp (hah _ (hBS (hmapz ε le_rfl huε))) hd
    have h4 := IGBlueprint.Lib.N4_1.harmonicAt_comp h0 (hfdiff.analyticAt (DW.isOpen.mem_nhds hyD))
    exact IGBlueprint.Lib.N21_3.harmonicAt_const_mul h4 s
  -- the constant of the angle
  set u : ℝ := AnnularCut.pathAngle p j * chi p.q with hu
  have hBh' : Harmonic (points E2) fun v => B v + u := fun y hy =>
    (hBh y hy).add (InnerProductSpace.harmonicAt_const u)
  -- the ray functions of the two charts
  have hexS : ∃ F, AnnularCut.RayVersion p (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z F := by
    obtain ⟨F, hF, -, hae⟩ := N79_1.ray_member_of_planeGraph p.q hk hPG c z hz h1r h2r
    exact ⟨F, hF, hae⟩
  have hexD : ∃ F, AnnularCut.RayVersion p (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) w0 F := by
    obtain ⟨F, hF, -, hae⟩ := N79_1.ray_member_of_planeGraph p.q hk hPG c' w0 hz' h1r' h2r'
    exact ⟨F, hF, hae⟩
  set Fs := Classical.epsilon (AnnularCut.RayVersion p (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z)
    with hFsd
  set Fd := Classical.epsilon (AnnularCut.RayVersion p (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) w0)
    with hFdd
  have hFsS : AnnularCut.RayVersion p (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z Fs :=
    Classical.epsilon_spec hexS
  have hFdS : AnnularCut.RayVersion p (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) w0 Fd :=
    Classical.epsilon_spec hexD
  have h0U' : (0 : ℂ) ∈ ball (c' - w0) (ε' : ℝ) := ball_subset_ball (h1r'.trans h2r').le h0d'
  have hFd : ∀ᵐ x ∂exitJoint (.flow p.q 0 0) (fun w => chi p.q * a (f w)) (around (win (ball c' δ')) w0) DW,
      Fd (restrictField (around (win (ball c' η')) w0) x.2) = x.1.exitPath (around (win (ball c' δ')) w0) := by
    have hgood : (Seed.flow p.q 0 0).good := IGBlueprint.Lib.PlaneTurn.flow_good hk
    have hU0 : properData (around (win (ball c' ε')) w0) (fun _ => 0) := by
      rw [around_disc]; exact disc_properData h0U'
    have hVU0 : exitWindow (around (win (ball c' δ')) w0) (around (win (ball c' ε')) w0) := by
      rw [around_disc, around_disc]; exact disc_exitWindow h0d' (h1r'.trans h2r')
    have hVO : insideCompactly (around (win (ball c' δ')) w0) (around (win (ball c' η')) w0) := by
      rw [around_disc, around_disc]; exact disc_compactly _ hδ'0 h1r'
    have hOU : insideCompactly (around (win (ball c' η')) w0) (around (win (ball c' ε')) w0) := by
      rw [around_disc, around_disc]; exact disc_compactly _ (hδ'0.trans h1r') h2r'
    have hOD : insideCompactly (around (win (ball c' η')) w0) DW := by
      unfold insideCompactly
      rw [hpO', closure_ball _ (hδ'0.trans h1r').ne', hpD]
      exact ⟨isCompact_closedBall _ _, (closedBall_subset_ball h2r').trans hdiscε⟩
    exact IGBlueprint.Lib.N79_1.ray_window hgood (m' := fun w => chi p.q * a (f w)) hU0 hDp hVU0 hVO hOU hOD
      (fun A hA hVA => ((IGBlueprint.n22_1 _ _ _ hgood hU0).1 _ hVU0 |>.2.2 A hA hVA).2
        hPG) hFdS.1 hFdS.2
  -- the transport
  have hε0 : (0 : ℝ) < ε := hδ0.trans (h1r.trans h2r)
  have haff := aff_disc
  have haffd : ∀ (a : ℂ) (r : ℝ), DifferentiableOn ℂ (fun w => a + (r : ℂ) * w) IGBlueprint.D :=
    fun a r => ((differentiable_id.const_mul _).const_add _).differentiableOn
  have hsD : scDomain DW := IGBlueprint.Lib.N27_1.Q025.Items.Transfer.scDomain_of_disk (fun w => g ((c - z) + (ε : ℂ) * w))
    (hpD ▸ hgi.bijOn_image.comp (haff _ _ hε0)) (hgd.comp (haffd _ _) (haff _ _ hε0).mapsTo)
  have hsU : scDomain (around (win (ball c ε)) z) := IGBlueprint.Lib.N27_1.Q025.Items.Transfer.scDomain_of_disk
    (fun w => (c - z) + (ε : ℂ) * w) (hpU ▸ haff _ _ hε0) (haffd _ _)
  have hcore := IGBlueprint.Lib.N79_1.ray_transport_core (k := p.q) hk (V := around (win (ball c δ)) z)
    (U := around (win (ball c ε)) z) (D := DW) (O := around (win (ball c η)) z)
    (Od := around (win (ball c' η')) w0) (Vd := around (win (ball c' δ')) w0) (E := E) (E'' := E1) (E' := E2)
    (N := dWin) (f := f) (g := g) (a := a) (M := M) (β := fun v => B v + u) (τ := τ)
    hsD hsU
    hf0 hfdiff hgdU hbij hinv hLift hDp hUp hV hO hEO hVd hVdB hOdE
    (hcomp η r1 hη0 hr1a (hr12.trans hr2e).le) (hcomp r1 r2 (hη0.trans hr1a) hr12 hr2e.le) hED hne
    (hZB E2 (hpE2.le.trans (image_mono (hsmall r2 hr2e.le)))) IGBlueprint.Lib.N21_1Pair.diskWin_admissible hMh
    (differentiableOn_id.add_const w0) (fun u _ v _ e => add_right_cancel e) hτm hBh'
    (Fs := Fs) (Fd := Fd) hFsS.2 hFd
  have hlaw : refLaw p I = gffLaw dWin M := rfl
  rw [hlaw]
  filter_upwards [hcore] with φ hφ h hh
  obtain ⟨R, hRc, hRm, hRs, σ, hσ, hRd⟩ := hφ
  have hwin : collar I x' ≤ I.window := (collar_equivalent p I hp hI hs ht x' hx).2.1
  obtain ⟨hcd, hci, hcm, hcc⟩ := ref_chart p I hp hI hs ht x' hx
  -- the chart of the strip takes the small disc into the collar
  have hLC : MapsTo L (ball c ε) (points (collar I x')) := by
    have hopen : IsOpen (L '' ball c ε) :=
      isOpen_image_univalent isOpen_ball (hLd.mono hBS) hLiB isOpen_ball Subset.rfl
    have hsub : L '' ball c ε ⊆ pt ⁻¹' (I.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x'}) := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, hBx u hu, (hLpt u (hBS hu)).symm⟩
    intro u hu
    exact interior_maximal hsub hopen (mem_image_of_mem L hu)
  have hmO : MapsTo (fun u => u + z) (points (around (win (ball c η)) z)) (ball c ε) := by
    rw [hpO]; exact hmapz η h2r.le
  -- the field of the strip, moved to `z`, is the field of the disk read in the coordinate of `g`
  have hBE : ContinuousOn B (points E) := fun y hy => (hBh y (hEE hy)).1.continuousAt.continuousWithinAt
  have hτE : MapsTo τ (points E) (points dWin) := hτm.mono_left hEE
  have hτd : DifferentiableOn ℂ τ (points E) := differentiableOn_id.add_const w0
  have hτi : InjOn τ (points E) := fun u _ v _ e => add_right_cancel e
  have hmη : MapsTo (fun w => w + z) (points (around (win (ball c η)) z)) (points (win (ball c (η : ℝ)))) := by
    rw [hpO, N79_1.points_disc]; exact fun v hv => (hadd c z v _).1 hv
  have hmη' : MapsTo (fun w => w + w0) (points (around (win (ball c' η')) w0)) (points (win (ball c' (η' : ℝ)))) := by
    rw [hpO', N79_1.points_disc]; exact fun v hv => (hadd c' w0 v _).1 hv
  have hsO : ball (c - z) (η : ℝ) ⊆ ball (c - z) ε := ball_subset_ball h2r.le
  have hx1 : moveField (around (win (ball c η)) z) z u (I.angularField p h (win (ball c η))) =
      coordField (around (win (ball c η)) z) g a (chi p.q) (pullAdd E τ (fun v => B v + u) φ) := by
    have h1 := strip_side hp hI hs ht hx h2r hBS hLiB hLC hsd hg haa hτ (hpU ▸ hLift.1) hBE hBg hgd hgi hpE hτE hh
    rw [show AnnularCut.pathAngle p false * chi p.q = 0 by simp [AnnularCut.pathAngle]] at h1
    rw [move_const hmη, h1, pull_const hτd hτi hτE hBE]
    unfold coordField
    refine (pull_shift ?_ ?_ ?_ ?_ u _).symm
    · rw [hpO]; exact hgd.mono hsO
    · rw [hpO]; exact hgi.mono hsO
    · intro v hv; rw [hpO] at hv; rw [hpE]; exact mem_image_of_mem g hv
    · rw [hpO]; exact continuousOn_const.mul ((hpU ▸ hLift.1).mono hsO)
  have hx2 : moveField (around (win (ball c' η')) w0) w0 u (diskAngular s β (win (ball c' η')) φ) =
      restrictField (around (win (ball c' η')) w0) (pullAdd E τ (fun v => B v + u) φ) := by
    rw [move_const hmη', disk_side hB hτ hBE hτE hOdE φ, pull_const hτd hτi hτE hBE, N29_12Fin.restrict_shift hOdE]
  have hRm' : MapsTo (fun u => R u + z) unitInterval (closedBall c (δ : ℝ)) := by
    intro u hu
    have h := hRm hu
    rw [hpV, closure_ball _ hδ0.ne', mem_closedBall, dist_eq_norm, sub_sub_eq_add_sub] at h
    rwa [mem_closedBall, dist_eq_norm]
  refine ⟨fun u => R u + z, hRc.add continuousOn_const, fun u hu =>
    closedBall_subset_closedBall (h1r.trans h2r).le (hRm' hu), ?_, σ, hσ, ?_⟩
  · change (Fs (moveField (around (win (ball c η)) z) z u
      (I.angularField p h (win (ball c η))))).map (translate z) = _
    rw [hx1, hRs]
    exact IGBlueprint.Lib.N79_1.map_ofFun_pt hRc (mapsTo_univ R unitInterval)
      (continuous_add_const z).continuousOn
  · change (Fd (moveField (around (win (ball c' η')) w0) w0 u
      (diskAngular s β (win (ball c' η')) φ))).map (translate w0) = _
    rw [hx2, hRd]
    have hmul : MapsTo (fun u : ℝ => σ * u) unitInterval unitInterval := fun u hu =>
      ⟨mul_nonneg hσ.1.le hu.1, mul_le_one₀ hσ.2 hu.1 hu.2⟩
    have hgR : ContinuousOn (fun u => g (R (σ * u))) unitInterval := by
      have hRB : MapsTo R unitInterval (ball (c - z) (ε : ℝ)) := by
        intro u hu
        have h := hRm hu
        rw [hpV, closure_ball _ hδ0.ne'] at h
        exact closedBall_subset_ball (h1r.trans h2r) h
      exact (hgd.continuousOn.comp hRc hRB).comp (continuous_const_mul σ).continuousOn hmul
    refine (IGBlueprint.Lib.N79_1.map_ofFun_pt (f := fun w => w + w0) hgR (mapsTo_univ _ unitInterval)
      (continuous_add_const w0).continuousOn).trans ?_
    exact congrArg Curve.ofFun (funext fun u => by simp only [g, sub_add_cancel])

end IGBlueprint.Lib.N79_1Trw
