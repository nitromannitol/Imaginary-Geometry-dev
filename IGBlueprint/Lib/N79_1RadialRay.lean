import IGBlueprint.Lib.N79_1RayTransport
import IGBlueprint.Lib.N79_1RayWindow
import IGBlueprint.Lib.N79_1RayMember
import IGBlueprint.Lib.N21_1DiskKilled
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6PullCongr

/-!
# The rays of the disk field move with a chart

`G` is a conformal map of a disc into the unit disk, for instance the radial Loewner map of a radial line up to a
time. A ray of the old field from `z`, built in the branch of the argument at the angle `β`, is the image under the
inverse of `G` of the ray of the new field from `G z`, built in the branch at the angle `β'`, as soon as the old field
is the new one read through `G` with the two arguments and the argument of `G'` corrected.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N79_1RadialRay

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 N25_2 N79_1

/-- an injective holomorphic function is open -/
private theorem isOpen_image_univalent {g : ℂ → ℂ} {s t : Set ℂ} (hs : IsOpen s) (hg : DifferentiableOn ℂ g s)
    (hi : InjOn g s) (hto : IsOpen t) (hts : t ⊆ s) : IsOpen (g '' t) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have han := hg.analyticAt (hs.mem_nhds (hts hz))
  rw [← han.hasStrictDerivAt.map_nhds_eq (QuantumZipper.CA.deriv_ne_zero_of_injOn hs hg hi (hts hz))]
  exact image_mem_map (hto.mem_nhds hz)

private theorem differentiableOn_inverse {g : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hg : DifferentiableOn ℂ g s)
    (hi : InjOn g s) : DifferentiableOn ℂ (Function.invFunOn g s) (g '' s) := by
  rintro _ ⟨z, hz, rfl⟩
  set h := Function.invFunOn g s with hh
  have hhg : ∀ x ∈ s, h (g x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  have hW : IsOpen (g '' s) := isOpen_image_univalent hs hg hi hs Subset.rfl
  have hc : ContinuousAt h (g z) := by
    rw [ContinuousAt, hhg z hz]
    intro N hN
    rw [mem_map]
    obtain ⟨t, ht, hto, hzt⟩ := _root_.mem_nhds_iff.1 (inter_mem hN (hs.mem_nhds hz))
    have hts : t ⊆ s := fun x hx => (ht hx).2
    refine mem_of_superset ((isOpen_image_univalent hs hg hi hto hts).mem_nhds ⟨z, hzt, rfl⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, hhg x (hts hx)]
    exact (ht hx).1
  have hd : HasDerivAt g (deriv g z) (h (g z)) := by
    rw [hhg z hz]
    exact (hg.differentiableAt (hs.mem_nhds hz)).hasDerivAt
  have hev : ∀ᶠ y in 𝓝 (g z), g (h y) = y := by
    filter_upwards [hW.mem_nhds ⟨z, hz, rfl⟩] with y hy
    exact Function.invFunOn_eq hy
  exact (HasDerivAt.of_local_left_inverse hc hd
    (QuantumZipper.CA.deriv_ne_zero_of_injOn hs hg hi hz) hev).differentiableAt.differentiableWithinAt

/-- the argument in the branch at the angle `β` -/
noncomputable def argAt (β : ℝ) (u : ℂ) : ℝ := β + Complex.arg (u * Complex.exp (-(β : ℂ) * Complex.I))

/-- the ray from `z` of the disk field, built with the argument of the insertion in the branch at `β` (`diskRay` of
the root of 79.1) -/
noncomputable def ray (k s β : ℝ) (V O U : Window) (z : ℂ) (φ : Fld dWin) : Curve :=
  (Classical.epsilon (fun F : Fld (around O z) → Curve => Measurable F ∧
      ∀ᵐ x ∂exitJoint (.flow k 0 0) (fun _ => 0) (around V z) (around U z),
        F (restrictField (around O z) x.2) = x.1.exitPath (around V z))
    (moveField (around O z) z 0 (pullAdd O id (fun ζ => s * argAt β ζ) φ))).map (translate z)

/-- the correction of the new field which gives the old one -/
noncomputable def correction (k s β β' : ℝ) (G : ℂ → ℂ) (a : ℂ → ℝ) (u : ℂ) : ℝ :=
  s * argAt β' (G u) - chi k * a u - s * argAt β u

/-- **The rays move with the chart.** -/
theorem chart_ray {k : ℝ} (hk : flowing k) (hpg : PlaneGraph (.flow k 0 0)) (G : ℂ → ℂ) (a0 : ℂ → ℝ)
    (c z c' : ℂ) (δ η ε δ' η' ε' s β β' : ℝ) (h1 : δ < η) (h2 : η < ε) (hz : z ∈ Metric.ball c δ)
    (h1' : δ' < η') (h2' : η' < ε') (hz' : G z ∈ Metric.ball c' δ')
    (hc1 : ∀ u ∈ Metric.ball c ε, ‖u‖ < 1)
    (hGd : DifferentiableOn ℂ G (Metric.ball c ε)) (hGi : InjOn G (Metric.ball c ε))
    (hG1 : ∀ u ∈ Metric.ball c ε, ‖G u‖ < 1) (hU' : Metric.ball c' ε' ⊆ G '' Metric.ball c δ)
    (ha0 : Lift (Metric.ball c ε) G a0)
    (hβ : ∀ u ∈ Metric.ball c ε, 0 < (u * Complex.exp (-(β : ℂ) * Complex.I)).re)
    (hβ' : ∀ u ∈ Metric.ball c ε, 0 < (G u * Complex.exp (-(β' : ℂ) * Complex.I)).re)
    (M : ℂ → ℝ) (hM : Harmonic (points dWin) M) :
    ∀ᵐ φ' ∂gffLaw dWin M, ∀ φ : Fld dWin,
      restrictField (win (Metric.ball c η)) φ = pullAdd (win (Metric.ball c η)) G (correction k s β β' G a0) φ' →
      ∃ R : ℝ → ℂ, ContinuousOn R unitInterval ∧ MapsTo R unitInterval (Metric.closedBall c ε) ∧
        ray k s β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) z φ =
          (Curve.ofFun fun u => pt (R u)) ∧
        ∃ σ ∈ Ioc (0 : ℝ) 1, ray k s β' (win (Metric.ball c' δ')) (win (Metric.ball c' η'))
          (win (Metric.ball c' ε')) (G z) φ' = Curve.ofFun fun u => pt (G (R (σ * u))) := by
  set w0 : ℂ := G z with hw0
  have hδ0 : (0 : ℝ) < δ := Metric.pos_of_mem_ball hz
  have hδ'0 : (0 : ℝ) < δ' := Metric.pos_of_mem_ball hz'
  have h0d : (0 : ℂ) ∈ Metric.ball (c - z) δ := by
    rw [Metric.mem_ball, dist_eq_norm, zero_sub, neg_sub, ← dist_eq_norm]
    exact Metric.mem_ball.1 hz
  have h0d' : (0 : ℂ) ∈ Metric.ball (c' - w0) δ' := by
    rw [Metric.mem_ball, dist_eq_norm, zero_sub, neg_sub, ← dist_eq_norm]
    exact Metric.mem_ball.1 hz'
  have hadd : ∀ (a b u : ℂ) (r : ℝ), u ∈ Metric.ball (a - b) r ↔ u + b ∈ Metric.ball a r := by
    intro a b u r
    rw [Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm, sub_sub_eq_add_sub]
  -- the chart in the coordinates centred at `z` and at `w0`
  set g : ℂ → ℂ := fun u => G (u + z) - w0 with hg
  have hmapz : ∀ r : ℝ, r ≤ ε → MapsTo (fun u => u + z) (Metric.ball (c - z) r) (Metric.ball c ε) :=
    fun r hr u hu => Metric.ball_subset_ball hr ((hadd c z u r).1 hu)
  have hgd : DifferentiableOn ℂ g (Metric.ball (c - z) ε) :=
    (hGd.comp (differentiableOn_id.add_const z) (hmapz ε le_rfl)).sub_const w0
  have hgi : InjOn g (Metric.ball (c - z) ε) := fun a ha b hb e =>
    add_right_cancel (hGi (hmapz ε le_rfl ha) (hmapz ε le_rfl hb) (sub_left_injective e))
  have hg0 : g 0 = 0 := by simp [g, hw0]
  have hsmall : ∀ r : ℝ, r ≤ ε → Metric.ball (c - z) r ⊆ Metric.ball (c - z) ε :=
    fun r hr => Metric.ball_subset_ball hr
  have hop : ∀ r : ℝ, r ≤ ε → IsOpen (g '' Metric.ball (c - z) r) := fun r hr =>
    isOpen_image_univalent Metric.isOpen_ball hgd hgi Metric.isOpen_ball (hsmall r hr)
  have hpts : ∀ r : ℝ, r ≤ ε → points (win (g '' Metric.ball (c - z) r)) = g '' Metric.ball (c - z) r := fun r hr =>
    (hop r hr).interior_eq
  have hg1 : ∀ u ∈ Metric.ball (c - z) ε, ‖g u + w0‖ < 1 := fun u hu => by
    simp only [g, sub_add_cancel]
    exact hG1 _ (hmapz ε le_rfl hu)
  have hw01 : ‖w0‖ < 1 := by
    have h := hg1 0 (hsmall δ (h1.trans h2).le h0d)
    rwa [hg0, zero_add] at h
  have hZB : ∀ V : Window, points V ⊆ g '' Metric.ball (c - z) ε → ZBAdmissible V := by
    intro V hV
    refine IGBlueprint.Lib.N22_1.zbAdmissible_of_disjoint_ball (c := 5) one_pos (disjoint_left.2 fun y hy h5 => ?_)
    obtain ⟨u, hu, rfl⟩ := hV hy
    have h6 := hg1 u hu
    have h7 : ‖g u‖ < 2 := by
      have := norm_sub_le (g u + w0) w0
      rw [add_sub_cancel_right] at this
      linarith
    rw [Metric.mem_ball, dist_eq_norm] at h5
    have h8 := norm_sub_norm_le (5 : ℂ) (g u)
    rw [norm_sub_rev (5 : ℂ)] at h8
    have h9 : ‖(5 : ℂ)‖ = 5 := by norm_num
    linarith
  have hdiscδ : Metric.ball (c' - w0) ε' ⊆ g '' Metric.ball (c - z) δ := by
    intro y hy
    obtain ⟨t, htm, hte⟩ := hU' ((hadd c' w0 y _).1 hy)
    refine ⟨t - z, (hadd c z _ _).2 (by rwa [sub_add_cancel]), ?_⟩
    simp only [g, sub_add_cancel, hte, add_sub_cancel_right]
  have hdiscη : Metric.ball (c' - w0) ε' ⊆ g '' Metric.ball (c - z) η :=
    hdiscδ.trans (image_mono (Metric.ball_subset_ball h1.le))
  have hdiscε : Metric.ball (c' - w0) ε' ⊆ g '' Metric.ball (c - z) ε :=
    hdiscδ.trans (image_mono (Metric.ball_subset_ball (h1.trans h2).le))
  set f : ℂ → ℂ := Function.invFunOn g (Metric.ball (c - z) ε) with hf
  have hfg : ∀ u ∈ Metric.ball (c - z) ε, f (g u) = u := fun u hu => hgi.leftInvOn_invFunOn hu
  -- the windows
  set DW : Window := win (g '' Metric.ball (c - z) ε) with hDd
  have hpD : points DW = g '' Metric.ball (c - z) ε := hpts ε le_rfl
  have hpV : points (around (win (Metric.ball c δ)) z) = Metric.ball (c - z) δ := by rw [around_disc, points_disc]
  have hpO : points (around (win (Metric.ball c η)) z) = Metric.ball (c - z) η := by rw [around_disc, points_disc]
  have hpU : points (around (win (Metric.ball c ε)) z) = Metric.ball (c - z) ε := by rw [around_disc, points_disc]
  have hpV' : points (around (win (Metric.ball c' δ')) w0) = Metric.ball (c' - w0) δ' := by
    rw [around_disc, points_disc]
  have hpO' : points (around (win (Metric.ball c' η')) w0) = Metric.ball (c' - w0) η' := by
    rw [around_disc, points_disc]
  have hfD : MapsTo f (points DW) (points (around (win (Metric.ball c ε)) z)) := by
    rw [hpD, hpU]
    rintro _ ⟨u, hu, rfl⟩
    rw [hfg u hu]; exact hu
  have hfdiff : DifferentiableOn ℂ f (points DW) := by
    rw [hpD]; exact differentiableOn_inverse Metric.isOpen_ball hgd hgi
  have hgdU : DifferentiableOn ℂ g (points (around (win (Metric.ball c ε)) z)) := by rw [hpU]; exact hgd
  have h0U : (0 : ℂ) ∈ Metric.ball (c - z) ε := hsmall δ (h1.trans h2).le h0d
  have hf0 : f 0 = 0 := by
    have := hfg 0 h0U
    rwa [hg0] at this
  have hbij : BijOn f (points DW) (points (around (win (Metric.ball c ε)) z)) := by
    refine ⟨hfD, fun a ha b hb e => ?_, fun u hu => ?_⟩
    · rw [hpD] at ha hb
      rw [← Function.invFunOn_eq ha, ← Function.invFunOn_eq hb]
      exact congrArg g e
    · rw [hpU] at hu
      exact ⟨g u, hpD ▸ mem_image_of_mem g hu, hfg u hu⟩
  have hinv : InvOn g f (points DW) (points (around (win (Metric.ball c ε)) z)) := by
    refine ⟨fun y hy => ?_, fun u hu => ?_⟩
    · rw [hpD] at hy; exact Function.invFunOn_eq hy
    · rw [hpU] at hu; exact hfg u hu
  -- the arguments
  set al : ℂ → ℝ := fun u => a0 (u + z) with hal
  have hLift : Lift (points (around (win (Metric.ball c ε)) z)) g al := by
    rw [hpU]
    refine ⟨ha0.1.comp (continuous_add_const z).continuousOn (hmapz ε le_rfl), fun u hu => ?_⟩
    have e : deriv g u = deriv G (u + z) := by
      simp only [g, deriv_sub_const]
      exact deriv_comp_add_const G z u
    rw [e]
    exact ha0.2 _ (hmapz ε le_rfl hu)
  have hDp : properData DW (fun w => chi k * al (f w)) := by
    refine ⟨⟨⟨0, ?_⟩, hZB DW hpD.le⟩, ?_, ?_, ?_,
      IGBlueprint.Lib.N79_1.harmonic_chart_mean k hfdiff hfD hgdU hLift⟩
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
  have hUp : properData (around (win (Metric.ball c ε)) z) (fun _ => 0) := by
    rw [around_disc]; exact disc_properData h0U
  have hV : exitWindow (around (win (Metric.ball c δ)) z) (around (win (Metric.ball c ε)) z) := by
    rw [around_disc, around_disc]; exact disc_exitWindow h0d (h1.trans h2)
  have hO : around (win (Metric.ball c η)) z ≤ around (win (Metric.ball c ε)) z := by
    intro u hu
    change u ∈ points _ at hu ⊢
    rw [hpO] at hu; rw [hpU]; exact hsmall η h2.le hu
  -- the two windows between the images
  set r1 : ℝ := η + (ε - η) / 3 with hr1
  set r2 : ℝ := η + 2 * ((ε - η) / 3) with hr2
  have hr1a : η < r1 := by rw [hr1]; linarith
  have hr12 : r1 < r2 := by rw [hr1, hr2]; linarith
  have hr2e : r2 < ε := by rw [hr2]; linarith
  have hpE := hpts η h2.le
  have hpE1 := hpts r1 (hr12.trans hr2e).le
  have hpE2 := hpts r2 hr2e.le
  have hcomp : ∀ r t : ℝ, 0 < r → r < t → t ≤ ε →
      insideCompactly (win (g '' Metric.ball (c - z) r)) (win (g '' Metric.ball (c - z) t)) := by
    intro r t hr hrt htε
    have hcl : Metric.closedBall (c - z) r ⊆ Metric.ball (c - z) ε := Metric.closedBall_subset_ball (hrt.trans_le htε)
    have hK : IsCompact (g '' Metric.closedBall (c - z) r) :=
      (isCompact_closedBall _ _).image_of_continuousOn (hgd.continuousOn.mono hcl)
    have hsub : closure (g '' Metric.ball (c - z) r) ⊆ g '' Metric.closedBall (c - z) r :=
      closure_minimal (image_mono Metric.ball_subset_closedBall) hK.isClosed
    unfold insideCompactly
    rw [hpts r (hrt.le.trans htε), hpts t htε]
    exact ⟨hK.of_isClosed_subset isClosed_closure hsub,
      hsub.trans (image_mono (Metric.closedBall_subset_ball hrt))⟩
  have hη0 : (0 : ℝ) < η := hδ0.trans h1
  set E : Window := win (g '' Metric.ball (c - z) η) with hEd
  set E1 : Window := win (g '' Metric.ball (c - z) r1) with hE1d
  set E2 : Window := win (g '' Metric.ball (c - z) r2) with hE2d
  have hEO : points E = g '' points (around (win (Metric.ball c η)) z) := by rw [hpO]; exact hpE
  have hED : E2 ≤ DW := by
    intro y hy
    change y ∈ points _ at hy ⊢
    rw [hpE2] at hy; rw [hpD]; exact image_mono (hsmall r2 hr2e.le) hy
  have hEE : points E ⊆ points E2 := by
    rw [hpE, hpE2]; exact image_mono (Metric.ball_subset_ball (hr1a.trans hr12).le)
  have hne : (points E1).Nonempty := by
    rw [hpE1]; exact ⟨0, 0, Metric.ball_subset_ball (h1.le.trans hr1a.le) h0d, hg0⟩
  -- the disk windows
  have hVd : exitWindow (around (win (Metric.ball c' δ')) w0) DW := by
    refine ⟨by rw [hpV']; exact h0d', ?_, ?_⟩
    · rw [hpV']; exact (convex_ball _ _).isConnected ⟨0, h0d'⟩
    · unfold insideCompactly
      rw [hpV', closure_ball _ hδ'0.ne', hpD]
      exact ⟨isCompact_closedBall _ _,
        (Metric.closedBall_subset_ball (h1'.trans h2')).trans hdiscε⟩
  have hVdB : points (around (win (Metric.ball c' δ')) w0) ⊆ g '' points (around (win (Metric.ball c δ)) z) := by
    rw [hpV', hpV]; exact (Metric.ball_subset_ball (h1'.trans h2').le).trans hdiscδ
  have hOdE : around (win (Metric.ball c' η')) w0 ≤ E := by
    intro y hy
    change y ∈ points _ at hy ⊢
    rw [hpO'] at hy; rw [hpE]; exact hdiscη (Metric.ball_subset_ball h2'.le hy)
  -- the new disk field
  set τ : ℂ → ℂ := fun u => u + w0 with hτ
  have hτm : MapsTo τ (points E2) (points dWin) := by
    intro y hy
    rw [hpE2] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    rw [IGBlueprint.Lib.N21_1Pair.points_diskWin]
    exact mem_ball_zero_iff.2 (hg1 u (hsmall r2 hr2e.le hu))
  set B : ℂ → ℝ := fun u => s * argAt β' (u + w0) with hB
  have hBg : ∀ u : ℂ, B (g u) = s * argAt β' (G (u + z)) := by
    intro u
    simp only [B, g, sub_add_cancel]
  have hBh : Harmonic (points E2) B := by
    intro y hy
    rw [hpE2] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    have huε := hsmall r2 hr2e.le hu
    have hsl : (g u + w0) * Complex.exp (-(β' : ℂ) * Complex.I) ∈ Complex.slitPlane := by
      refine Or.inl ?_
      simp only [g, sub_add_cancel]
      exact hβ' _ (hmapz ε le_rfl huε)
    have han : AnalyticAt ℂ (fun v => Complex.log ((v + w0) * Complex.exp (-(β' : ℂ) * Complex.I))) (g u) :=
      ((analyticAt_id.add analyticAt_const).mul analyticAt_const).clog hsl
    have h3 : InnerProductSpace.HarmonicAt (fun v => β' + (Complex.log ((v + w0) *
        Complex.exp (-(β' : ℂ) * Complex.I))).im) (g u) :=
      (InnerProductSpace.harmonicAt_const β').add han.harmonicAt_im
    have h4 := IGBlueprint.Lib.N21_3.harmonicAt_const_mul h3 s
    have e : B = fun v => s * (β' + (Complex.log ((v + w0) * Complex.exp (-(β' : ℂ) * Complex.I))).im) := by
      funext v
      simp only [B, argAt, Complex.log_im]
    rw [e]; exact h4
  -- the ray functions of the two charts
  have hexS : ∃ F : Fld (around (win (Metric.ball c η)) z) → Curve, Measurable F ∧
      ∀ᵐ x ∂exitJoint (.flow k 0 0) (fun _ => 0) (around (win (Metric.ball c δ)) z)
        (around (win (Metric.ball c ε)) z),
        F (restrictField (around (win (Metric.ball c η)) z) x.2) =
          x.1.exitPath (around (win (Metric.ball c δ)) z) := by
    obtain ⟨F, hF, -, hae⟩ := ray_member_of_planeGraph k hk hpg c z hz h1 h2
    exact ⟨F, hF, hae⟩
  have hexD : ∃ F : Fld (around (win (Metric.ball c' η')) w0) → Curve, Measurable F ∧
      ∀ᵐ x ∂exitJoint (.flow k 0 0) (fun _ => 0) (around (win (Metric.ball c' δ')) w0)
        (around (win (Metric.ball c' ε')) w0),
        F (restrictField (around (win (Metric.ball c' η')) w0) x.2) =
          x.1.exitPath (around (win (Metric.ball c' δ')) w0) := by
    obtain ⟨F, hF, -, hae⟩ := ray_member_of_planeGraph k hk hpg c' w0 hz' h1' h2'
    exact ⟨F, hF, hae⟩
  set Fs := Classical.epsilon (fun F : Fld (around (win (Metric.ball c η)) z) → Curve => Measurable F ∧
      ∀ᵐ x ∂exitJoint (.flow k 0 0) (fun _ => 0) (around (win (Metric.ball c δ)) z)
        (around (win (Metric.ball c ε)) z),
        F (restrictField (around (win (Metric.ball c η)) z) x.2) =
          x.1.exitPath (around (win (Metric.ball c δ)) z)) with hFsd
  set Fd := Classical.epsilon (fun F : Fld (around (win (Metric.ball c' η')) w0) → Curve => Measurable F ∧
      ∀ᵐ x ∂exitJoint (.flow k 0 0) (fun _ => 0) (around (win (Metric.ball c' δ')) w0)
        (around (win (Metric.ball c' ε')) w0),
        F (restrictField (around (win (Metric.ball c' η')) w0) x.2) =
          x.1.exitPath (around (win (Metric.ball c' δ')) w0)) with hFdd
  have hFsS := Classical.epsilon_spec hexS
  have hFdS := Classical.epsilon_spec hexD
  rw [← hFsd] at hFsS
  rw [← hFdd] at hFdS
  have h0U' : (0 : ℂ) ∈ Metric.ball (c' - w0) ε' := Metric.ball_subset_ball (h1'.trans h2').le h0d'
  have hFd : ∀ᵐ x ∂exitJoint (.flow k 0 0) (fun w => chi k * al (f w)) (around (win (Metric.ball c' δ')) w0) DW,
      Fd (restrictField (around (win (Metric.ball c' η')) w0) x.2) =
        x.1.exitPath (around (win (Metric.ball c' δ')) w0) := by
    have hgood : (Seed.flow k 0 0).good := IGBlueprint.Lib.PlaneTurn.flow_good hk
    have hU0 : properData (around (win (Metric.ball c' ε')) w0) (fun _ => 0) := by
      rw [around_disc]; exact disc_properData h0U'
    have hVU0 : exitWindow (around (win (Metric.ball c' δ')) w0) (around (win (Metric.ball c' ε')) w0) := by
      rw [around_disc, around_disc]; exact disc_exitWindow h0d' (h1'.trans h2')
    have hVO : insideCompactly (around (win (Metric.ball c' δ')) w0) (around (win (Metric.ball c' η')) w0) := by
      rw [around_disc, around_disc]; exact disc_compactly _ hδ'0 h1'
    have hOU : insideCompactly (around (win (Metric.ball c' η')) w0) (around (win (Metric.ball c' ε')) w0) := by
      rw [around_disc, around_disc]; exact disc_compactly _ (hδ'0.trans h1') h2'
    have hOD : insideCompactly (around (win (Metric.ball c' η')) w0) DW := by
      unfold insideCompactly
      rw [hpO', closure_ball _ (hδ'0.trans h1').ne', hpD]
      exact ⟨isCompact_closedBall _ _, (Metric.closedBall_subset_ball h2').trans hdiscε⟩
    exact IGBlueprint.Lib.N79_1.ray_window hgood (m' := fun w => chi k * al (f w)) hU0 hDp hVU0 hVO hOU hOD
      (fun A hA hVA => ((IGBlueprint.n22_1 _ _ _ hgood hU0).1 _ hVU0 |>.2.2 A hA hVA).2 hpg) hFdS.1 hFdS.2
  -- the transport
  have hε0 : (0 : ℝ) < ε := hδ0.trans (h1.trans h2)
  have haff : ∀ (a : ℂ) (r : ℝ), 0 < r → BijOn (fun w => a + (r : ℂ) * w) IGBlueprint.D (Metric.ball a r) := by
    intro a r hr
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hn : ∀ w : ℂ, ‖(r : ℂ) * w‖ = r * ‖w‖ := fun w => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine ⟨fun w hw => ?_, fun u _ v _ e => mul_left_cancel₀ hr' (add_left_cancel e), fun y hy => ?_⟩
    · have h4 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
      exact mul_lt_of_lt_one_right hr h4
    · have h4 : (r : ℂ) * ((y - a) / r) = y - a := mul_div_cancel₀ _ hr'
      refine ⟨(y - a) / r, mem_ball_zero_iff.2 ?_, by simp [h4]⟩
      have h5 := hn ((y - a) / r)
      rw [h4, ← dist_eq_norm] at h5
      have h6 := Metric.mem_ball.1 hy
      rw [h5] at h6
      exact (mul_lt_iff_lt_one_right hr).1 h6
  have haffd : ∀ (a : ℂ) (r : ℝ), DifferentiableOn ℂ (fun w => a + (r : ℂ) * w) IGBlueprint.D :=
    fun a r => ((differentiable_id.const_mul _).const_add _).differentiableOn
  have hsD : scDomain DW := IGBlueprint.Lib.N27_1.Q025.Items.Transfer.scDomain_of_disk
    (fun w => g ((c - z) + (ε : ℂ) * w))
    (hpD ▸ hgi.bijOn_image.comp (haff _ _ hε0)) (hgd.comp (haffd _ _) (haff _ _ hε0).mapsTo)
  have hsU : scDomain (around (win (Metric.ball c ε)) z) :=
    IGBlueprint.Lib.N27_1.Q025.Items.Transfer.scDomain_of_disk
      (fun w => (c - z) + (ε : ℂ) * w) (hpU ▸ haff _ _ hε0) (haffd _ _)
  have hcore := IGBlueprint.Lib.N79_1.ray_transport_core (k := k) hk (V := around (win (Metric.ball c δ)) z)
    (U := around (win (Metric.ball c ε)) z) (D := DW) (O := around (win (Metric.ball c η)) z)
    (Od := around (win (Metric.ball c' η')) w0) (Vd := around (win (Metric.ball c' δ')) w0) (E := E) (E'' := E1)
    (E' := E2) (N := dWin) (f := f) (g := g) (a := al) (M := M) (β := B) (τ := τ)
    hsD hsU
    hf0 hfdiff hgdU hbij hinv hLift hDp hUp hV hO hEO hVd hVdB hOdE
    (hcomp η r1 hη0 hr1a (hr12.trans hr2e).le) (hcomp r1 r2 (hη0.trans hr1a) hr12 hr2e.le) hED hne
    (hZB E2 (hpE2.le.trans (image_mono (hsmall r2 hr2e.le)))) IGBlueprint.Lib.N21_1Pair.diskWin_admissible hM
    (differentiableOn_id.add_const w0) (fun u _ v _ e => add_right_cancel e) hτm hBh
    (Fs := Fs) (Fd := Fd) hFsS.2 hFd
  filter_upwards [hcore] with φ' hφ φ hh
  obtain ⟨R, hRc, hRm, hRs, σ, hσ, hRd⟩ := hφ
  have hBc : ContinuousOn B (points E2) := fun y hy => (hBh y hy).1.continuousAt.continuousWithinAt
  -- the old field, moved to `z`, is the new field read in the coordinate of `g`
  have hx1 : moveField (around (win (Metric.ball c η)) z) z 0
        (pullAdd (win (Metric.ball c η)) id (fun ζ => s * argAt β ζ) φ) =
      coordField (around (win (Metric.ball c η)) z) g al (chi k) (pullAdd E τ B φ') := by
    set O0 : Window := win (Metric.ball c η) with hO0
    have hpO0 : points O0 = Metric.ball c η := points_disc _ _
    have hηS : Metric.ball c η ⊆ Metric.ball c ε := Metric.ball_subset_ball h2.le
    set A : ℂ → ℝ := fun ζ => s * argAt β ζ with hA
    set κ : ℂ → ℝ := correction k s β β' G a0 with hκ
    have hslit : ∀ u ∈ Metric.ball c ε, ContinuousAt (argAt β) u := by
      intro u hu
      have h5 : u * Complex.exp (-(β : ℂ) * Complex.I) ∈ Complex.slitPlane := Or.inl (hβ u hu)
      exact continuousAt_const.add (ContinuousAt.comp (g := Complex.arg)
        (Complex.continuousAt_arg h5) (continuousAt_id.mul continuousAt_const))
    have hAc : ContinuousOn A (Metric.ball c ε) := fun u hu =>
      (continuousAt_const.mul (hslit u hu)).continuousWithinAt
    have hA'c : ContinuousOn (fun u => argAt β' (G u)) (Metric.ball c ε) := by
      intro u hu
      have h5 : G u * Complex.exp (-(β' : ℂ) * Complex.I) ∈ Complex.slitPlane := Or.inl (hβ' u hu)
      have hG : ContinuousAt G u := (hGd.differentiableAt (Metric.isOpen_ball.mem_nhds hu)).continuousAt
      exact (continuousAt_const.add (ContinuousAt.comp (g := Complex.arg)
        (f := fun v => G v * Complex.exp (-(β' : ℂ) * Complex.I)) (x := u)
        (Complex.continuousAt_arg h5) (Filter.Tendsto.mul_const (Complex.exp (-(β' : ℂ) * Complex.I)) hG))).continuousWithinAt
    have hκc : ContinuousOn κ (Metric.ball c ε) :=
      ((continuousOn_const.mul hA'c).sub (continuousOn_const.mul ha0.1)).sub hAc
    have hO0d : MapsTo id (points O0) (points dWin) := by
      intro u hu
      rw [hpO0] at hu
      rw [IGBlueprint.Lib.N21_1Pair.points_diskWin]
      exact mem_ball_zero_iff.2 (hc1 u (hηS hu))
    have hO0le : O0 ≤ dWin := fun u hu => hO0d hu
    have hGO : DifferentiableOn ℂ G (points O0) := by rw [hpO0]; exact hGd.mono hηS
    have hGOi : InjOn G (points O0) := by rw [hpO0]; exact hGi.mono hηS
    have hGOm : MapsTo G (points O0) (points dWin) := by
      intro u hu
      rw [hpO0] at hu
      rw [IGBlueprint.Lib.N21_1Pair.points_diskWin]
      exact mem_ball_zero_iff.2 (hG1 u (hηS hu))
    have hidm : MapsTo id (points O0) (points O0) := mapsTo_id _
    have e1 : pullAdd O0 id A φ = pullAdd O0 G (fun u => κ u + A u) φ' := by
      have e2 : pullAdd O0 id A (pullAdd O0 id (fun _ => 0) φ) = pullAdd O0 id A φ := by
        rw [IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (f := id) (g := id) (a := fun _ => (0 : ℝ)) (b := A)
          differentiableOn_id (injOn_id _) hO0d continuousOn_const differentiableOn_id (injOn_id _) hidm
          (by rw [hpO0]; exact hAc.mono hηS)]
        simp only [Function.comp_id, zero_add]
      rw [← e2, IGBlueprint.Lib.N21_2.pullAdd_id_restrict hO0le, hh,
        IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (f := G) (g := id) (a := κ) (b := A)
          hGO hGOi hGOm (by rw [hpO0]; exact hκc.mono hηS) differentiableOn_id (injOn_id _) hidm
          (by rw [hpO0]; exact hAc.mono hηS)]
      simp only [Function.comp_id, id]
    have hsh : DifferentiableOn ℂ (fun u => u + z) (points (around O0 z)) :=
      (differentiable_id.add_const z).differentiableOn
    have hshi : InjOn (fun u => u + z) (points (around O0 z)) := fun u _ v _ e => add_right_cancel e
    have hshm : MapsTo (fun u => u + z) (points (around O0 z)) (points O0) := by
      intro u hu
      rw [hpO] at hu; rw [hpO0]; exact (hadd c z u _).1 hu
    have hsum : ContinuousOn (fun u => κ u + A u) (points O0) := by
      rw [hpO0]; exact (hκc.add hAc).mono hηS
    have hgm2 : MapsTo g (points (around O0 z)) (points E) := by
      intro u hu
      rw [hpO] at hu; rw [hpE]
      exact ⟨u, hu, rfl⟩
    have hac : ContinuousOn (fun y => -chi k * al y) (points (around O0 z)) :=
      continuousOn_const.mul (hLift.1.mono hO)
    rw [e1]
    unfold moveField coordField
    rw [IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (f := G) (g := fun w => w + z) (a := fun u => κ u + A u)
        (b := fun _ => (0 : ℝ)) hGO hGOi hGOm hsum hsh hshi hshm continuousOn_const,
      IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (f := τ) (g := g) (a := B)
        (differentiableOn_id.add_const w0) (fun u _ v _ e => add_right_cancel e) (hτm.mono_left hEE) (hBc.mono hEE)
        (hgdU.mono hO) (hgi.mono (hpO ▸ Metric.ball_subset_ball h2.le)) hgm2 hac φ']
    refine IGBlueprint.Lib.N4_6FieldRead.pullAdd_congr_on _ (fun y _ => ?_) (fun y _ => ?_)
    · simp only [Function.comp, τ, g, sub_add_cancel]
    · simp only [κ, correction, A, al]
      rw [hBg y]
      ring
  -- the new field, moved to `w0`
  have hx2 : moveField (around (win (Metric.ball c' η')) w0) w0 0
        (pullAdd (win (Metric.ball c' η')) id (fun ζ => s * argAt β' ζ) φ') =
      restrictField (around (win (Metric.ball c' η')) w0) (pullAdd E τ B φ') := by
    set α' : ℂ → ℝ := fun ζ => s * argAt β' ζ with hα'
    have hpO0 : points (win (Metric.ball c' η')) = Metric.ball c' η' := points_disc _ _
    have hm2 : ∀ y ∈ Metric.ball (c' - w0) η', y ∈ points E2 := fun y hy => by
      rw [hpE2]
      exact image_mono (Metric.ball_subset_ball (hr1a.trans hr12).le) (hdiscη (Metric.ball_subset_ball h2'.le hy))
    have hm1 : MapsTo (fun ζ => ζ - w0) (Metric.ball c' η') (Metric.ball (c' - w0) η') := fun ζ hζ =>
      (hadd c' w0 _ _).2 (by rwa [sub_add_cancel])
    have hαc : ContinuousOn α' (Metric.ball c' η') := by
      refine (hBc.comp (continuous_sub_right w0).continuousOn fun ζ hζ => hm2 _ (hm1 hζ)).congr fun ζ _ => ?_
      simp only [α', B, Function.comp, sub_add_cancel]
    have hdisk : MapsTo id (points (win (Metric.ball c' η'))) (points dWin) := by
      intro ζ hζ
      rw [hpO0] at hζ
      rw [IGBlueprint.Lib.N21_1Pair.points_diskWin]
      have h4 := hτm (hm2 _ (hm1 hζ))
      rw [IGBlueprint.Lib.N21_1Pair.points_diskWin] at h4
      simpa only [τ, sub_add_cancel, id] using h4
    have hm3 : MapsTo (fun w => w + w0) (points (around (win (Metric.ball c' η')) w0))
        (points (win (Metric.ball c' η'))) := by
      intro y hy
      rw [hpO'] at hy; rw [hpO0]; exact (hadd c' w0 _ _).1 hy
    have hOE : around (win (Metric.ball c' η')) w0 ≤ E := hOdE
    have hOE2 : around (win (Metric.ball c' η')) w0 ≤ E2 := by
      intro y hy
      change y ∈ points _ at hy ⊢
      rw [hpO'] at hy; exact hm2 y hy
    unfold moveField
    rw [IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (f := id) (g := fun w => w + w0) (a := α')
        (b := fun _ => (0 : ℝ)) differentiableOn_id (injOn_id _) hdisk (by rw [hpO0]; exact hαc)
        (differentiable_id.add_const w0).differentiableOn (fun u _ v _ e => add_right_cancel e) hm3
        continuousOn_const,
      ← IGBlueprint.Lib.N21_2.pullAdd_id_restrict hOE,
      IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (f := τ) (g := id) (a := B) (b := fun _ => (0 : ℝ))
        (differentiableOn_id.add_const w0) (fun u _ v _ e => add_right_cancel e) (hτm.mono_left hEE) (hBc.mono hEE)
        differentiableOn_id (injOn_id _) hOE continuousOn_const]
    refine IGBlueprint.Lib.N4_6FieldRead.pullAdd_congr_on _ (fun y _ => rfl) (fun y _ => ?_)
    simp only [α', B, id]
  have hRm' : MapsTo (fun u => R u + z) unitInterval (Metric.closedBall c δ) := by
    intro u hu
    have h := hRm hu
    rw [hpV, closure_ball _ hδ0.ne', Metric.mem_closedBall, dist_eq_norm, sub_sub_eq_add_sub] at h
    rwa [Metric.mem_closedBall, dist_eq_norm]
  refine ⟨fun u => R u + z, hRc.add continuousOn_const, fun u hu =>
    Metric.closedBall_subset_closedBall (h1.trans h2).le (hRm' hu), ?_, σ, hσ, ?_⟩
  · change (Fs (moveField (around (win (Metric.ball c η)) z) z 0
      (pullAdd (win (Metric.ball c η)) id (fun ζ => s * argAt β ζ) φ))).map (translate z) = _
    rw [hx1, hRs]
    exact IGBlueprint.Lib.N79_1.map_ofFun_pt hRc (mapsTo_univ R unitInterval)
      (continuous_add_const z).continuousOn
  · change (Fd (moveField (around (win (Metric.ball c' η')) w0) w0 0
      (pullAdd (win (Metric.ball c' η')) id (fun ζ => s * argAt β' ζ) φ'))).map (translate w0) = _
    rw [hx2, hRd]
    have hmul : MapsTo (fun u : ℝ => σ * u) unitInterval unitInterval := fun u hu =>
      ⟨mul_nonneg hσ.1.le hu.1, by nlinarith [hσ.2, hu.1, hu.2, hσ.1]⟩
    have hgR : ContinuousOn (fun u => g (R (σ * u))) unitInterval := by
      have hRB : MapsTo R unitInterval (Metric.ball (c - z) ε) := by
        intro u hu
        have h := hRm hu
        rw [hpV, closure_ball _ hδ0.ne'] at h
        exact Metric.closedBall_subset_ball (h1.trans h2) h
      exact (hgd.continuousOn.comp hRc hRB).comp (continuous_const_mul σ).continuousOn hmul
    refine (IGBlueprint.Lib.N79_1.map_ofFun_pt (f := fun w => w + w0) hgR (mapsTo_univ _ unitInterval)
      (continuous_add_const w0).continuousOn).trans ?_
    exact congrArg Curve.ofFun (funext fun u => by simp only [g, sub_add_cancel])

end IGBlueprint.Lib.N79_1RadialRay
