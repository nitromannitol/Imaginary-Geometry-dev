import IGBlueprint.Lib.N79_1ChartClause
import IGBlueprint.Lib.N79_1CutPush
import IGBlueprint.Lib.N27_5ExitPullAC
import IGBlueprint.Lib.N22_1CutCore
import IGBlueprint.Lib.N27_1_FromFrame

/-!
# The disk field and the field of a conformal chart of a window of the disk

The disk field `φ` and a field `φ'` of the chart `G` are tied on a ball by
`φ = φ' ∘ G + g`. Such a `φ'` exists for every `φ`, and for the disk field with a harmonic mean
every such `φ'` has the chart change of the rays on the ball.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N79_1DiskCharts
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1FollowedTransfer IGBlueprint.Lib.N79_1ChartClause
  IGBlueprint.Lib.N79_1RadialRay IGBlueprint.Lib.N4_6FieldCompose IGBlueprint.Lib.N25_2
  SupercriticalConformalCovariance LQGMetric InteractingSLE.GFF

/-- a nonvanishing holomorphic function of a ball has a holomorphic logarithm -/
theorem exists_log_of_ball {h : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ h (ball c r))
    (h0 : ∀ u ∈ ball c r, h u ≠ 0) :
    ∃ l : ℂ → ℂ, DifferentiableOn ℂ l (ball c r) ∧ ∀ u ∈ ball c r, Complex.exp (l u) = h u := by
  have hq : DifferentiableOn ℂ (fun u => deriv h u / h u) (ball c r) :=
    (hd.deriv isOpen_ball).div hd h0
  obtain ⟨F, hF⟩ := hq.isExactOn_ball
  have hFd : DifferentiableOn ℂ F (ball c r) := fun u hu => (hF u hu).differentiableAt.differentiableWithinAt
  set k : ℂ → ℂ := fun u => h u * Complex.exp (-F u) with hk
  have hkd (u : ℂ) (hu : u ∈ ball c r) : HasDerivAt k 0 u := by
    have h1 := (hd.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
    have h2 := h1.mul ((hF u hu).neg.cexp)
    have e : deriv h u * Complex.exp (-F u) + h u * (Complex.exp (-F u) * -(deriv h u / h u)) = 0 := by
      have := h0 u hu
      field_simp
      ring
    exact e ▸ h2
  have hkc (u : ℂ) (hu : u ∈ ball c r) : k u = k c :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
      (fun x hx => (hkd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hkd x hx).deriv)
      hu (mem_ball_self hr)
  have hc0 : k c ≠ 0 := mul_ne_zero (h0 c (mem_ball_self hr)) (Complex.exp_ne_zero _)
  refine ⟨fun u => F u + Complex.log (k c), hFd.add_const _, fun u hu => ?_⟩
  rw [Complex.exp_add, Complex.exp_log hc0, ← hkc u hu, hk]
  rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- two holomorphic functions of a ball with the same exponential differ by a constant -/
private theorem sub_eq_of_exp_eq {f g : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball c r)) (hg : DifferentiableOn ℂ g (ball c r))
    (he : ∀ u ∈ ball c r, Complex.exp (f u) = Complex.exp (g u)) :
    ∀ u ∈ ball c r, f u - g u = f c - g c := by
  have h1 (u : ℂ) (hu : u ∈ ball c r) : deriv (fun v => f v - g v) u = 0 := by
    have hD := (hf.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt.sub
      (hg.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
    have h2 := hD.cexp
    have h3 : HasDerivAt (fun v => Complex.exp (f v - g v)) 0 u := by
      refine (hasDerivAt_const u (1 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hu] with v hv
      rw [Complex.exp_sub, he v hv, div_self (Complex.exp_ne_zero _)]
    have h4 := h2.unique h3
    rw [show (fun v => f v - g v) = f - g from rfl, hD.deriv]
    exact (mul_eq_zero.1 h4).resolve_left (Complex.exp_ne_zero _)
  intro u hu
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected (hf.sub hg) h1 hu
    (mem_ball_self hr)

/-- **The correction of a piece continues to a larger ball**: it is the imaginary part of a holomorphic
function there. -/
theorem exists_correction_ext {G ℓ1 ℓ2 : ℂ → ℂ} {c : ℂ} {r r1 : ℝ} (hr : 0 < r) (hr1 : r ≤ r1)
    (hGd : DifferentiableOn ℂ G (ball c r1)) (hGi : InjOn G (ball c r1))
    (hG0 : ∀ u ∈ ball c r1, G u ≠ 0) (h0 : ∀ u ∈ ball c r1, u ≠ 0)
    (h1 : DifferentiableOn ℂ ℓ1 (ball c r)) (h2 : DifferentiableOn ℂ ℓ2 (ball c r))
    (e1 : ∀ u ∈ ball c r, Complex.exp (ℓ1 u) = u / G u)
    (e2 : ∀ u ∈ ball c r, deriv G u = Complex.exp (-(ℓ2 u))) (a b : ℝ) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (ball c r1) ∧
      ∀ u ∈ ball c r, (Φ u).im = a * (ℓ2 u).im - b * (ℓ1 u).im := by
  have hr10 : 0 < r1 := hr.trans_le hr1
  have hsub : ball c r ⊆ ball c r1 := ball_subset_ball hr1
  have hd0 (u : ℂ) (hu : u ∈ ball c r1) : deriv G u ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hGd hGi hu
  obtain ⟨L1, hL1, f1⟩ := exists_log_of_ball hr10 (h := fun u => u / G u)
    (differentiableOn_id.div hGd hG0) (fun u hu => div_ne_zero (h0 u hu) (hG0 u hu))
  obtain ⟨L2, hL2, f2⟩ := exists_log_of_ball hr10 (h := fun u => (deriv G u)⁻¹)
    ((hGd.deriv isOpen_ball).inv hd0) (fun u hu => inv_ne_zero (hd0 u hu))
  have k1 := sub_eq_of_exp_eq hr h1 (hL1.mono hsub) fun u hu => by rw [e1 u hu, f1 u (hsub hu)]
  have k2 := sub_eq_of_exp_eq hr h2 (hL2.mono hsub) fun u hu => by
    rw [f2 u (hsub hu), e2 u hu, ← Complex.exp_neg, neg_neg]
  refine ⟨fun u => (a : ℂ) * (L2 u + (ℓ2 c - L2 c)) - (b : ℂ) * (L1 u + (ℓ1 c - L1 c)),
    ((hL2.add_const _).const_mul _).sub ((hL1.add_const _).const_mul _), fun u hu => ?_⟩
  have m1 : L1 u + (ℓ1 c - L1 c) = ℓ1 u := by rw [← k1 u hu]; ring
  have m2 : L2 u + (ℓ2 c - L2 c) = ℓ2 u := by rw [← k2 u hu]; ring
  simp only [m1, m2, Complex.sub_im, Complex.im_ofReal_mul]

/-- **The field of the chart exists** for every disk field: the two are tied on every ball of the piece. -/
theorem exists_rel {G : ℂ → ℂ} {g : ℂ → ℝ} {c : ℂ} {r r1 : ℝ} (hr : 0 < r) (hr1 : r < r1)
    (h1 : ball c r1 ⊆ D) (hGd : DifferentiableOn ℂ G (ball c r1)) (hGi : InjOn G (ball c r1))
    (hG1 : MapsTo G (ball c r1) D) (hg : ContinuousOn g (ball c r1)) (φ : Fld dWin) :
    ∃ φ' : Fld dWin, ∀ (z : ℂ) (η : ℝ), ball z η ⊆ ball c r →
      restrictField (win (ball z η)) φ = pullAdd (win (ball z η)) G g φ' := by
  have hpB : points (win (ball c r1)) = ball c r1 := isOpen_ball.interior_eq
  let χ : ContDiffBump c := ⟨r, (r + r1) / 2, hr, by linarith⟩
  obtain ⟨Q, -, hQ⟩ := N79_1CutPush.exists_cutPush (B := win (ball c r1)) (G := G) (g := g) (χ := χ)
    (by rw [hpB]; exact hGd) (by rw [hpB]; exact hGi) (by rw [hpB]; exact hG1) (by rw [hpB]; exact h1)
    (by rw [hpB]; exact hg) χ.contDiff χ.hasCompactSupport
    (by rw [χ.tsupport_eq, hpB]; exact closedBall_subset_ball (show (r + r1) / 2 < r1 by linarith))
  refine ⟨Q φ, fun z η h => ?_⟩
  have hpb : points (win (ball z η)) = ball z η := isOpen_ball.interior_eq
  refine hQ (win (ball z η)) ?_ (fun w hw => ?_) φ
  · rw [hpb, hpB]; exact h.trans (ball_subset_ball hr1.le)
  · rw [hpb] at hw
    exact χ.one_of_mem_closedBall (ball_subset_closedBall (h hw))

private theorem harmonic_zero (U : Set ℂ) : Harmonic U (fun _ => (0 : ℝ)) :=
  fun _ _ => InnerProductSpace.harmonicAt_const _

private theorem zbAdmissible_dWin : ZBAdmissible dWin := by
  refine IGBlueprint.Lib.N22_1.zbAdmissible_of_disjoint_ball (c := 5) one_pos (disjoint_left.2 fun y hy h5 => ?_)
  have h6 : y ∈ D := interior_subset hy
  rw [D, mem_ball_zero_iff] at h6
  rw [mem_ball, dist_eq_norm] at h5
  have h8 := norm_sub_norm_le (5 : ℂ) y
  rw [norm_sub_rev (5 : ℂ)] at h8
  have h9 : ‖(5 : ℂ)‖ = 5 := by norm_num
  linarith

/-- an injective holomorphic function is open -/
private theorem isOpen_image_inj {g : ℂ → ℂ} {s t : Set ℂ} (hg : DifferentiableOn ℂ g s)
    (hi : InjOn g s) (hto : IsOpen t) (hts : t ⊆ s) : IsOpen (g '' t) :=
  SmallGammaGeodesics.CC.isOpen_image_conf hto (hg.mono hts) (hi.mono hts)

private theorem differentiableOn_inv {g : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hg : DifferentiableOn ℂ g s)
    (hi : InjOn g s) : DifferentiableOn ℂ (Function.invFunOn g s) (g '' s) := by
  rintro _ ⟨z, hz, rfl⟩
  set h := Function.invFunOn g s with hh
  have hhg : ∀ x ∈ s, h (g x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  have hW : IsOpen (g '' s) := isOpen_image_inj hg hi hs Subset.rfl
  have hc : ContinuousAt h (g z) := by
    rw [ContinuousAt, hhg z hz]
    intro N hN
    rw [mem_map]
    obtain ⟨t, ht, hto, hzt⟩ := _root_.mem_nhds_iff.1 (inter_mem hN (hs.mem_nhds hz))
    have hts : t ⊆ s := fun x hx => (ht hx).2
    refine mem_of_superset ((isOpen_image_inj hg hi hto hts).mem_nhds ⟨z, hzt, rfl⟩) ?_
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

/-- a pull back to a window reads the field only on the image -/
private theorem pullAdd_restrict_image {b E : Window} {G : ℂ → ℂ} {h : ℂ → ℝ} (hE : E ≤ dWin)
    (hd : DifferentiableOn ℂ G (points b)) (hi : InjOn G (points b)) (hm : MapsTo G (points b) (points E))
    (hh : ContinuousOn h (points b)) (φ : Fld dWin) :
    pullAdd b G h (restrictField E φ) = pullAdd b G h φ := by
  rw [← IGBlueprint.Lib.N27_1.Q025.Items.Transfer.pullAdd_restrict hE φ]
  rw [pullAdd_comp differentiableOn_id (injOn_id _) (fun w hw => hE hw) continuousOn_const hd hi hm hh φ]
  exact IGBlueprint.Lib.N27_1.Q025.Items.Transfer.pullAdd_congr (fun w _ => rfl) (fun w _ => by simp) φ

/-- **The chart change of one ray holds for every field of the chart**, for almost every disk field. -/
theorem ae_chartAt_disk {k : ℝ} (hk : flowing k) (hpg : PlaneGraph (.flow k 0 0)) (s : ℝ) {G : ℂ → ℂ}
    {a0 g : ℂ → ℝ} {c0 : ℂ} {r0 r1 : ℝ} (hr : r0 ≤ r1) (h1D : ball c0 r1 ⊆ D) (hGd : DifferentiableOn ℂ G (ball c0 r1))
    (hGi : InjOn G (ball c0 r1)) (hG1 : MapsTo G (ball c0 r1) D) (hg : Harmonic (ball c0 r1) g)
    (z c c' : ℂ) (δ η ε δ' η' ε' β β' : ℚ) (hB : ball c (ε : ℝ) ⊆ ball c0 r0) {M : ℂ → ℝ}
    (hM : Harmonic (points dWin) M) :
    ∀ᵐ φ ∂gffLaw dWin M, ∀ φ' : Fld dWin,
      (∀ (x : ℂ) (ρ : ℝ), ball x ρ ⊆ ball c0 r0 →
        restrictField (win (ball x ρ)) φ = pullAdd (win (ball x ρ)) G g φ') →
      ChartAt k s G a0 z c c' δ η ε δ' η' ε' β β' φ' := by
  by_cases hpre : (δ : ℝ) < η ∧ (η : ℝ) < ε ∧ z ∈ ball c δ ∧ (δ' : ℝ) < η' ∧ (η' : ℝ) < ε' ∧ G z ∈ ball c' δ' ∧
      Metric.ball c' ε' ⊆ G '' ball c δ
  swap
  · exact Eventually.of_forall fun φ φ' _ h1 h2 h3 h4 h5 h6 _ _ _ _ h11 _ _ _ =>
      absurd ⟨h1, h2, h3, h4, h5, h6, h11⟩ hpre
  obtain ⟨h1, h2, h3, h4, h5, h6, h11⟩ := hpre
  have hη0 : (0 : ℝ) < η := (pos_of_mem_ball h3).trans h1
  have hε1 : ball c (ε : ℝ) ⊆ ball c0 r1 := hB.trans (ball_subset_ball hr)
  set η2 : ℝ := (η + ε) / 2 with hη2
  have hηη2 : (η : ℝ) < η2 := by rw [hη2]; linarith
  have hη2ε : η2 < (ε : ℝ) := by rw [hη2]; linarith
  have hsub (ρ : ℝ) (hρ : ρ ≤ ε) : ball c ρ ⊆ ball c ε := ball_subset_ball hρ
  have hGdε : DifferentiableOn ℂ G (ball c ε) := hGd.mono hε1
  have hGiε : InjOn G (ball c ε) := hGi.mono hε1
  have hopen (ρ : ℝ) (hρ : ρ ≤ ε) : IsOpen (G '' ball c ρ) :=
    isOpen_image_inj hGdε hGiε isOpen_ball (hsub ρ hρ)
  have hcl (ρ σ : ℝ) (hρσ : ρ < σ) (hσ : σ ≤ ε) :
      IsCompact (closure (G '' ball c ρ)) ∧ closure (G '' ball c ρ) ⊆ G '' ball c σ := by
    have hsub' : closedBall c ρ ⊆ ball c ε := closedBall_subset_ball (hρσ.trans_le hσ)
    have hK : IsCompact (G '' closedBall c ρ) :=
      (isCompact_closedBall c ρ).image_of_continuousOn (hGdε.continuousOn.mono hsub')
    have h := closure_minimal (image_mono ball_subset_closedBall) hK.isClosed
      (s := G '' ball c ρ)
    exact ⟨hK.of_isClosed_subset isClosed_closure h, h.trans (image_mono (closedBall_subset_ball hρσ))⟩
  set E : Window := win (G '' ball c η) with hEd
  set E2 : Window := win (G '' ball c η2) with hE2d
  set E1 : Window := win (G '' ball c ε) with hE1d
  have hpE : points E = G '' ball c η := (hopen _ h2.le).interior_eq
  have hpE2 : points E2 = G '' ball c η2 := (hopen _ hη2ε.le).interior_eq
  have hpE1 : points E1 = G '' ball c ε := (hopen _ le_rfl).interior_eq
  have hDd : points dWin = D := isOpen_ball.interior_eq
  have hεD : ball c (ε : ℝ) ⊆ D := hε1.trans h1D
  have hE1D : E1 ≤ dWin := by
    intro w hw
    have hw' : w ∈ G '' ball c ε := hpE1 ▸ hw
    obtain ⟨u, hu, rfl⟩ := hw'
    show G u ∈ points dWin
    rw [hDd]; exact hG1 (hε1 hu)
  have hEE1 : E ≤ E1 := fun w hw => by
    have hw' : w ∈ G '' ball c η := hpE ▸ hw
    show w ∈ points E1
    rw [hpE1]; exact image_mono (hsub _ h2.le) hw'
  have hED : E ≤ dWin := hEE1.trans hE1D
  set Gi : ℂ → ℂ := Function.invFunOn G (ball c ε) with hGi'
  have hGiG (u : ℂ) (hu : u ∈ ball c (ε : ℝ)) : Gi (G u) = u := hGiε.leftInvOn_invFunOn hu
  have hGid : DifferentiableOn ℂ Gi (points E1) := hpE1 ▸ differentiableOn_inv isOpen_ball hGdε hGiε
  have hGim : MapsTo Gi (points E1) (ball c ε) := fun w hw => by
    rw [hpE1] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rw [hGiG u hu]; exact hu
  have hGiG' (w : ℂ) (hw : w ∈ points E1) : G (Gi w) = w := by
    have hw' : w ∈ G '' ball c ε := by rwa [hpE1] at hw
    exact Function.invFunOn_eq hw'
  have hGii : InjOn Gi (points E1) := fun x hx y hy e => by rw [← hGiG' x hx, ← hGiG' y hy, e]
  set β0 : ℂ → ℝ := fun w => -g (Gi w) with hβ0
  have hβh : Harmonic (points E1) β0 := by
    intro w hw
    have h := IGBlueprint.Lib.N4_1.harmonicAt_comp (hg _ (hε1 (hGim hw)))
      (hGid.analyticAt (E1.isOpen.mem_nhds hw))
    exact h.neg
  have hβc : ContinuousOn β0 (points E1) := IGBlueprint.Lib.N25_2.continuousOn_of_harmonic hβh
  have hE1ne : (points E1).Nonempty := hpE1 ▸ ⟨G c, c, mem_ball_self (hη0.trans h2), rfl⟩
  have hE2ne : (points E2).Nonempty := hpE2 ▸ ⟨G c, c, mem_ball_self (hη0.trans hηη2), rfl⟩
  have hin1 : insideCompactly E E2 := by
    unfold insideCompactly
    rw [hpE, hpE2]
    exact hcl _ _ hηη2 hη2ε.le
  have hin2 : insideCompactly E2 E1 := by
    unfold insideCompactly
    rw [hpE2, hpE1]
    exact hcl _ _ hη2ε le_rfl
  have hZ1 : ZBAdmissible E1 := zbAdmissible_mono hE1D zbAdmissible_dWin
  have hGiD : MapsTo Gi (points E1) (points dWin) := fun w hw => hDd.symm ▸ hεD (hGim hw)
  -- the absolute continuity of the law read through the inverse chart
  have hac1 := N27_5.exit_pull_ac (N := dWin) (E := E) (E'' := E2) (E' := E1) (g := Gi) (β := β0) (m := M)
    zbAdmissible_dWin hM hE2ne hin1 hin2 hZ1 hGid hGii hGiD hβh
  have hEcl : closure (points E) ⊆ points E1 := hin1.2.trans (fun w hw => hin2.2 (subset_closure hw))
  have hac2 := IGBlueprint.Lib.N25_2.proper_equiv_ref (U := dWin) (W := E1) (V := E) zbAdmissible_dWin
    (harmonic_zero (points dWin)) hE1D hin1.1 hEcl hE1ne
  have hrm : Measurable (restrictField (U := dWin) E) := IGBlueprint.Lib.N25_2.measurable_restrictField hED
  -- the chart property reads the field of the chart only on `E`
  have hplane := ae_chartAt hk hpg s G a0 z c c' δ η ε δ' η' ε' β β' (fun _ => 0) (harmonic_zero _)
  have hloc : ∀ φ1 φ2 : Fld dWin, restrictField E φ1 = restrictField E φ2 →
      ChartAt k s G a0 z c c' δ η ε δ' η' ε' β β' φ1 → ChartAt k s G a0 z c c' δ η ε δ' η' ε' β β' φ2 := by
    intro φ1 φ2 he hc1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 φ0 hφ0
    have hpb : points (win (ball c (η : ℝ))) = ball c η := isOpen_ball.interior_eq
    have hbε : ball c (η : ℝ) ⊆ ball c ε := hsub _ h2.le
    have hcorr : ContinuousOn (correction k s β β' G a0) (ball c η) := by
      have hA (β1 : ℝ) (f : ℂ → ℂ) (hf : ContinuousOn f (ball c η))
          (hp : ∀ u ∈ ball c (η : ℝ), 0 < (f u * Complex.exp (-((β1 : ℝ) : ℂ) * Complex.I)).re) :
          ContinuousOn (fun u => argAt β1 (f u)) (ball c η) := by
        refine continuousOn_const.add fun u hu => ?_
        have h : ContinuousWithinAt (fun w => f w * Complex.exp (-((β1 : ℝ) : ℂ) * Complex.I)) (ball c η) u :=
          (hf u hu).mul continuousWithinAt_const
        exact ContinuousAt.comp_continuousWithinAt (f := fun w => f w * Complex.exp (-((β1 : ℝ) : ℂ) * Complex.I)) (x := u)
          (Complex.continuousAt_arg (Or.inl (hp u hu))) h
      exact (((hA β' G (hGdε.continuousOn.mono hbε) fun u hu => a14 u (hbε hu)).const_smul s).sub
        ((a12.1.mono hbε).const_smul (chi k))).sub
        ((hA β id continuousOn_id fun u hu => a13 u (hbε hu)).const_smul s)
    have hpull : pullAdd (win (ball c η)) G (correction k s β β' G a0) φ1 =
        pullAdd (win (ball c η)) G (correction k s β β' G a0) φ2 := by
      have hm : MapsTo G (points (win (ball c (η : ℝ)))) (points E) := by
        rw [hpb, hpE]; exact mapsTo_image _ _
      rw [← pullAdd_restrict_image hED (hpb.symm ▸ hGdε.mono hbε) (hpb.symm ▸ hGiε.mono hbε) hm
          (hpb.symm ▸ hcorr) φ1, he,
        pullAdd_restrict_image hED (hpb.symm ▸ hGdε.mono hbε) (hpb.symm ▸ hGiε.mono hbε) hm
          (hpb.symm ▸ hcorr) φ2]
    have hpb' : points (win (ball c' (η' : ℝ))) = ball c' η' := isOpen_ball.interior_eq
    have hsub' : ball c' (η' : ℝ) ⊆ G '' ball c δ := (ball_subset_ball h5.le).trans h11
    have hOE : win (ball c' (η' : ℝ)) ≤ E := fun w hw => by
      have hw' : w ∈ ball c' (η' : ℝ) := hpb' ▸ hw
      show w ∈ points E
      rw [hpE]; exact image_mono (ball_subset_ball h1.le) (hsub' hw')
    have hcont' : ContinuousOn (fun ζ => s * argAt β' ζ) (points (win (ball c' (η' : ℝ)))) := by
      rw [hpb']
      refine continuousOn_const.mul (continuousOn_const.add fun w hw => ?_)
      obtain ⟨u, hu, rfl⟩ := hsub' hw
      have hp := a14 u (hsub _ (h1.trans h2).le hu)
      have h : ContinuousWithinAt (fun w => w * Complex.exp (-((β' : ℝ) : ℂ) * Complex.I)) (ball c' η') (G u) :=
        continuousWithinAt_id.mul continuousWithinAt_const
      exact ContinuousAt.comp_continuousWithinAt (f := fun w => w * Complex.exp (-((β' : ℝ) : ℂ) * Complex.I)) (x := G u)
        (Complex.continuousAt_arg (Or.inl hp)) h
    have hray : ray k s β' (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) (G z) φ2 =
        ray k s β' (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) (G z) φ1 := by
      have hO : pullAdd (win (ball c' (η' : ℝ))) id (fun ζ => s * argAt β' ζ) φ2 =
          pullAdd (win (ball c' (η' : ℝ))) id (fun ζ => s * argAt β' ζ) φ1 := by
        have hm : MapsTo id (points (win (ball c' (η' : ℝ)))) (points E) := fun w hw => hOE hw
        rw [← pullAdd_restrict_image hED differentiableOn_id (injOn_id _) hm hcont' φ1, he,
          pullAdd_restrict_image hED differentiableOn_id (injOn_id _) hm hcont' φ2]
      unfold ray
      rw [hO]
    obtain ⟨R, hR, hRm, hr1', σ, hσ, hr2⟩ := hc1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 φ0
      (hφ0.trans hpull.symm)
    exact ⟨R, hR, hRm, hr1', σ, hσ, hray.trans hr2⟩
  set P : Fld E → Prop := fun h => ∀ φ' : Fld dWin, restrictField E φ' = h →
    ChartAt k s G a0 z c c' δ η ε δ' η' ε' β β' φ' with hP
  have hml : LocallyIntegrableOn (fun _ : ℂ => (0 : ℝ)) (points dWin) := locallyIntegrableOn_zero
  have := isProbabilityMeasure_gffLaw zbAdmissible_dWin hml
  have hP1 : ∀ᵐ h ∂(gffLaw dWin fun _ => 0).map (restrictField E), P h := by
    refine AeFactor.ae_map_of_ae hrm ?_
    filter_upwards [hplane] with φ1 hφ1 φ2 he
    exact hloc φ1 φ2 he.symm hφ1
  have hP2 := (hac1.trans hac2.2).ae_le hP1
  have hψm : Measurable (pullAdd E Gi β0 : Fld dWin → Fld E) := by
    exact N27_1.measurable_pullAdd_fixed (hGid.mono hEE1) (hGii.mono hEE1) (hGiD.mono_left hEE1) (hβc.mono hEE1)
  filter_upwards [ae_of_ae_map hψm.aemeasurable hP2] with φ hφ φ' hrel
  refine hφ φ' ?_
  have hpb : points (win (ball c (η : ℝ))) = ball c η := isOpen_ball.interior_eq
  have hbε : ball c (η : ℝ) ⊆ ball c ε := hsub _ h2.le
  have hbD : win (ball c (η : ℝ)) ≤ dWin := fun w hw => by
    have hw' : w ∈ ball c (η : ℝ) := by rwa [← hpb]
    show w ∈ points dWin
    rw [hDd]; exact hεD (hbε hw')
  have hGib : MapsTo Gi (points E) (points (win (ball c (η : ℝ)))) := fun w hw => by
    rw [hpE] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rw [hpb, hGiG u (hbε hu)]; exact hu
  have hGbD : MapsTo G (points (win (ball c (η : ℝ)))) (points dWin) := fun u hu =>
    hDd.symm ▸ hG1 (hε1 (hbε (hpb ▸ hu)))
  have hgc : ContinuousOn g (points (win (ball c (η : ℝ)))) :=
    (IGBlueprint.Lib.N25_2.continuousOn_of_harmonic (fun x hx => hg x hx)).mono (hpb.symm ▸ hbε.trans hε1)
  have hGdb : DifferentiableOn ℂ G (points (win (ball c (η : ℝ)))) := hpb.symm ▸ hGdε.mono hbε
  have hGib' : InjOn G (points (win (ball c (η : ℝ)))) := hpb.symm ▸ hGiε.mono hbε
  have hb := hrel c η (hbε.trans hB)
  symm
  rw [← pullAdd_restrict_image hbD (hGid.mono hEE1) (hGii.mono hEE1) hGib (hβc.mono hEE1) φ, hb,
    pullAdd_comp hGdb hGib' hGbD hgc (hGid.mono hEE1) (hGii.mono hEE1) hGib (hβc.mono hEE1) φ',
    ← IGBlueprint.Lib.N27_1.Q025.Items.Transfer.pullAdd_restrict hED φ']
  refine IGBlueprint.Lib.N27_1.Q025.Items.Transfer.pullAdd_congr (fun w hw => hGiG' w (hEE1 hw)) (fun w _ => ?_) φ'
  simp only [hβ0, add_neg_cancel]

/-- the chart change of one ray reads the branch `a0` only on the old window -/
theorem chartAt_congr {k s : ℝ} {G : ℂ → ℂ} {a0 a0' : ℂ → ℝ} {z c c' : ℂ} {δ η ε δ' η' ε' β β' : ℚ}
    {φ' : Fld dWin} (h : EqOn a0 a0' (ball c ε)) (hc : ChartAt k s G a0 z c c' δ η ε δ' η' ε' β β' φ') :
    ChartAt k s G a0' z c c' δ η ε δ' η' ε' β β' φ' := by
  intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 φ hφ
  have hL : Lift (ball c ε) G a0 := ⟨a12.1.congr h, fun u hu => h hu ▸ a12.2 u hu⟩
  refine hc a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 hL a13 a14 φ (hφ.trans ?_)
  have hpb : points (win (ball c η)) = ball c η := isOpen_ball.interior_eq
  refine IGBlueprint.Lib.N27_1.Q025.Items.Transfer.pullAdd_congr (fun w _ => rfl) (fun w hw => ?_) φ'
  rw [hpb] at hw
  have h2 : (η : ℝ) ≤ ε := by exact_mod_cast a2.le
  simp only [correction, h (ball_subset_ball h2 hw)]

/-- **All rational chart changes inside `U` hold for every field of the chart**, for almost every disk
field. -/
theorem ae_chartsIn_disk {k : ℝ} (hk : flowing k) (hpg : PlaneGraph (.flow k 0 0)) (s : ℝ) {G : ℂ → ℂ}
    {a0 g : ℂ → ℝ} {c0 : ℂ} {r0 r1 : ℝ} (hr : r0 ≤ r1) (h1D : ball c0 r1 ⊆ D)
    (hGd : DifferentiableOn ℂ G (ball c0 r1)) (hGi : InjOn G (ball c0 r1)) (hG1 : MapsTo G (ball c0 r1) D)
    (hg : Harmonic (ball c0 r1) g) (Z : ℕ → ℂ) {M : ℂ → ℝ} (hM : Harmonic (points dWin) M) :
    ∀ᵐ φ ∂gffLaw dWin M, ∀ φ' : Fld dWin,
      (∀ (x : ℂ) (ρ : ℝ), ball x ρ ⊆ ball c0 r0 →
        restrictField (win (ball x ρ)) φ = pullAdd (win (ball x ρ)) G g φ') →
      ChartsIn k s G a0 Z (ball c0 r0) φ' := by
  have H : ∀ᵐ φ ∂gffLaw dWin M, ∀ (n : ℕ) (x y x' y' δ η ε δ' η' ε' β β' : ℚ),
      Metric.ball ((x : ℂ) + (y : ℂ) * Complex.I) (ε : ℝ) ⊆ ball c0 r0 → ∀ φ' : Fld dWin,
      (∀ (x : ℂ) (ρ : ℝ), ball x ρ ⊆ ball c0 r0 →
        restrictField (win (ball x ρ)) φ = pullAdd (win (ball x ρ)) G g φ') →
      ChartAt k s G a0 (Z n) ((x : ℂ) + (y : ℂ) * Complex.I) ((x' : ℂ) + (y' : ℂ) * Complex.I)
        δ η ε δ' η' ε' β β' φ' := by
    simp only [ae_all_iff]
    intro n x y x' y' δ η ε δ' η' ε' β β' hB
    exact ae_chartAt_disk hk hpg s hr h1D hGd hGi hG1 hg _ _ _ δ η ε δ' η' ε' β β' hB hM
  filter_upwards [H] with φ hφ φ' hrel n c c' δ η ε δ' η' ε' β β' hc hc' hB
  obtain ⟨x, y, rfl⟩ := hc
  obtain ⟨x', y', rfl⟩ := hc'
  exact hφ n x y x' y' δ η ε δ' η' ε' β β' hB φ' hrel

/-- a closed disc of the punctured disk on which `f` is bounded by `R` has a margin -/
private theorem exists_margin {f : ℂ → ℂ} (hf : ContinuousOn f (D \ {0})) {c : ℂ} {r R : ℝ} (hr : 0 ≤ r)
    (h : closedBall c r ⊆ D \ {0}) (hR : ∀ u ∈ closedBall c r, ‖f u‖ < R) :
    ∃ r1, r < r1 ∧ ball c r1 ⊆ D \ {0} ∧ ∀ u ∈ ball c r1, ‖f u‖ < R := by
  have hD0 : IsOpen (D \ {0} : Set ℂ) := (show IsOpen D from isOpen_ball).sdiff isClosed_singleton
  have hW : IsOpen ((D \ {0}) ∩ (fun u => ‖f u‖) ⁻¹' Iio R) := hf.norm.isOpen_inter_preimage hD0 isOpen_Iio
  obtain ⟨d, hd, hsub⟩ := (isCompact_closedBall c r).exists_thickening_subset_open hW
    (fun u hu => ⟨h hu, hR u hu⟩)
  rw [thickening_closedBall hd hr] at hsub
  exact ⟨d + r, by linarith, fun u hu => (hsub hu).1, fun u hu => (hsub hu).2⟩

/-- **The field of every piece of a conformal chart of the punctured disk exists.** -/
theorem exists_rel_piece {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f (D \ {0})) (hfi : InjOn f (D \ {0}))
    (hf0 : ∀ u ∈ D \ {0}, f u ≠ 0) (a b : ℝ) {R : ℕ} {c0 : ℂ} {r0 : ℝ} {ℓ1 ℓ2 : ℂ → ℂ} (hR : 0 < R)
    (hcl : closedBall c0 r0 ⊆ D \ {0}) (hbd : ∀ u ∈ closedBall c0 r0, ‖f u‖ < R)
    (h1 : DifferentiableOn ℂ ℓ1 (ball c0 r0)) (h2 : DifferentiableOn ℂ ℓ2 (ball c0 r0))
    (e1 : ∀ u ∈ ball c0 r0, Complex.exp (ℓ1 u) = u / (f u / (R : ℂ)))
    (e2 : ∀ u ∈ ball c0 r0, deriv (fun v => f v / (R : ℂ)) u = Complex.exp (-(ℓ2 u))) (φ : Fld dWin) :
    ∃ φ' : Fld dWin, ∀ (c : ℂ) (η : ℝ), ball c η ⊆ ball c0 r0 → restrictField (win (ball c η)) φ =
      pullAdd (win (ball c η)) (fun v => f v / (R : ℂ)) (fun u => a * (ℓ2 u).im - b * (ℓ1 u).im) φ' := by
  by_cases hr0 : 0 < r0
  swap
  · refine ⟨φ, fun c η h => ?_⟩
    ext ψ
    have hpb : points (win (ball c η)) = ball c η := isOpen_ball.interior_eq
    have hψ : ψ = 0 := by
      ext y
      refine image_eq_zero_of_notMem_tsupport fun hy => ?_
      have hy1 : y ∈ points (win (ball c η)) := ψ.tsupport_subset hy
      rw [hpb] at hy1
      exact hr0 (pos_of_mem_ball (h hy1))
    rw [hψ, map_zero, map_zero]
  obtain ⟨r1, hr1, hsub, hbd1⟩ := exists_margin hfd.continuousOn hr0.le hcl hbd
  have hRc : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  set G : ℂ → ℂ := fun v => f v / (R : ℂ) with hG
  have hGd : DifferentiableOn ℂ G (ball c0 r1) := (hfd.mono hsub).div_const _
  have hGi : InjOn G (ball c0 r1) := fun x hx y hy e => hfi (hsub hx) (hsub hy) ((div_left_inj' hRc).1 e)
  have hG1 : MapsTo G (ball c0 r1) D := fun u hu => by
    show G u ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, hG]
    simp only [norm_div, Complex.norm_natCast]
    rw [div_lt_one (Nat.cast_pos.2 hR)]
    exact hbd1 u hu
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_correction_ext hr0 hr1.le hGd hGi
    (fun u hu => div_ne_zero (hf0 u (hsub hu)) hRc) (fun u hu => (hsub hu).2) h1 h2 e1 e2 a b
  obtain ⟨φ', h⟩ := exists_rel hr0 hr1 (hsub.trans sdiff_subset) hGd hGi hG1
    (g := fun u => (Φ u).im) (Complex.continuous_im.comp_continuousOn hΦ.continuousOn) φ
  refine ⟨φ', fun c η hc => (h c η hc).trans ?_⟩
  refine IGBlueprint.Lib.N27_1.Q025.Items.Transfer.pullAdd_congr (fun w _ => rfl) (fun w hw => ?_) φ'
  have hpb : points (win (ball c η)) = ball c η := isOpen_ball.interior_eq
  rw [hpb] at hw
  exact hΦe w (hc hw)

/-- **The chart changes on every piece of a conformal chart of the punctured disk**: for almost every disk
field, whatever the rational disc, the scale, the branches of the two logarithms and the field of the
piece. -/
theorem ae_chartsIn_piece {k : ℝ} (hk : flowing k) (hpg : PlaneGraph (.flow k 0 0)) (s : ℝ) {f : ℂ → ℂ}
    (hfd : DifferentiableOn ℂ f (D \ {0})) (hfi : InjOn f (D \ {0})) (hf0 : ∀ u ∈ D \ {0}, f u ≠ 0)
    (Z : ℕ → ℂ) {M : ℂ → ℝ} (hM : Harmonic (points dWin) M) :
    ∀ᵐ φ ∂gffLaw dWin M, ∀ (R : ℕ) (c0 : ℂ) (r0 : ℚ) (ℓ1 ℓ2 : ℂ → ℂ), 0 < R → ratPoint c0 →
      closedBall c0 r0 ⊆ D \ {0} → (∀ u ∈ closedBall c0 (r0 : ℝ), ‖f u‖ < R) →
      DifferentiableOn ℂ ℓ1 (ball c0 r0) → DifferentiableOn ℂ ℓ2 (ball c0 r0) →
      (∀ u ∈ ball c0 (r0 : ℝ), Complex.exp (ℓ1 u) = u / (f u / (R : ℂ))) →
      (∀ u ∈ ball c0 (r0 : ℝ), deriv (fun v => f v / (R : ℂ)) u = Complex.exp (-(ℓ2 u))) →
      ∀ φ' : Fld dWin,
        (∀ (c : ℂ) (η : ℝ), ball c η ⊆ ball c0 r0 → restrictField (win (ball c η)) φ =
          pullAdd (win (ball c η)) (fun v => f v / (R : ℂ)) (fun u => chi k * (ℓ2 u).im - s * (ℓ1 u).im) φ') →
        ChartsIn k s (fun v => f v / (R : ℂ)) (fun u => -(ℓ2 u).im) Z (ball c0 r0) φ' := by
  have H : ∀ (R : ℕ) (x y r0 : ℚ), ∀ᵐ φ ∂gffLaw dWin M, ∀ (ℓ1 ℓ2 : ℂ → ℂ), 0 < R →
      closedBall ((x : ℂ) + (y : ℂ) * Complex.I) r0 ⊆ D \ {0} →
      (∀ u ∈ closedBall ((x : ℂ) + (y : ℂ) * Complex.I) (r0 : ℝ), ‖f u‖ < R) →
      DifferentiableOn ℂ ℓ1 (ball ((x : ℂ) + (y : ℂ) * Complex.I) r0) →
      DifferentiableOn ℂ ℓ2 (ball ((x : ℂ) + (y : ℂ) * Complex.I) r0) →
      (∀ u ∈ ball ((x : ℂ) + (y : ℂ) * Complex.I) (r0 : ℝ), Complex.exp (ℓ1 u) = u / (f u / (R : ℂ))) →
      (∀ u ∈ ball ((x : ℂ) + (y : ℂ) * Complex.I) (r0 : ℝ),
        deriv (fun v => f v / (R : ℂ)) u = Complex.exp (-(ℓ2 u))) →
      ∀ φ' : Fld dWin,
        (∀ (c : ℂ) (η : ℝ), ball c η ⊆ ball ((x : ℂ) + (y : ℂ) * Complex.I) r0 →
          restrictField (win (ball c η)) φ = pullAdd (win (ball c η)) (fun v => f v / (R : ℂ))
            (fun u => chi k * (ℓ2 u).im - s * (ℓ1 u).im) φ') →
        ChartsIn k s (fun v => f v / (R : ℂ)) (fun u => -(ℓ2 u).im) Z
          (ball ((x : ℂ) + (y : ℂ) * Complex.I) r0) φ' := by
    intro R x y r0
    set c0 : ℂ := (x : ℂ) + (y : ℂ) * Complex.I with hc0
    by_cases hpre : 0 < R ∧ (0 : ℝ) < r0 ∧ closedBall c0 r0 ⊆ D \ {0} ∧
        ∀ u ∈ closedBall c0 (r0 : ℝ), ‖f u‖ < R
    swap
    · refine Eventually.of_forall fun φ ℓ1 ℓ2 hR hcl hbd _ _ _ _ φ' _ n c c' δ η ε δ' η' ε' β β' _ _ hB => ?_
      intro a1 a2 a3
      have hε : (0 : ℝ) < ε := (pos_of_mem_ball a3).trans (a1.trans a2)
      have hr0 : (0 : ℝ) < r0 := pos_of_mem_ball (hB (mem_ball_self hε))
      exact absurd ⟨hR, hr0, hcl, hbd⟩ hpre
    obtain ⟨hR, hr0, hcl, hbd⟩ := hpre
    obtain ⟨r1, hr1, hsub, hbd1⟩ := exists_margin hfd.continuousOn hr0.le hcl hbd
    have hr10 : (0 : ℝ) < r1 := hr0.trans hr1
    have hRc : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
    set G : ℂ → ℂ := fun v => f v / (R : ℂ) with hG
    have hGd : DifferentiableOn ℂ G (ball c0 r1) := (hfd.mono hsub).div_const _
    have hGi : InjOn G (ball c0 r1) := fun a ha b hb e =>
      hfi (hsub ha) (hsub hb) ((div_left_inj' hRc).1 e)
    have hG1 : MapsTo G (ball c0 r1) D := fun u hu => by
      show G u ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, hG]
      simp only [norm_div, Complex.norm_natCast]
      rw [div_lt_one (Nat.cast_pos.2 hR)]
      exact hbd1 u hu
    have hG0 (u : ℂ) (hu : u ∈ ball c0 r1) : G u ≠ 0 := div_ne_zero (hf0 u (hsub hu)) hRc
    have hd0 (u : ℂ) (hu : u ∈ ball c0 r1) : deriv G u ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hGd hGi hu
    obtain ⟨L1, hL1, f1⟩ := exists_log_of_ball hr10 (h := fun u => u / G u)
      (differentiableOn_id.div hGd hG0) (fun u hu => div_ne_zero (hsub hu).2 (hG0 u hu))
    obtain ⟨L2, hL2, f2⟩ := exists_log_of_ball hr10 (h := fun u => (deriv G u)⁻¹)
      ((hGd.deriv isOpen_ball).inv hd0) (fun u hu => inv_ne_zero (hd0 u hu))
    set T : ℂ := 2 * (Real.pi : ℂ) * Complex.I with hT
    set g : ℤ → ℤ → ℂ → ℝ := fun m n u => chi k * (L2 u + n * T).im - s * (L1 u + m * T).im with hg
    set a : ℤ → ℂ → ℝ := fun n u => -(L2 u + n * T).im with ha
    have hgh (m n : ℤ) : Harmonic (ball c0 r1) (g m n) := by
      intro z hz
      have han : DifferentiableOn ℂ (fun u => (chi k : ℂ) * (L2 u + n * T) - (s : ℂ) * (L1 u + m * T))
          (ball c0 r1) := ((hL2.add_const _).const_mul _).sub ((hL1.add_const _).const_mul _)
      have h := (han.analyticAt (isOpen_ball.mem_nhds hz)).harmonicAt_im
      have e : (fun u => ((chi k : ℂ) * (L2 u + n * T) - (s : ℂ) * (L1 u + m * T)).im) = g m n := by
        funext u
        simp only [hg, Complex.sub_im, Complex.im_ofReal_mul]
      exact e ▸ h
    have hmn : ∀ᵐ φ ∂gffLaw dWin M, ∀ m n : ℤ, ∀ φ' : Fld dWin,
        (∀ (x : ℂ) (ρ : ℝ), ball x ρ ⊆ ball c0 r0 →
          restrictField (win (ball x ρ)) φ = pullAdd (win (ball x ρ)) G (g m n) φ') →
        ChartsIn k s G (a n) Z (ball c0 r0) φ' := by
      simp only [ae_all_iff]
      intro m n
      exact ae_chartsIn_disk hk hpg s hr1.le (hsub.trans sdiff_subset) hGd hGi hG1 (hgh m n) Z hM
    filter_upwards [hmn] with φ hφ ℓ1 ℓ2 _ _ _ h1 h2 e1 e2 φ' hrel
    have hsub0 : ball c0 (r0 : ℝ) ⊆ ball c0 r1 := ball_subset_ball hr1.le
    have hc0m : c0 ∈ ball c0 (r0 : ℝ) := mem_ball_self hr0
    have key (ℓ L : ℂ → ℂ) (h : DifferentiableOn ℂ ℓ (ball c0 r0)) (hL : DifferentiableOn ℂ L (ball c0 r1))
        (e : ∀ u ∈ ball c0 (r0 : ℝ), Complex.exp (ℓ u) = Complex.exp (L u)) :
        ∃ m : ℤ, ∀ u ∈ ball c0 (r0 : ℝ), ℓ u = L u + m * T := by
      have h3 : Complex.exp (ℓ c0 - L c0) = 1 := by
        rw [Complex.exp_sub, e c0 hc0m, div_self (Complex.exp_ne_zero _)]
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h3
      refine ⟨m, fun u hu => ?_⟩
      have h4 := sub_eq_of_exp_eq hr0 h (hL.mono hsub0) e u hu
      rw [hm] at h4
      linear_combination h4
    obtain ⟨m, hm⟩ := key ℓ1 L1 h1 hL1 fun u hu => by rw [e1 u hu, f1 u (hsub0 hu)]
    obtain ⟨n, hn⟩ := key ℓ2 L2 h2 hL2 fun u hu => by
      rw [f2 u (hsub0 hu), e2 u hu, ← Complex.exp_neg, neg_neg]
    have hrel' : ∀ (x : ℂ) (ρ : ℝ), ball x ρ ⊆ ball c0 r0 →
        restrictField (win (ball x ρ)) φ = pullAdd (win (ball x ρ)) G (g m n) φ' := by
      intro x ρ hx
      refine (hrel x ρ hx).trans (IGBlueprint.Lib.N27_1.Q025.Items.Transfer.pullAdd_congr
        (fun w _ => rfl) (fun w hw => ?_) φ')
      have hpb : points (win (ball x ρ)) = ball x ρ := isOpen_ball.interior_eq
      rw [hpb] at hw
      simp only [hg, hm w (hx hw), hn w (hx hw)]
    intro j c c' δ η ε δ' η' ε' β β' hc hc' hB
    refine chartAt_congr (a0 := a n) (fun u hu => ?_) (hφ m n φ' hrel' j c c' δ η ε δ' η' ε' β β' hc hc' hB)
    simp only [ha, hn u (hB hu)]
  have H' : ∀ᵐ φ ∂gffLaw dWin M, ∀ (R : ℕ) (x y r0 : ℚ), ∀ (ℓ1 ℓ2 : ℂ → ℂ), 0 < R →
      closedBall ((x : ℂ) + (y : ℂ) * Complex.I) r0 ⊆ D \ {0} →
      (∀ u ∈ closedBall ((x : ℂ) + (y : ℂ) * Complex.I) (r0 : ℝ), ‖f u‖ < R) →
      DifferentiableOn ℂ ℓ1 (ball ((x : ℂ) + (y : ℂ) * Complex.I) r0) →
      DifferentiableOn ℂ ℓ2 (ball ((x : ℂ) + (y : ℂ) * Complex.I) r0) →
      (∀ u ∈ ball ((x : ℂ) + (y : ℂ) * Complex.I) (r0 : ℝ), Complex.exp (ℓ1 u) = u / (f u / (R : ℂ))) →
      (∀ u ∈ ball ((x : ℂ) + (y : ℂ) * Complex.I) (r0 : ℝ),
        deriv (fun v => f v / (R : ℂ)) u = Complex.exp (-(ℓ2 u))) →
      ∀ φ' : Fld dWin,
        (∀ (c : ℂ) (η : ℝ), ball c η ⊆ ball ((x : ℂ) + (y : ℂ) * Complex.I) r0 →
          restrictField (win (ball c η)) φ = pullAdd (win (ball c η)) (fun v => f v / (R : ℂ))
            (fun u => chi k * (ℓ2 u).im - s * (ℓ1 u).im) φ') →
        ChartsIn k s (fun v => f v / (R : ℂ)) (fun u => -(ℓ2 u).im) Z
          (ball ((x : ℂ) + (y : ℂ) * Complex.I) r0) φ' := by
    simp only [ae_all_iff (ι := ℕ), ae_all_iff (ι := ℚ)]
    intro R x y r0
    exact H R x y r0
  filter_upwards [H'] with φ hφ R c0 r0 ℓ1 ℓ2 hR hc0
  obtain ⟨x, y, rfl⟩ := hc0
  exact hφ R x y r0 ℓ1 ℓ2 hR

end IGBlueprint.Lib.N79_1DiskCharts
