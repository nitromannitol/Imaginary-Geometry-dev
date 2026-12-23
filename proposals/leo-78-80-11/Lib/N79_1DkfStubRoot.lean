import IGBlueprint.Lib.N79_1DkfStubDefs
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N27_5PlainSample
import IGBlueprint.Lib.N23_1FinFlow

/-! Taken over from the other group: `IGBlueprint/Lib/N79_1StubRoot.lean`, branch `group-a/open-pieces`, commit a7d34a9e, text and names unchanged. -/


/-!
# 79.1, piece (b): `stub_along` from three named parts

`PartLine`  : facts on the sample which have no field in them (the chart is injective, it carries the inward
              line to the plane line, the radial driver generates).
`PartField` : near a point of the line, the disk field of the piece with the angular term of the line is the
              regular field of the plane, pulled back by `ζ ↦ R ζ`, plus the angular term and the constant of
              the sheet on which the line is.
`PartFollow`: the plane statement. The line follows rays of angle `0` of every such field.

`stubAlong_of` proves `StubAlong` from the three.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.QLines

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1ChartClause IGBlueprint.Lib.N79_1FollowedTransfer
  IGBlueprint.Lib.N79_1RadialRay IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin RadSew
open IGBlueprint.Lib.N20_0 (PlaneRecord)

noncomputable section

/-- the chart of the record of the sample at capacity time one -/
abbrev sChart (p : PairParameters) (x : PlaneRay × WPField (planeSeed p).r) : ℂ → ℂ :=
  recChart (x.1.record p.ρ 1)

/-- the plane line after capacity time one, divided by `R` -/
def sLine (x : ℝ → ℂ) (R : ℕ) (r : ℝ≥0) : ℂ := x (1 + (r : ℝ)) / (R : ℂ)

/-- **Part 1.** -/
def PartLine (p : PairParameters) : Prop :=
  ∀ᵐ x ∂entrance (planeSeed p), InjOn (sChart p x) (D \ {0}) ∧
    (∀ r : ℝ≥0, 0 < r → radialTip (x.1.inward 1).W r ∈ D \ {0} →
      sChart p x (radialTip (x.1.inward 1).W r) = x.1.η (1 + (r : ℝ))) ∧
    AllGen (x.1.inward 1).W

/-- **Part 2.** -/
def PartField (p : PairParameters) (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) : Prop :=
  ∀ᵐ x ∂entrance (planeSeed p), ∀ P : Piece, P.Ok (sChart p x) → ∀ φ' : DiskField,
    P.Rel (sChart p x) p.q ((x.1.record p.ρ 1).2.2.strength p.q)
      (stubField p ℓ (x.1.record p.ρ 1) (x.1.rechart (planeSeed p) 1 x.2)) φ' →
    ∀ t : ℝ≥0, 0 < t → radialTip (x.1.inward 1).W t ∈ P.B →
      ∃ (a0 : ℂ) (ρ0 : ℝ) (lg : ℂ → ℂ) (m j : ℤ) (ψ : DiskField), 0 < ρ0 ∧
        P.path (sChart p x) (x.1.inward 1) t ∈ Metric.ball a0 ρ0 ∧
        Metric.ball a0 ρ0 ⊆ P.G (sChart p x) '' P.B ∧ Metric.ball a0 ρ0 ⊆ D \ {0} ∧
        DifferentiableOn ℂ lg (Metric.ball ((P.R : ℂ) * a0) (P.R * ρ0)) ∧
        (∀ z ∈ Metric.ball ((P.R : ℂ) * a0) (P.R * ρ0), Complex.exp (lg z) = z) ∧
        (∀ i : ℤ, (x.1.addIndex i).aligned (planeSeed p) x.2.rep →
          (⟨0, lg⟩ : Sheet).marked ⊤ (x.1.addIndex i).sequence (1 + (t : ℝ)) m) ∧
        ∀ (c : ℂ) (ρ : ℝ), Metric.ball c ρ ⊆ Metric.ball a0 ρ0 →
          restrictField (win (Metric.ball c ρ)) ψ =
            pullAdd (win (Metric.ball c ρ)) (fun ζ => (P.R : ℂ) * ζ)
              (fun ζ => -(planeSeed p).A * (lg ((P.R : ℂ) * ζ)).im + m * (planeSeed p).r +
                j * (Seed.flow p.q 0 0).r) x.2.rep ∧
          diskAngular ((x.1.record p.ρ 1).2.2.strength p.q) (P.angle (x.1.inward 1) t)
            (win (Metric.ball c ρ)) φ' = restrictField (win (Metric.ball c ρ)) ψ

/-- the line `γ` follows, near the time `t`, rays of angle `0` of the field `ψ` from the points of `Z` -/
def Follows (k : ℝ) (Ω : Set ℂ) (Z : ℕ → ℂ) (γ : ℝ≥0 → ℂ) (ψ : DiskField) (t : ℝ≥0) : Prop :=
  ∀ N ∈ 𝓝 (γ t), ∀ e : ℝ, 0 < e →
    ∃ (n : ℕ) (c : ℂ) (δ η ε : ℚ) (a b : ℝ), ratPoint c ∧ δ < η ∧ η < ε ∧ Metric.ball c ε ⊆ N ∩ Ω ∧
      Z n ∈ Metric.ball c δ ∧ 0 < a ∧ a < t ∧ (t : ℝ) < b ∧ t - e < a ∧ b < t + e ∧
      (Curve.ofFun fun u => pt (γ (a + (b - a) * u).toNNReal)).subarc
        (ray k 0 0 (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) (Z n) ψ)

/-- **Part 3.** -/
def PartFollow (p : PairParameters) (w : ℕ → ℂ) : Prop :=
  ∀ᵐ x ∂entrance (planeSeed p), ∀ R : ℕ, 0 < R →
    ∀ (a0 : ℂ) (ρ0 : ℝ) (lg : ℂ → ℂ) (m j : ℤ) (ψ : DiskField), Metric.ball a0 ρ0 ⊆ D \ {0} →
      DifferentiableOn ℂ lg (Metric.ball ((R : ℂ) * a0) (R * ρ0)) →
      (∀ z ∈ Metric.ball ((R : ℂ) * a0) (R * ρ0), Complex.exp (lg z) = z) →
      ∀ t : ℝ≥0, 0 < t → sLine x.1.η R t ∈ Metric.ball a0 ρ0 →
        (∀ i : ℤ, (x.1.addIndex i).aligned (planeSeed p) x.2.rep →
          (⟨0, lg⟩ : Sheet).marked ⊤ (x.1.addIndex i).sequence (1 + (t : ℝ)) m) →
        (∀ (c : ℂ) (ρ : ℝ), Metric.ball c ρ ⊆ Metric.ball a0 ρ0 →
          restrictField (win (Metric.ball c ρ)) ψ =
            pullAdd (win (Metric.ball c ρ)) (fun ζ => (R : ℂ) * ζ)
              (fun ζ => -(planeSeed p).A * (lg ((R : ℂ) * ζ)).im + m * (planeSeed p).r +
                j * (Seed.flow p.q 0 0).r) x.2.rep) →
        Follows p.q (Metric.ball a0 ρ0) (fun n => w n / (R : ℂ)) (sLine x.1.η R) ψ t

/-- on the half plane of the branch the argument is within `π/2` of the branch angle, hence two near branches agree -/
theorem argAt_eq {β β' : ℝ} {u : ℂ} (h : 0 < (u * Complex.exp (-(β : ℂ) * Complex.I)).re)
    (h' : 0 < (u * Complex.exp (-(β' : ℂ) * Complex.I)).re) (hb : |β - β'| < 1) :
    argAt β u = argAt β' u := by
  have hu : u ≠ 0 := by rintro rfl; simp at h
  have key : ∀ γ : ℝ, 0 < (u * Complex.exp (-(γ : ℂ) * Complex.I)).re →
      |argAt γ u - γ| < π / 2 ∧ (argAt γ u : Real.Angle) = (Complex.arg u : Real.Angle) := by
    intro γ hγ
    have he : u * Complex.exp (-(γ : ℂ) * Complex.I) ≠ 0 := mul_ne_zero hu (Complex.exp_ne_zero _)
    refine ⟨?_, ?_⟩
    · unfold argAt
      rw [add_sub_cancel_left]
      exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hγ)
    · unfold argAt
      have h2 : (Complex.arg (Complex.exp (-(γ : ℂ) * Complex.I)) : Real.Angle) = ((-γ : ℝ) : Real.Angle) := by
        rw [show -(γ : ℂ) * Complex.I = ((-γ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod]
      rw [Real.Angle.coe_add, Complex.arg_mul_coe_angle hu (Complex.exp_ne_zero _), h2, Real.Angle.coe_neg]
      abel
  obtain ⟨h1, h2⟩ := key β h
  obtain ⟨h3, h4⟩ := key β' h'
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (h2.trans h4.symm)
  have hpi := Real.pi_gt_three
  have hlt : |argAt β u - argAt β' u| < 2 * π := by
    have a1 := abs_lt.1 h1
    have a3 := abs_lt.1 h3
    have a5 := abs_lt.1 hb
    rw [abs_lt]
    constructor <;> linarith [a1.1, a1.2, a3.1, a3.2, a5.1, a5.2]
  rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
  have hk0 : |(k : ℝ)| < 1 := by
    by_contra hc
    have h1k : (1 : ℝ) ≤ |(k : ℝ)| := not_lt.1 hc
    nlinarith [Real.two_pi_pos]
  have : k = 0 := by
    have : |k| < 1 := by exact_mod_cast hk0
    exact Int.abs_lt_one_iff.1 this
  subst this
  simp at hk
  linarith

/-- near a point `v` written as a positive multiple of `e^{iθ}` every angle near `θ` has `v`'s disc in its half
plane -/
theorem half_of_near {v ζ : ℂ} {r θ β : ℝ} (hr : 0 < r) (hv : v = r * Complex.exp (θ * Complex.I))
    (hζ : ‖ζ - v‖ < r / 2) (hβ : |β - θ| < 1 / 2) : 0 < (ζ * Complex.exp (-(β : ℂ) * Complex.I)).re := by
  have hu : ‖Complex.exp (-(β : ℂ) * Complex.I)‖ = 1 := by
    rw [show -(β : ℂ) * Complex.I = ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have h1 : (v * Complex.exp (-(β : ℂ) * Complex.I)).re = r * Real.cos (θ - β) := by
    rw [hv, mul_assoc, ← Complex.exp_add,
      show (θ : ℂ) * Complex.I + -(β : ℂ) * Complex.I = ((θ - β : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have h2 : ‖(ζ - v) * Complex.exp (-(β : ℂ) * Complex.I)‖ < r / 2 := by rwa [norm_mul, hu, mul_one]
  have h3 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h2)).1
  have h4 : 1 / 2 < Real.cos (θ - β) := by
    have := Real.one_sub_sq_div_two_le_cos (x := θ - β)
    have a := abs_lt.1 hβ
    nlinarith [a.1, a.2]
  have h5 : ζ * Complex.exp (-(β : ℂ) * Complex.I) =
      v * Complex.exp (-(β : ℂ) * Complex.I) + (ζ - v) * Complex.exp (-(β : ℂ) * Complex.I) := by ring
  rw [h5, Complex.add_re, h1]
  nlinarith

/-- a curve only reads its function on the unit interval -/
theorem ofFun_on {f g : ℝ → Sph} (h : ∀ u : ℝ, u ∈ Icc (0 : ℝ) 1 → f u = g u) : Curve.ofFun f = Curve.ofFun g := by
  unfold Curve.ofFun
  congr 2
  funext q
  exact propext (forall_congr' fun u => by rw [h u u.2])

/-- **`stub_along` from the three parts.** -/
theorem stubAlong_of (p : PairParameters) (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField)
    (w : ℕ → ℂ) (h1 : PartLine p) (h2 : PartField p ℓ) (h3 : PartFollow p w) : StubAlong p ℓ w := by
  filter_upwards [h1, h2, h3] with x hL hF hP P hok φ' hrel t ht htB
  obtain ⟨hinj, hcar, hA⟩ := hL
  have hok' := hok
  obtain ⟨hR, -, hcl, hlt, hd1, -, hexp, -⟩ := hok
  have hR0 : (P.R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  set f := sChart p x with hf
  set W := (x.1.inward 1).W with hW
  set θ : ℝ≥0 → ℝ := P.angle (x.1.inward 1) with hθ
  set γ : ℝ≥0 → ℂ := P.path f (x.1.inward 1) with hγ
  change ∀ u ∈ P.B, Complex.exp (P.ℓ1 u) = u / P.G f u at hexp
  have hBD : P.B ⊆ D \ {0} := Metric.ball_subset_closedBall.trans hcl
  obtain ⟨a0, ρ0, lg, m, j, ψ, hρ0, hmem, hsub, hD, hlg, hex, hmk, hψ⟩ := hF P hok' φ' hrel t ht htB
  change γ t ∈ Metric.ball a0 ρ0 at hmem
  have htip : Continuous (radialTip W) := by
    have h := hA.tip 0
    have e : shiftW W 0 = W := by
      funext s; simp [shiftW]
    rwa [e] at h
  have hBo : IsOpen P.B := Metric.isOpen_ball
  -- the line and its angle near `t`
  have hnear : ∀ᶠ r in 𝓝 t, radialTip W r ∈ P.B ∧ 0 < r :=
    Filter.Eventually.and (htip.continuousAt.preimage_mem_nhds (hBo.mem_nhds htB)) (Ioi_mem_nhds ht)
  have hline : ∀ r : ℝ≥0, radialTip W r ∈ P.B → 0 < r → γ r = sLine x.1.η P.R r := by
    intro r hr hr0
    change f (radialTip W r) / (P.R : ℂ) = x.1.η (1 + (r : ℝ)) / (P.R : ℂ)
    exact congrArg (fun v : ℂ => v / (P.R : ℂ)) (hcar r hr0 (hBD hr))
  have hpol : ∀ r : ℝ≥0, radialTip W r ∈ P.B →
      ∃ ρ : ℝ, 0 < ρ ∧ γ r = ρ * Complex.exp (θ r * Complex.I) := by
    intro r hr
    have hg : diskGenerated W r := by
      have h := hA.gen 0 r
      have e : shiftW W 0 = W := by
        funext s; simp [shiftW]
      rwa [e] at h
    have hc := radialCoverTip_exp hA.cont hg
    have he := hexp _ hr
    have hu0 : radialTip W r ≠ 0 := fun h => (hBD hr).2 h
    have hG : P.G f (radialTip W r) = radialTip W r * Complex.exp (-(P.ℓ1 (radialTip W r))) := by
      have hG0 : P.G f (radialTip W r) ≠ 0 := by
        intro h0
        rw [h0, div_zero] at he
        exact Complex.exp_ne_zero _ he
      rw [Complex.exp_neg, he]
      field_simp
    refine ⟨Real.exp (-(radialCoverTip W r).im - (P.ℓ1 (radialTip W r)).re), Real.exp_pos _, ?_⟩
    change P.G f (radialTip W r) = _
    rw [hG]
    conv_lhs => arg 1; rw [← hc]
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    change _ = _ + (((radialCoverTip W r).re - (P.ℓ1 (radialTip W r)).im : ℝ) : ℂ) * Complex.I
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  have hθc : ContinuousAt θ t := by
    have hc : ContinuousAt (fun r => (radialCoverTip W r).re) t :=
      Complex.continuous_re.continuousAt.comp (continuous_coverTip hA).continuousAt
    have hl : ContinuousAt (fun r => (P.ℓ1 (radialTip W r)).im) t :=
      Complex.continuous_im.continuousAt.comp
        (ContinuousAt.comp (g := P.ℓ1) ((hd1.differentiableAt (hBo.mem_nhds htB)).continuousAt)
          htip.continuousAt)
    exact hc.sub hl
  intro N hN e he
  obtain ⟨ρv, hρv, hv⟩ := hpol t htB
  have hN' : N ∩ Metric.ball (γ t) (ρv / 2) ∈ 𝓝 (γ t) :=
    inter_mem hN (Metric.ball_mem_nhds _ (half_pos hρv))
  -- a short time interval on which the tip stays in the disc and the angle stays near `θ t`
  have hθn : ∀ᶠ r in 𝓝 t, dist (θ r) (θ t) < min (e / 2) (1 / 4) :=
    Metric.tendsto_nhds.1 hθc.tendsto _ (lt_min (half_pos he) (by norm_num))
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 (hnear.and hθn)
  have hsub' : Metric.ball a0 ρ0 ⊆ D \ {0} := hD
  have hfol := hP P.R hR a0 ρ0 lg m j ψ hD hlg hex t ht (by rw [← hline t htB ht]; exact hmem) hmk
    (fun c ρ h => (hψ c ρ h).1)
  have hN'' : N ∩ Metric.ball (γ t) (ρv / 2) ∈ 𝓝 (sLine x.1.η P.R t) := by
    rw [← hline t htB ht]; exact hN'
  obtain ⟨n, c, δ, η, ε, a, b, hc, hδη, hηε, hcsub, hZ, ha0, hat, htb, hae, hbe, hsa⟩ :=
    hfol _ hN'' (min e (d / 2)) (lt_min he (half_pos hd))
  have hme : min e (d / 2) ≤ e := min_le_left _ _
  have hmd : min e (d / 2) ≤ d / 2 := min_le_right _ _
  -- times in `[a, b]`
  have htime : ∀ s : ℝ, a ≤ s → s ≤ b → dist (s.toNNReal) t < d := by
    intro s has hsb
    have hs0 : 0 ≤ s := ha0.le.trans has
    rw [NNReal.dist_eq, Real.coe_toNNReal s hs0, abs_lt]
    constructor <;> linarith
  have haθ := (hball (htime a le_rfl (hat.trans htb).le)).2
  rw [Real.dist_eq] at haθ
  -- the rational branch angle
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn (show θ t - min (e / 2) (1 / 4) < θ t + min (e / 2) (1 / 4) by
    have : 0 < min (e / 2) (1 / 4 : ℝ) := lt_min (half_pos he) (by norm_num)
    linarith)
  have hβt : |(β : ℝ) - θ t| < min (e / 2) (1 / 4) := by
    rw [abs_lt]; constructor <;> linarith
  have hmin1 : min (e / 2) (1 / 4 : ℝ) ≤ e / 2 := min_le_left _ _
  have hmin2 : min (e / 2) (1 / 4 : ℝ) ≤ 1 / 4 := min_le_right _ _
  have hβa : |(β : ℝ) - θ a.toNNReal| < e := by
    have := abs_sub_le (β : ℝ) (θ t) (θ a.toNNReal)
    rw [abs_sub_comm (θ t)] at this
    linarith
  have hhalf : ∀ ζ ∈ Metric.ball c ε, ∀ β' : ℝ, |β' - θ t| < 1 / 2 →
      0 < (ζ * Complex.exp (-(β' : ℂ) * Complex.I)).re := by
    intro ζ hζ β' hβ'
    have h := (hcsub hζ).1.2
    rw [Metric.mem_ball, dist_eq_norm] at h
    exact half_of_near hρv hv h hβ'
  have hηsub : Metric.ball c (η : ℝ) ⊆ Metric.ball c ε :=
    Metric.ball_subset_ball (by exact_mod_cast hηε.le)
  have hηΩ : Metric.ball c (η : ℝ) ⊆ Metric.ball a0 ρ0 := hηsub.trans fun ζ h => (hcsub h).2
  -- the ray of `φ'` with the branch `β` is the ray of `ψ` with angle zero
  have hray : ∀ s : ℝ, ray p.q s β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε))
        (P.pts f w n) φ' = ray p.q s β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε))
        (P.pts f w n) φ' := fun _ => rfl
  have hpts : P.pts f w n = w n / (P.R : ℂ) := by
    obtain ⟨u, hu, huw⟩ : w n / (P.R : ℂ) ∈ P.G f '' P.B :=
      hsub (hcsub (Metric.ball_subset_ball (by exact_mod_cast (hδη.trans hηε).le) hZ)).2
    have hfu : f u = w n := by
      have : f u / (P.R : ℂ) = w n / (P.R : ℂ) := huw
      exact (div_left_inj' hR0).1 this
    have himg : w n ∈ f '' (D \ {0}) := ⟨u, hBD hu, hfu⟩
    have hinv : diskPts f w n = u := by
      unfold diskPts
      rw [if_pos himg, ← hfu]
      exact hinj.leftInvOn_invFunOn (hBD hu)
    unfold Piece.pts
    rw [hinv, if_pos hu]
    exact huw
  have hcurve : (Curve.ofFun fun u => pt (γ (a + (b - a) * u).toNNReal)) =
      Curve.ofFun fun u => pt (sLine x.1.η P.R (a + (b - a) * u).toNNReal) := by
    refine ofFun_on fun u h01' => ?_
    have h01 : 0 ≤ u ∧ u ≤ 1 := h01'
    have hab : 0 ≤ b - a := by linarith
    have has : a ≤ a + (b - a) * u := le_add_of_nonneg_right (mul_nonneg hab h01.1)
    have hsb : a + (b - a) * u ≤ b := by
      have := mul_le_mul_of_nonneg_left h01.2 hab
      linarith
    have h := (hball (htime _ has hsb)).1
    exact congrArg pt (hline _ h.1 h.2)
  have hrayeq : ray p.q ((x.1.record p.ρ 1).2.2.strength p.q) β (win (Metric.ball c δ)) (win (Metric.ball c η))
        (win (Metric.ball c ε)) (P.pts f w n) φ' =
      ray p.q 0 0 (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) (w n / (P.R : ℂ)) ψ := by
    set s := (x.1.record p.ρ 1).2.2.strength p.q with hs
    have hsubD : points (win (Metric.ball c (η : ℝ))) ⊆ points dWin := by
      rw [N79_1.points_disc]
      intro ζ h
      have h' := (hD (hηΩ h)).1
      change ζ ∈ interior D
      have : IsOpen D := by
        have e : D = Metric.ball (0 : ℂ) 1 := by
          ext z; simp [D]
        rw [e]; exact Metric.isOpen_ball
      rwa [this.interior_eq]
    have hfield : pullAdd (win (Metric.ball c (η : ℝ))) id (fun ζ => s * argAt β ζ) φ' =
        pullAdd (win (Metric.ball c (η : ℝ))) id (fun ζ => 0 * argAt 0 ζ) ψ := by
      have hr : pullAdd (win (Metric.ball c (η : ℝ))) id (fun ζ => 0 * argAt 0 ζ) ψ =
          restrictField (win (Metric.ball c (η : ℝ))) ψ := by
        exact N27_5.pullAdd_id_gen (U := dWin) hsubD (fun ζ => 0 * argAt 0 ζ) (fun _ => zero_mul _) ψ
      have hl : diskAngular s (θ t) (win (Metric.ball c (η : ℝ))) φ' =
          pullAdd (win (Metric.ball c (η : ℝ))) id (fun ζ => s * argAt β ζ) φ' := by
        refine N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun ζ h => ?_) φ'
        rw [N79_1.points_disc] at h
        change s * argAt (θ t) ζ = s * argAt β ζ
        have hβh : |(β : ℝ) - θ t| < 1 / 2 := by linarith
        rw [argAt_eq (hhalf ζ (hηsub h) (θ t) (by simp)) (hhalf ζ (hηsub h) β hβh)
          (by rw [abs_sub_comm]; linarith)]
      rw [hr, ← hl]
      exact (hψ c η hηΩ).2
    rw [hpts]
    unfold ray
    rw [hfield]
  refine ⟨n, c, δ, η, ε, β, a, b, hc, hδη, hηε, fun ζ h => ⟨(hcsub h).1.1, hsub (hcsub h).2⟩, ?_, ha0, hat, htb,
    by linarith, by linarith, hβa, fun ζ h => hhalf ζ h β (by linarith), ?_⟩
  · rw [hpts]; exact hZ
  · rw [hcurve, hrayeq]; exact hsa


end

end IGBlueprint.QLines
