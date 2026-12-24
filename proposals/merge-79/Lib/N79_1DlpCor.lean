import IGBlueprint.Lib.N79_1DlpCrv
import IGBlueprint.Lib.N79_1DlpFld
import IGBlueprint.Lib.N79_1DlpChg
import IGBlueprint.Lib.N79_1HitPocketRoot

/-!
# Node 79.1, change of coordinates in a pocket: the sample at the force mark

`core`: the common part of `PocketTransfer` and `PocketTransferLow`. The pocket `P` begins at the point `i tp` for which the force mark of `J` stands; one of
its rays is on the old edge, the other on the grown piece. The curve of the pocket is line 2, and its field is the field of `I` at the angle of line 2.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N79_1Dlp

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Root79Tail IGBlueprint.Root79Line2 IGBlueprint.Root79Transport
open IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N62_4
open IGBlueprint.Lib.N79_1RingEdge

variable {p : PairParameters} {I J : AnnularCut} {A B C c₁ y : Curve} {T T₀ x tp : ℝ} {Φ Φc : ℂ → ℂ} {P : Pocket}

/-- What the planar part gives. -/
structure Loc (A c₁ y B : Curve) (P : Pocket) (T T₀ x tp : ℝ) : Prop where
  ent : Ent c₁ P (x - tp)
  past : Pasted c₁ y P.side
  zin : ∃ r > (0:ℝ), ∀ w ∈ Zt A T, ‖w - (tp:ℂ) * Complex.I‖ < r → ∃ z, pt z ∈ c₁.trace ∧ toS x z = w
  zarc : ∃ r > (0:ℝ), ∀ s ∈ Ico P.first (P.first + r), ∀ z, c₁.run s = pt z → toS x z ∈ Zt A T
  two : ∃ s₂ ∈ unitInterval, y.run s₂ = realPt (x - tp) ∧ ∀ δ > (0:ℝ), ∃ r > (0:ℝ), ∀ s ∈ Ico s₂ (s₂ + r), s ∈ unitInterval → ∀ z, y.run s = pt z →
    ∃ b ∈ Icc T₀ 1, b < T₀ + δ ∧ B.run b = pt (toS x z)

theorem hbar_of {ζ : ℂ} (h : ζ ∈ QuantumZipper.H) : ζ ∈ QuantumZipper.Hbar := show 0 ≤ ζ.im from (show 0 < ζ.im from h).le

/-- The chart of the pocket, read in the strip. -/
theorem pocket_read (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) (L : Loc A c₁ y B P T T₀ x tp) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0:ℝ), ContinuousOn (fun ζ => toS x (localCoord P.chart ζ)) (QuantumZipper.Hbar ∩ ball (0:ℂ) δ) ∧
      (∀ ζ ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ, P.chart (pt ζ) = pt (localCoord P.chart ζ) ∧ ‖localCoord P.chart ζ - ((x - tp : ℝ) : ℂ)‖ < η) ∧
      (∀ ζ ∈ halfDisk δ, toS x (localCoord P.chart ζ) ∈ Sr I.modulus ∧ toS x (localCoord P.chart ζ) ∉ Zt A T) ∧
      ∀ ζ ∈ ball (0:ℂ) δ, ζ.im = 0 → ((toS x (localCoord P.chart ζ)).re = 0 ∨ toS x (localCoord P.chart ζ) ∈ Zt A T) ∧
        (toS x (localCoord P.chart ζ)).re < I.modulus := by
  have mI : 0 < I.modulus := g.markI.2.2.2.1
  obtain ⟨r₁, hr₁, zin⟩ := L.zin
  obtain ⟨r₂, hr₂, zarc⟩ := L.zarc
  obtain ⟨δ₁, hδ₁, cont, fin⟩ := chart_near L.ent
  obtain ⟨δ₂, hδ₂, near⟩ := chart_close L.ent (lt_min hη (lt_min hr₁ mI))
  obtain ⟨δ₃, hδ₃, arc⟩ := chart_arc L.ent hr₂
  set δ := min δ₁ (min δ₂ δ₃) with hδ
  have b1 : ball (0:ℂ) δ ⊆ ball 0 δ₁ := ball_subset_ball (min_le_left _ _)
  have b2 : ball (0:ℂ) δ ⊆ ball 0 δ₂ := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have b3 : ball (0:ℂ) δ ⊆ ball 0 δ₃ := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have e0 : toS x ((x - tp : ℝ) : ℂ) = (tp:ℂ) * Complex.I := by rw [toS_real]; simp
  have re_lt : ∀ ζ ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ, (toS x (localCoord P.chart ζ)).re < I.modulus := fun ζ hζ => by
    have h1 := (near ζ ⟨hζ.1, b2 hζ.2⟩).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := (Complex.abs_im_le_norm _).trans_lt h1
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
    rw [toS_re]; exact (le_abs_self _).trans_lt h2
  refine ⟨δ, lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_, fun ζ hζ => ⟨fin ζ ⟨hζ.1, b1 hζ.2⟩, (near ζ ⟨hζ.1, b2 hζ.2⟩).trans_le (min_le_left _ _)⟩, fun ζ hζ => ?_, fun ζ hζ h0 => ?_⟩
  · exact continuousOn_const.mul ((cont.mono (inter_subset_inter_right _ b1)).add continuousOn_const)
  · have hζ' : ζ ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ := ⟨hbar_of hζ.1, hζ.2⟩
    obtain ⟨i1, i2⟩ := chart_inside L.ent.pocket hζ.1
    refine ⟨⟨by rw [toS_re]; exact i1, re_lt ζ hζ'⟩, fun hz => ?_⟩
    have h1 := (near ζ ⟨hζ'.1, b2 hζ.2⟩).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    obtain ⟨z, hz1, hz2⟩ := zin _ hz (by rw [← e0, toS_dist]; exact h1)
    exact i2 (toS_inj x hz2 ▸ hz1)
  · have hζ' : ζ ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ := ⟨show 0 ≤ ζ.im from h0.ge, hζ⟩
    have er : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h0])
    refine ⟨?_, re_lt ζ hζ'⟩
    by_cases hs : ζ.re ∈ P.side.ray
    · left; rw [toS_re, er]; exact chart_ray L.ent.pocket hs
    · right
      have h1 : |ζ.re| < δ₃ := by
        have := mem_ball_zero_iff.1 (b3 hζ)
        rwa [er, Complex.norm_real, Real.norm_eq_abs] at this
      obtain ⟨s, hs1, -, e⟩ := arc _ h1 hs
      rw [er]; exact zarc s hs1 _ e

/-- **The sample at the force mark.** -/
theorem core (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) (hle : J.window ≤ I.window) (h : Fld I.window)
    {U : Set (Word × (Curve × HField))} {c ε : ℚ} (ok : EdgeOk p J true (c,ε,J.force)) {c' ε' x' : ℚ} (hx' : (x':ℝ) = x) (hε' : 2 * (ε':ℝ) < min π I.modulus)
    (htp : |tp - c'| < ε') (hΦ : Φc ((J.force:ℂ) * Complex.I) = (tp:ℂ) * Complex.I) {gf : HField}
    (hg : restrictField (halfDisc c' ε') gf = I.edgeField p h c' ε') (L : Loc A c₁ y B P T T₀ x tp) {a : Stage} {v : Word}
    (us : Usual U a v (P.inPocket p.q (xfield p x' gf))) (br : P.branch y = a.path) (op : openingWord v = openingWord (eword p J c ε))
    (hB : B.Simple) (hT₀ : T₀ ∈ Ico (0:ℝ) 1) {k : ℝ → ℝ}
    (kc : ContinuousOn k (Icc T₀ 1)) (km : StrictMonoOn k (Icc T₀ 1)) (kI : MapsTo k (Icc T₀ 1) (Icc 0 1)) (k0 : k T₀ = 0)
    (Cs : C.start = J.start true) (Ct : C.trace ⊆ J.strip ∪ J.base) (hk : ∀ t ∈ Icc T₀ 1, B.run t = pt (Φc (value (C.run (k t))))) :
    LineSample p U J (restrictField J.window h) C c ε := by
  obtain ⟨ag, aW, a0, aT, aS, aU⟩ := id us
  have R := rdg_of g hc
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  obtain ⟨Fd, Fm, Fi, -, Fa⟩ := N4_5J.pocket_facts L.ent.pocket
  have cal : P.calibrated := L.ent.pocket.2.2.2.2.2.2.2.2.2
  set F := localCoord P.chart with hF
  set ψ : ℂ → ℂ := fun ζ => toS x (F ζ) with hψ
  have ηc : Continuous a.η := N4_5ZK.eta_cont ag
  have η0 : a.η 0 = 0 := ag.1.1
  -- the pocket in the strip
  obtain ⟨δ, hδ, ψc, near, h1, h2⟩ := pocket_read g hc L (η := ε' - |tp - c'|) (by linarith)
  have hs : halfDisk δ ⊆ QuantumZipper.H := fun z hz => hz.1
  have ψd : DifferentiableOn ℂ ψ (halfDisk δ) := (Fd.mono hs).add_const _ |>.const_mul _
  have ψi : InjOn ψ (halfDisk δ) := fun z hz w hw e => Fi hz.1 hw.1 (toS_inj x e)
  have e0 : toS x ((x - tp : ℝ) : ℂ) = (tp:ℂ) * Complex.I := by rw [toS_real]; simp
  -- line 2 in the pocket
  obtain ⟨s₂, hs₂, es₂, germ⟩ := L.two
  have line2 : ∀ δ' > (0:ℝ), ∃ t₁ : ℝ≥0, 0 < t₁ ∧ ∀ s ≤ t₁, a.η s ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ ∧ ‖a.η s‖ < δ' ∧
      ∃ b ∈ Icc T₀ 1, b < T₀ + δ' ∧ B.run b = pt (ψ (a.η s)) := by
    intro δ' hδ'
    obtain ⟨r, hr, gm⟩ := germ δ' hδ'
    obtain ⟨δ₂, hδ₂, bn⟩ := branch_near L.ent L.past hs₂ es₂ hr
    have h3 : Tendsto a.η (𝓝 0) (𝓝 0) := by have := ηc.tendsto 0; rwa [η0] at this
    obtain ⟨ε₁, hε₁, h4⟩ := Metric.eventually_nhds_iff.1 (h3.eventually (ball_mem_nhds 0 (lt_min hδ' (lt_min hδ hδ₂))))
    refine ⟨(ε₁ / 2).toNNReal, Real.toNNReal_pos.2 (by linarith), fun s hs => ?_⟩
    have h5 : ‖a.η s‖ < min δ' (min δ δ₂) := mem_ball_zero_iff.1 (h4 (by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg s)]
      have := NNReal.coe_le_coe.2 hs
      rw [Real.coe_toNNReal _ (by linarith)] at this; linarith))
    have h6 : a.η s ∈ QuantumZipper.Hbar := ag.2.1 s (by rw [aT]; exact le_top)
    have h7 : a.η s ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ := ⟨h6, mem_ball_zero_iff.2 (h5.trans_le ((min_le_right _ _).trans (min_le_left _ _)))⟩
    refine ⟨h7, h5.trans_le (min_le_left _ _), ?_⟩
    obtain ⟨w, hw, wI, e⟩ := bn (a.η s) ⟨h6, mem_ball_zero_iff.2 (h5.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩
      (by rw [br]; exact N4_5Q.mem_finiteTrace ag s)
    exact gm w hw wI _ e
  have vC := N79_1Dls.cont_value (H := C) fun u hu => (N79_1Dls.strip_run g.markJ Ct hu).1
  -- a point of line 2 inside, close to the root
  have inside : ∀ δ' > (0:ℝ), ∃ ζ ∈ halfDisk δ, ‖ζ‖ < δ' ∧ ∃ b ∈ Icc T₀ 1, b < T₀ + δ' ∧ value (C.run (k b)) ∈ Sr J.modulus ∧ Φ (value (C.run (k b))) = ψ ζ := by
    intro δ' hδ'
    obtain ⟨t₁, ht₁, h3⟩ := line2 δ' hδ'
    obtain ⟨u, hu, uH⟩ := N4_6LiftDense.exists_interior_between ag aW a0 ht₁ (by rw [aT]; exact ENNReal.coe_lt_top)
    obtain ⟨h4, h5, b, hb, hb', e⟩ := h3 u hu.2.le
    have h6 : a.η u ∈ halfDisk δ := ⟨uH, h4.2⟩
    refine ⟨a.η u, h6, h5, b, hb, hb', ?_⟩
    obtain ⟨-, re⟩ := N79_1Dls.strip_run g.markJ Ct (kI hb)
    set w := value (C.run (k b)) with hw
    have e' : Φc w = ψ (a.η u) := OnePoint.coe_injective ((hk b hb).symm.trans e)
    have h7 : w ∈ Sr J.modulus := by
      refine ⟨lt_of_le_of_ne re.1 fun h0 => ?_, re.2⟩
      obtain ⟨i1, i2⟩ := h1 _ h6
      rcases R.onb w h0.symm with h8 | h8
      · rw [e'] at h8; exact i1.1.ne' h8
      · rw [e'] at h8; exact i2 h8
    exact ⟨h7, by rw [← R.eq h7]; exact e'⟩
  obtain ⟨ζ₀, hζ₀, -, b₀, -, -, w₀, e₀⟩ := inside 1 one_pos
  obtain ⟨θ, θc, θd, θi, θm, θe, θr⟩ := inverse R ψc ψd ψi h1 h2 ⟨ζ₀, hζ₀, _, w₀, e₀⟩
  have z0 : (0:ℂ) ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ := ⟨show (0:ℝ) ≤ (0:ℂ).im by simp, mem_ball_self hδ⟩
  have C0 : value (C.run 0) = J.force * Complex.I := by rw [show C.run 0 = J.start true from Cs]; rfl
  have T0I : T₀ ∈ Icc T₀ 1 := left_mem_Icc.2 hT₀.2.le
  have θ0 : θ 0 = J.force * Complex.I := by
    by_contra ne
    set d := ‖θ 0 - J.force * Complex.I‖ with hd
    have d0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 ne)
    obtain ⟨δ₁, hδ₁, c1⟩ := Metric.continuousWithinAt_iff.1 (θc 0 z0) (d/2) (by linarith)
    obtain ⟨δ₂, hδ₂, c2⟩ := Metric.continuousWithinAt_iff.1 ((vC.comp kc kI) T₀ T0I) (d/2) (by linarith)
    obtain ⟨ζ, hζ, hζ', b, hb, hb', w1, e1⟩ := inside (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
    have hζH : ζ ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ := ⟨hbar_of hζ.1, hζ.2⟩
    have e2 : θ ζ = value (C.run (k b)) := by
      refine R.inj (θm hζ) w1 ?_
      rw [e1, ← R.eq (θm hζ)]; exact θe ζ hζH
    have c3 := c1 hζH (by rw [dist_zero_right]; exact hζ'.trans_le (min_le_left _ _))
    have c4 := c2 hb (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hb.1])]; linarith [min_le_right δ₁ δ₂])
    simp only [Function.comp_apply, k0, C0, ← e2] at c4
    rw [dist_eq_norm] at c3 c4
    have h3 : d ≤ ‖θ 0 - θ ζ‖ + ‖θ ζ - J.force * Complex.I‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev (θ 0)] at h3
    linarith
  -- the change of coordinates
  have hP : Lift (halfDisk δ) (fun ζ => Complex.I * ψ ζ) P.arg := by
    refine ⟨cal.1.1.mono hs, fun z hz => ?_⟩
    have e1 : (fun ζ => Complex.I * ψ ζ) = fun ζ => F ζ + ((-x : ℝ) : ℂ) := by
      funext ζ; simp only [hψ, toS]; rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [e1, deriv_add_const]; exact cal.1.2 z hz.1
  have hS : ∀ ε₁ > (0:ℝ), ∃ s ∈ P.side.ray, |s| < ε₁ := fun ε₁ h3 => by
    refine ⟨P.side.sign * (ε₁/2), ?_, ?_⟩
    · show 0 < P.side.sign * (P.side.sign * (ε₁/2))
      rw [← mul_assoc, N6_6.sign_mul_self, one_mul]; linarith
    · rw [abs_mul, show |P.side.sign| = 1 by cases P.side <;> simp [Side.sign], one_mul, abs_of_pos (by linarith)]; linarith
  have hS1 : ∀ s ∈ P.side.ray, |s| < δ → Tendsto P.arg (𝓝[halfDisk δ] (s:ℂ)) (𝓝 0) ∧ (ψ s).re = 0 := fun s hs' _ =>
    ⟨(cal.2 s hs').mono_left (nhdsWithin_mono _ hs), by rw [show ψ s = toS x (F s) from rfl, toS_re]; exact chart_ray L.ent.pocket hs'⟩
  obtain ⟨αL, α0⟩ := turn_of g
  obtain ⟨S, ρ₁, hρ₁, ρδ, Sd, Si, S0, Sp, Sc, Sm, Se, SL, Sg⟩ :=
    transition R αL g.reads.2.2.1 α0 hδ θc θd θi θm θe θr θ0 hP hS hS1
  -- the windows
  obtain ⟨hεp, h2ε, hnear, -, -⟩ := ok
  set ρ : ℝ := ε - |J.force - c| with hρ
  have ρ0 : 0 < ρ := sub_pos.2 hnear
  obtain ⟨t₁, ht₁, l2⟩ := line2 1 one_pos
  have ηne : a.η t₁ ≠ 0 := fun h3 => ht₁.ne' (aS.1 (by show ((t₁:ℝ≥0) : ℝ≥0∞) < a.life; rw [aT]; exact ENNReal.coe_lt_top)
    (by show ((0:ℝ≥0) : ℝ≥0∞) < a.life; rw [aT]; exact ENNReal.coe_lt_top) (h3.trans η0.symm))
  have Sc0 : ContinuousAt S 0 := (Sd 0 (mem_ball_self hρ₁)).continuousWithinAt.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ₁))
  obtain ⟨ρ₂, hρ₂, S2⟩ := Metric.continuousAt_iff.1 Sc0 ρ ρ0
  set r := min ρ₁ (min ρ₂ ‖a.η t₁‖) with hr
  have r0 : 0 < r := lt_min hρ₁ (lt_min hρ₂ (norm_pos_iff.2 ηne))
  have V1 : ball (0:ℂ) r ⊆ ball 0 ρ₁ := ball_subset_ball (min_le_left _ _)
  have V2 : MapsTo S (ball (0:ℂ) r) (ball 0 ρ) := fun z hz => by
    have := S2 (show dist z 0 < ρ₂ from (mem_ball.1 hz).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [S0] at this
  have D1 : ball (0:ℂ) r ∩ QuantumZipper.H ⊆ halfDisk ρ₁ := fun z hz => ⟨hz.2, V1 hz.1⟩
  have D2 : ball (0:ℂ) r ∩ QuantumZipper.H ⊆ halfDisk δ := fun z hz => ⟨hz.2, ball_subset_ball ρδ (V1 hz.1)⟩
  have Sθ : ∀ z ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) r, S z = Complex.I * θ z + J.force := fun z hz => Se z ⟨hz.1, V1 hz.2⟩
  have back : ∀ z ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) r, chartE J (S z) = θ z := fun z hz => by
    show -Complex.I * (S z - J.force) = θ z
    rw [Sθ z hz, add_sub_cancel_right, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have Dh : ∀ z ∈ ball (0:ℂ) r ∩ QuantumZipper.H, z ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ := fun z hz => ⟨hbar_of hz.2, (D2 hz).2⟩
  have Φθ : ∀ z ∈ ball (0:ℂ) r ∩ QuantumZipper.H, Φ (θ z) = ψ z := fun z hz => by
    rw [← R.eq (θm (D2 hz))]; exact θe z (Dh z hz)
  have SL' : Lift (ball (0:ℂ) r ∩ QuantumZipper.H) S (fun ζ => P.arg ζ - (J.diskTurn (θ ζ) - I.diskTurn (Φ (θ ζ)))) :=
    ⟨SL.1.mono D1, fun z hz => SL.2 z (D1 hz)⟩
  refine ⟨a, v, _, ball (0:ℂ) r, S, fun ζ => P.arg ζ - (J.diskTurn (θ ζ) - I.diskTurn (Φ (θ ζ))), ρ, isOpen_ball, us, op, ρ0, ?_, mem_ball_self r0, Sd.mono V1,
    Si.mono V1, S0, Sp, fun z hz => Sc z (V1 hz), fun z hz => Sm (D1 hz), V2, SL', ?_, ?_, ?_⟩
  · rw [hρ]; linarith
  · intro W hW h0W
    obtain ⟨ε₁, hε₁, hsub⟩ := Metric.isOpen_iff.1 hW 0 h0W
    obtain ⟨s, hs1, hs2⟩ := hS (min ε₁ ρ₁) (lt_min hε₁ hρ₁)
    refine ⟨s, hsub (by rw [mem_ball_zero_iff, Complex.norm_real]; exact hs2.trans_le (min_le_left _ _)), ?_⟩
    exact (Sg s hs1 (hs2.trans_le (min_le_right _ _))).mono_left (nhdsWithin_mono _ D1)
  · have key := field (p := p) (D := ⟨ball (0:ℂ) r ∩ QuantumZipper.H, isOpen_ball.inter QuantumZipper.isOpen_H⟩) g.markI g.markJ g.outer hle (lifting_of g) h
      (c := c) (ε := ε) h2ε hε' hg (fun z hz => hz.2) Fd Fi Fm Fa (x := x) (fun z hz => ?_) (θ := θ) (T := S)
      (μ := fun ζ => P.arg ζ - (J.diskTurn (θ ζ) - I.diskTurn (Φ (θ ζ)))) (ρ := ρ) (fun z hz => θm (D2 hz)) (fun z hz => Φθ z hz)
      (Sd.mono (inter_subset_left.trans V1)) (Si.mono (inter_subset_left.trans V1)) (fun z hz => Sθ z ⟨hbar_of hz.2, hz.1⟩)
      (fun z hz => ⟨V2 hz.1, Sm (D1 hz)⟩) (by rw [hρ]; linarith) SL'.1 (fun z _ => rfl)
    · rw [← hx'] at key; exact key
    · rw [N79_1PosSta.halfDisc_eq, N79_1PosSta.mem_half]
      refine ⟨?_, ?_⟩
      · have h3 := (near z (Dh z hz)).2
        have h4 : F z + ((-x : ℝ) : ℂ) - ((-c' : ℝ) : ℂ) = (F z - ((x - tp : ℝ) : ℂ)) + ((c' - tp : ℝ) : ℂ) := by push_cast; ring
        rw [h4]
        refine (norm_add_le _ _).trans_lt ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm (c':ℝ) tp]; linarith
      · rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact Fm hz.2
  · intro t ht hV
    have lt : t < t₁ := by
      by_contra h3
      have h4 := mem_ball_zero_iff.1 (hV ⟨t₁, ⟨zero_le, not_lt.1 h3⟩, rfl⟩)
      exact h4.not_ge ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨u, hu, e⟩ := curve_corr g hc hB hT₀ kc km kI k0 Cs Ct hk ag aW a0 aT θc θm θe θr θ0 (fun ζ hζ => (h1 ζ hζ).2) ht₁
      (fun s hs' => (l2 s hs').1) (fun s hs' => by obtain ⟨b, hb, -, e⟩ := (l2 s hs').2.2; exact ⟨b, hb, e⟩) ht lt.le
    refine ⟨u, hu, e.trans (image_congr fun z hz => ?_)⟩
    obtain ⟨s, hs', rfl⟩ := id hz
    show pt (θ _) = pt (chartE J (S _))
    rw [back _ ⟨(l2 s (hs'.2.trans lt.le)).1.1, hV hz⟩]

end IGBlueprint.Lib.N79_1Dlp
