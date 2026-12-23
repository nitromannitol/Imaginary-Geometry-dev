import IGBlueprint.Lib.N34_5FinDskMob
import IGBlueprint.Lib.N34_5FinPrjGeo
import IGBlueprint.Lib.N29_7FinArg
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1FinRdB
import IGBlueprint.Lib.N72_10Fin
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N21_1DiskLog

/-!
# Node 34.5, `DiskStep`: the field in the disk of a chain is a function of the field in the lens

`disk_eq`: the coordinate change with the marked point `a` and the turn `θ` takes the field in the half plane of the lens of a mark to
the field in the disk of the inward chain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N34_5FinDsk
open IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)

/-! ### The argument of a lens -/

theorem coord_conf {f : SphereMap} {S V : Set ℂ} (h : IsUniformization f (pt '' S) (pt '' V)) :
    (∀ z ∈ S, f (pt z) = pt (localCoord f z)) ∧ IsConformalBijection (localCoord f) S V := by
  obtain ⟨-, -, hb, -, hd⟩ := h
  have hF : ∀ z ∈ S, localCoord f z ∈ V ∧ f (pt z) = pt (localCoord f z) := fun z hz => by
    obtain ⟨w, hw, he⟩ := hb.mapsTo (mem_image_of_mem pt hz)
    have : localCoord f z = w := by show value (f (pt z)) = w; rw [← he]; rfl
    exact ⟨this ▸ hw, by rw [this, he]⟩
  refine ⟨fun z hz => (hF z hz).2, fun z hz => ?_, fun z hz => (hF z hz).1, fun z hz z' hz' e => ?_, fun w hw => ?_⟩
  · refine (hd z (mem_image_of_mem pt hz) ?_).differentiableWithinAt
    rw [(hF z hz).2]; exact OnePoint.coe_ne_infty _
  · refine OnePoint.coe_injective (hb.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hz') ?_)
    exact (hF z hz).2.trans ((congrArg pt e).trans (hF z' hz').2.symm)
  · obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hb.surjOn (mem_image_of_mem pt hw)
    exact ⟨z, hz, by show value (f (pt z)) = w; rw [he]; rfl⟩

theorem lift_conf {l : Lens} (hv : l.valid) : DifferentiableOn ℂ l.liftMap H ∧ InjOn l.liftMap H :=
  let h := (coord_conf (S := H) (V := points l.dom) hv.1).2
  ⟨h.1, h.2.injOn⟩

theorem arg_lens {l : Lens} (hv : l.valid) :
    ContinuousOn l.argument H ∧ ∀ z ∈ H, ArgOf (l.argument z) (deriv l.liftMap z) := by
  obtain ⟨hd, hi⟩ := lift_conf hv
  obtain ⟨Θ, h1, h2, h3⟩ := N29_7Fin.turn_diag hd hi
    ⟨hv.2.2.2.2.1.mono fun p hp => ⟨N29_7Fin.H_sub hp.1, N29_7Fin.H_sub hp.2.1, hp.2.2⟩,
      fun z hz w hw h => hv.2.2.2.2.2 z (N29_7Fin.H_sub hz) w (N29_7Fin.H_sub hw) h⟩
  have he : ∀ z ∈ H, l.argument z = Θ (z, z) := fun z hz => N29_7Fin.argument_eq rfl ⟨h1, h2, h3⟩ hz
  refine ⟨ContinuousOn.congr (h1.comp (continuous_id.prodMk continuous_id).continuousOn fun z hz => ⟨hz, hz⟩) he, fun z hz => ?_⟩
  rw [he z hz, ← dslope_same]
  exact h2 (z, z) ⟨hz, hz⟩

/-! ### The coordinate change -/

/-- The chart of the half plane by the disk with the marks `cis (θ + 2 arg a)` and `cis θ`. -/
def bb (a : ℂ) (θ : ℝ) (w : ℂ) : ℂ := bom a (cis (-θ) * w)
/-- The correction. -/
def gg (k : ℝ) (a : ℂ) (θ : ℝ) (ζ : ℂ) : ℝ := -(chi k * (θ + π / 2 - 2 * (ζ - (starRingEnd ℂ) a).arg))
/-- The field in the disk. -/
def Psi (k : ℝ) (a : ℂ) (θ : ℝ) (f : HField) : DiskField := pullAdd dWin (bb a θ) (fun w => gg k a θ (bb a θ w)) (-f)

variable {a : ℂ} {θ : ℝ}

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I x
theorem cis_neg_mul (x : ℝ) : cis (-x) * cis x = 1 := by
  unfold cis; rw [← Complex.exp_add]; push_cast; rw [neg_mul, neg_add_cancel, Complex.exp_zero]
theorem cis_mul_neg (x : ℝ) : cis x * cis (-x) = 1 := by rw [mul_comm, cis_neg_mul]

theorem rot_mem {w : ℂ} (x : ℝ) (hw : w ∈ D) : ‖cis x * w‖ < 1 := by rw [norm_mul, norm_cis, one_mul]; exact mem_D.1 hw

theorem bij_bb (ha : a ∈ H) : IsConformalBijection (bb a θ) D H := by
  refine ⟨fun w hw => ?_, fun w hw => im_bom ha (rot_mem _ hw), fun w hw w' hw' h => ?_, fun z hz => ⟨cis θ * mob a z, ?_, ?_⟩⟩
  · exact ((hasDeriv_bom (rot_mem _ hw)).differentiableAt.comp w (by fun_prop)).differentiableWithinAt
  · have h1 := (bij_bom ha).2.injOn (mem_ball_zero_iff.2 (rot_mem (-θ) hw)) (mem_ball_zero_iff.2 (rot_mem (-θ) hw')) h
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (cis_neg_mul θ)) h1
  · exact mem_D.2 (rot_mem θ (mem_D.2 (norm_mob ha hz)))
  · show bom a (cis (-θ) * (cis θ * mob a z)) = z
    rw [← mul_assoc, cis_neg_mul, one_mul, bom_mob ha hz]

theorem bb_mob (ha : a ∈ H) {w : ℂ} (hw : w ∈ D) : cis θ * mob a (bb a θ w) = w := by
  show cis θ * mob a (bom a (cis (-θ) * w)) = w
  rw [mob_bom ha (rot_mem _ hw), ← mul_assoc, cis_mul_neg, one_mul]

theorem sub_mem (ha : a ∈ H) {ζ : ℂ} (hζ : ζ ∈ H) : ζ - (starRingEnd ℂ) a ∈ H := by
  show 0 < (ζ - (starRingEnd ℂ) a).im
  rw [den_im]; exact add_pos hζ ha

theorem cont_arg (ha : a ∈ H) : ContinuousOn (fun ζ : ℂ => (ζ - (starRingEnd ℂ) a).arg) H := fun ζ hζ => by
  have h1 : 0 < (ζ - (starRingEnd ℂ) a).im := sub_mem ha hζ
  exact ((Complex.continuousAt_arg (Or.inr h1.ne')).comp (f := fun ζ : ℂ => ζ - (starRingEnd ℂ) a) (by fun_prop)).continuousWithinAt

theorem cont_gg (k : ℝ) (ha : a ∈ H) : ContinuousOn (gg k a θ) H := by
  unfold gg
  exact (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul (cont_arg ha)))).neg

theorem arg_self (ha : a ∈ H) : (a - (starRingEnd ℂ) a).arg = π / 2 := by
  have h2 : 0 < a.im := ha
  have h : a - (starRingEnd ℂ) a = ((2 * a.im : ℝ) : ℂ) * I := by rw [Complex.sub_conj]
  rw [h, Complex.arg_real_mul _ (by positivity), Complex.arg_I]

/-- The argument of the derivative of the chart of the disk. -/
theorem arg_dmob (ha : a ∈ H) (y : ℝ) {ζ : ℂ} (hζ : ζ ∈ H) :
    ArgOf (y + π / 2 - 2 * (ζ - (starRingEnd ℂ) a).arg) (cis y * ((a - (starRingEnd ℂ) a) / (ζ - (starRingEnd ℂ) a) ^ 2)) := by
  have h1 : ArgOf y (cis y) := ⟨norm_ne_zero_iff.1 (by rw [norm_cis]; exact one_ne_zero), by rw [norm_cis]; simp⟩
  have h2 := N27_3Fin.argOf_arg (conj_ne ha)
  rw [arg_self ha] at h2
  have h3 := N27_3Fin.argOf_arg (den_ne ha (le_of_lt hζ))
  have h4 := N27_2.arg_mul h1 (N27_1Fin.argOf_div' h2 (N27_2.arg_mul h3 h3))
  rw [← sq] at h4
  convert h4 using 1
  ring

/-! ### The identity -/

theorem pull_neg {U V : Window} {f : ℂ → ℂ} {b : ℂ → ℝ} (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V)) (h : Fld U) :
    pullAdd V f b (-h) = -pullAdd V f (fun z => -b z) h := by
  obtain ⟨P, hPs, hP, -, hPv⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb
  obtain ⟨Q, hQs, hQ, -, hQv⟩ := N4_6FieldCompose.pullAdd_rule (b := fun z => -b z) hd hi hm hb.neg
  refine N25_2.fld_ext fun φ => ?_
  have e : P φ = Q φ := by
    ext y
    by_cases hy : y ∈ f '' points V
    · obtain ⟨z, hz, rfl⟩ := hy
      have h0 : ‖deriv f z‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz))
      exact mul_right_cancel₀ h0 ((hPv φ z hz).trans (hQv φ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hPs φ h), image_eq_zero_of_notMem_tsupport fun h => hy (hQs φ h)]
  have h1 : (-pullAdd V f (fun z => -b z) h) φ = -(pullAdd V f (fun z => -b z) h φ) := rfl
  have h2 : (-h) (P φ) = -(h (P φ)) := rfl
  have h3 : ∫ z, -b z * φ z = -∫ z, b z * φ z := by rw [← integral_neg]; simp only [neg_mul]
  rw [h1, hP, hQ, h2, e, h3]
  ring

theorem argOf_exp (z : ℂ) : ArgOf z.im (cexp z) := by
  refine ⟨Complex.exp_ne_zero z, ?_⟩
  rw [Complex.norm_exp, Complex.ofReal_exp, cis, ← Complex.exp_add, Complex.re_add_im]

theorem cis_turn (x : ℝ) (n : ℤ) : cis (x + n * (2 * π)) = cis x := by
  unfold cis
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

variable {l : Lens} {e : Inward} {s : ℝ} {z u : ℂ}

/-- What the identification of the disk with the half plane of the lens says in coordinates. -/
theorem ident_coord (hv : l.valid) (hN : normalizedDisk (e.U s) s (e.f s)) (hi : e.identifies s z u l) (ha : a ∈ H)
    (hu : l.chartAt z (pt a) = pt u) (hθ : θ = (l.liftMap a).im + l.argument a + π / 2) :
    (∀ ζ ∈ H, localCoord (e.f s) (cis θ * mob a ζ) + u = l.project ζ + z) ∧ cis (e.w s) = cis θ * mob a 0 ∧
      cis θ = cis (e.v s) ∧
      ∀ ζ ∈ H, (logDeriv D (localCoord (e.f s)) (-s) (cis θ * mob a ζ)).im =
        (l.liftMap ζ).im + l.argument ζ - (θ + π / 2 - 2 * (ζ - (starRingEnd ℂ) a).arg) := by
  obtain ⟨-, T, hT, hE⟩ := hi
  obtain ⟨hF1, hFb⟩ := coord_conf (S := D) (V := points (e.U s)) hN.1
  set F := localCoord (e.f s) with hF
  have hF0 : F 0 = 0 := by show value (e.f s (pt 0)) = 0; rw [hN.2.1]; rfl
  have h0D : (0 : ℂ) ∈ D := mem_D.2 (by simp)
  have hT0 : T (pt a) = pt 0 := by
    obtain ⟨t, ht, he⟩ := hT.1.1.1.2.2.1.mapsTo (mem_image_of_mem pt ha)
    have h1 := hE (mem_image_of_mem pt ha)
    rw [hu] at h1
    have h2 : translate u (e.f s (T (pt a))) = pt u := h1
    rw [← he, hF1 t ht] at h2
    have h3 : F t + u = u := OnePoint.coe_injective h2
    have h4 : t = 0 := hFb.2.injOn ht h0D (by rw [hF0]; exact add_eq_right.1 h3)
    rw [← he, h4]
  obtain ⟨hTm, hw⟩ := strip_mob hT ha hT0
  set y := e.v s with hy
  have hD : ∀ ζ ∈ H, cis y * mob a ζ ∈ D := fun ζ hζ => mem_D.2 (rot_mem y (mem_D.2 (norm_mob ha hζ)))
  have hp : ∀ ζ ∈ H, F (cis y * mob a ζ) + u = l.project ζ + z := fun ζ hζ => by
    have h1 := hE (mem_image_of_mem pt hζ)
    rw [N34_5FinPrj.chartAt_pt hv z hζ] at h1
    have h2 : translate u (e.f s (T (pt ζ))) = pt (l.project ζ + z) := h1
    rw [hTm ζ hζ, hF1 _ (hD ζ hζ)] at h2
    exact OnePoint.coe_injective h2
  -- the derivative
  have hDo : IsOpen D := Metric.isOpen_ball
  have hHo : IsOpen H := N1_1.isOpen_H
  have hdn : ∀ w ∈ D, deriv F w ≠ 0 := fun w hw => QuantumZipper.CA.deriv_ne_zero_of_injOn hDo hFb.1 hFb.2.injOn hw
  obtain ⟨hd1, hd2, hd3⟩ := N21_1Pair.logAt_disk_spec (f := deriv F) (v := ((-s : ℝ) : ℂ)) (hFb.1.deriv hDo) hdn
    (by rw [← Complex.ofReal_exp]; exact hN.2.2)
  set d := logDeriv D F (-s) with hdd
  have hd1 : DifferentiableOn ℂ d D := hd1
  have hd2 : d 0 = ((-s : ℝ) : ℂ) := hd2
  have hd3 : ∀ w ∈ D, cexp (d w) = deriv F w := hd3
  obtain ⟨hL, -⟩ := lift_conf hv
  obtain ⟨hac, haa⟩ := arg_lens hv
  have hA : ∀ ζ ∈ H, ArgOf ((l.liftMap ζ).im + l.argument ζ - (y + π / 2 - 2 * (ζ - (starRingEnd ℂ) a).arg))
      (deriv F (cis y * mob a ζ)) := fun ζ hζ => by
    have hLd := (hL.differentiableAt (hHo.mem_nhds hζ)).hasDerivAt
    have h1 : HasDerivAt (fun ζ => l.project ζ + z) (cexp (l.liftMap ζ) * deriv l.liftMap ζ) ζ := (hLd.cexp).add_const z
    have hFd := (hFb.1.differentiableAt (hDo.mem_nhds (hD ζ hζ))).hasDerivAt
    have h2 := (hFd.comp ζ ((hasDeriv_mob ha (le_of_lt hζ)).const_mul (cis y))).add_const u
    have h3 := h2.unique (h1.congr_of_eventuallyEq (by
      filter_upwards [hHo.mem_nhds hζ] with ξ hξ using hp ξ hξ))
    have h4 := arg_dmob ha y hζ
    have h5 := N27_1Fin.argOf_div' (N27_2.arg_mul (argOf_exp (l.liftMap ζ)) (haa ζ hζ)) h4
    rwa [← h3, mul_div_cancel_right₀ _ h4.1] at h5
  have hmc : ContinuousOn (fun ζ => cis y * mob a ζ) H := fun ζ hζ =>
    ((hasDeriv_mob ha (le_of_lt hζ)).continuousAt.const_mul (cis y)).continuousWithinAt
  obtain ⟨j, hj⟩ := N29_7Fin.arg_const (convex_halfSpace_im_gt 0).isPreconnected (x := fun ζ => (d (cis y * mob a ζ)).im)
    (y := fun ζ => (l.liftMap ζ).im + l.argument ζ - (y + π / 2 - 2 * (ζ - (starRingEnd ℂ) a).arg))
    (z := fun ζ => deriv F (cis y * mob a ζ))
    (Complex.continuous_im.comp_continuousOn (hd1.continuousOn.comp hmc hD))
    (((Complex.continuous_im.comp_continuousOn hL.continuousOn).add hac).sub
      (continuousOn_const.sub (continuousOn_const.mul (cont_arg ha))))
    (fun ζ hζ => by rw [← hd3 _ (hD ζ hζ)]; exact argOf_exp _) hA
  have hj0 := hj a ha
  have hma : mob a a = 0 := by simp [mob]
  simp only [hma, mul_zero, hd2, Complex.ofReal_im, arg_self ha] at hj0
  have hyθ : y = θ + j * (2 * π) := by rw [hθ]; linarith
  have hc : cis θ = cis y := by rw [hyθ, cis_turn]
  rw [hc]
  refine ⟨hp, hw, rfl, fun ζ hζ => ?_⟩
  have h1 : (d (cis y * mob a ζ)).im = _ := hj ζ hζ
  rw [h1]; linarith

theorem seed_flow (k : ℝ) (hk : 0 < k) : (Seed.flow k 0 0).A = 0 ∧ (Seed.flow k 0 0).σ = chi k ∧ (Seed.flow k 0 0).b = 0 := by
  refine ⟨?_, rfl, rfl⟩
  have h1 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.le
  have h2 := Real.sqrt_pos.2 hk
  have h3 := Real.pi_pos
  show (2 - k + fullTurn * 0 / lam k + 2) * lam k / fullTurn - chi k = 0
  rw [show lam k = π / Real.sqrt k from rfl, show chi k = 2 / Real.sqrt k - Real.sqrt k / 2 from rfl, show fullTurn = 2 * π from rfl]
  field_simp
  nlinarith

theorem seed_inv (k : ℝ) (hk : 0 < k) : (ordinaryInversion k).a = 0 ∧ (ordinaryInversion k).σ = -chi k ∧ (ordinaryInversion k).b = 0 := by
  refine ⟨?_, N72_10Fin.chi_neg_dual hk, rfl⟩
  have hd : 0 < dual k := div_pos (by norm_num) hk
  have h1 : Real.sqrt (dual k) * Real.sqrt (dual k) = dual k := Real.mul_self_sqrt hd.le
  have h2 := Real.sqrt_pos.2 hd
  have h3 := Real.pi_pos
  show 2 * chi (dual k) + ((dual k - 6 + 2) * lam (dual k) / fullTurn - chi (dual k)) = 0
  rw [show lam (dual k) = π / Real.sqrt (dual k) from rfl,
    show chi (dual k) = 2 / Real.sqrt (dual k) - Real.sqrt (dual k) / 2 from rfl, show fullTurn = 2 * π from rfl]
  field_simp
  nlinarith

/-- **The field in the disk of the chain is a function of the field in the lens.** -/
theorem disk_eq (hv : l.valid) (hN : normalizedDisk (e.U s) s (e.f s)) (hi : e.identifies s z u l) (ha : a ∈ H)
    (hu : l.chartAt z (pt a) = pt u) (hθ : θ = (l.liftMap a).im + l.argument a + π / 2) {k : ℝ} (hk : 0 < k) (h : PlaneField) :
    e.diskField (ordinaryInversion k) s (moveField ⊤ u 0 h) = Psi k a θ (l.unsigned k z h) := by
  obtain ⟨h1, -, -, h2⟩ := ident_coord hv hN hi ha hu hθ
  obtain ⟨-, hFb⟩ := coord_conf (S := D) (V := points (e.U s)) hN.1
  obtain ⟨hL, -⟩ := lift_conf hv
  obtain ⟨hac, -⟩ := arg_lens hv
  obtain ⟨a1, a2, a3⟩ := seed_inv k hk
  obtain ⟨b1, b2, b3⟩ := seed_flow k hk
  have hB := bij_bb (θ := θ) ha
  have hP : ∀ ζ ∈ H, l.project ζ = localCoord (e.f s) (cis θ * mob a ζ) + (u - z) := fun ζ hζ => by
    linear_combination -h1 ζ hζ
  have hmD : ∀ ζ ∈ H, cis θ * mob a ζ ∈ D := fun ζ hζ => mem_D.2 (rot_mem θ (mem_D.2 (norm_mob ha hζ)))
  have hpd : DifferentiableOn ℂ l.project H := hL.cexp
  have hpi : InjOn l.project H := fun ζ hζ ζ' hζ' he => by
    rw [hP ζ hζ, hP ζ' hζ'] at he
    have h3 := hFb.2.injOn (hmD ζ hζ) (hmD ζ' hζ') (add_right_cancel he)
    have h4 : mob a ζ = mob a ζ' := mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [norm_cis]; exact one_ne_zero)) h3
    rw [← bom_mob ha hζ, h4, bom_mob ha hζ']
  have hDo : IsOpen D := Metric.isOpen_ball
  have hdc : ContinuousOn (fun w => (logDeriv D (localCoord (e.f s)) (-s) w).im) D := by
    have hdn : ∀ w ∈ D, deriv (localCoord (e.f s)) w ≠ 0 := fun w hw =>
      QuantumZipper.CA.deriv_ne_zero_of_injOn hDo hFb.1 hFb.2.injOn hw
    exact Complex.continuous_im.comp_continuousOn (N21_1Pair.logAt_disk_spec (f := deriv (localCoord (e.f s)))
      (v := ((-s : ℝ) : ℂ)) (hFb.1.deriv hDo) hdn (by rw [← Complex.ofReal_exp]; exact hN.2.2)).1.continuousOn
  have hdW : points dWin = D := N21_1Pair.points_diskWin
  -- the left side
  have e1 : e.diskField (ordinaryInversion k) s (moveField ⊤ u 0 h) =
      -pullAdd dWin (fun w => localCoord (e.f s) w + u) (fun w => -(chi k * (logDeriv D (localCoord (e.f s)) (-s) w).im)) h := by
    have h3 : e.diskField (ordinaryInversion k) s (moveField ⊤ u 0 h) = pullAdd dWin (localCoord (e.f s))
        (fun w => chi k * (logDeriv D (localCoord (e.f s)) (-s) w).im) (-moveField ⊤ u 0 h) := by
      show pullAdd dWin (localCoord (e.f s)) (fun w => (ordinaryInversion k).a * _ + (ordinaryInversion k).b * _ -
        (ordinaryInversion k).σ * _) _ = _
      rw [a1, a2, a3]
      congr 1
      funext w
      ring
    rw [h3, pull_neg (by rw [hdW]; exact hFb.1) (by rw [hdW]; exact hFb.2.injOn) (fun _ _ => mem_univ _)
      (by rw [hdW]; exact continuousOn_const.mul hdc)]
    congr 1
    show pullAdd dWin _ _ (pullAdd ⊤ (fun w => w + u) (fun _ => 0) h) = _
    rw [N4_6FieldCompose.pullAdd_comp (by fun_prop) (add_left_injective u).injOn (fun _ _ => mem_univ _) continuousOn_const
      (by rw [hdW]; exact hFb.1) (by rw [hdW]; exact hFb.2.injOn) (fun _ _ => mem_univ _)
      (by rw [hdW]; exact (continuousOn_const.mul hdc).neg)]
    simp only [zero_add]
    rfl
  -- the right side
  have hg1 : ContinuousOn (fun ζ => -(chi k * ((l.liftMap ζ).im + l.argument ζ))) H :=
    (continuousOn_const.mul ((Complex.continuous_im.comp_continuousOn hL.continuousOn).add hac)).neg
  have e2 : l.unsigned k z h = pullAdd hWin (fun ζ => l.project ζ + z) (fun ζ => -(chi k * ((l.liftMap ζ).im + l.argument ζ))) h := by
    show pullAdd hWin l.project (fun ζ => 0 * (Seed.flow k 0 0).σ - ((Seed.flow k 0 0).A + (Seed.flow k 0 0).σ) * (l.liftMap ζ).im -
      (Seed.flow k 0 0).b * (l.liftMap ζ).re - (Seed.flow k 0 0).σ * l.argument ζ) (pullAdd ⊤ (fun w => w + z) (fun _ => 0) h) = _
    rw [b1, b2, b3]
    have h3 : (fun ζ => 0 * chi k - (0 + chi k) * (l.liftMap ζ).im - 0 * (l.liftMap ζ).re - chi k * l.argument ζ) =
        fun ζ => -(chi k * ((l.liftMap ζ).im + l.argument ζ)) := by funext ζ; ring
    rw [h3, N4_6FieldCompose.pullAdd_comp (by fun_prop) (add_left_injective z).injOn (fun _ _ => mem_univ _) continuousOn_const
      hpd hpi (fun _ _ => mem_univ _) hg1]
    simp only [zero_add]
    rfl
  have hpd' : DifferentiableOn ℂ (fun ζ => l.project ζ + z) H := hpd.add_const z
  have hpi' : InjOn (fun ζ => l.project ζ + z) H := fun ζ hζ ζ' hζ' he => hpi hζ hζ' (add_right_cancel he)
  have hgb : ContinuousOn (fun w => gg k a θ (bb a θ w)) D := (cont_gg k ha).comp hB.1.continuousOn hB.2.mapsTo
  rw [e1, Psi, pull_neg (by rw [hdW]; exact hB.1) (by rw [hdW]; exact hB.2.injOn) (by rw [hdW]; exact hB.2.mapsTo)
    (by rw [hdW]; exact hgb), e2, N4_6FieldCompose.pullAdd_comp hpd' hpi' (fun _ _ => mem_univ _) hg1
      (by rw [hdW]; exact hB.1) (by rw [hdW]; exact hB.2.injOn) (by rw [hdW]; exact hB.2.mapsTo) (by rw [hdW]; exact hgb.neg)]
  congr 1
  refine N14_1.pullAdd_congrOn ?_ ?_ h
  · rw [hdW]; intro w hw
    have h3 := h1 _ (hB.2.mapsTo hw)
    rw [bb_mob ha hw] at h3
    exact h3
  · rw [hdW]; intro w hw
    have h3 := h2 _ (hB.2.mapsTo hw)
    rw [bb_mob ha hw] at h3
    simp only [h3]
    unfold gg
    ring

end IGBlueprint.Lib.N34_5FinDsk
