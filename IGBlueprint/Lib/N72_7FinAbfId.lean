import IGBlueprint.Lib.N72_7FinAbvDefs
import IGBlueprint.Lib.N72_7FinAbfMap
import IGBlueprint.Lib.N72_0FinLtc
import IGBlueprint.Lib.N72_6FinCarFld
import IGBlueprint.Lib.N51_3FinCro

/-!
# Node 72.7, `AbvField`: the passage field in the chart

`field_id`: on the half disc `cap` the passage field is the opposite of the field in the domain at the time `v`, read in the chart `ph`. The added function depends on
the path only through two numbers of full turns.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Abf

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (passageField mE mE_open)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_0Fin.Ltc (Fs Us norm_inv pts_Us dom_sub)
open IGBlueprint.Lib.N72_6Fin.Car (padd passage_eq proj_val padd_cont)

variable {p : ConeProfile} {x : DiskPair} {v : ℝ≥0} {y ρ : ℝ} {f : SphereMap} {a : ℂ → ℝ}

/-- The added function in the chart. -/
def ad (p : ConeProfile) (y ρ : ℝ) (n m : ℤ) (z : ℂ) : ℝ :=
  (period (dual p.K) / 2 - p.circular.strength p.K * (y + 2 * π * n) - chi (dual p.K) * (2 * π * m)) + -p.circular.strength p.K * (ρ * (mu z).re) +
    -p.b * (ρ * (mu z).im) - chi (dual p.K) * ta y ρ z

/-! ### The logarithms of the inverse map -/

theorem logs_spec {U : Window} {s : ℝ} {F : SphereMap} (h : normalizedDisk U s F) :
    (DifferentiableOn ℂ (logRatio D (localCoord F) (-s)) D ∧ ∀ z ∈ D, z ≠ 0 → Complex.exp (logRatio D (localCoord F) (-s) z) = localCoord F z / z) ∧
      DifferentiableOn ℂ (logDeriv D (localCoord F) (-s)) D ∧ ∀ z ∈ D, Complex.exp (logDeriv D (localCoord F) (-s) z) = deriv (localCoord F) z := by
  obtain ⟨hd, hb⟩ := N46_3Fin.chart_conf h
  have h00 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hF0 : localCoord F 0 = 0 := congrArg value h.2.1
  have hne : ∀ w ∈ D, deriv (localCoord F) w ≠ 0 := fun w hw => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hb.injOn hw
  have h0 : deriv (localCoord F) 0 = Complex.exp ((-s : ℝ) : ℂ) := h.2.2.trans (Complex.ofReal_exp _)
  have hq : DifferentiableOn ℂ (fun z => if z = 0 then deriv (localCoord F) 0 else localCoord F z / z) D := by
    have h1 : DifferentiableOn ℂ (dslope (localCoord F) 0) D := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h00)).2 hd
    refine h1.congr fun z _ => ?_
    by_cases hz : z = 0
    · rw [ite_eq_left hz, hz, dslope_same]
    · rw [ite_eq_right hz, dslope_of_ne _ hz, slope_def_field, hF0, sub_zero, sub_zero]
  have k1 := N21_1Pair.logAt_disk_spec (v := ((-s : ℝ) : ℂ)) hq (fun w hw => by
    by_cases hz : w = 0
    · simp only [hz, ite_eq_left]; exact hne 0 h00
    · simp only [hz, ite_eq_right, not_false_eq_true]
      exact div_ne_zero (fun e => hz (hb.injOn hw h00 (e.trans hF0.symm))) hz) (by rw [ite_eq_left rfl]; exact h0)
  have k2 := N21_1Pair.logAt_disk_spec (hd.deriv isOpen_ball) hne h0
  exact ⟨⟨k1.1, fun z hz hz0 => (k1.2.2 z hz).trans (ite_eq_right hz0)⟩, k2.1, k2.2.2⟩

/-! ### The chart of the walk -/

theorem Near.loc (h : Near p x v y ρ f) {z : ℂ} (hz : z ∈ H) : f (pt z) = pt (localCoord f z) ∧ localCoord f z ∈ H := by
  obtain ⟨w, hw, e⟩ := h.sub ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
  have e1 : localCoord f z = w := congrArg value e.symm
  rw [e1]; exact ⟨e.symm, hw⟩

theorem Near.diff (h : Near p x v y ρ f) : DifferentiableOn ℂ (localCoord f) H := fun z hz =>
  (h.chart.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ (by rw [(Near.loc h hz).1]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt

/-- The point of the disc. -/
theorem Near.val (h : Near p x v y ρ f) {z : ℂ} (hz : z ∈ H) : localCoord (coneProjection ∘ f) z = x.1.inv v (ph y ρ z) :=
  congrArg value (h.cov (pt z) (subset_closure ⟨z, hz, rfl⟩))

theorem Near.val_exp (h : Near p x v y ρ f) {z : ℂ} (hz : z ∈ H) : Complex.exp (coverTurn (localCoord f z)) = x.1.inv v (ph y ρ z) :=
  (proj_val (fun _ hz => (Near.loc h hz).1) (fun _ hz => (Near.loc h hz).2) hz).symm.trans (Near.val h hz)

theorem H_conn : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected

theorem ne0 {z : ℂ} (hz : z ∈ H) : z ≠ 0 := fun e => by rw [e] at hz; exact lt_irrefl (0:ℝ) hz

/-- **The first number of turns.** -/
theorem turns_one (hA : AllGen x.1.W) (h : Near p x v y ρ f) :
    ∃ n : ℤ, ∀ z ∈ H, coverTurn (localCoord f z) = logRatio D (x.1.inv v) (-(v:ℝ)) (ph y ρ z) + Complex.I * (y + ρ * mu z) + n * (2 * π * Complex.I) := by
  obtain ⟨⟨l1, l2⟩, -⟩ := logs_spec (norm_inv (T := v) hA)
  have l1 : DifferentiableOn ℂ (logRatio D (x.1.inv v) (-(v:ℝ))) D := l1
  have hφ : MapsTo (ph y ρ) H D := fun z hz => ph_D h.pos hz
  have c0 : ContinuousOn mu H := mu_cont.mono fun z hz => le_of_lt (show 0 < z.im from hz)
  set F : ℂ → ℂ := fun z => coverTurn (localCoord f z) - logRatio D (x.1.inv v) (-(v:ℝ)) (ph y ρ z) - Complex.I * (y + ρ * mu z) with hF
  have hc : ContinuousOn F H := ((continuousOn_const.div (Near.diff h).continuousOn fun z hz => ne0 (Near.loc h hz).2).sub
    (l1.continuousOn.comp ph_diff.continuousOn hφ)).sub (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul c0)))
  have h1 : ∀ z ∈ H, Complex.exp (F z) = 1 := fun z hz => by
    have e1 : Complex.exp (logRatio D (x.1.inv v) (-(v:ℝ)) (ph y ρ z)) = x.1.inv v (ph y ρ z) / ph y ρ z := l2 _ (hφ hz) (ph_ne z)
    have e2 : x.1.inv v (ph y ρ z) ≠ 0 := by rw [← Near.val_exp h hz]; exact Complex.exp_ne_zero _
    have e3 : ph y ρ z ≠ 0 := ph_ne z
    simp only [hF]
    rw [Complex.exp_sub, Complex.exp_sub, Near.val_exp h hz, e1]
    show _ / ph y ρ z = 1
    field_simp
  have hI : Complex.I ∈ H := by show (0:ℝ) < Complex.I.im; simp
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h1 _ hI)
  refine ⟨n, fun z hz => ?_⟩
  have h2 := (N51_3Fin.log_const H_conn hc h1 hz hI).trans hn
  simp only [hF] at h2
  linear_combination h2

theorem argOf_exp {t : ℝ} {w : ℂ} (h : ArgOf t w) : Complex.exp ((Real.log ‖w‖ : ℝ) + t * Complex.I) = w := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 h.1)]; exact h.2.symm

/-- **The second number of turns.** -/
theorem turns_two (hA : AllGen x.1.W) (h : Near p x v y ρ f) (ha : Lift H (localCoord f) a) :
    ∃ m : ℤ, ∀ z ∈ H, π / 2 - 2 * (localCoord f z).arg + (coverTurn (localCoord f z)).im + a z =
      (logDeriv D (x.1.inv v) (-(v:ℝ)) (ph y ρ z)).im + ta y ρ z + 2 * π * m := by
  obtain ⟨-, l1, l2⟩ := logs_spec (norm_inv (T := v) hA)
  have l1 : DifferentiableOn ℂ (logDeriv D (x.1.inv v) (-(v:ℝ))) D := l1
  have hφ : MapsTo (ph y ρ) H D := fun z hz => ph_D h.pos hz
  have hdi : DifferentiableOn ℂ (x.1.inv v) D := (N46_3Fin.chart_conf (norm_inv (T := v) hA)).1
  have ht := ta_lift (y := y) h.pos
  have hm : MapsTo (localCoord f) H H := fun z hz => (Near.loc h hz).2
  have cT : ContinuousOn (fun z => coverTurn (localCoord f z)) H := continuousOn_const.div (Near.diff h).continuousOn fun z hz => ne0 (hm hz)
  set M : ℂ → ℝ := fun z => π / 2 - 2 * (localCoord f z).arg + (coverTurn (localCoord f z)).im + a z -
    ((logDeriv D (x.1.inv v) (-(v:ℝ)) (ph y ρ z)).im + ta y ρ z) with hM
  have hc : ContinuousOn M H := ((((continuousOn_const.sub (continuousOn_const.mul (N57_2Fin.arg_contH.comp (Near.diff h).continuousOn hm))).add
    (Complex.continuous_im.comp_continuousOn cT)).add ha.1)).sub
      ((Complex.continuous_im.comp_continuousOn (l1.continuousOn.comp ph_diff.continuousOn hφ)).add ht.1)
  have h1 : ∀ z ∈ H, ∃ m : ℤ, M z = m * (2 * π) := fun z hz => by
    have hz' : 0 < z.im := hz
    set w := localCoord f z with hw
    have w0 : w ≠ 0 := ne0 (hm hz)
    have d1 : HasDerivAt (localCoord f) (deriv (localCoord f) z) z := ((Near.diff h).differentiableAt (N1_1.isOpen_H.mem_nhds hz)).hasDerivAt
    have d2 : HasDerivAt coverTurn (Complex.I / w ^ 2) w := by
      have := ((hasDerivAt_id w).inv w0).const_mul (-Complex.I)
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      · simp only [id]; ring
      · unfold coverTurn; simp only [Pi.inv_apply, id]; rw [div_eq_mul_inv]
    have d3 : HasDerivAt (fun z => Complex.exp (coverTurn (localCoord f z))) (Complex.exp (coverTurn w) * (Complex.I / w ^ 2 * deriv (localCoord f) z)) z :=
      (d2.comp z d1).cexp
    have d4 : HasDerivAt (fun z => x.1.inv v (ph y ρ z)) (deriv (x.1.inv v) (ph y ρ z) * deriv (ph y ρ) z) z :=
      ((hdi.differentiableAt (isOpen_ball.mem_nhds (hφ hz))).hasDerivAt).comp z (ph_deriv hz').differentiableAt.hasDerivAt
    have d5 := d3.unique (d4.congr_of_eventuallyEq (eventuallyEq_of_mem (N1_1.isOpen_H.mem_nhds hz) fun u hu => Near.val_exp h hu))
    have e1 := argOf_exp (ha.2 z hz)
    have e2 := argOf_exp (ht.2 z hz)
    have e3 : Complex.exp (logDeriv D (x.1.inv v) (-(v:ℝ)) (ph y ρ z)) = deriv (x.1.inv v) (ph y ρ z) := l2 _ (hφ hz)
    have e4 : Complex.exp (2 * Complex.log w) = w ^ 2 := by rw [two_mul, Complex.exp_add, Complex.exp_log w0, sq]
    have e5 : Complex.exp (coverTurn w + ((((π / 2 : ℝ) : ℂ) * Complex.I - 2 * Complex.log w) + ((Real.log ‖deriv (localCoord f) z‖ : ℝ) + a z * Complex.I))) =
        Complex.exp (logDeriv D (x.1.inv v) (-(v:ℝ)) (ph y ρ z) + ((Real.log ‖deriv (ph y ρ) z‖ : ℝ) + ta y ρ z * Complex.I)) := by
      rw [Complex.exp_add, Complex.exp_add, Complex.exp_add (logDeriv _ _ _ _), Complex.exp_sub, e1, e2, e3, e4, ← d5]
      rw [show ((π / 2 : ℝ) : ℂ) * Complex.I = π / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 e5
    refine ⟨m, ?_⟩
    have h2 := congrArg Complex.im hm
    have h3 : (2 * Complex.log w).im = 2 * w.arg := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul, Complex.log_im]
    have h4 : ((m : ℂ) * (2 * π * Complex.I)).im = m * (2 * π) := by
      rw [show (m : ℂ) * (2 * π * Complex.I) = ((m * (2 * π) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    simp only [Complex.add_im, Complex.sub_im, h3, h4, Complex.im_ofReal_mul, Complex.I_im, mul_one, Complex.ofReal_im, zero_add] at h2
    simp only [hM]
    linarith
  have hI : Complex.I ∈ H := by show (0:ℝ) < Complex.I.im; simp
  obtain ⟨m, hm'⟩ := h1 _ hI
  refine ⟨m, fun z hz => ?_⟩
  have h2 := N72_5Fin.zero_of_int (D := fun z => M z - M Complex.I) H_conn (hc.sub continuousOn_const) (fun u hu => by
    obtain ⟨j, hj⟩ := h1 u hu
    exact ⟨j - m, by rw [hj, hm']; push_cast; ring⟩) hI (sub_self _) hz
  have h3 : M z = m * (2 * π) := by rw [← hm']; linarith [h2]
  simp only [hM] at h3
  linarith

/-- **The passage field in the chart.** -/
theorem field_id (hK : 0 < p.K) (hA : AllGen x.1.W) (h : Near p x v y ρ f) (hπ : ρ ≤ π) (ha : Lift H (localCoord f) a) :
    ∃ n m : ℤ, restrictField cap (passageField p x f a) =
      pullAdd cap (ph y ρ) (ad p y ρ n m) (-(x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2)) := by
  obtain ⟨n, hn⟩ := turns_one hA h
  obtain ⟨m, hm⟩ := turns_two hA h ha
  refine ⟨n, m, ?_⟩
  have hN := norm_inv (T := v) hA
  obtain ⟨⟨l1, -⟩, l2, -⟩ := logs_spec hN
  have l1 : DifferentiableOn ℂ (logRatio D (x.1.inv v) (-(v:ℝ))) D := l1
  have l2 : DifferentiableOn ℂ (logDeriv D (x.1.inv v) (-(v:ℝ))) D := l2
  obtain ⟨i1, i2⟩ := N46_3Fin.chart_conf hN
  have i1 : DifferentiableOn ℂ (x.1.inv v) D := i1
  have i3 : InjOn (x.1.inv v) D := i2.injOn
  have i4 : MapsTo (x.1.inv v) D D := fun z hz => by
    have h1 : x.1.inv v z ∈ points (Us x.1.W v) := i2.mapsTo hz
    rw [pts_Us hA] at h1; exact dom_sub hA h1
  have hp : points cap = halfDisk (1/4) := N27_1Q3.points_hCap _
  have hle : cap ≤ hWin := fun z hz => ((show z ∈ halfDisk (1/4) from hp ▸ hz).1 : z ∈ H)
  have hD : points dWin = D := N46_1Noise.dpts
  have hφ : MapsTo (ph y ρ) H D := fun z hz => ph_D h.pos hz
  have hm' : MapsTo (localCoord f) H H := fun z hz => (Near.loc h hz).2
  have F1 : DifferentiableOn ℂ (localCoord (coneProjection ∘ f)) (points hWin) := (i1.comp ph_diff hφ).congr fun z hz => Near.val h hz
  have F2 : InjOn (localCoord (coneProjection ∘ f)) (points hWin) := fun z hz z' hz' e => by
    rw [Near.val h hz, Near.val h hz'] at e
    exact ph_inj h.pos hπ hz hz' (i3 (hφ hz) (hφ hz') e)
  have F3 : MapsTo (localCoord (coneProjection ∘ f)) (points hWin) (points dWin) := fun z hz => by
    rw [hD, Near.val h hz]; exact i4 (hφ hz)
  have F4 : ContinuousOn (padd p f a) (points hWin) := padd_cont (Near.diff h) hm' ha.1
  set C : ℂ → ℝ := fun z => p.circular.strength p.K * (logRatio D (x.1.inv v) (-(v:ℝ)) z).im - chi p.K * (logDeriv D (x.1.inv v) (-(v:ℝ)) z).im +
    -p.b * (logRatio D (x.1.inv v) (-(v:ℝ)) z).re with hC
  have cC : ContinuousOn C (points dWin) := by
    rw [hD]
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn l1.continuousOn)).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn l2.continuousOn))).add (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn l1.continuousOn))
  rw [← hD] at i1 i3
  have i4' : MapsTo (x.1.inv v) (points dWin) (points dWin) := by rw [hD]; exact i4
  have e1 : -(x.1.rechart (p.circular.strength p.K) (chi p.K) (-p.b) v x.2) = pullAdd dWin (x.1.inv v) (fun z => -C z) (-x.2) := by
    have cN : ContinuousOn (fun z => -C z) (points dWin) := cC.neg
    have h1 := N34_5FinDsk.pull_neg (h := x.2) i1 i3 i4' cN
    simp only [neg_neg] at h1
    exact h1.symm
  have hφ' : MapsTo (ph y ρ) (points cap) (points dWin) := fun z hz => by rw [hD]; exact hφ (hle hz)
  have cad : ContinuousOn (ad p y ρ n m) (points cap) := by
    have cmu : ContinuousOn mu (points cap) := mu_cont.mono fun z hz => le_of_lt (show 0 < z.im from hle hz)
    exact ((continuousOn_const.add (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn cmu)))).add
      (continuousOn_const.mul (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn cmu)))).sub (continuousOn_const.mul ((ta_lift h.pos).1.mono hle))
  have cN : ContinuousOn (fun z => -C z) (points dWin) := cC.neg
  rw [e1, N4_6FieldCompose.pullAdd_comp i1 i3 i4' cN (ph_diff.mono hle) ((ph_inj h.pos hπ).mono hle) hφ' cad, ← N27_3Fin.pullAdd_self hle, passage_eq]
  refine (N4_6FieldCompose.pullAdd_comp F1 F2 F3 F4 differentiableOn_id (injOn_id _) hle continuousOn_const _).trans ?_
  refine N14_1.pullAdd_congrOn (fun z hz => Near.val h (hle hz)) (fun z hz => ?_) _
  have h1 := hn z (hle hz)
  have h2 := hm z (hle hz)
  have h3 : (coverTurn (localCoord f z)).im = (logRatio D (x.1.inv v) (-(v:ℝ)) (ph y ρ z)).im + (y + ρ * (mu z).re) + 2 * π * n := by
    rw [h1, show (n : ℂ) * (2 * π * Complex.I) = ((2 * π * n : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  have h4 : (coverTurn (localCoord f z)).re = (logRatio D (x.1.inv v) (-(v:ℝ)) (ph y ρ z)).re - ρ * (mu z).im := by
    rw [h1, show (n : ℂ) * (2 * π * Complex.I) = ((2 * π * n : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp; ring
  show padd p f a z + 0 = -C (ph y ρ z) + ad p y ρ n m z
  unfold padd ad
  simp only [hC]
  rw [h2, h3, h4, N72_5Fin.chi_dual' hK]
  ring

end IGBlueprint.Lib.N72_7Fin.Abf
