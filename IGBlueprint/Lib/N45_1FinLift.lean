import IGBlueprint.Lib.N45_1FinCover

/-! # Node 45.1: the clock, and the choice of the lift

`LiftStep`: along a driver which sits at the tip, the lift of the chart at the driver is a continuous logarithm of the path, so it
differs from the given logarithm by one multiple of the full turn. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N45_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N34_5Fin IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin
open InwardLift RadSew

/-! ### The clock -/

section Clock
variable {d : InwardLift} (hc : d.clock)
include hc

theorem time_phys (s : ℝ) : d.time (d.phys s) = s := Function.rightInverse_invFun hc.2.2.1 s

theorem phys_time (t : ℝ) : d.phys (d.time t) = t := hc.1.injective (time_phys hc _)

theorem phys_mono : StrictMono d.phys := fun a b hab =>
  hc.1.lt_iff_lt.1 (by rwa [time_phys hc, time_phys hc])

theorem phys_cont : Continuous d.phys :=
  (phys_mono hc).monotone.continuous_of_surjective fun t => ⟨_, phys_time hc t⟩

theorem phys_Iic (s : ℝ) : d.phys '' Iic s = Iic (d.phys s) := by
  ext t
  refine ⟨?_, fun ht => ⟨d.time t, ?_, phys_time hc t⟩⟩
  · rintro ⟨r, hr, rfl⟩; exact (phys_mono hc).monotone hr
  · rw [mem_Iic, ← time_phys hc s]; exact hc.1.monotone ht

theorem prefixCopy_eq (s : ℝ) (j : ℤ) : d.prefixCopy s j = deck j '' (d.liftAt '' Iic s) := by
  rw [prefixCopy, ← phys_Iic hc, image_image d.L]; rfl

theorem chart (s : ℝ) : Chart (win (d.regionAt s)) s (d.f s) := ⟨(hc.2.2.2 s).1, (hc.2.2.2 s).2⟩

variable (hd : d.valid)
include hd

theorem liftAt_cont : Continuous d.liftAt := hd.2.2.2.1.comp (phys_cont hc)

omit hc in
theorem exp_liftAt (s : ℝ) : Complex.exp (d.liftAt s) = d.X (d.phys s) := (hd.2.2.2.2.1 _).1

theorem regionAt_eq (s : ℝ) : d.regionAt s = connectedComponentIn (Complex.exp '' (d.liftAt '' Iic s))ᶜ 0 := by
  have : d.X '' Iic (d.phys s) = Complex.exp '' (d.liftAt '' Iic s) := by
    rw [← phys_Iic hc, ← image_comp, ← image_comp]
    exact image_congr fun r _ => (exp_liftAt hd r).symm
  rw [regionAt, dom, this]

end Clock

/-! ### The driver -/

/-- The driver after the time `s`. -/
def drv (w : ℝ → ℝ) (s : ℝ) : Angle := fun r => w (s + r)

theorem shift_drv (w : ℝ → ℝ) (s : ℝ) (r : ℝ≥0) : shiftW (drv w s) r = drv w (s + r) := by
  funext u; simp only [shiftW, drv, NNReal.coe_add, add_assoc]

variable {d : InwardLift} {w : ℝ → ℝ}

theorem drives_pre (h : d.drives w) : Pre d w := ⟨h.2.1, fun s => (h.2.2 s).1, fun s => (h.2.2 s).2.2.2⟩

theorem Pre.allGen (h : Pre d w) (s : ℝ) : AllGen (drv w s) where
  cont := h.cont.comp (by fun_prop)
  gen r t := by rw [shift_drv]; exact (h.flow _ t).1
  tip r := by
    rw [shift_drv, continuous_iff_continuousAt]
    intro t
    refine ((h.flow (s + r) (t + 1)).2.2 t ⟨bot_le, le_self_add⟩).continuousAt ?_
    exact mem_of_superset (Iio_mem_nhds (lt_add_one t)) fun u hu => ⟨bot_le, (mem_Iio.1 hu).le⟩

theorem Pre.read (h : Pre d w) (s : ℝ) (t : ℝ≥0) : ∀ z ∈ closure D, d.f (s + t) (pt z) = d.f s (pt (radialInv (drv w s) t z)) :=
  (h.flow s t).2.1

theorem impression_eq (d : InwardLift) (s x : ℝ) : d.impression s x = lift (d.f s) s (x : ℂ) := by
  show (x : ℂ) * Complex.I + bd (d.f s) s (cis x) = _
  rw [lift, cis_eq, mul_comm]

/-- The lift of the chart at the driver, read in an earlier chart. -/
theorem Pre.lift_tip (hc : d.clock) (h : Pre d w) (s : ℝ) (t : ℝ≥0) :
    lift (d.f (s + t)) (s + t) (w (s + t) : ℂ) = lift (d.f s) s (radialCoverTip (drv w s) t) :=
  lift_step (chart hc s) (chart hc (s + t)) (h.allGen s).cont ((h.allGen s).gen0 t) (h.read s t) (by simp) (by
    rw [cis_eq]; exact (h.tip (s + t)).symm ▸ OnePoint.coe_ne_infty _)

theorem Pre.tip_mem (h : Pre d w) (s : ℝ) (t : ℝ≥0) : radialCoverTip (drv w s) t ∈
    {z : ℂ | 0 ≤ z.im ∧ d.f s (pt (Complex.exp (Complex.I * z))) ≠ pole} := by
  have hA := h.allGen s
  refine ⟨radialCoverTip_im_nonneg hA.cont (hA.gen0 t), ?_⟩
  rw [radialCoverTip_exp hA.cont (hA.gen0 t), radialTip, ← h.read s t _ (mem_closure_D_cis _)]
  exact (h.tip (s + t)).symm ▸ OnePoint.coe_ne_infty _

theorem Pre.lift_cont (hc : d.clock) (h : Pre d w) : Continuous fun t => lift (d.f t) t (w t : ℂ) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have h1 : Continuous fun t : ℝ => lift (d.f (t₀ - 1)) (t₀ - 1) (radialCoverTip (drv w (t₀ - 1)) (t - (t₀ - 1)).toNNReal) :=
    (chart hc (t₀ - 1)).lift_cont.comp_continuous
      ((continuous_coverTip (h.allGen _)).comp (by fun_prop)) fun t => h.tip_mem _ _
  refine h1.continuousAt.congr ?_
  filter_upwards [Ioi_mem_nhds (show t₀ - 1 < t₀ by linarith)] with t ht
  have h2 := h.lift_tip hc (t₀ - 1) (t - (t₀ - 1)).toNNReal
  rw [Real.coe_toNNReal _ (sub_nonneg.2 (le_of_lt ht)), add_sub_cancel] at h2
  exact h2.symm

theorem Pre.lift_exp (hc : d.clock) (h : Pre d w) (t : ℝ) :
    Complex.exp (lift (d.f t) t (w t : ℂ)) = d.X (d.phys t) := by
  have h1 := (chart hc t).lift_exp (z := (w t : ℂ)) (by simp) (by
    rw [cis_eq]; exact (h.tip t).symm ▸ OnePoint.coe_ne_infty _)
  rw [cis_eq] at h1
  exact OnePoint.coe_injective (h1.trans (h.tip t))

theorem cis_neg_turn (x : ℝ) (k : ℤ) : cis (-(x + fullTurn * k)) = cis (-x) := by
  have := Complex.exp_int_mul_two_pi_mul_I (-k)
  rw [cis, cis, show ((-(x + fullTurn * k) : ℝ) : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * (2 * π * Complex.I) by
    push_cast [fullTurn]; ring, Complex.exp_add, this, mul_one]

theorem cis_turn (x : ℝ) (k : ℤ) : cis (x + fullTurn * k) = cis x := by
  have := cis_neg_turn (-x) (-k)
  rwa [show -(-x + fullTurn * ((-k : ℤ) : ℝ)) = x + fullTurn * k by push_cast; ring, neg_neg] at this

/-- Only the class of the driver matters for the flow. -/
theorem diskSol_turn (W : Angle) (k : ℤ) : DiskSol (fun r => W r + fullTurn * k) = DiskSol W := by
  funext t z y
  simp only [DiskSol, cis_neg_turn]

theorem radialDomain_turn (W : Angle) (k : ℤ) : radialDomain (fun r => W r + fullTurn * k) = radialDomain W := by
  funext t; simp only [radialDomain, diskSol_turn]

theorem radialMap_turn (W : Angle) (k : ℤ) : radialMap (fun r => W r + fullTurn * k) = radialMap W := by
  funext t z; simp only [radialMap, diskSol_turn]

theorem radialInv_turn (W : Angle) (k : ℤ) : radialInv (fun r => W r + fullTurn * k) = radialInv W := by
  funext t z; simp only [radialInv, radialDomain_turn, radialMap_turn]

theorem radialTip_turn (W : Angle) (k : ℤ) : radialTip (fun r => W r + fullTurn * k) = radialTip W := by
  funext t; simp only [radialTip, radialInv_turn, cis_turn]

theorem diskGenerated_turn (W : Angle) (k : ℤ) : diskGenerated (fun r => W r + fullTurn * k) = diskGenerated W := by
  funext t; simp only [diskGenerated, radialDomain_turn, radialMap_turn, radialInv_turn, radialTip_turn]

/-- **One turn index makes the driver agree with the logarithm of the path.** -/
theorem liftStep : LiftStep := by
  intro d w hd hc h
  have hex : ∀ t, Complex.exp (lift (d.f t) t (w t : ℂ) - d.liftAt t) = 1 := fun t => by
    rw [Complex.exp_sub, h.lift_exp hc, exp_liftAt hd, div_self (hd.2.2.2.2.1 _).2]
  have hcon : ∀ t, lift (d.f t) t (w t : ℂ) - d.liftAt t = lift (d.f 0) 0 (w 0 : ℂ) - d.liftAt 0 := fun t =>
    N29_5Fin.const_of_exp_one isPreconnected_univ ((h.lift_cont hc).sub (liftAt_cont hc hd)).continuousOn
      (fun s _ => hex s) (mem_univ t) (mem_univ 0)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hex 0)
  have hL : ∀ t, lift (d.f t) t ((w t + fullTurn * ((-n : ℤ) : ℝ) : ℝ) : ℂ) = d.liftAt t := fun t => by
    have h1 := lift_deck (d.f t) t (w t : ℂ) (-n)
    have h2 := (hcon t).trans hn
    rw [show ((w t + fullTurn * ((-n : ℤ) : ℝ) : ℝ) : ℂ) = (w t : ℂ) + 2 * π * ((-n : ℤ) : ℂ) by push_cast [fullTurn]; ring, h1]
    push_cast
    linear_combination h2
  refine ⟨-n, hc, h.cont.add continuous_const, fun s => ⟨?_, ?_, fun x hx hx' => ?_, fun t => ?_⟩⟩
  · rw [cpt, cis_turn]; exact h.tip s
  · rw [impression_eq]; exact hL s
  · rw [impression_eq, ← hL s, lift, lift, cis_eq, cis_eq, hx] at hx'
    have h1 := mul_left_cancel₀ Complex.I_ne_zero (add_right_cancel hx')
    exact_mod_cast h1
  · obtain ⟨h1, h2, h3⟩ := h.flow s t
    show diskGenerated (fun r : ℝ≥0 => w (s + r) + fullTurn * ((-n : ℤ) : ℝ)) t ∧ (∀ z ∈ closure D, d.f (s + t) (pt z) =
      d.f s (pt (radialInv (fun r : ℝ≥0 => w (s + r) + fullTurn * ((-n : ℤ) : ℝ)) t z))) ∧
        ContinuousOn (radialTip (fun r : ℝ≥0 => w (s + r) + fullTurn * ((-n : ℤ) : ℝ))) (Icc 0 t)
    rw [diskGenerated_turn, radialInv_turn, radialTip_turn]
    exact ⟨h1, h2, h3⟩

end IGBlueprint.Lib.N45_1Fin
