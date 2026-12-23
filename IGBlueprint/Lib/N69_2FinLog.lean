import IGBlueprint.Lib.N69_2FinAsm
import IGBlueprint.Lib.N62_7FinBnk
import IGBlueprint.Lib.N62_7FinStm

/-!
# Node 69.2: the logarithm of the stem

`StemGood.exists_log`: a good stem `S` is the lift `lm T 0` of 62.7 for a simple logarithm `T` of the first part of the lower bank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N59_2Fin

variable {u : ℂ} {a : Arrival} {S : Curve} {l : ℝ}

/-- The Möbius coordinate of the image is the exponential. -/
theorem bb_cover (hu : u ∈ H) {x : Sph} (hx : x ≠ pt 0) : bb (-u⁻¹) (coverOut u x) = ex x := by
  have hz : -u⁻¹ ∈ H := N7_1F.J_mem hu
  by_cases h : ex x = 1
  · rw [coverOut_of_eq hu hx h, h, bb_pole]
  · rw [coverOut_of_ne hu hx h, bb_pt]
    have h0 : (1 : ℂ) - ex x ≠ 0 := fun e => h (by linear_combination -e)
    have hk : (kap u : ℂ) * Complex.I = -u⁻¹ - star (-u⁻¹) := by
      have h3 : (-u⁻¹).im = kap u / 2 := by unfold kap; rw [Complex.neg_im, Complex.inv_im]; ring
      refine Complex.ext ?_ ?_
      · simp
      · have h4 : (-u⁻¹ - star (-u⁻¹)).im = 2 * (-u⁻¹).im := by
          have : (star (-u⁻¹)).im = -(-u⁻¹).im := rfl
          rw [Complex.sub_im, this]; ring
        rw [h4, h3]; simp; ring
    have hk0 : (kap u : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (kap_pos hu).ne') Complex.I_ne_zero
    have e1 : mob u (ex x) - -u⁻¹ = (kap u : ℂ) * Complex.I * (ex x / (1 - ex x)) := by unfold mob; ring
    have e2 : mob u (ex x) - star (-u⁻¹) = (kap u : ℂ) * Complex.I / (1 - ex x) := by
      have : mob u (ex x) - star (-u⁻¹) = (mob u (ex x) - -u⁻¹) + (-u⁻¹ - star (-u⁻¹)) := by ring
      rw [this, e1, ← hk]; field_simp; ring
    have hk1 : (kap u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (kap_pos hu).ne'
    rw [e1, e2]; field_simp

/-- The logarithmic coordinate. -/
def lg (x : Sph) : ℂ := Complex.I * wc x

theorem exp_lg (x : Sph) : Complex.exp (lg x) = ex x := rfl

theorem up_lg {x : Sph} (hx : x ≠ pt 0) : up (lg x) = x := by
  unfold up lg
  rw [show -Complex.I * (Complex.I * wc x) = wc x by linear_combination -(wc x) * Complex.I_sq, ← exchange_eq hx, N3_2.exchange_exchange]

theorem lg_up (T : ℂ) : lg (up T) = T := up_inj (up_lg (up_ne T))

theorem lg_cont {x : Sph} (hx : x ≠ pt 0) : ContinuousAt lg x := continuousAt_const.mul (continuousAt_wc hx)

theorem lg_lap (t : ℝ) : lg (lapAt t) = (fullTurn * t : ℝ) * Complex.I := by
  unfold lg wc lapAt
  rw [N3_2.exchange_exchange]
  show Complex.I * ((fullTurn*t : ℝ) : ℂ) = _
  ring

theorem up_lap (t : ℝ) : up ((fullTurn * t : ℝ) * Complex.I) = lapAt t := by
  rw [← lg_lap, up_lg]
  intro h
  have := congrArg exchange h
  unfold lapAt at this
  rw [N3_2.exchange_exchange, exchange_zero] at this
  exact OnePoint.coe_ne_infty _ this

theorem StemGood.z_mem (hS : StemGood u a S l) : a.z ∈ H := hS.slit.seed

theorem StemGood.u_eq (hS : StemGood u a S l) : -a.z⁻¹ = u := by rw [hS.seed, inv_neg, inv_inv, neg_neg]

/-- **The stem is the lift on the sheet `0` for a suitable logarithm.** -/
theorem StemGood.exists_log (hu : u ∈ H) (hS : StemGood u a S l) :
    ∃ T, LogLift a.z a.stem T ∧ S = Curve.ofFun (lm T 0) := by
  have h0 : ∀ t ∈ Ioc (0:ℝ) 1, S.run t ≠ pt 0 := fun t ht h => by
    have h1 := hS.simple ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (h.trans hS.start.symm)
    exact ht.1.ne' h1
  have hg : ContinuousOn (fun t => coverOut u (S.run t)) (Icc 0 1) := by
    have h1 : ContinuousOn (coverOut u) S.trace :=
      (N17_2Rev.continuous_exchange.comp (continuous_diskToHalf u hu)).comp_continuousOn hS.cont
    exact h1.comp (continuous_run S).continuousOn fun t ht => ⟨t, ht, rfl⟩
  have hA : a.stem = Curve.ofFun fun t => coverOut u (S.run t) := hS.image.symm
  have hz : coverOut u (S.run 0) = pt a.z := by
    rw [show S.run 0 = pt 0 from hS.start, hS.seed]
    have := cover_zero (z := a.z) hS.z_mem
    rw [hS.u_eq, hS.seed] at this; exact this
  have hc : ContinuousOn (fun t => lg (S.run t)) (Ioc 0 1) := fun t ht =>
    (ContinuousAt.comp (f := S.run) (lg_cont (h0 t ht)) (continuous_run S).continuousAt).continuousWithinAt
  have hi : InjOn (fun t => lg (S.run t)) (Ioc 0 1) := fun t ht t' ht' h => by
    have h1 := congrArg up (show lg (S.run t) = lg (S.run t') from h)
    rw [up_lg (h0 t ht), up_lg (h0 t' ht')] at h1
    exact hS.simple ⟨ht.1.le, ht.2⟩ ⟨ht'.1.le, ht'.2⟩ h1
  have he : ∀ t ∈ Ioc (0:ℝ) 1, Complex.exp (lg (S.run t)) = bb a.z (coverOut u (S.run t)) := fun t ht => by
    rw [exp_lg, hS.seed, bb_cover hu (h0 t ht)]
  obtain ⟨T, hT⟩ := logLift_of hg hz hc hi he
  rw [← hA] at hT
  obtain ⟨ψ, hψ⟩ := exists_clocked hg
  have hpos : ∀ t ∈ Ioc (0:ℝ) 1, ψ t ∈ Ioc (0:ℝ) 1 := fun t ht => by
    refine ⟨lt_of_le_of_ne (hψ.maps ⟨ht.1.le, ht.2⟩).1 fun h => ?_, (hψ.maps ⟨ht.1.le, ht.2⟩).2⟩
    have h1 := hψ.run t ⟨ht.1.le, ht.2⟩
    rw [← h, ← hA] at h1
    have h2 : a.stem.run 0 = pt a.z := hS.slit.start
    rw [h2] at h1
    have h3 := he t ht
    rw [← h1, bb_seed] at h3
    exact Complex.exp_ne_zero _ h3
  have hrun : ∀ t ∈ Icc (0:ℝ) 1, a.stem.run (ψ t) = coverOut u (S.run t) := fun t ht => by rw [hA]; exact hψ.run t ht
  obtain ⟨n, hn⟩ := InteractingSLE.Sec7.exists_int_eqOn_of_exp_eq (isPreconnected_Ioc (a := (0:ℝ)) (b := 1))
    (f₁ := fun t => lg (S.run t)) (f₂ := fun t => T (ψ t)) hc
    (hT.cont.comp (hψ.cont.mono Ioc_subset_Icc_self) hpos) fun t ht => by
      rw [he t ht, hT.exp _ (hpos t ht), hrun t ⟨ht.1.le, ht.2⟩]
  let T' : ℝ → ℂ := fun s => T s + n * (2 * π * Complex.I)
  have hT' : LogLift a.z a.stem T' := ⟨hT.cont.add continuousOn_const, fun s hs t ht h => hT.inj hs ht (add_right_cancel h),
    fun s hs => (exp_sheet (T s) n).trans (hT.exp s hs)⟩
  refine ⟨T', hT', ?_⟩
  rw [← ofFun_run S]
  refine ofFun_reparam (lm_cont hS.slit hT' 0) hψ.toClk fun t ht => ?_
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, hψ.zero, lm_zero]; exact hS.start.symm
  · rw [lm_pos 0 (hpos t ⟨h, ht.2⟩).1]
    have h1 := hn t ⟨h, ht.2⟩
    show up (T (ψ t) + n * (2 * π * Complex.I) + ((0:ℤ):ℂ) * (2 * π * Complex.I)) = _
    rw [← h1, Int.cast_zero, zero_mul, add_zero, up_lg (h0 t ⟨h, ht.2⟩)]

/-- The logarithm at the landing. -/
theorem StemGood.log_one (hS : StemGood u a S l) {T : ℝ → ℂ} (hT : LogLift a.z a.stem T) (h : S = Curve.ofFun (lm T 0)) :
    T 1 = (fullTurn * l : ℝ) * Complex.I := by
  obtain ⟨φ, hφ⟩ := exists_clocked (lm_cont hS.slit hT 0)
  have h1 := hS.finish
  rw [h, hφ.finish, lm_pos 0 one_pos, Int.cast_zero, zero_mul, add_zero] at h1
  rw [← lg_up (T 1), h1, lg_lap]

end IGBlueprint.Lib.N69_2Fin
