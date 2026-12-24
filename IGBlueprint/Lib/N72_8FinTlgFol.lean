import IGBlueprint.Lib.N72_8FinTlgTip
import IGBlueprint.Lib.N72_8FinTlgFlw
import IGBlueprint.Lib.N62_8FinRigCmp

/-!
# Node 72.8, `Tsn.LocalGo`: beyond a common landing

`Tip.follow`: as long as the rest of `X` stays small, its points go to points of the rest of `Y`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_8Fin.Tlg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap)
open IGBlueprint.Lib.N62_8Fin (Sample cap_pts)
open IGBlueprint.Lib.N63_6Fin (Sym hd hd_ball)
open IGBlueprint.Lib.N72_8Fin.Tsn (Match)
open QuantumZipper (Hbar)

theorem sym_of {G ϑ : ℂ → ℂ} (g1 : DifferentiableOn ℂ G (ball 0 2)) (g2 : InjOn G (ball 0 2)) (g3 : G 0 = 0) (g4 : MapsTo G (halfDisk 2) H)
    (t1 : DifferentiableOn ℂ ϑ (ball 0 2)) (t2 : ∀ z ∈ ball (0 : ℂ) 2, Complex.exp (ϑ z) = deriv G z) (t3 : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) 2 → (ϑ x).im = 0) : Sym G ϑ := by
  have hb : ball (0 : ℂ) 1 ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  refine ⟨g1.mono hb, g2.mono hb, g3, fun z hz => g4 ⟨hz.1, hb hz.2⟩, t1.mono hb, fun z hz => t2 z (hb hz), N62_8Fin.real_jets (t1.mono hb) fun x hx => t3 x ?_⟩
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith

variable {Φ : ℂ → ℂ} {W : Set ℂ} {J : Set ℝ} {w v : Word} {X Y : Stage} {s : Side} {r r' : ℝ≥0} {κ k : ℝ} {g h : HField} {α : ℂ → ℝ} {U : Set Sample}

/-- **Beyond the landing the points of `X` go to points of `Y`.** -/
theorem Tip.follow (P : Tip Φ W J w v X Y s r r' κ) (hU : N65_1Fin.MarkSet k U) (M : Match k w v g h Φ α W J) {A B : Stage} (RA : N43_1Fin.Rst X A r) (RB : N43_1Fin.Rst Y B r')
    (regA : Reg (X.reword w r) A) (regB : Reg (Y.reword v r') B) (oA : (X.reword w r).ordered) (oB : (Y.reword v r').ordered)
    (mA : (X.reword w r, (A.path, X.active k g r)) ∈ U) (mB : (Y.reword v r', (B.path, Y.active k h r')) ∈ U) {q₀ : ℝ≥0} (hq₀ : (q₀ : ℝ≥0∞) < A.life)
    (hsm : ∀ q ≤ q₀, ‖A.η q‖ ≤ κ / 2) :
    ∃ Q : ℝ≥0, (Q : ℝ≥0∞) ≤ B.life ∧ ∀ q ≤ q₀, X.η (r + q) ∈ W ∪ Complex.ofReal '' J ∧ ∃ q' ≤ Q, Y.η (r' + q') = Φ (X.η (r + q)) := by
  have hκ := P.pos
  have hκ0 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  obtain ⟨G, g1, g2, g3, g4, g5, g6⟩ := P.germ M
  have hbx : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) 2 → |x| < 2 := fun x hx => by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hx
  obtain ⟨ϑ, t1, t2, t3⟩ := Rid.exists_theta two_pos g1 g2 fun x hx => ⟨(g5 x (hbx x hx)).1, Complex.pos_iff.2 ⟨(g5 x (hbx x hx)).2.2, (g5 x (hbx x hx)).2.1.symm⟩⟩
  have hsub : halfDisk 2 ⊆ ball (0 : ℂ) 2 := fun z hz => hz.2
  obtain ⟨c, hc⟩ := P.field M RA RB g1 g2 g4 g6 (t1.continuousOn.mono hsub) fun z hz => t2 z (hsub hz)
  have S' := sym_of g1 g2 g3 g4 t1 t2 t3
  have S : Sym (fun z => (κ : ℂ) * z) (fun _ => ((Real.log κ : ℝ) : ℂ)) := sym_of (by fun_prop) (fun z _ z' _ e => mul_left_cancel₀ hκ0 e) (mul_zero _)
    (fun z hz => scale_up hκ hz) (by fun_prop) (fun z _ => by
      have : HasDerivAt (fun z => (κ : ℂ) * z) κ z := by simpa using (hasDerivAt_id z).const_mul (κ : ℂ)
      rw [this.deriv, ← Complex.ofReal_exp, Real.exp_log hκ]) fun x _ => Complex.ofReal_im _
  -- the smaller window
  have h12 : halfDisk 1 ⊆ halfDisk 2 := fun z hz => ⟨hz.1, ball_subset_ball (by norm_num) hz.2⟩
  have hle : hCap 1 ≤ hCap 2 := by show points _ ⊆ points _; rw [cap_pts, cap_pts]; exact h12
  have hp : points (hCap 2) = halfDisk 2 := cap_pts 2
  have hc1 := congrArg (restrictField (hCap 1)) hc
  unfold coordField at hc1
  rw [N21_2.restrictField_pullAdd hle (by rw [hp]; fun_prop) (by rw [hp]; exact fun z _ z' _ e => mul_left_cancel₀ hκ0 e) (by rw [hp]; exact fun z hz => scale_up hκ hz)
      (by rw [hp]; exact continuousOn_const), N21_2.restrictField_pullAdd hle (by rw [hp]; exact g1.mono hsub) (by rw [hp]; exact g2.mono hsub) (by rw [hp]; exact g4)
      (by rw [hp]; exact continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (t1.continuousOn.mono hsub)))] at hc1
  obtain ⟨f1, f2⟩ := hU.same _ mA _ mB _ _ _ _ c S S' hc1
  obtain ⟨m, hm⟩ := P.landX
  obtain ⟨m', hm'⟩ := P.landY
  have lX := (N62_8Fin.landing_facts P.oX P.rX.gen P.rX.fr.1 P.rX.zero P.rX.tr hm).1.2
  have lY := (N62_8Fin.landing_facts P.oY P.rY.gen P.rY.fr.1 P.rY.zero P.rY.tr hm').1.2
  have hF := f2 (no_shift oA oB lX lY S S' f1) (1 / 2) ⟨by norm_num, by norm_num⟩
  have lA : 0 < A.life := by rw [RA.life]; exact tsub_pos_of_lt RA.lt
  have lB : 0 < B.life := by rw [RB.life]; exact tsub_pos_of_lt RB.lt
  obtain ⟨Q, hQ, hQ'⟩ := follow_pts regA lA regB lB S.hol.continuousOn S'.hol.continuousOn (by norm_num) hF hq₀ fun q hq => by
    refine ⟨((κ⁻¹ : ℝ) : ℂ) * A.η q, ⟨?_, ?_⟩, ?_⟩
    · rw [Complex.im_ofReal_mul]; exact mul_nonneg (inv_nonneg.2 hκ.le) (regA.gen.2.1 q ((ENNReal.coe_le_coe.2 hq).trans hq₀.le))
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hκ), inv_mul_le_iff₀ hκ]; linarith [hsm q hq]
    · show A.η q = (κ : ℂ) * (((κ⁻¹ : ℝ) : ℂ) * A.η q)
      rw [← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hκ0, one_mul]
  refine ⟨Q, hQ, fun q hq => ?_⟩
  obtain ⟨u, hu, e1, q', hq', e2⟩ := hQ' q hq
  have hu2 : ‖u‖ < 2 := hu.2.trans_lt (by norm_num)
  have e3 : capX X r κ u = X.η (r + q) := by
    show zipMap X r ((κ : ℂ) * u) = _
    have e1' : A.η q = (κ : ℂ) * u := e1
    rw [← e1', Rid.zip_rest P.rX RA ((ENNReal.coe_le_coe.2 hq).trans hq₀.le)]
  have hcl : (κ : ℂ) * u ∈ Hbar ∧ ‖(κ : ℂ) * u‖ ≤ 2 * κ := by
    refine ⟨?_, ?_⟩
    · show 0 ≤ ((κ : ℂ) * u).im
      rw [Complex.im_ofReal_mul]; exact mul_nonneg hκ.le hu.1
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ, mul_comm 2]; exact mul_le_mul_of_nonneg_left hu2.le hκ.le
  refine ⟨by rw [← e3]; exact (P.cap _ hcl.1 hcl.2).1, q', hq', ?_⟩
  rw [← Rid.zip_rest P.rY RB ((ENNReal.coe_le_coe.2 hq').trans hQ), e2, g6 u ⟨hu.1, hu2⟩, e3]

end IGBlueprint.Lib.N72_8Fin.Tlg
