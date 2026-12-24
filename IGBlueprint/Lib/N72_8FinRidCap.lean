import IGBlueprint.Lib.N4_1ChainImg
import IGBlueprint.Lib.N4_1ChainSide
import IGBlueprint.Lib.N62_4DiskLaunch
import IGBlueprint.Lib.N14_1LiftAgreement

/-!
# Node 72.8, `Goi.TwinStep`: the capacity of the hulls seen through a conformal map

`cap_lip`: `P` is conformal in a disc at the root, real on the real line and fixes the root. For hulls near the root the capacity of the image by `P` is a Lipschitz function of the time.
The clock of the image chain of node 4.1 (`N4_1Chain.Duo.stage`) is used, with two launches from discs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ComplexOrder

namespace IGBlueprint.Lib.N72_8Fin.Rid

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_4 (diskLaunch diskLaunch_coord diskLaunch_valid diskNest diskNest_valid)
open IGBlueprint.Lib.N4_1Chain
open InteractingSLE.ConformalImage (hcapSet)
open InteractingSLE.ZhanGT4.A1Ref (hcapSet_fwdHull)

/-- **The capacity through a conformal map is Lipschitz in the time.** -/
theorem cap_lip {w : Word} (hw : w.ready) {P : ℂ → ℂ} {β : ℂ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hd : DifferentiableOn ℂ P (ball 0 ρ)) (hi : InjOn P (ball 0 ρ)) (h0 : P 0 = 0)
    (hH : MapsTo P (halfDisk ρ) H) (hr : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) ρ → (P x).im = 0 ∧ 0 < deriv P x) (hl : Lift (halfDisk ρ) P β) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (a : Stage) (S : ℝ≥0), Continuous a.W → a.W 0 = 0 → Continuous a.η → a.generated → (S : ℝ≥0∞) ≤ a.life →
      (∀ t ≤ S, 0 ≤ (a.η t).im ∧ ‖a.η t‖ ≤ ρ / 4) → ∀ t ≤ S, ∀ t' ≤ S, t ≤ t' →
        hcapSet (P '' a.toDrive.hull t') - hcapSet (P '' a.toDrive.hull t) ≤ Q * ((t' : ℝ) - t) := by
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have nm : ∀ z : ℂ, ‖(ρ : ℂ) * z‖ = ρ * ‖z‖ := fun z => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have im' : ∀ z : ℂ, ((ρ : ℂ) * z).im = ρ * z.im := fun z => by simp
  have hb : MapsTo (fun z : ℂ => (ρ : ℂ) * z) (ball 0 1) (ball 0 ρ) := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢; rw [nm]; nlinarith
  have hh : MapsTo (fun z : ℂ => (ρ : ℂ) * z) (halfDisk 1) (halfDisk ρ) := fun z hz =>
    ⟨show 0 < ((ρ : ℂ) * z).im by rw [im']; exact mul_pos hρ hz.1, hb hz.2⟩
  have hd1 : Differentiable ℂ (fun z : ℂ => (ρ : ℂ) * z) := by fun_prop
  have hi1 : Function.Injective (fun z : ℂ => (ρ : ℂ) * z) := fun z w e => mul_left_cancel₀ hρc e
  have ho : ∀ r : ℝ, IsOpen (halfDisk r) := fun r => QuantumZipper.isOpen_H.inter isOpen_ball
  have hl1 : Lift (halfDisk 1) (fun z : ℂ => (ρ : ℂ) * z) (fun _ => 0) := by
    refine ⟨continuousOn_const, fun z _ => ?_⟩
    have h1 : deriv (fun z : ℂ => (ρ : ℂ) * z) z = ρ := by simp
    rw [h1]
    exact ⟨hρc, by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]; simp [cis]⟩
  have hl2 : Lift (halfDisk 1) (P ∘ fun z : ℂ => (ρ : ℂ) * z) (fun z => β (ρ * z) + 0) :=
    N14_1.lift_comp_on (ho 1) (ho ρ) (hd.mono fun z hz => hz.2) hd1.differentiableOn hh hl hl1
  set N := diskNest (1 / 4) (1 / 2) (3 / 4) with hN
  have hNv : N.valid := diskNest_valid (by norm_num) (by norm_num) (by norm_num)
  set A := diskLaunch w (fun z : ℂ => (ρ : ℂ) * z) (fun _ => 0) with hA
  set B := diskLaunch w (P ∘ fun z : ℂ => (ρ : ℂ) * z) (fun z => β (ρ * z) + 0) with hB
  have hAv : A.valid N := (diskLaunch_valid (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw (by simp) hd1.continuous.continuousOn hi1.injOn hd1.differentiableOn
    (fun z hz => (hh hz).1) hl1 (fun x _ => by simp) (fun x _ y _ hxy => by simpa using mul_lt_mul_of_pos_left hxy hρ)).1
  have hxb : ∀ x : ℝ, |x| ≤ 3 / 4 → ((ρ * x : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := fun x hx => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hρ]; nlinarith
  have hc1 : ∀ x : ℝ, (P ∘ fun z : ℂ => (ρ : ℂ) * z) (x : ℂ) = P ((ρ * x : ℝ) : ℂ) := fun x => by simp
  have hm : StrictMonoOn (fun x : ℝ => (P x).re) (Ioo (-ρ) ρ) := by
    have hbx : ∀ x ∈ Ioo (-ρ) ρ, (x : ℂ) ∈ ball (0 : ℂ) ρ := fun x hx => by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx
    have hdx : ∀ x ∈ Ioo (-ρ) ρ, HasDerivAt (fun x : ℝ => (P x).re) (deriv P x).re x := fun x hx =>
      ((hd.differentiableAt (isOpen_ball.mem_nhds (hbx x hx))).hasDerivAt.real_of_complex)
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx => (hdx x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioo] at hx
    rw [(hdx x hx).deriv]
    have := (hr x (hbx x hx)).2
    rw [Complex.lt_def] at this
    exact this.1
  have hBv : B.valid N := by
    refine (diskLaunch_valid (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw (by simp [h0]) (hd.continuousOn.comp hd1.continuous.continuousOn hb)
      (hi.comp hi1.injOn hb) (hd.comp hd1.differentiableOn hb) (hH.comp hh) hl2 (fun x hx => ?_) (fun x hx y hy hxy => ?_)).1
    · rw [hc1]; exact (hr _ (hxb x (abs_le.2 hx))).1
    · show ((P ∘ fun z : ℂ => (ρ : ℂ) * z) (x : ℂ)).re < ((P ∘ fun z : ℂ => (ρ : ℂ) * z) (y : ℂ)).re
      rw [hc1, hc1]
      refine hm ?_ ?_ (mul_lt_mul_of_pos_left hxy hρ)
      · constructor <;> nlinarith [hx.1, hx.2]
      · constructor <;> nlinarith [hy.1, hy.2]
  have hO : N4_1Parts.Outside N (-(5 / 8)) (5 / 8) := by
    constructor <;> constructor <;> simp [hN, diskNest, N6_3Nest.semiCap] <;> norm_num
  have hD := duo hNv hAv hBv hO
  obtain ⟨Q, hQ1, hQ⟩ := hD.stage (zero_mem_closure_cor hNv hAv)
  refine ⟨2 * Q ^ 2, by positivity, fun a S a1 a2 a3 a4 a5 a6 t ht t' ht' htt => ?_⟩
  have hcor : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ ρ / 4 → z ∈ cor N A := fun z hz hz' => by
    refine ⟨z / ρ, ?_, ?_⟩
    · show pt (z / ρ) ∈ closure (onSphere (hCap (1 / 4)))
      rw [N6_3Nest.onSphere_hCap, N6_3Nest.closure_semi (by norm_num)]
      refine ⟨z / ρ, ⟨?_, ?_⟩, rfl⟩
      · rw [Complex.div_ofReal_im]; positivity
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_le_iff₀ hρ]; linarith
    · show (ρ : ℂ) * (z / ρ) = z
      field_simp
  obtain ⟨b, s, f, b1, b2, b3, b4, I⟩ := hQ a S a1 a2 a3 a4 a5 fun t ht => hcor _ (a6 t ht).1 (a6 t ht).2
  have hψ : EqOn (trans N A B) P (cor N A) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [trans_coord hAv (clos_inner_sub hNv hz)]; rfl
  have hcap : ∀ t ≤ S, hcapSet (P '' a.toDrive.hull t) = 2 * s t := fun t ht => by
    rw [← (hψ.mono fun z hz => (I.sub t ht hz).1).image_eq, ← I.hull t ht]
    exact hcapSet_fwdHull (W := b.toDrive.realDriver) (b1.comp continuous_real_toNNReal) (by show b.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero, b2]) (s t).coe_nonneg
  rw [hcap t ht, hcap t' ht']
  -- the clock is Lipschitz
  rcases (bot_le : (0 : ℝ≥0) ≤ t').eq_or_lt with h1 | h1
  · have h2 : t = 0 := le_antisymm (htt.trans h1.ge) bot_le
    have h3 : t' = 0 := h1.symm
    rw [h2, h3]; simp
  have hint : IntervalIntegrable (fun u : ℝ => (deriv (f u.toNNReal) (a.W u.toNNReal)).re ^ 2) volume 0 t' := by
    by_contra hn
    have h2 := I.clock t' ht'
    rw [intervalIntegral.integral_undef hn] at h2
    have h3 := I.mono (show (0 : ℝ≥0) ∈ Iic S from show (0 : ℝ≥0) ≤ S from bot_le) ht' h1
    rw [I.zero] at h3
    exact h3.ne' (by exact_mod_cast h2)
  have htt' : (t : ℝ) ≤ t' := by exact_mod_cast htt
  have hint1 : IntervalIntegrable (fun u : ℝ => (deriv (f u.toNNReal) (a.W u.toNNReal)).re ^ 2) volume 0 t :=
    hint.mono_set (by rw [uIcc_of_le t.coe_nonneg, uIcc_of_le t'.coe_nonneg]; exact Icc_subset_Icc le_rfl htt')
  have hint2 : IntervalIntegrable (fun u : ℝ => (deriv (f u.toNNReal) (a.W u.toNNReal)).re ^ 2) volume t t' :=
    hint.mono_set (by rw [uIcc_of_le htt', uIcc_of_le t'.coe_nonneg]; exact Icc_subset_Icc t.coe_nonneg le_rfl)
  have h2 : (s t' : ℝ) - s t = ∫ u in (t : ℝ)..t', (deriv (f u.toNNReal) (a.W u.toNNReal)).re ^ 2 := by
    rw [I.clock t' ht', I.clock t ht, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]; ring
  have h3 : ∫ u in (t : ℝ)..t', (deriv (f u.toNNReal) (a.W u.toNNReal)).re ^ 2 ≤ ∫ _ in (t : ℝ)..t', Q ^ 2 := by
    refine intervalIntegral.integral_mono_on htt' hint2 (intervalIntegrable_const) fun u hu => ?_
    have h4 : u.toNNReal ≤ S := (Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht'
    obtain ⟨g1, g2⟩ := I.gap _ h4
    have hQi : 0 < Q⁻¹ := by positivity
    obtain ⟨g3, g4, -⟩ := I.bound _ h4 (a.W u.toNNReal) ⟨by linarith, by linarith⟩
    exact pow_le_pow_left₀ (hQi.le.trans g3) g4 2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h3
  nlinarith

end IGBlueprint.Lib.N72_8Fin.Rid
