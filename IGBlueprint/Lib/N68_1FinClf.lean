import IGBlueprint.Lib.N68_1FinPsi
import IGBlueprint.Lib.N57_2FinIs

/-!
# Node 68.1: the lift of the cell chart to the radial covers

Let `F` be a chart of a cell in the half-plane which takes `q` to `u`. It lifts to a map `P` of the cover of `q` into the cover of `u`.
`lift_exists`: such a lift exists for every point `X0` over `F 0`, it is conformal in the half-plane, injective up to the boundary, and its image is the full preimage of the closed cell.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (wp wp_zero wp_cont wp_inj wp_ne wp_wc wp_closure wp_tendsto cover_wp wc_im half_wc half_ne wp_half wc_wp wc_far)
open IGBlueprint.Lib.N59_2Fin (wc wc_pole wc_pt continuousAt_wc value_pt pt_value)

/-- `P` is a lift of the cell chart `F` which starts at `X0`. -/
structure CellLift (F : SphereMap) (q u : ℂ) (X0 : Sph) (P : SphereMap) : Prop where
  start : P pole = X0
  zero : P (pt 0) = pt 0
  maps : MapsTo P (closure half) (closure half)
  half' : MapsTo P half half
  cont : ContinuousOn P (closure half)
  inj : InjOn P (closure half)
  conf : ∀ z, pt z ∈ half → P (pt z) ≠ pole ∧ DifferentiableAt ℂ (localCoord P) z
  cover : ∀ x ∈ closure half, coverIn u (P x) = F (coverIn q x)
  surj : ∀ x ∈ closure half, coverIn u x ∈ F '' closure half → x ∈ P '' closure half
  deck : ∃ f : ℂ → ℂ, ∀ z : ℂ, 0 ≤ z.im → P (wp z) = wp (f z) ∧ f (z + 2 * π) = f z + 2 * π

/-- The covering of the disc with the turn of `q`. -/
def EE (q z : ℂ) : ℂ := cis (2 * q.arg) * Complex.exp (Complex.I * z)

theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I t
theorem cis_ne (t : ℝ) : cis t ≠ 0 := Complex.exp_ne_zero _
theorem EE_ne (q z : ℂ) : EE q z ≠ 0 := mul_ne_zero (cis_ne _) (Complex.exp_ne_zero _)

theorem EE_norm (q z : ℂ) : ‖EE q z‖ = Real.exp (-z.im) := by
  unfold EE; rw [norm_mul, norm_cis, one_mul, Complex.norm_exp]; simp

theorem EE_le {q z : ℂ} (h : 0 ≤ z.im) : ‖EE q z‖ ≤ 1 := by rw [EE_norm]; exact Real.exp_le_one_iff.2 (by linarith)
theorem EE_lt {q z : ℂ} (h : 0 < z.im) : ‖EE q z‖ < 1 := by rw [EE_norm]; exact Real.exp_lt_one_iff.2 (by linarith)

theorem EE_cont (q : ℂ) : Continuous (EE q) := by unfold EE; fun_prop

theorem EE_add (q z : ℂ) : EE q (z + 2 * π) = EE q z := by
  unfold EE; rw [mul_add, Complex.exp_add, show Complex.I * (2 * π) = 2 * π * Complex.I by ring, Complex.exp_two_pi_mul_I, mul_one]

theorem cover_EE (q z : ℂ) : coverIn q (wp z) = diskToHalf q (pt (EE q z)) := by
  show diskToHalf q (coverDisk q (wp z)) = _
  rw [cover_wp]; rfl

theorem EE_surj (q : ℂ) {z : ℂ} (h0 : z ≠ 0) (h1 : ‖z‖ ≤ 1) : ∃ v : ℂ, 0 ≤ v.im ∧ EE q v = z := by
  refine ⟨-Complex.I * Complex.log (z / cis (2 * q.arg)), ?_, ?_⟩
  · have e : (-Complex.I * Complex.log (z / cis (2 * q.arg))).im = -Real.log ‖z‖ := by
      simp [Complex.log_re, norm_cis]
    rw [e]; linarith [Real.log_nonpos (norm_nonneg z) h1]
  · unfold EE
    rw [show Complex.I * (-Complex.I * Complex.log (z / cis (2 * q.arg))) = Complex.log (z / cis (2 * q.arg)) by
      linear_combination (-Complex.log (z / cis (2 * q.arg))) * Complex.I_mul_I, Complex.exp_log (div_ne_zero h0 (cis_ne _)), mul_div_cancel₀ _ (cis_ne _)]

/-- The lift in the coordinate of the cover. -/
def fi (L : ℂ → ℂ) (q k z : ℂ) : ℂ := z - Complex.I * L (EE q z) + k

/-- The lift. -/
def Pl (L : ℂ → ℂ) (q k : ℂ) (x : Sph) : Sph := if x = pt 0 then pt 0 else wp (fi L q k (wc x))

theorem Pl_wp (L : ℂ → ℂ) (q k z : ℂ) : Pl L q k (wp z) = wp (fi L q k z) := by
  unfold Pl; rw [ite_eq_right (wp_ne z), wc_wp]

variable {F : SphereMap} {U : Region} {q u : ℂ}

theorem lift_exists (h : Cht F U q u) {X0 : Sph} (hX : X0 ∈ closure half) (hX0 : X0 ≠ pt 0) (he : coverIn u X0 = F (pt 0)) :
    ∃ P, CellLift F q u X0 P := by
  obtain ⟨L, l1, l2, l3⟩ := h.exists_log
  have mem1 : ∀ {z : ℂ}, 0 ≤ z.im → EE q z ∈ closedBall (0 : ℂ) 1 := fun hz => mem_closedBall_zero_iff.2 (EE_le hz)
  have hcd : ∀ {z : ℂ}, ‖z‖ ≤ 1 → pt z ∈ closure disc := fun hz => N47_2Fin.mem_cdisc.2 hz
  set k : ℂ := wc X0 + Complex.I * L (EE q 0) with hk
  have hE0 : diskToHalf q (pt (EE q 0)) = pt 0 := by rw [← cover_EE, wp_zero, N56_9Fin.coverIn_pole h.hq]
  have him0 := wc_im hX0 hX
  -- the value at the beginning
  have h0 : EE u (wc X0) = psi F q u (EE q 0) := by
    refine OnePoint.coe_injective (N47_2Fin.injOn_dth h.hu (hcd (EE_le him0)) (hcd (h.psi_le (EE_le (by simp)))) ?_)
    show diskToHalf u (pt _) = diskToHalf u (pt _)
    rw [← cover_EE, wp_wc hX0, he, h.psi_dth (EE_le (by simp)), hE0]
  have hkk : cis (2 * u.arg) * Complex.exp (Complex.I * k) = cis (2 * q.arg) := by
    rw [l3 _ (mem1 (by simp))] at h0
    unfold EE at h0
    have e1 : Complex.I * k = Complex.I * wc X0 + -L (EE q 0) := by rw [hk]; linear_combination L (EE q 0) * Complex.I_mul_I
    rw [e1, Complex.exp_add, ← mul_assoc, h0, Complex.exp_neg]
    unfold EE
    have := Complex.exp_ne_zero (L (cis (2 * q.arg) * Complex.exp (Complex.I * 0)))
    field_simp
    simp
  -- the main formula
  have main : ∀ {z : ℂ}, 0 ≤ z.im → EE u (fi L q k z) = psi F q u (EE q z) := fun {z} hz => by
    rw [l3 _ (mem1 hz)]
    have e1 : Complex.I * fi L q k z = Complex.I * k + (Complex.I * z + L (EE q z)) := by unfold fi; linear_combination (-L (EE q z)) * Complex.I_mul_I
    show cis (2 * u.arg) * Complex.exp (Complex.I * fi L q k z) = _
    rw [e1, Complex.exp_add, ← mul_assoc, hkk, Complex.exp_add, ← mul_assoc]; rfl
  have im0 : ∀ {z : ℂ}, 0 ≤ z.im → 0 ≤ (fi L q k z).im := fun {z} hz => by
    have h1 := h.psi_le (EE_le (q := q) hz)
    rw [← main hz, EE_norm, Real.exp_le_one_iff] at h1; linarith
  have im1 : ∀ {z : ℂ}, 0 < z.im → 0 < (fi L q k z).im := fun {z} hz => by
    have h1 := h.psi_lt (EE_lt (q := q) hz)
    rw [← main hz.le, EE_norm, Real.exp_lt_one_iff] at h1; linarith
  have per : ∀ z, fi L q k (z + 2 * π) = fi L q k z + 2 * π := fun z => by unfold fi; rw [EE_add]; ring
  have fc : ContinuousOn (fi L q k) {z | 0 ≤ z.im} := by
    unfold fi
    exact (continuousOn_id.sub (continuousOn_const.mul (l1.comp (EE_cont q).continuousOn fun z hz => mem1 hz))).add continuousOn_const
  have fd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ (fi L q k) z := fun z hz => by
    have h1 : DifferentiableAt ℂ L (EE q z) := l2.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (EE_lt hz)))
    have h2 : DifferentiableAt ℂ (EE q) z := by unfold EE; fun_prop
    have h3 : DifferentiableAt ℂ (fun z => L (EE q z)) z := DifferentiableAt.comp (g := L) z h1 h2
    unfold fi; fun_prop
  obtain ⟨M, hM⟩ : ∃ M, ∀ z ∈ closedBall (0 : ℂ) 1, ‖L z‖ ≤ M := (isCompact_closedBall _ _).exists_bound_of_continuousOn l1
  have Pw := Pl_wp L q k
  have P0 : Pl L q k (pt 0) = pt 0 := ite_eq_left rfl
  have fi0 : fi L q k 0 = wc X0 := by unfold fi; rw [hk]; ring
  have hw : ∀ {x : Sph}, x ∈ closure half → x ≠ pt 0 → ∃ z : ℂ, 0 ≤ z.im ∧ x = wp z := fun hx h1 => ⟨_, wc_im h1 hx, (wp_wc h1).symm⟩
  refine ⟨Pl L q k, ⟨?_, P0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fi L q k, fun z _ => ⟨Pw z, per z⟩⟩⟩
  · rw [← wp_zero, Pw, fi0, wp_wc hX0]
  · intro x hx
    by_cases h1 : x = pt 0
    · rw [h1, P0, ← h1]; exact hx
    · obtain ⟨z, hz, rfl⟩ := hw hx h1
      rw [Pw]; exact wp_closure (im0 hz)
  · intro x hx
    rw [← wp_wc (half_ne hx), Pw]; exact wp_half (im1 (half_wc hx))
  · intro x hx
    by_cases h1 : x = pt 0
    · subst h1
      rw [← continuousWithinAt_sdiff_self]
      show Tendsto (Pl L q k) _ (𝓝 (Pl L q k (pt 0)))
      rw [P0]
      have h1 : Tendsto (fun x => ‖fi L q k (wc x)‖) (𝓝[closure half \ {pt 0}] (pt 0)) atTop := by
        have h2 : Tendsto (fun x => ‖wc x‖ - (M + ‖k‖)) (𝓝[closure half \ {pt 0}] (pt 0)) atTop :=
          tendsto_atTop_add_const_right _ _ (wc_far.mono_left (nhdsWithin_mono _ fun y hy => hy.2))
        refine tendsto_atTop_mono' _ ?_ h2
        filter_upwards [self_mem_nhdsWithin] with y hy
        have h3 := hM _ (mem1 (wc_im hy.2 hy.1))
        have h4 : wc y = fi L q k (wc y) + Complex.I * L (EE q (wc y)) - k := by unfold fi; ring
        have h5 : ‖wc y‖ ≤ ‖fi L q k (wc y)‖ + ‖L (EE q (wc y))‖ + ‖k‖ := by
          conv_lhs => rw [h4]
          refine (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (le_of_eq ?_)) _)
          rw [norm_mul, Complex.norm_I, one_mul]
        linarith
      refine (wp_tendsto h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      unfold Pl; rw [ite_eq_right (show y ≠ pt 0 from hy.2)]
    · have h2 : Pl L q k =ᶠ[𝓝[closure half] x] fun y => wp (fi L q k (wc y)) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h1)] with y hy
        unfold Pl; rw [ite_eq_right hy]
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ h2 (by unfold Pl; rw [ite_eq_right h1])
      refine wp_cont.continuousAt.comp_continuousWithinAt ?_
      refine Tendsto.comp (fc (wc x) (wc_im h1 hx)) (tendsto_nhdsWithin_iff.2 ⟨(continuousAt_wc h1).mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds h1)] with y hy hy'
      exact wc_im hy' hy
  · intro x hx y hy e
    by_cases h1 : x = pt 0
    · by_cases h2 : y = pt 0
      · rw [h1, h2]
      · obtain ⟨z, hz, rfl⟩ := hw hy h2
        rw [h1, P0, Pw] at e; exact absurd e.symm (wp_ne _)
    · obtain ⟨z, hz, rfl⟩ := hw hx h1
      by_cases h2 : y = pt 0
      · rw [h2, P0, Pw] at e; exact absurd e (wp_ne _)
      · obtain ⟨z', hz', rfl⟩ := hw hy h2
        rw [Pw, Pw] at e
        have e1 := wp_inj e
        have e2 : EE q z = EE q z' := h.psi_inj (mem1 hz) (mem1 hz') (by rw [← main hz, ← main hz', e1])
        unfold fi at e1; rw [e2] at e1
        congr 1; linear_combination e1
  · intro z hz
    have hz' : 0 < z.im := N57_2Fin.pt_half.1 hz
    have hz0 : z ≠ 0 := fun e => by rw [e] at hz'; exact lt_irrefl _ hz'
    have hi : ∀ {y : ℂ}, 0 < y.im → 0 < (-y⁻¹).im := fun {y} hy => by
      rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_pos hy (Complex.normSq_pos.2 fun e => by rw [e] at hy; exact lt_irrefl _ hy)
    have hv : ∀ {y : ℂ}, 0 < y.im → Pl L q k (pt y) = pt (-(fi L q k (-y⁻¹))⁻¹) := fun {y} hy => by
      have hy0 : y ≠ 0 := fun e => by rw [e] at hy; exact lt_irrefl _ hy
      have h3 : fi L q k (-y⁻¹) ≠ 0 := fun e => by have := im1 (hi hy); rw [e] at this; exact lt_irrefl _ this
      rw [← wp_wc (half_ne (N57_2Fin.pt_half.2 hy)), Pw, wc_pt hy0]
      show exchange (pt _) = _
      rw [N17_2Raw.exchange_pt h3]; congr 1; push_cast; ring
    refine ⟨by rw [hv hz']; exact OnePoint.coe_ne_infty _, ?_⟩
    have e : localCoord (Pl L q k) =ᶠ[𝓝 z] fun y => -(fi L q k (-y⁻¹))⁻¹ := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz'] with y hy
      show value (Pl L q k (pt y)) = _
      rw [hv hy, value_pt]
    have h3 : fi L q k (-z⁻¹) ≠ 0 := fun e => by have := im1 (hi hz'); rw [e] at this; exact lt_irrefl _ this
    have h4 : DifferentiableAt ℂ (fun y : ℂ => fi L q k (-y⁻¹)) z :=
      DifferentiableAt.comp (g := fi L q k) z (fd _ (hi hz')) ((differentiableAt_inv hz0).neg)
    exact ((h4.inv h3).neg).congr_of_eventuallyEq e
  · intro x hx
    by_cases h1 : x = pt 0
    · rw [h1, P0, N56_9Fin.coverIn_zero, N56_9Fin.coverIn_zero, h.at']
    · obtain ⟨z, hz, rfl⟩ := hw hx h1
      rw [Pw, cover_EE, cover_EE, main hz, h.psi_dth (EE_le hz)]
  · rintro x hx ⟨y, hy, e⟩
    by_cases h1 : x = pt 0
    · exact ⟨pt 0, h1 ▸ hx, by rw [P0, h1]⟩
    obtain ⟨w, hwi, rfl⟩ := hw hx h1
    obtain ⟨g1, g2⟩ := N47_2Fin.dth_roundIn h.hq hy
    obtain ⟨z, rfl, hz1⟩ : ∃ z, y = diskToHalf q (pt z) ∧ ‖z‖ ≤ 1 := by
      have g3 := pt_value fun e => N47_2Fin.pole_cdisc (e ▸ g1)
      exact ⟨value (roundIn q y), by rw [g3, g2], N47_2Fin.mem_cdisc.1 (by rw [g3]; exact g1)⟩
    have h3 : psi F q u z = EE u w := by
      refine OnePoint.coe_injective (N47_2Fin.injOn_dth h.hu (hcd (h.psi_le hz1)) (hcd (EE_le hwi)) ?_)
      show diskToHalf u (pt _) = diskToHalf u (pt _)
      rw [h.psi_dth hz1, e, cover_EE]
    have h4 : z ≠ 0 := fun e' => EE_ne u w (by rw [← h3, e', h.psi_zero])
    obtain ⟨v, hv, rfl⟩ := EE_surj q h4 hz1
    rw [← main hv] at h3
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ (cis_ne _) h3)
    have h5 : fi L q k v = w + n * (2 * π) := by linear_combination (-Complex.I) * hn + (fi L q k v - w - n * (2 * π)) * Complex.I_mul_I
    have h6 : fi L q k (v - n * (2 * π)) = w := by
      have h7 : EE q (v - n * (2 * π)) = EE q v := by
        unfold EE
        rw [show Complex.I * (v - n * (2 * π)) = Complex.I * v - n * (2 * π * Complex.I) by ring, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
      unfold fi at h5 ⊢; rw [h7]; linear_combination h5
    exact ⟨wp (v - n * (2 * π)), wp_closure (by simpa using hv), by rw [Pw, h6]⟩

end IGBlueprint.Lib.N68_1Fin
