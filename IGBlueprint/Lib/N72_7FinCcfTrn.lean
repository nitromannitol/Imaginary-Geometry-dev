import IGBlueprint.Lib.N72_7FinAbtCov
import IGBlueprint.Lib.N72_7FinCrtTrn
import IGBlueprint.Lib.N37_4FinLawMeaD

/-!
# Node 72.7, `CcpField`: the turn of the lifted chart on an arc of the circle

`th_arc`: where the lifted chart is real on the line, the normalised argument of its derivative tends to zero, with no full turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Ccf

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_2 (dd)
open IGBlueprint.Lib.N23_1 (radialCoverInv)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_6Fin (dd_ne dd_nz dd_cont dd_same up_sub conv_H)
open IGBlueprint.Lib.N72_7Fin.Abt (Cov cov th jfar)
open QuantumZipper (Hbar)

variable {W : Angle} {v : ℝ≥0} {l r : ℝ}

theorem real_mem (s : ℝ) : (s : ℂ) ∈ Hbar := (Complex.ofReal_im s).ge

theorem edge (hA : AllGen W) (h : ∀ s ∈ Ioo l r, (radialCoverInv W v (s : ℂ)).im = 0) : N37_4Fin.Edge (radialCoverInv W v) (Ioo l r) := by
  have hP := (cov (v := v) hA).plate
  refine ⟨isOpen_Ioo, ordConnected_Ioo, hP.hol, hP.inj, hP.up, fun s hs => ?_⟩
  have h1 : ContinuousWithinAt (radialCoverInv W v) H (s : ℂ) := (hP.cont _ (real_mem s)).mono fun _ => up_sub
  have h2 := (Complex.continuous_im.tendsto _).comp h1.tendsto
  rwa [h s hs] at h2

/-- **No full turn on the arc.** -/
theorem th_arc (hA : AllGen W) (h : ∀ s ∈ Ioo l r, (radialCoverInv W v (s : ℂ)).im = 0) {t : ℝ} (ht : t ∈ Ioo l r) :
    Tendsto (th W v) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  have hcov := cov (v := v) hA
  have hP := hcov.plate
  set F := radialCoverInv W v with hF
  have hπ := Real.pi_gt_three
  obtain ⟨ω, w1, w2, w3⟩ := (edge hA h).exists_turn ⟨t, ht⟩
  obtain ⟨J, j1, j2, j3⟩ := N72_6Fin.joint hP
  have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  set c : ℝ := th W v Complex.I - ω Complex.I with hc
  have e1 : ∀ z ∈ H, th W v z = ω z + c := fun z hz => by
    have := N29_1.arg_lifts_sub_const conv_H.isPreconnected hP.lift.1 w1 (fun u hu => ⟨hP.lift.2 u hu, w2 u hu⟩) hz hI
    rw [hc]; linarith
  obtain ⟨n, hn⟩ : ∃ n : ℤ, c = n * fullTurn := N27_1Fin.argOf_diff (hP.lift.2 _ hI) (w2 _ hI)
  -- the part near `t`
  obtain ⟨δ, hδ, hN⟩ := Metric.mem_nhdsWithin_iff.1 ((w3 t ht).eventually (Ioo_mem_nhds (show -(1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)))
  set N : Set ℂ := ball (t : ℂ) δ ∩ H with hNd
  have hNc : Convex ℝ N := (convex_ball _ _).inter conv_H
  have hNo : IsOpen N := isOpen_ball.inter N59_2Fin.isOpen_uh
  have hNH : N ⊆ H := inter_subset_right
  have hθ : ∀ z ∈ N, |ω z| < 1 := fun z hz => abs_lt.2 (hN hz)
  have hre : ∀ z ∈ N, 0 < (deriv F z).re := fun z hz => by
    obtain ⟨n1, n2⟩ := w2 z (hNH hz)
    rw [n2, show (‖deriv F z‖ : ℂ) * cis (ω z) = ((‖deriv F z‖ : ℝ) : ℂ) * Complex.exp ((ω z : ℝ) * Complex.I) from rfl, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_pos (norm_pos_iff.2 n1) (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 (hθ z hz)).1], by linarith [(abs_lt.1 (hθ z hz)).2]⟩)
  have hcl : ∀ ε > 0, ∃ z ∈ N, ‖z - t‖ < ε := fun ε hε => by
    have hm : 0 < min δ ε / 2 := by have := lt_min hδ hε; linarith
    have e : ‖((t : ℂ) + ((min δ ε / 2 : ℝ) : ℂ) * Complex.I) - t‖ = min δ ε / 2 := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
    refine ⟨(t : ℂ) + ((min δ ε / 2 : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, e]; linarith [min_le_left δ ε]
    · show 0 < ((t : ℂ) + ((min δ ε / 2 : ℝ) : ℂ) * Complex.I).im
      rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]; exact hm
    · rw [e]; linarith [min_le_right δ ε]
  obtain ⟨w₀, hw₀, -⟩ := hcl 1 one_pos
  have hsub : N ×ˢ N ⊆ Hbar ×ˢ H := fun p hp => ⟨up_sub (hNH hp.1), hNH hp.2⟩
  have b1 : ∀ p ∈ N ×ˢ N, J p.1 p.2 - c = (dd F p.1 p.2).arg := N47_2FinLaw.near (hNc.prod hNc).isPreconnected ((j1.mono hsub).sub continuousOn_const)
    ((dd_cont hP).mono hsub) (fun p hp => by
      have h1 := N27_3Fin.argOf_add_turn (j2 _ (hsub hp).1 _ (hsub hp).2) (-n)
      convert h1 using 1
      rw [hn]; push_cast; ring)
    (fun p hp => dd_pos hNc hNo (hP.hol.mono hNH) hre hp.1 hp.2) (x₀ := (w₀, w₀)) ⟨hw₀, hw₀⟩ (by
      show |J w₀ w₀ - c| < _
      rw [j3 _ (hNH hw₀), e1 _ (hNH hw₀), add_sub_cancel_right]; linarith [hθ _ hw₀])
  have b2 : |J t w₀ - c| ≤ π / 2 := by
    have c1 : ContinuousWithinAt (fun z : ℂ => J z w₀ - c) N t :=
      (((j1.comp (f := fun z : ℂ => (z, w₀)) (s := Hbar) (by fun_prop) fun z hz => ⟨hz, hNH hw₀⟩).continuousWithinAt (real_mem t)).sub continuousWithinAt_const).mono
        fun z hz => up_sub (hNH hz)
    have hcl' : (t : ℂ) ∈ closure N := Metric.mem_closure_iff.2 fun ε hε => by
      obtain ⟨z, hz, h1⟩ := hcl ε hε
      exact ⟨z, hz, by rwa [dist_comm, dist_eq_norm]⟩
    have : (𝓝[N] (t : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl'
    refine le_of_tendsto c1.tendsto.abs (eventually_nhdsWithin_of_forall fun z hz => ?_)
    rw [b1 (z, w₀) ⟨hz, hw₀⟩]
    exact (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (dd_pos hNc hNo (hP.hol.mono hNH) hre hz hw₀))).le
  -- the principal arguments from `t`
  set P : ℂ → ℝ := fun w => (F w - F t).arg - (w - t).arg with hPd
  have p0 : ∀ w ∈ H, F w - F t ∈ H ∧ w - (t : ℂ) ∈ H := fun w hw => ⟨sub_up (hP.up hw) (h t ht), sub_up hw (Complex.ofReal_im t)⟩
  have nz : ∀ {u : ℂ}, u ∈ H → u ≠ 0 := fun hu e => by rw [e] at hu; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hu)
  have p1 : ∀ w ∈ H, ArgOf (P w) (dd F t w) := fun w hw => by
    rw [dd_ne (sub_ne_zero.1 (nz (p0 w hw).2)).symm]
    exact N27_1Fin.argOf_div' (N27_3Fin.argOf_arg (nz (p0 w hw).1)) (N27_3Fin.argOf_arg (nz (p0 w hw).2))
  have p2 : ∀ w ∈ H, |P w| < π := fun w hw => by
    have a1 := arg_open (p0 w hw).1
    have a2 := arg_open (p0 w hw).2
    rw [abs_lt]; constructor <;> simp only [hPd] <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have p3 : ContinuousOn P H := (arg_cont ((hP.cont.mono fun _ => up_sub).sub continuousOn_const) fun w hw => (p0 w hw).1).sub
    (arg_cont (continuousOn_id.sub continuousOn_const) fun w hw => (p0 w hw).2)
  obtain ⟨R, hR0, hR⟩ := jfar hcov j1 j2 j3 (real_mem t) one_pos
  set u : ℂ := ((R + 1 : ℝ) : ℂ) * Complex.I with hu
  have hui : u.im = R + 1 := by rw [hu, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have huH : u ∈ H := show 0 < u.im by rw [hui]; linarith
  have q1 := N62_8Fin.argOf_pi (j2 _ (real_mem t) _ huH) (p1 _ huH) (by
    have a1 := abs_lt.1 (hR u (by rw [hui]; linarith))
    have a2 := abs_lt.1 (p2 u huH)
    rw [abs_lt]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2])
  have q2 := N29_1.arg_lifts_sub_const conv_H.isPreconnected (a := fun w => J t w) (b := P)
    (j1.comp (f := fun w : ℂ => ((t : ℂ), w)) (by fun_prop) fun w hw => ⟨real_mem t, hw⟩) p3 (fun w hw => ⟨j2 _ (real_mem t) _ hw, p1 w hw⟩) (hNH hw₀) huH
  have q3 : |c| < fullTurn := by
    have a1 := abs_le.1 b2
    have a2 := abs_lt.1 (p2 _ (hNH hw₀))
    unfold fullTurn
    rw [abs_lt]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have hc0 : c = 0 := by
    rw [hn, abs_mul, abs_of_pos (show 0 < fullTurn by unfold fullTurn; positivity)] at q3
    have h1 : |(n : ℝ)| < 1 := by
      have : 0 < fullTurn := by unfold fullTurn; positivity
      by_contra! h2; nlinarith
    have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [hn, this]; simp
  refine (w3 t ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [e1 z hz, hc0, add_zero]

end IGBlueprint.Lib.N72_7Fin.Ccf
