import IGBlueprint.Lib.N79_1CmnShiCut
import IGBlueprint.Lib.N57_2FinSec
import IGBlueprint.Lib.GaTransport79

/-!
# Node 79.1, `ShiftStep`: the map of the two strips and the inverse radial map

`phi_turn`: the map `Φ` of the new strip into the old one, with the argument of its derivative. `cover_turn`: the lifted inverse radial map.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.QMarkov IGBlueprint.QLines
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1CmnShi

open N79_1Cmn N79_1CmnInn
open N23_1 (radialCoverInv radialCoverInv_spec radialCoverLog radialCoverLog_spec)

variable {I J : AnnularCut} {Φ : ℂ → ℂ}

/-- A constant does not change the turning. -/
theorem Turn.sub_const {Ω : Set ℂ} {g : ℂ → ℂ} {b : ℂ → ℝ} {τ τ' : ℂ} {c : ℝ} (h : Turn Ω g b τ τ' c) (a : ℂ) :
    Turn Ω (fun w => g w - a) b τ τ' c := by
  obtain ⟨o, cv, n, d, m, p, Λ, h1, h2, h3⟩ := h
  refine ⟨o, cv, n, d.sub_const a, m, fun w hw => by show g (w + τ) - a = _; rw [p w hw]; ring, Λ, h1, fun z hz w hw => ?_, h3⟩
  have e : quot (fun w => g w - a) z w = quot g z w := by
    unfold quot
    simp only [deriv_sub_const]
  rw [e]; exact h2 z hz w hw

/-- The lifted disk chart of the new cut runs through the one of the old cut. -/
theorem lift_eq (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer) (hc : ContinuousOn Φ J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hm : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ))) :
    ∀ w ∈ N79_2.strip J.modulus, J.diskLift w = I.diskLift (Φ w) := by
  obtain ⟨⟨hd, hx, hl⟩, -⟩ := cut_lift hI
  obtain ⟨⟨hd', hx', hl'⟩, -⟩ := cut_lift hJ
  have hmaps : MapsTo Φ (N79_2.strip J.modulus) (N79_2.strip I.modulus) := fun w hw => (hv w hw).1
  have hcc : ContinuousOn (fun w => J.diskLift w - I.diskLift (Φ w)) (N79_2.strip J.modulus) :=
    hd'.continuousOn.sub (hd.continuousOn.comp hc hmaps)
  have hn : ∀ w ∈ N79_2.strip J.modulus, ∃ n : ℤ, J.diskLift w - I.diskLift (Φ w) = n * (2 * π * Complex.I) := fun w hw => by
    have h1 : Complex.exp (J.diskLift w) = Complex.exp (I.diskLift (Φ w)) := by
      rw [hx' w hw, hx _ (hmaps hw)]
      unfold AnnularCut.diskLog
      rw [ho, (hv w hw).2]
    obtain ⟨n, h⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    exact ⟨n, by rw [h]; ring⟩
  have him : ∀ w ∈ N79_2.strip J.modulus, ∃ n : ℤ, (J.diskLift w - I.diskLift (Φ w)).im = n * (2 * π) := fun w hw => by
    obtain ⟨n, h⟩ := hn w hw
    exact ⟨n, by rw [h]; simp⟩
  have hre : ∀ w ∈ N79_2.strip J.modulus, (J.diskLift w - I.diskLift (Φ w)).re = 0 := fun w hw => by
    obtain ⟨n, h⟩ := hn w hw
    rw [h]; simp
  have hlim : Tendsto (fun w => J.diskLift w - I.diskLift (Φ w)) (𝓝[N79_2.strip J.modulus] (J.modulus : ℂ)) (𝓝 0) := by
    have h1 := hl'.sub (hl.comp (tendsto_nhdsWithin_iff.2 ⟨hm, eventually_nhdsWithin_of_forall fun w hw => hmaps hw⟩))
    rw [sub_zero] at h1; exact h1
  have hne : (𝓝[N79_2.strip J.modulus] (J.modulus : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have h : N79_2.strip J.modulus = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
    rw [h, Complex.closure_preimage_re, closure_Ioo hJ.2.2.2.1.ne]
    show ((J.modulus : ℝ) : ℂ).re ∈ Icc 0 J.modulus
    rw [Complex.ofReal_re]; exact ⟨hJ.2.2.2.1.le, le_rfl⟩
  intro w hw
  have h3 : (J.diskLift w - I.diskLift (Φ w)).im = 0 := by
    have h4 := (Complex.continuous_im.tendsto _).comp hlim
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun w' hw' =>
      N79_Arms.const_turns (strip_conv _).isPreconnected (Complex.continuous_im.comp_continuousOn hcc) him hw hw')) h4
  exact sub_eq_zero.1 (Complex.ext (hre w hw) h3)

/-- **The map of the strips and its turning.** -/
theorem phi_turn (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer) (hc : ContinuousOn Φ J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hm : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ))) :
    Turn (N79_2.strip J.modulus) Φ (fun w => J.diskTurn w - I.diskTurn (Φ w)) full full 0 := by
  have he := lift_eq hI hJ ho hc hv hm
  have hmaps : MapsTo Φ (N79_2.strip J.modulus) (N79_2.strip I.modulus) := fun w hw => (hv w hw).1
  have hd : DifferentiableOn ℂ Φ (N79_2.strip J.modulus) := (QGrow.read_facts I J Φ hI hJ ho hc hv).differentiableOn
  have hp : ∀ w ∈ N79_2.strip J.modulus, Φ (w + full) = Φ w + full := fun w hw => by
    refine zeta_inj hI (hmaps (strip_full1 hw)) (strip_full1 (hmaps hw)) ?_
    rw [← he _ (strip_full1 hw), (zeta_turn hJ).per w hw, (zeta_turn hI).per _ (hmaps hw), he w hw]
  simpa using turn_inner (zeta_turn hJ) (zeta_turn hI) hd hmaps he hp

/-- **The lifted inverse radial map and its turning.** -/
theorem cover_turn {W : Angle} {t : ℝ≥0} (hA : N23_1Fin.AllGen W) :
    Turn H (N57_2Fin.ph W t) (N57_2Fin.dp W t) (-(2 * π)) (-(2 * π)) 0 := by
  obtain ⟨d1, d2, -⟩ := N21_1Pair.radialInv_logDeriv_spec (RadSew.contW hA.cont t)
  obtain ⟨l1, l2, -⟩ := radialCoverLog_spec hA.cont (hA.gen0 t)
  have hs := radialCoverInv_spec hA.cont (hA.gen0 t)
  have hl := N57_2Fin.dp_lift (T := t) hA
  have h0D : (0:ℂ) ∈ D := Metric.mem_ball_self one_pos
  have hτ : (-(2 * π) : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact neg_ne_zero.2 (mul_ne_zero two_ne_zero this)
  have hshift : ∀ w : ℂ, ∀ v : ℝ, (w + v * (-(2 * π) : ℂ)).im = w.im := fun w v => by
    have : (v : ℂ) * (-(2 * π) : ℂ) = ((-(v * (2 * π)) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.add_im, Complex.ofReal_im, add_zero]
  refine turn_of N47_2FinLaw.isOpen_H N47_2FinLaw.convex_H ⟨Complex.I, by show 0 < Complex.I.im; simp⟩ (N57_2Fin.ph_diff hA)
    (N57_2Fin.ph_injOn hA) hl.1 hl.2 hτ (fun w hw => ?_) (fun w hw => ?_) (argOf_one hτ) ?_
  · show 0 < (w + _).im
    have := hshift w 1
    rw [Complex.ofReal_one, one_mul] at this
    rw [this]; exact hw
  · unfold N57_2Fin.ph
    have h := hs.2.2.2.2.2.2 (w + W t) (-1)
    have e : w + -(2 * π : ℂ) + W t = w + W t + 2 * π * ((-1 : ℤ) : ℂ) := by push_cast; ring
    rw [e, h]; push_cast; ring
  · have hG : ContinuousAt (fun E : ℂ => (logDeriv D (radialInv W t) (-(t:ℝ)) E).im - (radialCoverLog W t E).im) 0 :=
      (Complex.continuous_im.continuousAt.comp (d1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h0D))).sub
        (Complex.continuous_im.continuousAt.comp ((l1.mono subset_closure).continuousAt (Metric.isOpen_ball.mem_nhds h0D)))
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hG 1 one_pos
    have h00 : (logDeriv D (radialInv W t) (-(t:ℝ)) 0).im - (radialCoverLog W t 0).im = 0 := by
      rw [d2, l2]; simp
    obtain ⟨y, hy, hy0⟩ := ((Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hδ)).and (eventually_gt_atTop 0)).exists
    refine ⟨y * Complex.I, by show 0 < ((y : ℂ) * Complex.I).im; simpa using hy0, fun v _ => ?_⟩
    set u : ℂ := y * Complex.I + v * (-(2 * π) : ℂ) with hu
    have him : u.im = y := by rw [hu, hshift]; simp
    have h1 := h (x := Complex.exp (Complex.I * (u + W t))) (by
      rw [dist_zero_right, N23_1Fin.norm_exp_I_mul]
      have : (u + (W t : ℂ)).im = y := by rw [Complex.add_im, Complex.ofReal_im, add_zero, him]
      rw [this]; exact hy)
    rw [h00, dist_zero_right, Real.norm_eq_abs] at h1
    have e : N57_2Fin.dp W t u - 0 = (logDeriv D (radialInv W t) (-(t:ℝ)) (Complex.exp (Complex.I * (u + W t)))).im -
        (radialCoverLog W t (Complex.exp (Complex.I * (u + W t)))).im := by
      unfold N57_2Fin.dp N57_2Fin.ph radialCoverInv
      simp; ring
    rw [e]; exact h1

end IGBlueprint.Lib.N79_1CmnShi
