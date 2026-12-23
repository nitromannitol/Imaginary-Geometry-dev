import IGBlueprint.Lib.N62_2FinDefs
import IGBlueprint.Lib.N62_2FinEvt
import IGBlueprint.Lib.N62_2FinSee
import IGBlueprint.Lib.N43_6FinCodes
import IGBlueprint.Lib.N27_1Q11

/-!
# Node 62.2: every allowed integer has positive probability

`landStep : LandStep`. The automorphism `mob` carries the model trial to the ray from `z`; the field is read on the window `trialW` with
the lift `turn t n`, so that the wall in `(l, r)` has the height of the model wall with the force `ρ`; `jumpWindow k c n` says that `ρ`
is in the landing window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N62_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Sees)
open IGBlueprint.Lib.N22_1Fin (rayCode)
open IGBlueprint.Lib.N28_2Fin (RayStd decR encR Fine measurable_encR decR_encR)

/-- The force of the model wall. -/
theorem force_mem {k c : ℝ} {n : ℤ} (hk : flowing k) (hj : jumpWindow k c n) :
    ∃ ρ ∈ Ioo (crit k) (avoid k), N43_6Fin.wallH k .left ρ = c - n * period k := by
  have hl : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
  have hP : period k = (4 - k) * lam k := N27_1Fin.period_eq hk.1
  obtain ⟨h1, h2⟩ := hj .right
  simp only [genuineJump, arriveHeight, Side.sign, Side.select, reduceCtorEq, ite_false] at h1 h2
  refine ⟨(n * period k - c) / lam k - 5 + k, ⟨?_, ?_⟩, ?_⟩
  · have : 1 - k / 2 < (n * period k - c) / lam k := by
      rw [lt_div_iff₀ hl]; nlinarith
    unfold crit; linarith
  · have : (n * period k - c) / lam k < 3 - k / 2 := by
      rw [div_lt_iff₀ hl]; nlinarith
    unfold avoid; linarith
  · unfold N43_6Fin.wallH Side.sign
    field_simp
    ring

/-- **Every allowed integer has positive probability.** -/
theorem landStep : LandStep := by
  intro k θ b z l r c n hk hb hz hlr hdis hval hj hnull
  have hy : 0 < z.im := hz
  have hp := PlaneTurn.flow_good hk
  obtain ⟨hHG, hHt, -, -⟩ := N43_1Fin.half_greenian
  have hPl : IsProbabilityMeasure b.law := N43_2Fin.isProb_law hk hb
  obtain ⟨ρ, hρ, hμ⟩ := force_mem hk hj
  set q := z.re with hq
  set y := z.im with hy'
  set t : ℝ := ((l + r) / 2 - q) / y with ht
  have hzq : z = q + y * Complex.I := (Complex.re_add_im z).symm
  -- the real points near zero
  have h0 : q + y * ((0 + t) / (1 - t * 0)) = (l + r) / 2 := by rw [ht]; field_simp; ring
  have hc1 : ContinuousAt (fun x : ℝ => 1 - t * x) 0 := by fun_prop
  have hc2 : ContinuousAt (fun x : ℝ => q + y * ((x + t) / (1 - t * x))) 0 :=
    continuousAt_const.add (continuousAt_const.mul (ContinuousAt.div (by fun_prop) hc1 (by norm_num)))
  obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.1 ((hc1.eventually_const_lt (show (0 : ℝ) < 1 - t * 0 by norm_num)).and
    (hc2.eventually_mem (isOpen_Ioo.mem_nhds (show q + y * ((0 + t) / (1 - t * 0)) ∈ Ioo l r by rw [h0]; constructor <;> linarith))))
  set ε : ℝ := min (η / 2) 1 with hε
  have hε0 : 0 < ε := lt_min (by linarith) one_pos
  have hreal : ∀ x : ℝ, |x| < 2 * ε → 0 < 1 - t * x ∧ q + y * ((x + t) / (1 - t * x)) ∈ Ioo l r := fun x hx => by
    refine hηs ?_
    rw [Real.dist_eq, sub_zero]
    linarith [min_le_left (η / 2) 1]
  -- the model event and its reader
  obtain ⟨N, S, hSm, hS, hSp⟩ := trial_event hk hρ hε0
  have hδ := dl_pos hε0 N
  have hδε := dl_lt hε0 N
  have hε1 : ε ≤ 1 := min_le_right _ _
  set A := trialW ε (dl ε N) with hA
  have hAI : Complex.I ∈ points A := I_mem (by linarith)
  have hAs : IsSimplyConnected (points A) := trialS_sc hδ hδε (by linarith)
  have hAH : ∀ w ∈ points A, w ∈ H := fun w hw => hw.1
  have := N27_1Q12.polish_rayStd
  obtain ⟨G, hG, hG1, hGp, hread⟩ := N27_1Q11.exists_reader hk hp (N43_6Fin.wallH k .left ρ) (A := A) trialW_le hAI hAs trialS_bdd
    hSm.analyticSet fun g hg => (hS g hg).1
  have hac := wall_ac (θ := θ) (μ := N43_6Fin.wallH k .left ρ) (q := q) (y := y) (t := t) (n := n) hk.1 hb hy hδ hδε (by linarith)
    fun x hx => ⟨(hreal x hx).1, disjoint_left.1 hdis (hreal x hx).2, by
      rw [hval _ (hreal x hx).2, hμ]; unfold period; ring⟩
  -- the ray as a kernel
  let F : HField → Ray := halfRay k θ b z
  have hF : Measurable F := (N43_2Fin.version hk hb hz).1
  let κ : Kernel HField RayStd := Kernel.deterministic (fun u => encR (F u)) (measurable_encR.comp hF)
  have hκ : ∀ u, κ u = Measure.dirac (encR (F u)) := fun u => Kernel.deterministic_apply _ u
  have hcod := N43_6Fin.codesStep k θ b z hp hk hb hz
  have hMS : MeasurableSingletonClass RayStd := inferInstance
  have k1 : DifferentiableOn ℂ (mob q y t) (points A) := (mob_diff q y t).mono hAH
  have main : ∀ᵐ u ∂b.law, G (coordField A (mob q y t) (fun w => turn t n w - θ) (chi k) u) ≤
      κ u {s | ∃ g ∈ S, Sees k hWin z θ A (mob q y t) (turn t n) g (decR s)} := by
    refine hread hHG.2 hHt (z := z) (θ := θ) (f := mob q y t) (α := turn t n) k1 ((mob_inj hy).mono hAH)
      (fun w hw => mob_im hy (hAH w hw)) ((mob_I q y t).trans hzq.symm)
      ⟨(turn_lift q hy t n).1.mono hAH, fun w hw => (turn_lift q hy t n).2 w (hAH w hw)⟩ (μ := b.law) (K := κ) ?_ ?_ hac.1
    · filter_upwards [hcod] with u hu
      rw [hκ, ae_dirac_eq]
      show Fine _ (decR (encR (F u)))
      rw [decR_encR hu.2.1]; exact hu.1
    · intro a d h1 h2 h3 h4
      filter_upwards [hcod] with u hu
      rw [hκ, Measure.map_dirac]
      show Measure.dirac (rayCode (Ray.stop _ _ (decR (encR (F u))))) = _
      rw [decR_encR hu.2.1]
      exact hu.2.2 a d h1 h2 h3 fun v hv => by
        obtain ⟨v', hv', he⟩ := h4 v hv
        rw [← he]; exact mob_im hy (hAH v' hv')
  -- the probability of the model event is not zero
  have hzero : ∀ᵐ u ∂b.law, G (coordField A (mob q y t) (fun w => turn t n w - θ) (chi k) u) = 0 := by
    filter_upwards [main, hcod, measure_eq_zero_iff_ae_notMem.1 hnull] with u h1 h2 h3
    by_contra h4
    have h5 : κ u _ ≠ 0 := fun h => h4 (le_zero_iff.1 (h ▸ h1))
    rw [hκ, Measure.dirac_apply] at h5
    obtain ⟨g, hg, hsee⟩ := mem_of_indicator_ne_zero h5
    rw [decR_encR h2.2.1] at hsee
    obtain ⟨g1, ⟨x, hx, g2⟩, g3⟩ := hS g hg
    have hx' := hreal x (by linarith)
    have h6 := seen_index hy hzq g1 h2.1 trialW_le hAI hAs g3 hx'.1 g2 hsee
    rw [zero_add] at h6
    exact h3 ⟨_, hx'.2, h6⟩
  have k2 : Measurable (coordField A (mob q y t) (fun w => turn t n w - θ) (chi k) : HField → Fld A) :=
    N27_1Fin.coord_meas (chi k) k1 ((mob_inj hy).mono hAH) (fun w hw => mob_im hy (hAH w hw))
      (((turn_lift q hy t n).1.mono hAH).sub continuousOn_const)
  have hG0 : MeasurableSet {v : Fld A | G v = 0} := hG (measurableSet_singleton 0)
  have h1 := hac.2.ae_le ((ae_map_iff k2.aemeasurable hG0).2 hzero)
  have h2 := (ae_map_iff (N2_3R.measurable_restrictField trialW_le).aemeasurable hG0).1 h1
  have h3 := hSp.trans_le hGp
  rw [lintegral_congr_ae (h2.mono fun h hh => hh), lintegral_zero] at h3
  exact lt_irrefl _ h3

end IGBlueprint.Lib.N62_2Fin
