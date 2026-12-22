import IGBlueprint.Lib.N23_1FinGen
import IGBlueprint.Lib.N21_1PairValidity
import IGBlueprint.Lib.N21_1PairWindowRestart

/-!
# Node 40.2, corrected form: every restart of a radial word path is generated

The one-force argument of node 23.1 with any finite family of force points.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Cor
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin SW RadSew WinDet N20_0 ChartInst ChartRad ChartProc OneRad OneLaw
open IGBlueprint.Lib.N21_1Pair

/-- Every small rational window with a separated pole carries actual chordal
trace data. Which of the rational poles is selected may depend on the sample. -/
theorem exists_traced_short_window_word {ι : Type} [Fintype ι] {W : Angle} {V : ι → ℝ} {T : ℚ}
    (hT : 0 < T) (hTπ : (T : ℝ) ≤ π / 16) (hW : Continuous W)
    (hcl : ∀ r ∈ Icc (0 : ℝ) T, |W r.toNNReal - W 0| < π / 8)
    (htr : ∀ x : ℚ, (∀ i, AvoidsMod x (V i)) → WinTracedE W 0 T x) :
    TracedShortWindow W T := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hW' : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)) :=
    (continuous_toNNReal_comp hW).continuousOn
  obtain ⟨x, hx1, hx2, hxv⟩ := exists_rat_avoids_all
    (show W 0 - π - π / 8 < W 0 - π + π / 8 by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) V
  have hx : |(x : ℝ) - (W 0 - π)| < π / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hk : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨θ, hθ0, hθd⟩ := pole_exists hT0.le hW' hk (x : ℝ)
  have hθb : ∀ r ∈ Icc (0 : ℝ) T, |θ r - x| ≤ π / 8 := by
    intro r hr
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := θ) hθd
      (fun y _ => by rw [Real.norm_eq_abs]; exact (clampF_abs_le _ hk y (θ y)).trans (by norm_num : (1 : ℝ) / (1 / 2) ≤ 2)) r hr
    rw [Real.norm_eq_abs, hθ0, sub_zero] at this
    linarith [hr.2]
  have hsepk : ∀ r ∈ Icc (0 : ℝ) T, 1 / 2 ≤ Real.sin ((W r.toNNReal - θ r) / 2) := by
    intro r hr
    apply sin_ge_half
    have h1 := hcl r hr
    have h2 := hθb r hr
    have he : W r.toNNReal - θ r - π = (W r.toNNReal - W 0) + ((W 0 - π) - x) + (x - θ r) := by ring
    rw [he]
    calc
      _ ≤ |W r.toNNReal - W 0| + |(W 0 - π) - x| + |(x : ℝ) - θ r| := abs_add_three _ _ _
      _ < π / 8 + π / 8 + π / 8 := by
        rw [abs_sub_comm ((W 0 - π)) x, abs_sub_comm (x : ℝ) (θ r)]
        linarith
      _ = 3 * π / 8 := by ring
  have hpole := pole_of_clamp (W := W) hθd hsepk
  have hsep : ∀ r ∈ Icc (0 : ℝ) T, Real.sin ((θ r - W r.toNNReal) / 2) ≠ 0 := by
    intro r hr
    rw [show (θ r - W r.toNNReal) / 2 = -((W r.toNNReal - θ r) / 2) by ring, Real.sin_neg]
    have := hsepk r hr
    intro h; linarith
  have hzero : shiftW W 0 = W := shiftW_zero hW
  obtain ⟨A, C, u, hwin, hc0, η, hη, -⟩ := htr x hxv θ hθ0 (by rwa [hzero]) (by rwa [hzero])
  exact ⟨θ, A, C, u, hwin, hc0, η, hη⟩

/-- Traced windows at nonnegative rational cuts generate all restarts at
real times. -/
theorem allGen_of_rational_word {ι : Type} [Fintype ι] {W : Angle} {V : ι → Angle} (hW : Continuous W)
    (htr : ∀ s T z : ℚ, 0 ≤ s → 0 < T → (∀ i, AvoidsMod z (V i (s : ℝ).toNNReal)) → WinTracedE W (s : ℝ).toNNReal T z) :
    AllGen W := by
  have hfin (s t : ℝ≥0) : diskGenerated (shiftW W s) t ∧ ContinuousOn (radialTip (shiftW W s)) (Icc 0 t) := by
    have hu := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s+t+2)).uniformContinuousOn_of_continuous hW.continuousOn
    obtain ⟨δ,hδ,hδc⟩ := Metric.uniformContinuousOn_iff.1 hu (π/8) (by positivity)
    obtain ⟨T,hT₀,hT₁⟩ := exists_rat_btwn (show (0 : ℝ) < min δ (min 1 (π/16)) by positivity)
    have hT : 0 < T := by exact_mod_cast hT₀
    have hTδ : (T : ℝ) < δ := hT₁.trans_le (min_le_left _ _)
    have hTπ : (T : ℝ) ≤ π/16 := hT₁.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hT1 : (T : ℝ) < 1 := hT₁.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    let d := ((T : ℝ)/2).toNNReal
    have hdc : (d : ℝ) = (T : ℝ)/2 := Real.coe_toNNReal _ (by linarith)
    have hd : 0 < d := NNReal.coe_pos.1 (by rw [hdc]; positivity)
    apply sew_uniform_windows (continuous_shiftW hW s) hd (t := t)
    intro n hn
    let b : ℝ≥0 := s+n*d
    obtain ⟨p,hp0,hpb,hpT⟩ : ∃ p : ℚ, 0 ≤ p ∧ (p : ℝ) ≤ b ∧ (b : ℝ) < p+T/2 := by
      by_cases hb0 : (b : ℝ) = 0
      · exact ⟨0,le_rfl,by rw [hb0]; simp,by rw [hb0]; simpa using hT₀⟩
      · have hb : (0 : ℝ) < b := lt_of_le_of_ne b.coe_nonneg (Ne.symm hb0)
        obtain ⟨p,hp1,hp2⟩ := exists_rat_btwn (show max 0 ((b : ℝ)-T/2) < (b : ℝ) from
          max_lt hb (by linarith))
        exact ⟨p,by exact_mod_cast ((le_max_left _ _).trans hp1.le),hp2.le,
          by linarith [(le_max_right _ _).trans_lt hp1]⟩
    have hp0' : (0 : ℝ) ≤ p := by exact_mod_cast hp0
    let p' := (p : ℝ).toNNReal
    have hp' : (p' : ℝ) = p := Real.coe_toNNReal _ hp0'
    have hd1 : d ≤ 1 := NNReal.coe_le_coe.1 (by rw [hdc,NNReal.coe_one]; linarith)
    have hbt : b ≤ s+t+1 := by
      change s+n*d ≤ s+t+1
      rw [add_assoc]
      exact add_le_add_right (hn.trans (add_le_add_right hd1 t)) s
    have hpb' : p' ≤ b := NNReal.coe_le_coe.1 (by rw [hp']; exact hpb)
    have hw0 : shiftW W p' 0 = W p' := by simp only [shiftW,add_zero]
    have hcl : ∀ r ∈ Icc (0 : ℝ) T, |shiftW W p' r.toNNReal-shiftW W p' 0| < π/8 := by
      intro r hr
      have hr1 : r.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.2 (by rw [NNReal.coe_one]; linarith [hr.2])
      have h := hδc (p'+r.toNNReal) ⟨bot_le,(add_le_add (hpb'.trans hbt) hr1).trans (le_of_eq (by ring))⟩
        p' ⟨bot_le,(hpb'.trans hbt).trans (add_le_add_right one_le_two _)⟩ (by
        rw [NNReal.dist_eq,NNReal.coe_add,add_sub_cancel_left,Real.coe_toNNReal _ hr.1,abs_of_nonneg hr.1]
        linarith [hr.2])
      rw [Real.dist_eq] at h
      rwa [hw0]
    have htraced : TracedShortWindow (shiftW W p') T := by
      apply exists_traced_short_window_word hT hTπ (continuous_shiftW hW p') hcl (V := fun i => V i p')
      intro x hx θ
      have h := htr p T x hp0 hT hx θ
      rwa [IGBlueprint.Lib.N23_1Fin.shiftW_zero]
    obtain ⟨θ,A,C,u,hwindow,hc0,η,hη⟩ := htraced
    let a := b-p'
    have hac : (a : ℝ) = b-p := by rw [NNReal.coe_sub hpb',hp']
    have ha : (a : ℝ)+(d : ℝ) < T := by rw [hac,hdc]; linarith
    obtain ⟨hg,hc⟩ := traced_window_shift (t := a) hwindow (NNReal.coe_pos.2 hd) ha hc0 hη
    have he : shiftW (shiftW W p') (0+a) = shiftW (shiftW W s) ((n : ℝ≥0)*d) := by
      rw [shiftW_shiftW,shiftW_shiftW,zero_add,add_tsub_cancel_of_le hpb']
    rw [he] at hg hc
    exact ⟨fun r hr => hg r (NNReal.coe_le_coe.2 hr),hc.mono fun r hr => NNReal.coe_le_coe.2 hr.2⟩
  refine ⟨hW,fun s t => (hfin s t).1,fun s => ?_⟩
  rw [continuous_iff_continuousAt]
  intro t
  exact (hfin s (t+1)).2.continuousAt (mem_of_superset (Iio_mem_nhds (lt_add_one t)) fun r hr => ⟨bot_le,le_of_lt hr⟩)


/-- The certificate of node 21.1 gives generation of every restart. -/
theorem allGen_of_event {N : ℕ} {r : Radial} (hl : r.life = ⊤)
    (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (h : radialValidityEvent N r) : AllGen r.W := by
  refine allGen_of_rational_word hc.1 (V := fun i : Fin N => r.V i.val) fun s T x hs hT hav => ?_
  let s' := (s:ℝ).toNNReal
  let T' := (T:ℝ).toNNReal
  have hT0 : (0:ℝ) ≤ (T:ℝ) := by exact_mod_cast hT.le
  have hTl : (T':ℝ≥0∞) < (r.rest s').life := by
    change (T':ℝ≥0∞) < r.life-s'
    rw [hl]; simp
  have hRest : Continuous (r.rest s').W ∧ ∀ i, Continuous ((r.rest s').V i) :=
    ⟨hc.1.comp (continuous_const.add continuous_id), fun i => (hc.2 i).comp (continuous_const.add continuous_id)⟩
  have hcert := h s T x
  rw [decodeRadial_encode hc] at hcert
  have hwin := wordWindowEvent_traced hRest hcert hTl (fun i => by simpa only [Radial.rest, add_zero, s'] using hav i)
  rw [show (T':ℝ) = T from Real.coe_toNNReal _ hT0] at hwin
  have hwin' : WinTracedE (shiftW r.W s') 0 T x := hwin
  simpa only [add_zero, s'] using IGBlueprint.Lib.RMk.winTracedE_shift.1 hwin'

end IGBlueprint.Lib.N40_2Cor
