import IGBlueprint.Lib.N23_1FinInject
import IGBlueprint.Lib.N23_1FinWindow
import IGBlueprint.Lib.N20_0WindowCover
import IGBlueprint.Lib.N20_1G

/-! All restarts of the one-force radial law are generated, the force
solves its integrated equation, and the lifted tip is simple. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 SW RadSew WinDet N20_0 ChartInst ChartRad ChartProc OneRad OneLaw

/-- Traced windows at nonnegative rational cuts generate all restarts at
real times. -/
theorem allGen_of_rational {W V : Angle} (hW : Continuous W)
    (htr : ∀ s T z : ℚ, 0 ≤ s → 0 < T → AvoidsMod z (V (s : ℝ).toNNReal) → WinTracedE W (s : ℝ).toNNReal T z) :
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
      apply exists_traced_short_window hT hTπ (continuous_shiftW hW p') hcl (V := V p')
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

variable {q ρ μ w x : ℝ}

theorem ae_allGen (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2*π)) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, AllGen r.W := by
  obtain ⟨P,hP,hB,hP0⟩ := RadTransfer.exists_wiener
  have := hP
  apply RadTransfer.ae_radial_of_ae (μ := μ) (w := w) hq hρ hx hB hP0 (p := fun r => AllGen r.W)
  have h : ∀ᵐ f ∂P, ∀ s T z : ℚ, 0 ≤ s → 0 < T →
      AvoidsMod z ((radProc q ρ μ w x RadTransfer.canonBM0 f).V 0 (s : ℝ).toNNReal) →
      WinTracedE (radProc q ρ μ w x RadTransfer.canonBM0 f).W (s : ℝ).toNNReal T z := by
    rw [ae_all_iff]; intro s
    rw [ae_all_iff]; intro T
    rw [ae_all_iff]; intro z
    by_cases hT : 0 < T
    · have hT' : (0 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT.le
      filter_upwards [ae_canonTraced (μ := μ) (w := w) hq hρ hx hB RadTransfer.measurable_canonBM0
        RadTransfer.continuous_canonBM0 (s : ℝ).toNNReal hT' (z : ℝ)] with f hf _ _ havoid
      exact winTracedE_of_canon (continuous_radProc RadTransfer.continuous_canonBM0 hρ f).1 hT' (hf havoid)
    · exact Eventually.of_forall fun f _ h => (hT h).elim
  filter_upwards [h] with f hf
  exact allGen_of_rational (continuous_radProc RadTransfer.continuous_canonBM0 hρ f).1 hf

theorem ae_forceEq (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2*π)) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, ForceEq r.W (fun t => r.V 0 t-r.W t) := by
  obtain ⟨P,hP,hB,hP0⟩ := RadTransfer.exists_wiener
  have := hP
  apply RadTransfer.ae_radial_of_ae (μ := μ) (w := w) hq hρ hx hB hP0
    (p := fun r => ForceEq r.W (fun t => r.V 0 t-r.W t))
  filter_upwards [ae_fin_eq (q := q) (μ := μ) hB RadTransfer.measurable_canonBM0 RadTransfer.continuous_canonBM0 hρ hx]
    with f ⟨hfin,heq⟩
  have hgood := goodGap_gapPath RadTransfer.continuous_canonBM0 hρ hfin heq
  have hr : radProc q ρ μ w x RadTransfer.canonBM0 f = build w x (gapPath q ρ μ x RadTransfer.canonBM0 f) := by
    unfold radProc
    rw [ite_eq_left hfin]
  rw [hr]
  have hX : (fun t => (build w x (gapPath q ρ μ x RadTransfer.canonBM0 f)).V 0 t-
      (build w x (gapPath q ρ μ x RadTransfer.canonBM0 f)).W t) = gapPath q ρ μ x RadTransfer.canonBM0 f := by
    funext t
    simp [build]
  rw [hX]
  refine ⟨hgood.1,hgood.2.1,hgood.2.2.1,fun t => ?_⟩
  simp [build,cotInt_zero]

/-- The lifted tip of the one-force radial law never returns, for every
force weight and every start of the force. -/
theorem ae_coverTip_injective (hq : flowing q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2*π)) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, AllGen r.W ∧ Function.Injective (radialCoverTip r.W) := by
  filter_upwards [ae_allGen (μ := μ) (w := w) hq.1 hρ hx,ae_forceEq (μ := μ) (w := w) hq.1 hρ hx,
    ae_radial_window_geometry (μ := μ) (w := w) hq hρ hx] with r hA hF hgeo
  exact ⟨hA,coverTip_injective hA hF (contactRule_of_geometry hA hF.mem hgeo)⟩

end IGBlueprint.Lib.N23_1Fin
