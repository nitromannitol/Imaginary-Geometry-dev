import IGBlueprint.Lib.N21_2SupportRead
import IGBlueprint.Lib.N24_2FinCap
import IGBlueprint.Lib.N34_5FinPrjRec
import IGBlueprint.Lib.N34_2_Center
import IGBlueprint.Lib.N51_1FinRec

/-!
# Node 80.3, `LocalStep`: the disk off the radial trace as a window

`rw t W` is the disk off the trace up to `t`, read from the driver `W` in a measurable way. The windows at the dyadic times up to 1
determine the driver up to 1 (`driver_of_windows`). The trace up to time 1 stays off the closed ball of radius `exp (-1) / 8`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open InteractingSLE.Sec2.Assembly (dyad flr dyad_flr_le tendsto_dyad_flr)

namespace IGBlueprint.Lib.N80_3Fin.Loc

open IGBlueprint IGBlueprint.Lib

/-- The tips at the dyadic times up to `t`. -/
def tset (t : ℝ≥0) (W : Angle) : Set ℂ := {z | ∃ m k, dyad m k ≤ t ∧ N20_1T.tipM (dyad m k) W = z}

/-- The disk off the trace. -/
def rw (t : ℝ≥0) (W : Angle) : Window := win (D \ closure (tset t W))

theorem points_rw (t : ℝ≥0) (W : Angle) : points (rw t W) = D \ closure (tset t W) :=
  (isOpen_ball.sdiff isClosed_closure).interior_eq

theorem rw_le (t : ℝ≥0) (W : Angle) : rw t W ≤ dWin := interior_mono sdiff_subset

/-- A compact set avoids the closure if and only if it has a positive distance to the tips. -/
theorem sub_rw_iff {K : Set ℂ} (hK : IsCompact K) (t : ℝ≥0) (W : Angle) :
    K ⊆ points (rw t W) ↔ K ⊆ D ∧ ∃ n : ℕ, ∀ m k, dyad m k ≤ t → (1 : ℝ≥0∞) / (n + 1) ≤ infEDist (N20_1T.tipM (dyad m k) W) K := by
  rw [points_rw]
  constructor
  · intro h
    refine ⟨fun z hz => (h hz).1, ?_⟩
    have hd : Disjoint K (closure (tset t W)) := disjoint_left.2 fun z hz hk => (h hz).2 hk
    obtain ⟨δ, hδ, hsep⟩ := exists_pos_forall_lt_edist hK isClosed_closure hd
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (δ : ℝ))
    have hb : (1 : ℝ≥0∞) / (n + 1) ≤ δ := by
      rw [ENNReal.div_le_iff (by simp) (by simp)]
      exact_mod_cast (show (1 : ℝ) ≤ (δ : ℝ) * ((n : ℝ) + 1) by
        have h := (div_lt_iff₀ (show (0 : ℝ) < δ from hδ)).1 hn
        nlinarith)
    refine ⟨n, fun m k ht => le_infEDist.2 fun y hy => hb.trans ?_⟩
    rw [edist_comm]
    exact (hsep y hy _ (subset_closure ⟨m, k, ht, rfl⟩)).le
  · rintro ⟨hKD, n, hn⟩ z hz
    refine ⟨hKD hz, fun hc => ?_⟩
    have hle : closure (tset t W) ⊆ {y | (1 : ℝ≥0∞) / (n + 1) ≤ infEDist y K} :=
      closure_minimal (fun y ⟨m, k, h1, h2⟩ => h2 ▸ hn m k h1) (isClosed_le continuous_const continuous_infEDist)
    have h1 : (1 : ℝ≥0∞) / (n + 1) ≤ infEDist z K := hle hc
    rw [infEDist_zero_of_mem hz] at h1
    exact (not_le_of_gt (by rw [pos_iff_ne_zero]; exact ENNReal.div_ne_zero.2 ⟨by simp, by simp⟩ : 0 < (1 : ℝ≥0∞) / (n + 1))) h1

theorem measurable_rw (t : ℝ≥0) : Measurable (rw t) := N34_5FinPrj.meas_of_sub fun K hK => by
  simp only [sub_rw_iff hK]
  refine (MeasurableSet.const (K ⊆ D)).inter (?_ : MeasurableSet {W : Angle | ∃ n : ℕ, ∀ m k, dyad m k ≤ t →
    (1 : ℝ≥0∞) / (n + 1) ≤ infEDist (N20_1T.tipM (dyad m k) W) K})
  simp only [ofPred_exists, ofPred_forall]
  refine MeasurableSet.iUnion fun n => ?_
  refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le measurable_const (continuous_infEDist.measurable.comp (N20_1T.measurable_tipM _))

/-- What is used of a radial path. -/
structure Fine (r : Radial) : Prop where
  cset : r ∈ N21_3.Cset
  life : r.life = ⊤
  valid : r.valid

variable {r r' : Radial}

theorem Fine.gen (h : Fine r) (t : ℝ≥0) : diskGenerated r.W t := h.valid.2 t (h.life ▸ ENNReal.coe_lt_top)

theorem Fine.tip_cont (h : Fine r) : Continuous r.tip := by
  have h1 := h.valid.1
  have e : {t : ℝ≥0 | (t : ℝ≥0∞) < r.life} = univ := eq_univ_of_forall fun t => by
    show (t : ℝ≥0∞) < r.life
    rw [h.life]; exact ENNReal.coe_lt_top
  rw [e] at h1
  exact continuousOn_univ.1 h1

theorem Fine.points_rw (h : Fine r) (t : ℝ≥0) : points (rw t r.W) = r.residual t := by
  ext z
  have h1 := sub_rw_iff (isCompact_singleton (x := z)) t r.W
  have h2 := N21_2.residualCert_iff (isCompact_singleton (x := z)) t h.valid h.life h.cset.1
  rw [singleton_subset_iff] at h1 h2
  exact h1.trans h2

/-- The window at time `t` only sees the driver up to `t`. -/
theorem Fine.rw_stop (h : Fine r) (t : ℝ≥0) : rw t (fun s => r.W (min t s)) = rw t r.W := by
  have e : tset t (fun s => r.W (min t s)) = tset t r.W := by
    ext z
    refine exists_congr fun m => exists_congr fun k => and_congr_right fun hk => ?_
    have hp : EqOn r.W (fun s => r.W (min t s)) (Iic (dyad m k)) := fun s hs => by
      show _ = r.W (min t s)
      rw [min_eq_right (le_trans hs hk)]
    have h1 : N20_1T.tipM (dyad m k) (fun s => r.W (min t s)) = N20_1T.tipM (dyad m k) r.W := by
      have hc : Continuous fun s => r.W (min t s) := h.cset.1.comp (continuous_const.min continuous_id)
      rw [N20_1T.tipM_eq hc (N23_1.diskGenerated_of_prefix hp (h.gen _)),
        N20_1T.tipM_eq h.cset.1 (h.gen _)]
      show radialInv _ _ (cis (r.W (min t (dyad m k)))) = radialInv _ _ (cis (r.W (dyad m k)))
      rw [min_eq_right hk, ← N23_1.radialInv_eq_of_prefix hp]
    rw [h1]
  unfold rw; rw [e]

/-- The trace up to time 1 is outside the hole. -/
theorem Fine.wall (h : Fine r) {t : ℝ≥0} (ht : t ≤ 1) :
    points dWin \ points (rw t r.W) ⊆ points (win {z : ℂ | Real.exp (-1) / 8 < ‖z‖ ∧ ‖z‖ < 1}) := by
  have ho : IsOpen {z : ℂ | Real.exp (-1) / 8 < ‖z‖ ∧ ‖z‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  rw [h.points_rw t]
  rintro z ⟨hz, hzr⟩
  have hzD : z ∈ D := by
    have : points dWin = D := isOpen_ball.interior_eq
    exact this ▸ hz
  refine ho.interior_eq.symm.subset ⟨?_, mem_ball_zero_iff.1 hzD⟩
  by_contra hn
  have h1 : z ∈ r.dom 1 := N34_2.closedBall_subset_dom r h.cset.1 1 (mem_closedBall_zero_iff.2 (by simpa using not_lt.1 hn))
  have h2 : r.dom 1 = connectedComponentIn (D \ r.trace 1) 0 := (h.gen 1).2.2.2.2.2
  rw [h2] at h1
  exact hzr ⟨hzD, fun ⟨s, hs, e⟩ => (connectedComponentIn_subset _ _ h1).2 ⟨s, ⟨hs.1, hs.2.trans ht⟩, e⟩⟩

/-! ### The windows determine the driver -/

theorem res_sub (h : Fine r) (h' : Fine r') (he : ∀ m k, dyad m k ≤ 1 → rw (dyad m k) r.W = rw (dyad m k) r'.W) {t : ℝ≥0} (ht : t ≤ 1) :
    r.residual t ⊆ r'.residual t := by
  rintro z ⟨hzD, hz⟩
  refine ⟨hzD, ?_⟩
  rintro ⟨s, hs, rfl⟩
  have hcl : IsClosed (r.trace t) := N51_1Fin.trace_closed h.life h.valid t
  have h1 : Tendsto (fun n => r'.tip (dyad n (flr n s))) atTop (𝓝 (r'.tip s)) := (h'.tip_cont.tendsto s).comp (tendsto_dyad_flr s)
  refine hz (hcl.mem_of_tendsto h1 ?_)
  filter_upwards [h1.eventually (isOpen_ball.mem_nhds hzD)] with n hn
  have h2 : dyad n (flr n s) ≤ t := (dyad_flr_le n s).trans hs.2
  have h3 := congrArg points (he n (flr n s) (h2.trans ht))
  rw [h.points_rw, h'.points_rw] at h3
  by_contra hc
  have h4 : r'.tip (dyad n (flr n s)) ∈ r.residual (dyad n (flr n s)) :=
    ⟨hn, fun ⟨u, hu, e⟩ => hc ⟨u, ⟨hu.1, hu.2.trans h2⟩, e⟩⟩
  rw [h3] at h4
  exact h4.2 ⟨_, ⟨zero_le, le_rfl⟩, rfl⟩

/-- The same domain gives the same inverse map. -/
theorem inv_eq {W W' : Angle} (hW : Continuous W) (hW' : Continuous W') {t : ℝ≥0} (hU : radialDomain W t = radialDomain W' t) :
    EqOn (radialInv W t) (radialInv W' t) D := by
  have hc := N24_2Fin.contW₀ hW t
  have hc' := N24_2Fin.contW₀ hW' t
  have ho := RadGen.isOpen_radialDomain hc
  have h0 := RadGen.zero_mem_radialDomain hc
  have hd := RadGen.deriv_radialMap_zero hc
  have hd' := RadGen.deriv_radialMap_zero hc'
  have hE : EqOn (radialMap W t) (radialMap W' t) (radialDomain W t) := by
    refine InteractingSLE.isConformalBijection_unique_of_deriv_pos ho h0 (N21_1Pair.radialMap_conformal hc) ?_
      (RadGen.radialMap_zero hc) (RadGen.radialMap_zero hc') ?_ ?_ ?_ ?_
    · rw [hU]; exact N21_1Pair.radialMap_conformal hc'
    · rw [hd, Complex.ofReal_re]; exact Real.exp_pos _
    · rw [hd, Complex.ofReal_im]
    · rw [hd', Complex.ofReal_re]; exact Real.exp_pos _
    · rw [hd', Complex.ofReal_im]
  intro x hx
  have h1 : radialInv W t x ∈ radialDomain W t := (RadGen.bijOn_radialInv hc).mapsTo hx
  have h2 : radialInv W' t x ∈ radialDomain W t := by
    rw [hU]; exact (RadGen.bijOn_radialInv hc').mapsTo hx
  refine (N21_1Pair.radialMap_conformal hc).2.injOn h1 h2 ?_
  rw [hE h2]
  exact ((RadGen.invOn_radial hc).1 hx).trans ((RadGen.invOn_radial hc').1 hx).symm

/-- **The windows at the dyadic times up to 1 determine the driver up to 1.** -/
theorem driver_of_windows (h : Fine r) (h' : Fine r') (h0 : r.W 0 = r'.W 0)
    (he : ∀ m k, dyad m k ≤ 1 → rw (dyad m k) r.W = rw (dyad m k) r'.W) {t : ℝ≥0} (ht : t ≤ 1) : r.W t = r'.W t := by
  refine N24_2Fin.driver_eq h.cset.1 h'.cset.1 zero_lt_one (fun s _ => h.gen s) (fun s _ => h'.gen s) (fun s hs => ?_) h0 ht
  refine inv_eq h.cset.1 h'.cset.1 ?_
  rw [(h.gen s).2.2.2.2.2, (h'.gen s).2.2.2.2.2]
  exact congrArg (fun A => connectedComponentIn A 0)
    ((res_sub h h' he hs).antisymm (res_sub h' h (fun m k hk => (he m k hk).symm) hs))

/-- Windows are separated by countably many events. -/
theorem win_ext {V V' : Window} (h : ∀ O ∈ TopologicalSpace.countableBasis ℂ, (O \ points V).Nonempty ↔ (O \ points V').Nonempty) :
    V = V' := by
  have key : ∀ {V V' : Window}, (∀ O ∈ TopologicalSpace.countableBasis ℂ, (O \ points V').Nonempty → (O \ points V).Nonempty) →
      points V ⊆ points V' := by
    intro V V' h z hz
    obtain ⟨O, hO, hzO, hOV⟩ := (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open hz V.isOpen
    by_contra hn
    obtain ⟨y, hy, hyV⟩ := h O hO ⟨z, hzO, hn⟩
    exact hyV (hOV hy)
  exact TopologicalSpace.Opens.ext ((key fun O hO => (h O hO).2).antisymm (key fun O hO => (h O hO).1))

end IGBlueprint.Lib.N80_3Fin.Loc
