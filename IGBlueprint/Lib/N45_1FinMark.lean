import IGBlueprint.Lib.N45_1FinFlow
import IGBlueprint.Lib.N45_1FinDom

/-! # Node 45.1: tested cuts of a bounded tail

`st w s t` reads the lifted chart of the time `t` in the lifted chart of the earlier time `s`. A boundary point whose value lies on the
copy `j` of the prefix stays on the boundary unless it is near the copy `j` of the driver (`real_near`), and the turns of the tested
cuts are kept along the flow (`index`). Hence the tested cuts move little over a short time (`close`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N45_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N34_5Fin IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin
open InwardLift RadSew

/-- The lifted transition from the time `t` back to the time `s`. -/
def st (w : ℝ → ℝ) (s t : ℝ) : ℂ → ℂ := radialCoverInv (drv w s) (t - s).toNNReal

variable {d : InwardLift} {w : ℝ → ℝ}

theorem st_step (w : ℝ → ℝ) (a : ℝ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    coverStep (drv w a) u.toNNReal v.toNNReal = st w (a + u) (a + v) := by
  rw [coverStep, shift_drv, st, Real.coe_toNNReal _ hu]
  congr 1
  rw [← NNReal.coe_inj, NNReal.coe_sub (Real.toNNReal_le_toNNReal huv), Real.coe_toNNReal _ hu, Real.coe_toNNReal _ (hu.trans huv),
    Real.coe_toNNReal _ (by linarith)]
  ring

variable (hp : Pre d w)
include hp

theorem st_im (s t : ℝ) {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (st w s t z).im :=
  (radialCoverInv_spec (hp.allGen s).cont ((hp.allGen s).gen0 _)).2.2.1 hz

theorem st_cont (s t : ℝ) : Continuous fun x : ℝ => st w s t (x : ℂ) :=
  (radialCoverInv_spec (hp.allGen s).cont ((hp.allGen s).gen0 _)).1.comp_continuous Complex.continuous_ofReal fun x => by simp

/-- Short transitions are near the identity, and the driver moves little. -/
theorem st_near (a : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ s t, s ≤ t → |s - a| < δ → |t - a| < δ →
    (∀ z : ℂ, 0 ≤ z.im → ‖st w s t z - z‖ ≤ ε) ∧ |w s - w t| ≤ ε := by
  obtain ⟨δ, hδ, h1⟩ := coverStep_near (hp.allGen (a - 1)) 2 hε
  obtain ⟨ρ, hρ, h2⟩ := Metric.continuousAt_iff.1 (hp.cont.continuousAt (x := a)) (ε / 2) (half_pos hε)
  refine ⟨min (min (δ / 2) ρ) 1, by positivity, fun s t hst hs ht => ⟨fun z hz => ?_, ?_⟩⟩
  · obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
    obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
    have m1 := min_le_right (min (δ / 2) ρ) 1
    have m2 := (min_le_left (min (δ / 2) ρ) 1).trans (min_le_left _ _)
    have h3 := st_step w (a - 1) (u := s - (a - 1)) (v := t - (a - 1)) (by linarith) (by linarith)
    rw [add_sub_cancel, add_sub_cancel] at h3
    rw [← h3]
    refine h1 _ _ (Real.toNNReal_le_toNNReal (by linarith)) (Real.toNNReal_le_iff_le_coe.2 (by push_cast; linarith)) ?_ z hz
    rw [Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith)]
    linarith
  · have m2 := (min_le_left (min (δ / 2) ρ) 1).trans (min_le_right _ _)
    have h3 := h2 (x := s) (by rw [Real.dist_eq]; linarith)
    have h4 := h2 (x := t) (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at h3 h4
    have := abs_sub_le (w s) (w a) (w t)
    rw [abs_sub_comm (w a) (w t)] at this
    linarith

omit hp in
theorem impression_turn (d : InwardLift) (s x : ℝ) (n : ℤ) : d.impression s (x + fullTurn * n) = deck n (d.impression s x) := by
  rw [impression_eq, impression_eq, deck, show ((x + fullTurn * n : ℝ) : ℂ) = (x : ℂ) + 2 * π * n by push_cast [fullTurn]; ring, lift_deck]
  push_cast [fullTurn]; ring

/-! ### A bounded tail -/

variable (hd : d.valid) (hc : d.clock) (hb : ∀ s, Bornology.IsBounded (d.regionAt s))
include hd hc hb

omit hp in
theorem fin_cl (s : ℝ) {z : ℂ} (hz : z ∈ closure D) : d.f s (pt z) ≠ pole := by
  have h := chart hc s
  have h1 : d.f s (pt z) ∈ closure ((fun z => d.f s (pt z)) '' D) :=
    ((h.cont_pt z hz).mono subset_closure).mem_closure_image hz
  have h2 : IsCompact (pt '' closure (d.regionAt s)) := (hb s).isCompact_closure.image OnePoint.continuous_coe
  have h3 : (fun z => d.f s (pt z)) '' D ⊆ pt '' closure (d.regionAt s) := by
    rintro _ ⟨y, hy, rfl⟩
    have h4 := chart_val h.norm hy
    exact ⟨_, subset_closure (points_region hd s ▸ h4.1), h4.2.symm⟩
  obtain ⟨y, -, hy⟩ := closure_minimal h3 h2.isClosed h1
  rw [← hy]; exact OnePoint.coe_ne_infty _

omit hp in
theorem impression_cont (s : ℝ) : Continuous (d.impression s) := by
  have : d.impression s = fun x : ℝ => lift (d.f s) s (x : ℂ) := funext fun x => impression_eq d s x
  rw [this]
  exact (chart hc s).lift_cont.comp_continuous Complex.continuous_ofReal fun x => ⟨by simp, fin_cl hd hc hb s (exp_cl (by simp))⟩

theorem lift_st {s t : ℝ} (h : s ≤ t) {z : ℂ} (hz : 0 ≤ z.im) : lift (d.f t) t z = lift (d.f s) s (st w s t z) := by
  have h1 := lift_step (z := z) (chart hc s) (chart hc (s + (t - s).toNNReal)) (hp.allGen s).cont ((hp.allGen s).gen0 _)
    (hp.read s _) hz (fin_cl hd hc hb _ (exp_cl hz))
  rwa [Real.coe_toNNReal _ (sub_nonneg.2 h), add_sub_cancel] at h1

theorem impression_st {s t x : ℝ} (h : s ≤ t) (him : (st w s t x).im = 0) : d.impression t x = d.impression s (st w s t x).re := by
  rw [impression_eq, impression_eq, lift_st hp hd hc hb h (by simp)]
  congr 1
  exact Complex.ext (by simp) (by simpa using him)

omit hp in
/-- The lift is injective at interior points. -/
theorem lift_inj {s : ℝ} {p q : ℂ} (hp : 0 < p.im) (hq : 0 ≤ q.im) (h : lift (d.f s) s p = lift (d.f s) s q) : p = q := by
  have hC := chart hc s
  have h1 := hC.lift_exp hp.le (fin_cl hd hc hb s (exp_cl hp.le))
  have h2 := hC.lift_exp hq (fin_cl hd hc hb s (exp_cl hq))
  have h3 : Complex.exp (Complex.I * p) ∈ D := by
    refine mem_ball_zero_iff.2 ?_
    rw [Complex.norm_exp, Real.exp_lt_one_iff]; simpa using hp
  have h4 : Complex.exp (Complex.I * q) ∈ D := (hC.in_iff (exp_cl hq) h2.symm).1 (h ▸ (hC.in_iff (exp_cl hp.le) h1.symm).2 h3)
  have h5 : Complex.exp (Complex.I * p) = Complex.exp (Complex.I * q) :=
    chart_inj hC.norm h3 h4 (congrArg value (h1.symm.trans ((congrArg (fun z => pt (Complex.exp z)) h).trans h2)))
  rw [lift, lift, h5] at h
  exact mul_left_cancel₀ Complex.I_ne_zero (add_right_cancel h)

variable (hw : d.drives w)
include hw

omit hp in
/-- **A boundary point on the copy `j` of the prefix** which enters the domain is the copy `j` of a tip. -/
theorem enters {s t x : ℝ} (h : s ≤ t) {j : ℤ} (hx : d.impression t x ∈ d.prefixCopy t j) (him : 0 < (st w s t x).im) :
    ∃ r ∈ Ioc s t, st w s t x = st w s r (w r) + 2 * π * j := by
  have hp := drives_pre hw
  rw [prefixCopy_eq hc] at hx
  obtain ⟨_, ⟨r, hr, rfl⟩, hxr⟩ := hx
  have hC := chart hc s
  rw [impression_eq, lift_st hp hd hc hb h (by simp)] at hxr
  have hsr : s < r := by
    by_contra hn
    have h1 := hC.lift_exp him.le (fin_cl hd hc hb s (exp_cl him.le))
    have h2 := (hC.in_iff (exp_cl him.le) h1.symm).2 (mem_ball_zero_iff.2 (by
      rw [Complex.norm_exp, Real.exp_lt_one_iff]; simpa using him))
    have h3 : Complex.exp (deck j (d.liftAt r)) = d.X (d.phys r) := by
      rw [← exp_liftAt hd, deck, show (fullTurn : ℂ) * j * Complex.I = j * (2 * π * Complex.I) by push_cast [fullTurn]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [← hxr, h3, points_region hd] at h2
    exact dom_out _ ((phys_mono hc).monotone (not_lt.1 hn)) h2
  refine ⟨r, ⟨hsr, hr⟩, lift_inj (s := s) hd hc hb him ?_ ?_⟩
  · have := st_im hp s r (z := (w r : ℂ)) (by simp)
    simpa using this
  · rw [lift_deck, ← lift_st hp hd hc hb hsr.le (by simp), ← impression_eq, (hw.2.2 r).2.1, ← hxr, deck]
    push_cast [fullTurn]; ring

omit hp in
/-- **A boundary point stays on the boundary** unless it is near the copy of the driver. -/
theorem real_near (a : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ s t, s ≤ t → |s - a| < δ → |t - a| < δ →
    ((∀ z : ℂ, 0 ≤ z.im → ‖st w s t z - z‖ ≤ ε) ∧ |w s - w t| ≤ ε) ∧
    ∀ (x : ℝ) (j : ℤ), d.impression t x ∈ d.prefixCopy t j → 3 * ε < |x - (w t + 2 * π * j)| → (st w s t x).im = 0 := by
  have hp := drives_pre hw
  obtain ⟨δ, hδ, h1⟩ := st_near hp a hε
  refine ⟨δ, hδ, fun s t hst hs ht => ⟨h1 s t hst hs ht, fun x j hx hfar => ?_⟩⟩
  by_contra hne
  obtain ⟨r, hr, h2⟩ := enters hd hc hb hw hst hx (lt_of_le_of_ne (st_im hp s t (by simp)) (Ne.symm hne))
  have hra : |r - a| < δ := by
    rw [abs_lt] at hs ht ⊢
    constructor <;> linarith [hr.1, hr.2, hs.1, ht.2]
  have h3 := (h1 s t hst hs ht).1 x (by simp)
  have h4 := (h1 s r hr.1.le hs hra).1 (w r) (by simp)
  have h5 := (h1 r t hr.2 hra ht).2
  have h6 : ((x - (w t + 2 * π * j) : ℝ) : ℂ) = (st w s r (w r) - w r) - (st w s t x - x) + ((w r - w t : ℝ) : ℂ) := by
    rw [h2]; push_cast; ring
  have h7 := norm_add_le ((st w s r (w r) - w r) - (st w s t x - x)) ((w r - w t : ℝ) : ℂ)
  have h8 := norm_sub_le (st w s r (w r) - w r) (st w s t x - x)
  rw [← h6, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h7
  linarith

end IGBlueprint.Lib.N45_1Fin
