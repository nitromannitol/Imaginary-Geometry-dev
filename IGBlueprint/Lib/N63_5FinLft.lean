import IGBlueprint.Lib.N63_5FinAxi
import IGBlueprint.Lib.N63_1FinJon
import IGBlueprint.Lib.N63_1FinWgt

/-!
# Node 63.5: the lift of the fresh shores

`Lif d F`: the lift `F` of the common disk to the logarithmic half-plane. It sends the fresh shores to the line (`fresh_line`), to the two parts of the
stop interval, and a dense part of each fresh shore is in the open lower disk (`fresh_dense`). `fresh_val`: so each interval of the line between `0` and
the switch has a value at a point of the fresh shore which is in the open lower disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (up up_cont up_ne up_inj up_half exchange_up)
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_inj realPt_not_half)
open IGBlueprint.Host (cut driver toV)
open IGBlueprint.Lib.N63_1Fin (fr ft pos ft_eq ft_pole fr_eq fr_iff pos_ray pos_eq set_open depths com_off com_nz com_spec exch_exch exch_up exch_cl exch_not outC_mem extD pole_not D_eq)

variable {d : Host} {s : Side}

/-- The facts about a clean host which are used. -/
structure Hs (d : Host) : Prop where
  hc : d.clean
  S : N50_2Fin.Site d
  R : resolved d
  X : N63_1Fin.Sit d
  ray : ∀ e, MapsTo (common d) (fresh d e) e.physicalRay

/-- The lift of the common disk to the logarithmic half-plane. -/
structure Lif (d : Host) (F : Sph → ℂ) : Prop where
  cont : ContinuousOn F (closure half)
  inj : InjOn F (closure half)
  inf : F pole = 0
  re : ∀ p ∈ closure half, (F p).re ≤ 0
  ovr : ∀ p ∈ closure half, coverIn d.q (up (F p)) = exchange (common d p)

theorem exists_lif (h : Hs d) : ∃ F, Lif d F := by
  obtain ⟨F, h1, h2, h3, h4⟩ := lift_cl h.hc h.S h.R h.X
  exact ⟨F, h1, h2, h3, fun p hp => (h4 p hp).1, fun p hp => (h4 p hp).2⟩

theorem fresh_real (h : Hs d) {p : Sph} (hp : p ∈ fresh d s) : ∃ x : ℝ, realPt x = p ∧ foot d s ≠ pole ∧ s.sign * pos (depth d) s < s.sign * x := by
  have hs : ft (depth d) s ≠ pole := fun hs => by
    change p ∈ (if foot d s = pole then ∅ else (newSide d s).openTrace) at hp
    rw [ite_eq_left (show foot d s = pole from hs)] at hp; exact hp
  have hp' : p ∈ fr (depth d) s := hp
  rw [fr_eq (depths h.R) hs] at hp'
  obtain ⟨x, hx, e⟩ := hp'
  exact ⟨x, e, hs, hx⟩

theorem fresh_cl (h : Hs d) {p : Sph} (hp : p ∈ fresh d s) : p ∈ closure half := by
  obtain ⟨x, rfl, -⟩ := fresh_real h hp; exact realPt_mem x

theorem foot_cl (d : Host) (s : Side) : foot d s ∈ closure half := exch_cl (realPt_mem _)

theorem foot_ne (d : Host) (s : Side) : foot d s ≠ pt 0 := fun h1 => by
  have h2 := congrArg exchange h1
  rw [N7_1C.exchange_zero] at h2
  have h3 : exchange (exchange (realPt (depth d s.opp))) = pole := h2
  rw [exch_exch] at h3; exact OnePoint.coe_ne_infty _ h3

/-- **A dense part of a fresh shore is in the open lower disk.** -/
theorem fresh_dense (h : Hs d) {x : ℝ} (hp : realPt x ∈ fresh d s) {U : Set ℝ} (hU : U ∈ 𝓝 x) :
    ∃ y ∈ U, realPt y ∈ fresh d s ∧ outD d (realPt y) ∈ onSphere (d.V.window d.u) := by
  have hr := h.R
  have he := depths hr
  have hp' : realPt x ∈ fr (depth d) s := hp
  obtain ⟨hs, hx⟩ := (fr_iff he).1 hp'
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (Filter.Eventually.and hU ((set_open (s := s) _).mem_nhds hx))
  have hpos := pos_ray he hs
  have hopp : depth d s.opp ≠ 0 := fun h => hs ((ft_pole s).2 h)
  have hx' := hx
  rw [pos_eq] at hx' hpos
  have hy0 : -x⁻¹ ∈ Ioo (depth d .left) (depth d .right) ∧ x ≠ 0 := by
    cases s
    · have h2 : 0 < depth d .right := lt_of_le_of_ne he.right (Ne.symm hopp)
      have h3 : (-1 : ℝ) * -(depth d .right)⁻¹ < (-1) * x := hx'
      have h4 := inv_pos.2 h2
      have h5 : 0 < -x := by linarith
      have h6 : (-x)⁻¹ < depth d .right := by rw [inv_lt_comm₀ h5 h2]; linarith
      rw [inv_neg] at h6
      have h7 := inv_pos.2 h5
      rw [inv_neg] at h7
      exact ⟨⟨by linarith [he.left], h6⟩, by linarith [h5] |> fun h : x < 0 => h.ne⟩
    · have h2 : depth d .left < 0 := lt_of_le_of_ne he.left hopp
      have h3 : (1 : ℝ) * -(depth d .left)⁻¹ < 1 * x := hx'
      have h4 := inv_lt_zero.2 h2
      have h5 : 0 < x := by linarith
      have h6 : x⁻¹ < -depth d .left := by
        rw [inv_lt_comm₀ h5 (by linarith), inv_neg]; linarith
      have h7 := inv_pos.2 h5
      exact ⟨⟨by linarith, by linarith [he.right]⟩, h5.ne'⟩
  obtain ⟨hy0, hx0⟩ := hy0
  have hy0' : -x⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hx0)
  have hinv : -(-x⁻¹)⁻¹ = x := by rw [inv_neg, inv_inv, neg_neg]
  have h2 : ∀ᶠ y in 𝓝 (-x⁻¹), y ≠ 0 ∧ -y⁻¹ ∈ ball x ε ∧ y ∈ Ioo (depth d .left) (depth d .right) := by
    refine (eventually_ne_nhds hy0').and (Eventually.and ?_ (Ioo_mem_nhds hy0.1 hy0.2))
    have h3 : Tendsto (fun y : ℝ => -y⁻¹) (𝓝 (-x⁻¹)) (𝓝 x) := by
      have := (tendsto_inv₀ hy0').neg
      rwa [hinv] at this
    exact h3.eventually (ball_mem_nhds _ hε)
  obtain ⟨η, hη, hball'⟩ := Metric.eventually_nhds_iff_ball.1 h2
  obtain ⟨t, ht, hth⟩ := N63_1Fin.cut_dense h.S.bdd (c := (Host.cut d).halfCut.cap 1) hr.2.2.2.2.2.2.2.2.2.1
    (a := -x⁻¹ - η + driver d) (b := -x⁻¹ + η + driver d) (by linarith) fun t ht => by
      have h3 : t - driver d ∈ ball (-x⁻¹) η := by
        rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h4 := (hball' _ h3).2.2
      have e1 : depth d .left = (cut d).endImage .left - driver d := rfl
      have e2 : depth d .right = (cut d).endImage .right - driver d := rfl
      rw [e1, e2] at h4
      exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  have h3 : t - driver d ∈ ball (-x⁻¹) η := by
    rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨h4, h5, -⟩ := hball' _ h3
  set y := t - driver d with hyd
  obtain ⟨h6, h6'⟩ := hball _ h5
  refine ⟨-y⁻¹, h6, (fr_iff he).2 ⟨hs, h6'⟩, ?_⟩
  have h7 : outD d (realPt (-y⁻¹)) = d.inV ((cut d).hydroChart (realPt t)) := by
    show d.inV ((cut d).hydroChart (translate (driver d) (exchange (realPt (-y⁻¹))))) = _
    rw [← N9_4Fin.exch_real h4, exch_exch, N7_3Fin.translate_realPt, hyd, sub_add_cancel]
  rw [h7]; exact h.X.extV.1.2.2.1.mapsTo (exch_up hth)

namespace Lif
variable {F : Sph → ℂ} (hF : Lif d F) (h : Hs d)
include hF h

omit hF h in
theorem eq_im {p : Sph} (h0 : (F p).re = 0) : F p = (F p).im * Complex.I := by
  apply Complex.ext <;> simp [h0]

omit h in
/-- The value of the cover at a point of the line. -/
theorem over_im {p : Sph} (hp : p ∈ closure half) (h0 : (F p).re = 0) : coverIn d.q (up ((F p).im * Complex.I)) = exchange (common d p) := by
  rw [← eq_im h0]; exact hF.ovr p hp

/-- The fresh shores are lifted to the line. -/
theorem fresh_re {p : Sph} (hp : p ∈ fresh d s) : (F p).re = 0 := by
  have hcl := fresh_cl h hp
  refine le_antisymm (hF.re p hcl) (not_lt.1 fun h3 => ?_)
  obtain ⟨v, hv, e⟩ := up_half h3
  have h4 := N50_2Fin.coverIn_mem h.S.q_mem hv
  rw [e, hF.ovr p hcl] at h4
  exact exch_not (com_off h.X h.hc h.R h.S (s := s) hp) h4

omit hF in
/-- **The closed fresh shore as a path** from the switch to infinity. -/
theorem _root_.IGBlueprint.Lib.N63_5Fin.shore_path (hs : foot d s ≠ pole) : ∃ w : ℝ → Sph, Continuous w ∧ w 0 = foot d s ∧ w 1 = pole ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, w t ∈ fresh d s) ∧ (∀ t, w t ∈ closure half) ∧ ∀ p ∈ fresh d s, ∃ t ∈ Ioo (0 : ℝ) 1, w t = p := by
  have he := depths h.R
  have hp := pos_ray he hs
  set x := pos (depth d) s with hx
  have hx0 : x ≠ 0 := fun h => by rw [h, mul_zero] at hp; exact lt_irrefl _ hp
  refine ⟨fun t => exchange (realPt ((1 - t) * -x⁻¹)), ?_, ?_, ?_, fun t ht => ?_, fun t => exch_cl (realPt_mem _), fun p hq => ?_⟩
  · exact N17_2Rev.continuous_exchange.comp (OnePoint.continuous_coe.comp (by fun_prop))
  · have h1 : foot d s = realPt x := ft_eq hs
    show exchange (realPt ((1 - 0) * -x⁻¹)) = _
    rw [sub_zero, one_mul, N9_4Fin.exch_real (neg_ne_zero.2 (inv_ne_zero hx0)), h1, inv_neg, inv_inv, neg_neg]
  · show exchange (realPt ((1 - 1) * -x⁻¹)) = pole
    rw [sub_self, zero_mul]; exact N17_2Ends.exchange_pt_zero
  · have h1 : 0 < 1 - t := by linarith [ht.2]
    show exchange (realPt ((1 - t) * -x⁻¹)) ∈ _
    rw [N9_4Fin.exch_real (mul_ne_zero h1.ne' (neg_ne_zero.2 (inv_ne_zero hx0)))]
    refine (fr_iff he).2 ⟨hs, ?_⟩
    have h2 : -((1 - t) * -x⁻¹)⁻¹ = x * (1 - t)⁻¹ := by field_simp
    rw [h2, ← hx, ← mul_assoc]
    have h3 : 1 < (1 - t)⁻¹ := (one_lt_inv₀ h1).2 (by linarith [ht.1])
    exact lt_mul_of_one_lt_right hp h3
  · obtain ⟨y, rfl, -, hy⟩ := fresh_real h hq
    have hy1 : 0 < s.sign * y := hp.trans hy
    have hy0 : y ≠ 0 := fun h => by rw [h, mul_zero] at hy1; exact lt_irrefl _ hy1
    have h1 : x / y = (s.sign * x) / (s.sign * y) := (mul_div_mul_left _ _ (N7_3Fin.sign_ne s)).symm
    refine ⟨1 - x / y, ⟨?_, ?_⟩, ?_⟩
    · rw [h1, sub_pos, div_lt_one hy1]; exact hy
    · rw [h1]; linarith [div_pos hp hy1]
    · show exchange (realPt ((1 - (1 - x / y)) * -x⁻¹)) = _
      rw [show (1 - (1 - x / y)) * -x⁻¹ = -y⁻¹ by field_simp; ring, N9_4Fin.exch_real (neg_ne_zero.2 (inv_ne_zero hy0)), inv_neg, inv_inv, neg_neg]

/-- The switch is lifted to the line. -/
theorem foot_re (s : Side) : (F (foot d s)).re = 0 := by
  by_cases hs : foot d s = pole
  · rw [hs, hF.inf]; rfl
  obtain ⟨w, w1, w2, w3, w4, w5, w6⟩ := shore_path h hs
  have h1 : ContinuousOn (fun t => (F (w t)).re) (Icc 0 1) := Complex.continuous_re.comp_continuousOn (hF.cont.comp w1.continuousOn fun t _ => w5 t)
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, (F (w t)).re ∈ closure ({0} : Set ℝ) := fun t ht => by
    rw [← closure_Ioo (zero_ne_one' ℝ)] at ht
    have h3 := ((h1 t (closure_Ioo (zero_ne_one' ℝ) ▸ ht)).mono Ioo_subset_Icc_self).mem_closure_image ht
    refine closure_mono ?_ h3
    rintro _ ⟨r, hr, rfl⟩; exact hF.fresh_re h (w4 r hr)
  have h3 := h2 0 ⟨le_rfl, zero_le_one⟩
  rw [closure_singleton, w2] at h3; exact h3

/-- A closed fresh shore is lifted to the interval of the line without points over infinity. -/
theorem path_mem {w : ℝ → Sph} (w1 : Continuous w) (w2 : w 0 = foot d s) (w3 : w 1 = pole) (w4 : ∀ t ∈ Ioo (0 : ℝ) 1, w t ∈ fresh d s)
    (w5 : ∀ t, w t ∈ closure half) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (F (w t)).im ∈ Jax d.q := by
  have hre : ∀ t ∈ Icc (0 : ℝ) 1, (F (w t)).re = 0 := fun t ht => by
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, w2]; exact hF.foot_re h s
    rcases ht.2.eq_or_lt with h1 | h1
    · rw [h1, w3, hF.inf]; rfl
    · exact hF.fresh_re h (w4 t ⟨h0, h1⟩)
  have h1 : ContinuousOn (fun t => (F (w t)).im) (Icc 0 1) := Complex.continuous_im.comp_continuousOn (hF.cont.comp w1.continuousOn fun t _ => w5 t)
  refine path_J h.S.q_mem (isPreconnected_Icc.image _ h1) ⟨1, ⟨zero_le_one, le_rfl⟩, by simp only [w3, hF.inf]; rfl⟩ ?_ ⟨t, ht, rfl⟩
  rintro _ ⟨r, hr, rfl⟩ h2
  rw [hF.over_im (w5 r) (hre r hr)] at h2
  have h3 := congrArg exchange h2
  rw [exch_exch, N17_2Ends.exchange_pole] at h3
  exact com_nz h.X h.R (w5 r) h3

theorem foot_J (s : Side) : (F (foot d s)).im ∈ Jax d.q := by
  by_cases hs : foot d s = pole
  · rw [hs, hF.inf]
    obtain ⟨a1, a2⟩ := argH h.S.q_mem
    exact ⟨by simp only [Complex.zero_im]; linarith, by simp only [Complex.zero_im]; linarith⟩
  obtain ⟨w, w1, w2, w3, w4, w5, w6⟩ := shore_path h hs
  have := hF.path_mem h w1 w2 w3 w4 w5 ⟨le_rfl, zero_le_one⟩
  rwa [w2] at this

/-- **The fresh shore of a side is lifted to the stop interval of this side.** -/
theorem fresh_line {p : Sph} (hp : p ∈ fresh d s) : (F p).im ∈ Jax d.q ∧ (F p).im ∈ s.opp.ray := by
  have hcl := fresh_cl h hp
  obtain ⟨x, e, hs, hx⟩ := fresh_real h hp
  have hpos := pos_ray (depths h.R) hs
  have hJ : (F p).im ∈ Jax d.q := by
    obtain ⟨w, w1, w2, w3, w4, w5, w6⟩ := shore_path h hs
    obtain ⟨t, ht, rfl⟩ := w6 p hp
    exact hF.path_mem h w1 w2 w3 w4 w5 (Ioo_subset_Icc_self ht)
  refine ⟨hJ, ?_⟩
  obtain ⟨y, hy, e1⟩ := h.ray s hp
  have h1 := hF.over_im hcl (hF.fresh_re h hp)
  have hy0 := N56_9Fin.ray_ne hy
  rw [← e1, N9_4Fin.exch_real hy0] at h1
  refine ray_of h.S.q_mem hJ ?_ h1
  have h2 : 0 < s.sign * y := hy
  rw [mem_ray]
  have h3 : s.opp.sign * -y⁻¹ = s.sign * y * (y⁻¹ * y⁻¹) := by
    have : s.opp.sign = - s.sign := by cases s <;> simp [Side.opp, Side.sign]
    rw [this]; field_simp
  rw [h3]; exact mul_pos h2 (mul_self_pos.2 (inv_ne_zero hy0))

/-- The switch is lifted to the stop interval. -/
theorem foot_line (hs : foot d s ≠ pole) : (F (foot d s)).im ∈ s.opp.ray := by
  have hne : (F (foot d s)).im ≠ 0 := fun h0 => hs (hF.inj (foot_cl d s) N17_2Chart.pole_mem (by
    rw [hF.inf]; exact Complex.ext (hF.foot_re h s) h0))
  obtain ⟨w, w1, w2, w3, w4, w5, w6⟩ := shore_path h hs
  have h1 : ContinuousOn (fun t => s.opp.sign * (F (w t)).im) (Icc 0 1) :=
    continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (hF.cont.comp w1.continuousOn fun t _ => w5 t))
  have h2 : s.opp.sign * (F (w 0)).im ∈ closure (Ioi (0 : ℝ)) := by
    have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo (zero_ne_one' ℝ)]; exact ⟨le_rfl, zero_le_one⟩
    have h3 := ((h1 0 ⟨le_rfl, zero_le_one⟩).mono Ioo_subset_Icc_self).mem_closure_image h0
    refine closure_mono ?_ h3
    rintro _ ⟨r, hr, rfl⟩; exact (hF.fresh_line h (w4 r hr)).2
  rw [closure_Ioi, w2] at h2
  exact lt_of_le_of_ne h2 (Ne.symm (mul_ne_zero (N7_3Fin.sign_ne _) hne))

/-- **Each interval of the line between `0` and the switch** contains the lift of a point of the fresh shore in the open lower disk. -/
theorem fresh_val (hs : foot d s ≠ pole) {α β : ℝ} (hab : α < β) (h1 : Ioo α β ⊆ uIcc (F (foot d s)).im 0) :
    ∃ x : ℝ, realPt x ∈ fresh d s ∧ outD d (realPt x) ∈ onSphere (d.V.window d.u) ∧ (F (realPt x)).im ∈ Ioo α β := by
  obtain ⟨w, w1, w2, w3, w4, w5, w6⟩ := shore_path h hs
  have hc : ContinuousOn (fun t => (F (w t)).im) (Icc 0 1) := Complex.continuous_im.comp_continuousOn (hF.cont.comp w1.continuousOn fun t _ => w5 t)
  -- a point of the interval which is not an end
  obtain ⟨m, hm, hm0, hm1⟩ : ∃ m ∈ Ioo α β, m ≠ 0 ∧ m ≠ (F (foot d s)).im := by
    have h2 : ((Ioo α β) \ {0, (F (foot d s)).im}).Nonempty := (Ioo_infinite hab).sdiff (toFinite _) |>.nonempty
    obtain ⟨m, hm, hn⟩ := h2
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
    exact ⟨m, hm, hn.1, hn.2⟩
  have h2 : m ∈ (fun t => (F (w t)).im) '' uIcc 0 1 := by
    refine intermediate_value_uIcc (by rwa [uIcc_of_le zero_le_one]) ?_
    simp only [w2, w3, hF.inf, Complex.zero_im]
    exact h1 hm
  obtain ⟨t, ht, e⟩ := h2
  rw [uIcc_of_le zero_le_one] at ht
  have ht' : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 fun h => hm1 ?_, lt_of_le_of_ne ht.2 fun h => hm0 ?_⟩
    · rw [← e, ← h]; simp only [w2]
    · rw [← e, h]; simp only [w3, hF.inf, Complex.zero_im]
  have hp := w4 t ht'
  obtain ⟨x, ex, -⟩ := fresh_real h hp
  rw [← ex] at hp
  have h3 : ContinuousAt (fun y : ℝ => (F (realPt y)).im) x := by
    refine Complex.continuous_im.continuousAt.comp ?_
    have h4 : ContinuousWithinAt F (closure half) (realPt x) := hF.cont _ (realPt_mem x)
    exact h4.tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto x, Eventually.of_forall realPt_mem⟩)
  have h5 : (F (realPt x)).im ∈ Ioo α β := by rw [ex, show (F (w t)).im = m from e]; exact hm
  obtain ⟨y, y1, y2, y3⟩ := fresh_dense h hp (h3.preimage_mem_nhds (isOpen_Ioo.mem_nhds h5))
  exact ⟨y, y2, y3, y1⟩

end Lif

end IGBlueprint.Lib.N63_5Fin
