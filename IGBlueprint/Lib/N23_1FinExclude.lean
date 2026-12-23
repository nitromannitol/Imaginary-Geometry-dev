import IGBlueprint.Lib.N23_1FinCore
import IGBlueprint.Lib.N23_1FinFold
import IGBlueprint.Lib.N23_1FinMono

/-! A real access beyond the force cannot be a point of the same lifted
strand, and an access before the force cannot be a point of the next one. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew

/-- The strict one-sided contact rule on one window after `r`: the lifted
window is simple, and its real contacts lie strictly beyond the force. -/
def WindowRule (W X : Angle) (r δ : ℝ≥0) : Prop :=
  InjOn (radialCoverTip (shiftW W r)) (Iic δ) ∧
  ∀ u : ℝ≥0, 0 < u → u ≤ δ → ∀ c : ℝ, radialCoverTip (shiftW W r) u = c →
    (W r+X r < c ∧ c < W r+π) ∨ (W r-π < c ∧ c < W r+X r-2*π)

/-- Every capacity time is interior to such a window from an arbitrarily
close earlier time. -/
def ContactRule (W X : Angle) : Prop :=
  ∀ t₀ : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ r δ : ℝ≥0, (r = 0 ∧ t₀ = 0 ∨ r < t₀) ∧ (t₀ : ℝ)-ε < r ∧ t₀ < r+δ ∧
    WindowRule W X r δ

variable {W X : Angle}

theorem coverStep_self (hA : AllGen W) (r : ℝ≥0) {z : ℂ} (hz : 0 ≤ z.im) : coverStep W r r z = z := by
  by_contra hne
  have hpos : 0 < ‖coverStep W r r z-z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨δ,hδ,h⟩ := coverStep_near hA r (half_pos hpos)
  have h' := h r r le_rfl le_rfl (by rw [sub_self]; exact hδ) z hz
  linarith

theorem tip_mem_traceSet {s r : ℝ≥0} (h : s ≤ r) : radialTip W s ∈ traceSet W r :=
  Or.inr ⟨s,⟨bot_le,h⟩,rfl⟩

/-- An access whose value is a point of the drawn lifted strands is real. -/
theorem im_eq_zero_of_strand (hA : AllGen W) {s r : ℝ≥0} (hsr : s ≤ r) {z : ℂ} (hz : 0 ≤ z.im) {m : ℤ}
    (he : radialCoverInv W r z = radialCoverTip W s+2*π*m) : z.im = 0 := by
  by_contra hne
  have hpos : z ∈ H := lt_of_le_of_ne hz (Ne.symm hne)
  have h := (radialCoverInv_bijOn hA.cont (hA.gen0 r)).mapsTo hpos
  change Complex.exp (Complex.I*radialCoverInv W r z) ∈ radialDomain W r at h
  rw [he,show Complex.I*(radialCoverTip W s+2*π*m) = Complex.I*radialCoverTip W s+(m : ℂ)*(2*π*Complex.I) by ring,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one,radialCoverTip_exp hA.cont (hA.gen0 s)] at h
  exact traceSet_disjoint (hA.gen0 r) (tip_mem_traceSet hsr) h

/-- At its own time a simple strand has the driver as only real access to
its tip. -/
theorem access_tip_unique (hA : AllGen W) {s : ℝ≥0} (hi : InjOn (radialCoverTip W) (Iic s)) {c : ℝ} {m : ℤ}
    (he : radialCoverInv W s c = radialCoverTip W s+2*π*m) : c = W s+2*π*m := by
  have htip : radialCoverInv W s ((W s+2*π*m : ℝ) : ℂ) = radialCoverTip W s+2*π*m := by
    have h := (radialCoverInv_spec hA.cont (hA.gen0 s)).2.2.2.2.2.2 (W s : ℂ) m
    push_cast
    exact h
  have hg : ∀ r ≤ s, diskGenerated W r := fun r _ => hA.gen0 r
  have hc : ContinuousOn (radialTip W) (Icc 0 s) := hA.tip0.continuousOn
  have hlc : ContinuousOn (radialCoverTip W) (Icc 0 s) := (continuous_coverTip hA).continuousOn
  have hli : InjOn (radialCoverTip W) (Icc 0 s) := hi.mono fun x hx => hx.2
  have hd := dist_lt_turn hA.cont hg hc (he.trans htip.symm)
  obtain ⟨hd1,hd2⟩ := abs_lt.1 hd
  have hpi := Real.pi_pos
  rcases lt_trichotomy c (W s+2*π*m) with h | h | h
  · obtain ⟨j,hj⟩ := tip_between hA.cont hg hc hlc hli h (he.trans htip.symm)
    have h1 : (m : ℝ)-1 < j := by by_contra! hn; nlinarith [hj.1]
    have h2 : (j : ℝ) < m := by by_contra! hn; nlinarith [hj.2]
    have h1' : m-1 < j := by exact_mod_cast h1
    have h2' : j < m := by exact_mod_cast h2
    omega
  · exact h
  · obtain ⟨j,hj⟩ := tip_between hA.cont hg hc hlc hli h (htip.trans he.symm)
    have h1 : (m : ℝ) < j := by by_contra! hn; nlinarith [hj.1]
    have h2 : (j : ℝ) < m+1 := by by_contra! hn; nlinarith [hj.2]
    have h1' : m < j := by exact_mod_cast h1
    have h2' : j < m+1 := by exact_mod_cast h2
    omega

section Exclude

variable (hA : AllGen W) {s r : ℝ≥0} (hsr : s ≤ r) (hi : InjOn (radialCoverTip W) (Iic r)) {y : ℝ} {m : ℤ}
  (he : radialCoverInv W r y = radialCoverTip W s+2*π*m)
include hA hsr hi he

omit hsr hi in
theorem back_value {u : ℝ≥0} (hur : u ≤ r) :
    radialCoverInv W u (coverStep W u r y) = radialCoverTip W s+2*π*m := by
  rw [←coverInv_step hA hur (by simp)]
  exact he

omit hsr hi in
theorem back_real {u : ℝ≥0} (hsu : s ≤ u) (hur : u ≤ r) : (coverStep W u r y).im = 0 :=
  im_eq_zero_of_strand hA hsu (coverStep_im hA (by simp)) (back_value hA he hur)

omit hsr hi in
theorem back_coe {u : ℝ≥0} (hsu : s ≤ u) (hur : u ≤ r) :
    coverStep W u r y = ((coverStep W u r y).re : ℂ) :=
  Complex.ext (by simp) (by simpa using back_real hA he hsu hur)

theorem back_start : (coverStep W s r y).re = W s+2*π*m := by
  apply access_tip_unique hA (hi.mono fun x (hx : x ≤ s) => hx.trans hsr)
  rw [←back_coe hA he le_rfl hsr]
  exact back_value hA he hsr

omit hsr hi in
/-- Contacts of the backward image with the lifted driver are visits of the
same point. -/
theorem back_hit {u : ℝ≥0} (hsu : s ≤ u) (hur : u ≤ r) {k : ℤ} (h : (coverStep W u r y).re = W u+2*π*k) :
    radialCoverTip W u+2*π*k = radialCoverTip W s+2*π*m := by
  have h1 := back_value hA he hur
  rw [back_coe hA he hsu hur,h] at h1
  rw [←h1]
  have h2 := (radialCoverInv_spec hA.cont (hA.gen0 u)).2.2.2.2.2.2 (W u : ℂ) k
  push_cast
  exact h2.symm

omit hsr hi in
/-- At such a contact the earlier window reads a real contact. -/
theorem back_contact {u r₁ : ℝ≥0} (hsr₁ : s ≤ r₁) (hru : r₁ ≤ u) (hur : u ≤ r) {k : ℤ}
    (h : (coverStep W u r y).re = W u+2*π*k) :
    radialCoverTip (shiftW W r₁) (u-r₁) = (((coverStep W r₁ r y).re-2*π*k : ℝ) : ℂ) := by
  rw [tip_step r₁ u hru]
  have h1 := coverStep_deck hA (u := r₁) (v := u) (W u : ℂ) k
  have h2 : (W u : ℂ)+2*π*k = coverStep W u r y := by
    rw [back_coe hA he (hsr₁.trans hru) hur,h]
    push_cast
    ring
  rw [h2,←coverStep_comp hA hru hur (by simp),back_coe hA he hsr₁ (hru.trans hur)] at h1
  push_cast
  linear_combination -h1

end Exclude

/-- Accesses strictly between the force and the next lifted tip do not read
points of the strand itself. -/
theorem exclude_right (hA : AllGen W) (hF : ForceEq W X) (hC : ContactRule W X) {s r : ℝ≥0} (hsr : s ≤ r)
    (hi : InjOn (radialCoverTip W) (Iic r)) {y : ℝ} (hy1 : W r+X r < y) (hy2 : y < W r+2*π) :
    radialCoverInv W r y ≠ radialCoverTip W s := by
  intro he0
  have he : radialCoverInv W r y = radialCoverTip W s+2*π*(0 : ℤ) := by simpa using he0
  have hpi := Real.pi_pos
  have hX0 := (hF.mem r).1
  have hself : (coverStep W r r y).re = y := by rw [coverStep_self hA r (by simp),Complex.ofReal_re]
  have hst := back_start hA hsr hi he
  rcases hsr.eq_or_lt with rfl | hlt
  · rw [hself] at hst
    push_cast at hst
    linarith
  have hbd {u : ℝ} (hu : u ∈ Icc (s : ℝ) r) : s ≤ u.toNNReal ∧ u.toNNReal ≤ r :=
    ⟨by rw [←Real.toNNReal_coe (r := s)]; exact Real.toNNReal_le_toNNReal hu.1,Real.toNNReal_le_iff_le_coe.2 hu.2⟩
  have hu0 {u : ℝ} (hu : u ∈ Icc (s : ℝ) r) : 0 ≤ u := s.coe_nonneg.trans hu.1
  have hXc : Continuous fun u : ℝ => X u.toNNReal := hF.cont.comp continuous_real_toNNReal
  have hYc : ContinuousOn (fun u : ℝ => (coverStep W u.toNNReal r y).re-W u.toNNReal) (Icc (s : ℝ) r) :=
    (continuousOn_backre hA r y le_rfl).sub (hA.cont.comp continuous_real_toNNReal).continuousOn
  refine core_false (s := s) (r := r) (NNReal.coe_lt_coe.2 hlt) (X := fun u => X u.toNNReal)
    (Y := fun u => (coverStep W u.toNNReal r y).re-W u.toNNReal) hXc.continuousOn hYc
    (fun u _ => (hF.mem _).1) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Real.toNNReal_coe,hst]
    push_cast
    ring
  · simp only [Real.toNNReal_coe,hself]
    linarith
  · simp only [Real.toNNReal_coe,hself]
    linarith
  · intro u hu h0
    have hb := hbd (Ioc_subset_Icc_self hu)
    have h1 := back_hit hA he hb.1 hb.2 (k := 0) (by push_cast; linarith)
    have h2 := hi hb.2 (hb.1.trans hb.2) (by simpa using h1)
    rw [←h2] at hu
    have h3 : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ (NNReal.coe_nonneg _ |>.trans hu.1.le)
    rw [h3] at hu
    exact lt_irrefl _ hu.1
  · intro u hu v hv h1 h2
    have hbu := hbd hu
    have hbv := hbd hv
    have h1' := back_hit hA he hbu.1 hbu.2 (k := 1) (by push_cast; linarith)
    have h2' := back_hit hA he hbv.1 hbv.2 (k := 1) (by push_cast; linarith)
    have h3 := hi hbu.2 hbv.2 (add_right_cancel (h1'.trans h2'.symm))
    rw [←Real.coe_toNNReal _ (hu0 hu),←Real.coe_toNNReal _ (hu0 hv),h3]
  · intro u hu h2 hprev
    by_contra! hXu
    have huI := Ioo_subset_Icc_self hu
    have hb := hbd huI
    have huc : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal _ (hu0 huI)
    have hlim : ∀ᶠ v in 𝓝[Icc (s : ℝ) r] u, X v.toNNReal < (coverStep W v.toNNReal r y).re-W v.toNNReal := by
      apply (hXc.continuousOn u huI).eventually_lt (hYc u huI)
      change X u.toNNReal < _
      linarith
    obtain ⟨ε,hε,hε2⟩ := Metric.mem_nhdsWithin_iff.1 hlim
    obtain ⟨r₁,δ,hr₁,hr₁ε,hr₁δ,hrule⟩ := hC u.toNNReal (min ε (u-s)) (lt_min hε (by linarith [hu.1]))
    rw [huc] at hr₁ε
    have hr₁u : r₁ < u.toNNReal := by
      rcases hr₁ with h | h
      · have : u = 0 := by rw [←huc,h.2]; rfl
        linarith [hu.1,s.coe_nonneg]
      · exact h
    have hr₁u' : (r₁ : ℝ) < u := by rw [←huc]; exact NNReal.coe_lt_coe.2 hr₁u
    have hsr₁ : (s : ℝ) < r₁ := by linarith [min_le_right ε (u-s)]
    have hct := back_contact hA he (NNReal.coe_le_coe.1 hsr₁.le) hr₁u.le hb.2 (k := 1) (by push_cast; linarith)
    have hd := hrule.2 (u.toNNReal-r₁) (tsub_pos_of_lt hr₁u) (tsub_le_iff_left.2 hr₁δ.le) _ hct
    have hnear : X r₁ < (coverStep W r₁ r y).re-W r₁ := by
      have h := hε2 ⟨Metric.mem_ball.2 (show dist (r₁ : ℝ) u < ε by
        rw [Real.dist_eq,abs_sub_comm,abs_of_pos (by linarith)]
        linarith [min_le_left ε (u-s)]),hsr₁.le,hr₁u'.le.trans hu.2.le⟩
      change X (r₁ : ℝ).toNNReal < _ at h
      rwa [Real.toNNReal_coe] at h
    have hlow := (hprev r₁ ⟨hsr₁,hr₁u'⟩).2
    rw [Real.toNNReal_coe] at hlow
    push_cast at hd
    rcases hd with h | h
    · linarith [h.1,(hF.mem r₁).1]
    · linarith [h.2]
  · intro a ha b hb hab hin
    exact gap_mono_right hA hF r y (hu0 ha) hab hb.2 (fun u hu => by
      have h := hbd (show u ∈ Icc (s : ℝ) r from ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩)
      exact back_real hA he h.1 h.2) hin

/-- Accesses strictly between a lifted tip and the force do not read points
of the next strand. -/
theorem exclude_left (hA : AllGen W) (hF : ForceEq W X) (hC : ContactRule W X) {s r : ℝ≥0} (hsr : s ≤ r)
    (hi : InjOn (radialCoverTip W) (Iic r)) {y : ℝ} (hy1 : W r < y) (hy2 : y < W r+X r) :
    radialCoverInv W r y ≠ radialCoverTip W s+2*π := by
  intro he0
  have he : radialCoverInv W r y = radialCoverTip W s+2*π*(1 : ℤ) := by simpa using he0
  have hpi := Real.pi_pos
  have hX0 := (hF.mem r).2
  have hself : (coverStep W r r y).re = y := by rw [coverStep_self hA r (by simp),Complex.ofReal_re]
  have hst := back_start hA hsr hi he
  rcases hsr.eq_or_lt with rfl | hlt
  · rw [hself] at hst
    push_cast at hst
    linarith
  have hbd {u : ℝ} (hu : u ∈ Icc (s : ℝ) r) : s ≤ u.toNNReal ∧ u.toNNReal ≤ r :=
    ⟨by rw [←Real.toNNReal_coe (r := s)]; exact Real.toNNReal_le_toNNReal hu.1,Real.toNNReal_le_iff_le_coe.2 hu.2⟩
  have hu0 {u : ℝ} (hu : u ∈ Icc (s : ℝ) r) : 0 ≤ u := s.coe_nonneg.trans hu.1
  have hXc : Continuous fun u : ℝ => 2*π-X u.toNNReal := continuous_const.sub (hF.cont.comp continuous_real_toNNReal)
  have hYc : ContinuousOn (fun u : ℝ => 2*π-((coverStep W u.toNNReal r y).re-W u.toNNReal)) (Icc (s : ℝ) r) :=
    continuousOn_const.sub ((continuousOn_backre hA r y le_rfl).sub (hA.cont.comp continuous_real_toNNReal).continuousOn)
  refine core_false (s := s) (r := r) (NNReal.coe_lt_coe.2 hlt) (X := fun u => 2*π-X u.toNNReal)
    (Y := fun u => 2*π-((coverStep W u.toNNReal r y).re-W u.toNNReal)) hXc.continuousOn hYc
    (fun u _ => by linarith [(hF.mem u.toNNReal).2]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Real.toNNReal_coe,hst]
    push_cast
    ring
  · simp only [Real.toNNReal_coe,hself]
    linarith
  · simp only [Real.toNNReal_coe,hself]
    linarith
  · intro u hu h0
    have hb := hbd (Ioc_subset_Icc_self hu)
    have h1 := back_hit hA he hb.1 hb.2 (k := 1) (by push_cast; linarith)
    have h2 := hi hb.2 (hb.1.trans hb.2) (add_right_cancel h1)
    rw [←h2] at hu
    have h3 : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ (NNReal.coe_nonneg _ |>.trans hu.1.le)
    rw [h3] at hu
    exact lt_irrefl _ hu.1
  · intro u hu v hv h1 h2
    have hbu := hbd hu
    have hbv := hbd hv
    have h1' := back_hit hA he hbu.1 hbu.2 (k := 0) (by push_cast; linarith)
    have h2' := back_hit hA he hbv.1 hbv.2 (k := 0) (by push_cast; linarith)
    have h3 := hi hbu.2 hbv.2 (add_right_cancel (h1'.trans h2'.symm))
    rw [←Real.coe_toNNReal _ (hu0 hu),←Real.coe_toNNReal _ (hu0 hv),h3]
  · intro u hu h2 hprev
    by_contra! hXu
    have huI := Ioo_subset_Icc_self hu
    have hb := hbd huI
    have huc : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal _ (hu0 huI)
    have hlim : ∀ᶠ v in 𝓝[Icc (s : ℝ) r] u,
        2*π-X v.toNNReal < 2*π-((coverStep W v.toNNReal r y).re-W v.toNNReal) := by
      apply (hXc.continuousOn u huI).eventually_lt (hYc u huI)
      change 2*π-X u.toNNReal < _
      linarith
    obtain ⟨ε,hε,hε2⟩ := Metric.mem_nhdsWithin_iff.1 hlim
    obtain ⟨r₁,δ,hr₁,hr₁ε,hr₁δ,hrule⟩ := hC u.toNNReal (min ε (u-s)) (lt_min hε (by linarith [hu.1]))
    rw [huc] at hr₁ε
    have hr₁u : r₁ < u.toNNReal := by
      rcases hr₁ with h | h
      · have : u = 0 := by rw [←huc,h.2]; rfl
        linarith [hu.1,s.coe_nonneg]
      · exact h
    have hr₁u' : (r₁ : ℝ) < u := by rw [←huc]; exact NNReal.coe_lt_coe.2 hr₁u
    have hsr₁ : (s : ℝ) < r₁ := by linarith [min_le_right ε (u-s)]
    have hct := back_contact hA he (NNReal.coe_le_coe.1 hsr₁.le) hr₁u.le hb.2 (k := 0) (by push_cast; linarith)
    have hd := hrule.2 (u.toNNReal-r₁) (tsub_pos_of_lt hr₁u) (tsub_le_iff_left.2 hr₁δ.le) _ hct
    have hnear : (coverStep W r₁ r y).re-W r₁ < X r₁ := by
      have h := hε2 ⟨Metric.mem_ball.2 (show dist (r₁ : ℝ) u < ε by
        rw [Real.dist_eq,abs_sub_comm,abs_of_pos (by linarith)]
        linarith [min_le_left ε (u-s)]),hsr₁.le,hr₁u'.le.trans hu.2.le⟩
      change 2*π-X (r₁ : ℝ).toNNReal < _ at h
      rw [Real.toNNReal_coe] at h
      linarith
    have hlow := (hprev r₁ ⟨hsr₁,hr₁u'⟩).2
    rw [Real.toNNReal_coe] at hlow
    push_cast at hd
    rcases hd with h | h
    · linarith [h.1]
    · linarith [h.2,(hF.mem r₁).2]
  · intro a ha b hb hab hin
    have h := gap_mono_left hA hF r y (hu0 ha) hab hb.2 (fun u hu => by
      have h := hbd (show u ∈ Icc (s : ℝ) r from ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩)
      exact back_real hA he h.1 h.2) (fun u hu => ⟨by linarith [(hin u hu).2],by linarith [(hin u hu).1]⟩)
    linarith

end IGBlueprint.Lib.N23_1Fin
