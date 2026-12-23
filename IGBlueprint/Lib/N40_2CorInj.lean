import IGBlueprint.Lib.N23_1FinInject

/-!
# Node 40.2, corrected form: simplicity under a split contact rule

The argument of node 23.1 (`N23_1FinExclude`, `N23_1FinInject`) with windows which may end at the time
in question or start there. This form passes through the angle changes of a held ray.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N40_2Cor
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin

variable {W X : Angle}

/-- Contact windows from arbitrarily close earlier times up to the given time. -/
def PastRule (W X : Angle) : Prop :=
  ∀ t₀ : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ r δ : ℝ≥0, (r = 0 ∧ t₀ = 0 ∨ r < t₀) ∧ (t₀ : ℝ)-ε < r ∧ t₀ ≤ r+δ ∧
    WindowRule W X r δ

/-- Contact windows which pass the given time. -/
def NextRule (W X : Angle) : Prop :=
  ∀ t₀ : ℝ≥0, ∃ r δ : ℝ≥0, r ≤ t₀ ∧ t₀ < r+δ ∧ WindowRule W X r δ

theorem past_of_contact (h : ContactRule W X) : PastRule W X := fun t ε hε => by
  obtain ⟨r, δ, h1, h2, h3, h4⟩ := h t ε hε
  exact ⟨r, δ, h1, h2, h3.le, h4⟩

theorem next_of_contact (h : ContactRule W X) : NextRule W X := fun t => by
  obtain ⟨r, δ, h1, h2, h3, h4⟩ := h t 1 one_pos
  refine ⟨r, δ, ?_, h3, h4⟩
  rcases h1 with h1 | h1
  · rw [h1.1, h1.2]
  · exact h1.le

/-- Accesses strictly between the force and the next lifted tip do not read
points of the strand itself. -/
theorem exclude_right' (hA : AllGen W) (hF : ForceEq W X) (hC : PastRule W X) {s r : ℝ≥0} (hsr : s ≤ r)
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
    have hd := hrule.2 (u.toNNReal-r₁) (tsub_pos_of_lt hr₁u) (tsub_le_iff_left.2 hr₁δ) _ hct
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
theorem exclude_left' (hA : AllGen W) (hF : ForceEq W X) (hC : PastRule W X) {s r : ℝ≥0} (hsr : s ≤ r)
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
    have hd := hrule.2 (u.toNNReal-r₁) (tsub_pos_of_lt hr₁u) (tsub_le_iff_left.2 hr₁δ) _ hct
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

/-- One contact window extends simplicity of the lifted strand. -/
theorem injOn_extend' (hA : AllGen W) (hF : ForceEq W X) (hC : PastRule W X) {r δ : ℝ≥0}
    (hi : InjOn (radialCoverTip W) (Iic r)) (hR : WindowRule W X r δ) :
    InjOn (radialCoverTip W) (Iic (r+δ)) := by
  have hpi := Real.pi_pos
  have hX := hF.mem r
  have key (a b : ℝ≥0) (hab : a < b) (hb : b ≤ r+δ) : radialCoverTip W a ≠ radialCoverTip W b := by
    intro he
    rcases le_or_gt b r with hbr | hrb
    · exact hab.ne (hi (hab.le.trans hbr) hbr he)
    have hub : 0 < b-r := tsub_pos_of_lt hrb
    have hubδ : b-r ≤ δ := tsub_le_iff_left.2 hb
    have hbs := coverTip_step hA hrb.le
    have himb := radialCoverTip_im_nonneg' hA r (b-r)
    rcases le_or_gt a r with har | hra
    · have h0 : radialCoverInv W r (radialCoverTip (shiftW W r) (b-r)) = radialCoverTip W a+2*π*(0 : ℤ) := by
        rw [←hbs,he]
        simp
      have hre := im_eq_zero_of_strand hA har himb h0
      have hc : radialCoverTip (shiftW W r) (b-r) = ((radialCoverTip (shiftW W r) (b-r)).re : ℂ) :=
        Complex.ext (by simp) (by simpa using hre)
      have hrule := hR.2 _ hub hubδ _ hc
      rw [hc] at h0
      rcases hrule with h | h
      · exact exclude_right' hA hF hC har hi h.1 (by linarith [h.2]) (by simpa using h0)
      · refine exclude_left' hA hF hC har hi (y := (radialCoverTip (shiftW W r) (b-r)).re+2*π)
          (by linarith [h.1]) (by linarith [h.2]) ?_
        have hd := (radialCoverInv_spec hA.cont (hA.gen0 r)).2.2.2.2.2.2
          ((radialCoverTip (shiftW W r) (b-r)).re : ℂ) 1
        rw [h0] at hd
        push_cast at hd ⊢
        simpa using hd
    · have hrb' : r ≤ b := hrb.le
      have has := coverTip_step hA hra.le
      have hima := radialCoverTip_im_nonneg' hA r (a-r)
      have huaδ : a-r ≤ δ := tsub_le_iff_left.2 (hab.le.trans hb)
      have hne : radialCoverTip (shiftW W r) (a-r) ≠ radialCoverTip (shiftW W r) (b-r) := by
        intro h
        have h1 := hR.1 huaδ hubδ h
        have h2 : a = b := by
          rw [←tsub_add_cancel_of_le hra.le,h1,tsub_add_cancel_of_le hrb']
        exact hab.ne h2
      have hval : radialCoverInv W r (radialCoverTip (shiftW W r) (a-r)) =
          radialCoverInv W r (radialCoverTip (shiftW W r) (b-r)) := by rw [←has,←hbs,he]
      have hmaps := (radialCoverInv_bijOn hA.cont (hA.gen0 r)).mapsTo
      have hbdry (c : ℝ) : radialCoverInv W r c ∈ liftSet W r := real_mem_liftSet hA.cont (hA.gen0 r)
        hA.tip0.continuousOn c
      have hint (z : ℂ) (hz : 0 < z.im) (c : ℝ) : radialCoverInv W r z ≠ radialCoverInv W r c := by
        intro h
        have h1 : Complex.exp (Complex.I*radialCoverInv W r z) ∈ radialDomain W r := hmaps hz
        exact traceSet_disjoint (hA.gen0 r) (h ▸ hbdry c) h1
      have hcoe (z : ℂ) (hz : 0 = z.im) : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hz.symm)
      rcases hima.lt_or_eq with ha0 | ha0
      · rcases himb.lt_or_eq with hb0 | hb0
        · exact hne ((radialCoverInv_bijOn hA.cont (hA.gen0 r)).injOn ha0 hb0 hval)
        · rw [hcoe _ hb0] at hval
          exact hint _ ha0 _ hval
      · rcases himb.lt_or_eq with hb0 | hb0
        · rw [hcoe _ ha0] at hval
          exact hint _ hb0 _ hval.symm
        · have hca := hcoe _ ha0
          have hcb := hcoe _ hb0
          have hra' := hR.2 _ (tsub_pos_of_lt hra) huaδ _ hca
          have hrb'' := hR.2 _ hub hubδ _ hcb
          generalize (radialCoverTip (shiftW W r) (a-r)).re = ca at *
          generalize (radialCoverTip (shiftW W r) (b-r)).re = cb at *
          rw [hca,hcb] at hval hne
          have hne' : ca ≠ cb := fun h => hne (by rw [h])
          have hg : ∀ s ≤ r, diskGenerated W s := fun s _ => hA.gen0 s
          have hc : ContinuousOn (radialTip W) (Icc 0 r) := hA.tip0.continuousOn
          have hlc : ContinuousOn (radialCoverTip W) (Icc 0 r) := (continuous_coverTip hA).continuousOn
          have hli : InjOn (radialCoverTip W) (Icc 0 r) := hi.mono fun x hx => hx.2
          have hbt : ∃ j : ℤ, W r+2*π*j ∈ Ioo (min ca cb) (max ca cb) := by
            rcases hne'.lt_or_gt with h | h
            · rw [min_eq_left h.le,max_eq_right h.le]
              exact tip_between hA.cont hg hc hlc hli h hval
            · rw [min_eq_right h.le,max_eq_left h.le]
              exact tip_between hA.cont hg hc hlc hli h hval.symm
          obtain ⟨j,hj1,hj2⟩ := hbt
          rcases hra' with h1 | h1 <;> rcases hrb'' with h2 | h2
          · have h3 : W r < min ca cb := lt_min (by linarith [h1.1,hX.1]) (by linarith [h2.1,hX.1])
            have h4 : max ca cb < W r+π := max_lt h1.2 h2.2
            have h5 : (0 : ℝ) < j := by by_contra! hn; nlinarith
            have h6 : (j : ℝ) < 1 := by by_contra! hn; nlinarith
            have h5' : 0 < j := by exact_mod_cast h5
            have h6' : j < 1 := by exact_mod_cast h6
            omega
          · linarith [h1.1,h1.2,h2.1,h2.2]
          · linarith [h1.1,h1.2,h2.1,h2.2]
          · have h3 : W r-π < min ca cb := lt_min h1.1 h2.1
            have h4 : max ca cb < W r := max_lt (by linarith [h1.2,hX.2]) (by linarith [h2.2,hX.2])
            have h5 : (-1 : ℝ) < j := by by_contra! hn; nlinarith
            have h6 : (j : ℝ) < 0 := by by_contra! hn; nlinarith
            have h5' : -1 < j := by exact_mod_cast h5
            have h6' : j < 0 := by exact_mod_cast h6
            omega
  intro a ha b hb he
  rcases lt_trichotomy a b with h | h | h
  · exact (key a b h hb he).elim
  · exact h
  · exact (key b a h ha he.symm).elim

/-- **The lifted radial tip never returns**, under the split rule. -/
theorem coverTip_injective' (hA : AllGen W) (hF : ForceEq W X) (hC : PastRule W X) (hN : NextRule W X) :
    Function.Injective (radialCoverTip W) := by
  have hall (T : ℝ≥0) : InjOn (radialCoverTip W) (Iic T) := by
    let S : Set ℝ≥0 := {t | t ≤ T ∧ InjOn (radialCoverTip W) (Iic t)}
    have h0 : (0 : ℝ≥0) ∈ S := ⟨bot_le,fun a ha b hb _ => by
      rw [show a = 0 from le_antisymm ha bot_le,show b = 0 from le_antisymm hb bot_le]⟩
    have hbdd : BddAbove S := ⟨T,fun t ht => ht.1⟩
    obtain ⟨r,δ,hr,-,hrδ,hR⟩ := hC (sSup S) 1 one_pos
    have hri : InjOn (radialCoverTip W) (Iic r) := by
      rcases hr with h | h
      · rw [h.1]
        exact h0.2
      · obtain ⟨t,ht,hrt⟩ := exists_lt_of_lt_csSup ⟨0,h0⟩ h
        exact ht.2.mono (Iic_subset_Iic.2 hrt.le)
    have hsup : InjOn (radialCoverTip W) (Iic (sSup S)) :=
      (injOn_extend' hA hF hC hri hR).mono (Iic_subset_Iic.2 hrδ)
    obtain ⟨p,η,hp,hpη,hP⟩ := hN (sSup S)
    have hext := injOn_extend' hA hF hC (hsup.mono (Iic_subset_Iic.2 hp)) hP
    by_contra hn
    have hlt : p+η < T := by
      by_contra! h
      exact hn (hext.mono (Iic_subset_Iic.2 h))
    exact absurd (le_csSup hbdd (show p+η ∈ S from ⟨hlt.le,hext⟩)) (not_le_of_gt hpη)
  intro a b he
  exact hall (max a b) (le_max_left a b) (le_max_right a b) he

end IGBlueprint.Lib.N40_2Cor
