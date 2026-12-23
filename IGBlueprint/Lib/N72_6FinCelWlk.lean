import IGBlueprint.Lib.N72_6FinCelTst
import IGBlueprint.Lib.N72_6FinCelDet
import IGBlueprint.Lib.N72_5FinWlk

/-!
# Node 72.6, the cells: the rule of the late walks

`Pic.rule`: the sides of the late bands of 72.5, made with the test `tst p.K`, have the rule `LRule` at all times: the chart `fc` of a walk takes real points to real points, in
the same order (`fc_mono`), and the changes of its data to the marks (`Frm.chg`). No condition on `p.c` is used beyond `Pic`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin.Cel

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin
open IGBlueprint.Lib.N72_2Fin.Fo (ze)

variable {p : ConeProfile} {x : ℝ} {e : ℝ} {l : List ℂ} {M c : ℝ} {n : ℕ} {y t : ℝ}

theorem zt_eq (h1 : ‖zt x y‖ < 1) : ∃ s : ℝ, zt x y = s ∧ |s| < 1 ∧ s ≠ 0 := by
  have h2 := zt_real h1
  have e1 : zt x y = (((zt x y).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h2])
  refine ⟨_, e1, (Complex.abs_re_le_norm _).trans_lt h1, fun h3 => zt_ne (x := x) (y := (y : ℂ)) (by simp) ?_⟩
  rw [e1, h3, Complex.ofReal_zero]

theorem zt_shift (h1 : ‖zt x y‖ < 1) : -(sE (zt x y))⁻¹ = (y : ℂ) + x := by
  have := zt_inv (x := x) (y := (y : ℂ)) (by simp) h1
  linear_combination -this

/-- A real point in the window goes to a real point. -/
theorem fc_real (h : Frm p e l M c n) (h1 : ‖zt x y‖ < 1) : ∃ t : ℝ, fc (el e l n) x (realPt y) = realPt t ∧ -Complex.I / el e l n (zt x y) = t := by
  obtain ⟨s, hs, hs1, hs0⟩ := zt_eq h1
  have h3 : el e l n s = ((el e l n s).im : ℂ) * Complex.I := Complex.ext (by simp [(el_real h hs1).1]) (by simp)
  have h4 : (el e l n s).im ≠ 0 := by
    rcases lt_or_gt_of_ne hs0 with h5 | h5
    · exact (el_neg h hs1 h5).2.ne
    · exact (el_pos h hs1 h5).1.ne'
  have h5 : -Complex.I / el e l n (zt x y) = ((-1 / (el e l n s).im : ℝ) : ℂ) := by
    obtain ⟨w, hw⟩ : ∃ w, (el e l n s).im = w := ⟨_, rfl⟩
    rw [hw] at h3 h4 ⊢
    have h6 : (w : ℂ) ≠ 0 := by exact_mod_cast h4
    have hI := Complex.I_ne_zero
    rw [hs, h3]; push_cast; field_simp
  exact ⟨_, (h.slt.fc_pt x (y := (y : ℂ)) (by simp) h1).trans (congrArg pt h5), h5⟩

theorem real_half (t : ℝ) : realPt t ∉ half := N7_3Fin.realPt_not_half t

/-- Only real points go to real points. -/
theorem real_of_fc (h : Frm p e l M c n) {z : Sph} (hz : z ∈ closure half) (hp : z ≠ pole) (hr : fc (el e l n) x z ∈ range realPt) : z ∈ range realPt := by
  refine (N66_1Fin.front_real hp).1 ⟨hz, fun h1 => ?_⟩
  obtain ⟨t, ht⟩ := hr
  have h2 : fc (el e l n) x z ∈ Lc (el e l n) '' half := by rw [← Slt.fc_img x]; exact mem_image_of_mem _ (interior_subset h1)
  obtain ⟨w, hw, h3⟩ := h2
  exact real_half t (by rw [ht, ← h3]; exact h.slt.mapsO hw)

theorem zt_near (x y : ℝ) : ContinuousAt (fun y : ℝ => zt x y) y := by
  have h1 : Continuous fun y : ℝ => zt x y := zt_cont.comp_continuous Complex.continuous_ofReal fun y => by simp
  exact h1.continuousAt

theorem pos_of_arg {a r : ℝ} (h : ArgOf a (r : ℂ)) (ha : |a| < 1) : 0 < r := by
  obtain ⟨h0, h1⟩ := h
  have h2 := congrArg Complex.re h1
  have h3 : (cis a).re = Real.cos a := by unfold cis; exact Complex.exp_ofReal_mul_I_re a
  rw [Complex.re_ofReal_mul, h3, Complex.ofReal_re] at h2
  rw [h2]
  have hp := Real.pi_gt_three
  exact mul_pos (norm_pos_iff.2 h0) (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 ha).1], by linarith [(abs_lt.1 ha).2]⟩)

/-- **The chart of a walk keeps the order of the real points.** -/
theorem fc_mono (h : Frm p e l M c n) (h1 : ‖zt x y‖ < 1) (hf : fc (el e l n) x (realPt y) = realPt t) :
    ∀ᶠ y' : ℝ in 𝓝 y, y' ≠ y → ∀ t' : ℝ, fc (el e l n) x (realPt y') = realPt t' → 0 < (t' - t) / (y' - y) := by
  obtain ⟨A, hA, hA1, -, hA3⟩ := h.slt.exists_turn
  have hb : zt x y ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h1
  obtain ⟨s, hs, hs1, -⟩ := zt_eq h1
  have h2 : ContinuousAt (fun y' : ℝ => A (zt x y, zt x y')) y :=
    ContinuousAt.comp (f := fun y' : ℝ => (zt x y, zt x y')) (hA.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hb, hb⟩)) (continuousAt_const.prodMk (zt_near x y))
  have h3 : A (zt x y, zt x y) = 0 := by rw [hs]; exact hA3 s hs1
  have h4 : ∀ᶠ y' : ℝ in 𝓝 y, |A (zt x y, zt x y')| < 1 := by
    have := h2.abs
    refine this.eventually (Iio_mem_nhds ?_)
    simp only [h3, abs_zero, zero_lt_one]
  filter_upwards [h4, (zt_near x y).norm.eventually (Iio_mem_nhds h1)] with y' h5 h6 hne t' ht'
  have h6 : ‖zt x y'‖ < 1 := h6
  have e1 : -Complex.I / el e l n (zt x y) = t := by
    obtain ⟨r, k1, k2⟩ := fc_real h h1
    rw [k2]; exact congrArg value (k1.symm.trans hf)
  have e2 : -Complex.I / el e l n (zt x y') = t' := by
    obtain ⟨r, k1, k2⟩ := fc_real h h6
    rw [k2]; exact congrArg value (k1.symm.trans ht')
  have hz : zt x y ≠ zt x y' := fun e3 => hne (by
    have k1 := zt_shift h1
    have k2 := zt_shift h6
    rw [e3, k2] at k1
    exact_mod_cast (add_right_cancel k1))
  have h7 := hA1 _ hb _ (mem_ball_zero_iff.2 h6) (zt_ne (by simp)) (zt_ne (by simp)) hz
  rw [e1, e2, zt_shift h1, zt_shift h6] at h7
  refine pos_of_arg (a := A (zt x y, zt x y')) ?_ h5
  convert h7 using 1
  push_cast; ring

/-- **The changes of the data of a walk lie over the marks.** -/
theorem chg (h : Frm p e l M c n) {d : Candidate} (he : d.e = pole) (h1 : ‖zt d.x y‖ < 1) (hf : fc (el e l n) d.x (realPt y) = realPt t)
    (hy : y ∈ (bs d p.K (vw p e l M c n)).changes) : p.realMark t := by
  obtain ⟨s₀, hs₀, hs1, hs2⟩ := zt_eq h1
  have hee : ∀ r : ℝ, ee r = r / (1 + r ^ 2) := fun r => rfl
  have h0 : y + d.x ≠ 0 := fun h0 => by
    have k1 := zt_shift h1
    rw [hs₀, show sE (s₀ : ℂ) = ((ee s₀ : ℝ) : ℂ) from Complex.ext (by rw [sE_real, Complex.ofReal_re]) (by rw [sE, N72_2Fin.Leg.slM_real, Complex.ofReal_im, Complex.ofReal_im]), show (y : ℂ) + d.x = ((y + d.x : ℝ) : ℂ) by push_cast; rfl, h0, Complex.ofReal_zero, neg_eq_zero, inv_eq_zero] at k1
    have k2 : ee s₀ = 0 := by exact_mod_cast k1
    rw [hee, div_eq_zero_iff] at k2
    exact k2.elim hs2 (by positivity : (1 : ℝ) + s₀ ^ 2 ≠ 0)
  obtain ⟨s, hs, hes, hs0, h2 | ⟨i, h2⟩⟩ := h.real_pt h0 hf
  swap
  · exfalso
    have e1 : s = s₀ := Complex.ofReal_injective (hs.symm.trans hs₀)
    rw [← hes, e1, hee, div_eq_div_iff (by positivity) two_ne_zero] at h2
    have := abs_lt.1 hs1
    cases i <;> simp only [Side.sign] at h2 <;> nlinarith
  obtain ⟨h3, ht⟩ := h2
  obtain ⟨i, a, j, g1, g2, g3, g4, g5, g6⟩ := h.side_pt h3 hs0
  have hleg := N72_2Fin.Fo.tie_legal h.good h.low h.tie
  have hφ : (el e l n s).im ≠ 0 := by
    rcases lt_or_gt_of_ne hs0 with h5 | h5
    · exact (el_neg h h3 h5).2.ne
    · exact (el_pos h h3 h5).1.ne'
  obtain ⟨m1, -⟩ := (N72_2Fin.Fo.frm_good h.good h.low h.tie).marks i _ g2 a g3 g6
  rw [bs_changes he, or_iff_right h0, ← hes, cut_marks (one_lt_rn n) h.sym hleg.1 (abs_lt.1 h3), ← site_mark h g2] at hy
  exact (mark_cover h.good ht g3 g4 hφ).2 (m1.1 hy)

/-! ### The change of the clock -/

/-- The rule goes over along an increasing change of the clock. -/
theorem LRule.pull {s : Side} {A B : ℝ → Sph} {κ : ℝ → ℝ} {o : ℝ} (hκ : Ck κ o) (he : B ∘ κ =ᶠ[𝓝 o] A) (h : LRule p s B (κ o)) : LRule p s A o := by
  have h0 : B (κ o) = A o := he.self_of_nhds
  refine ⟨fun h1 t ht => ?_, fun h1 t ht => ?_⟩
  · obtain ⟨σ, h2, h3⟩ := h.inside (hκ.rn.1 ((rn_congr he).2 h1)) t (h0.trans ht)
    exact ⟨σ, (dir_congr he).1 (hκ.dir.2 h2), h3⟩
  · exact h.ends (hκ.ends.1 ((ends_congr he).2 h1)) t (h0.trans ht)

/-- The rule goes over along an increasing change of the clock, the other way. -/
theorem LRule.push {s : Side} {A B : ℝ → Sph} {κ : ℝ → ℝ} {o : ℝ} (hκ : Ck κ o) (he : B ∘ κ =ᶠ[𝓝 o] A) (h : LRule p s A o) : LRule p s B (κ o) := by
  have h0 : B (κ o) = A o := he.self_of_nhds
  refine ⟨fun h1 t ht => ?_, fun h1 t ht => ?_⟩
  · obtain ⟨σ, h2, h3⟩ := h.inside ((rn_congr he).1 (hκ.rn.2 h1)) t (h0.symm.trans ht)
    exact ⟨σ, hκ.dir.1 ((dir_congr he).2 h2), h3⟩
  · exact h.ends ((ends_congr he).1 (hκ.ends.2 h1)) t (h0.symm.trans ht)

theorem reading_le {K : ℝ} (hK : 4 < K) {b : Steps} {s σ : Side} {y : ℝ} (h : b.reading (dual K) s.θ σ y ≤ -2) :
    σ.sign * (b.value y + s.θ * chi (dual K)) ≤ -lam (dual K) := by
  obtain ⟨-, -, c3⟩ := N47_2Fin.consts hK
  unfold Steps.reading at h
  have h3 : σ.sign * (b.value y + s.θ * chi (dual K)) / lam (dual K) ≤ -1 := by linarith
  rwa [div_le_iff₀ c3, neg_one_mul] at h3

variable {X : DiskPair} {T : ℝ≥0} {a b : ℂ → ℝ} {g : HField} {d : Candidate} {σ : ℝ}

/-- **The sides of the late bands have the rule.** -/
theorem pic_rule (h : Pic p (tst p.K) X T e l M c n a b g d σ) (s : Side) : ∀ r ∈ Ioo (0 : ℝ) 1, LRule p s (upW p e l M c n g d s).run r := by
  intro r hr
  have hF := h.frm
  have hd := h.chd
  have hK : 4 < p.K := hF.good.1
  obtain ⟨q₀, γ, hT, e1, e2⟩ := h.side s
  have hst := h.stay s hT.mem e2
  set v := vw p e l M c n with hv
  set R := lc d p.K v g s with hR
  have h1I : (1 : ℝ) ∈ Icc q₀ 1 := ⟨hT.mem.2.le, le_rfl⟩
  obtain ⟨o, ho, rfl⟩ : ∃ o ∈ Ioo q₀ 1, γ o = r := by
    have := intermediate_value_Ioo hT.mem.2.le hT.cont
    rw [hT.zero, hT.one] at this
    exact this hr
  have hck : Ck γ o := ck_of hT.cont hT.mono ho
  have hsm := hd.smp s
  have h01 : ∀ u ∈ Ioo q₀ 1, u ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨hT.mem.1.trans hu.1.le, hu.2.le⟩
  have hne : ∀ u ∈ Ioo q₀ 1, R.run u ≠ pole := fun u hu e3 => hu.2.ne (hsm (h01 u hu) ⟨zero_le_one, le_rfl⟩ (e3.trans (hd.fin s).symm))
  have hcl : ∀ u ∈ Ioo q₀ 1, R.run u ∈ closure half := fun u hu => hd.sub s ⟨u, h01 u hu, rfl⟩
  have hzt : ∀ u ∈ Ioo q₀ 1, ∀ y : ℝ, R.run u = realPt y → ‖zt d.x y‖ < 1 := fun u hu y hy => by
    have := hst u ⟨hu.1.le, hu.2.le⟩
    rw [hy] at this
    exact this.trans (rn_mem n).2
  have hiff : ∀ u ∈ Ioo q₀ 1, fc (el e l n) d.x (R.run u) ∈ range realPt ↔ R.run u ∈ range realPt := fun u hu => by
    refine ⟨real_of_fc hF (hcl u hu) (hne u hu), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨t, ht, -⟩ := fc_real hF (hzt u hu y hy.symm)
    exact ⟨t, by rw [← hy, ht]⟩
  have hnear : ∀ᶠ u in 𝓝 o, u ∈ Ioo q₀ 1 := Ioo_mem_nhds ho.1 ho.2
  refine LRule.push (A := fun u => fc (el e l n) d.x (R.run u)) hck (by filter_upwards [hnear] with u hu using hT.run u ⟨hu.1.le, hu.2.le⟩) ?_
  have hW : WRule (dual p.K) (bs d p.K v) s R.run o := by
    have k1 := hd.tst s d v s ⟨hF.legal, hd.e⟩ hd.val rfl rfl
    refine k1 hd.av (hd.slt.geo.cont.mono (hd.walk_sub s)) ?_ q₀ hT.mem e2 o ho
    show (lc d p.K v g s).finish ≠ (lc d p.K v g s).start
    rw [hd.fin s, hd.beg s]; exact OnePoint.infty_ne_coe _
  constructor
  · intro h1 t ht
    have h2 : Rn R.run o := by filter_upwards [h1, hnear] with u hu hu' using (hiff u hu').1 hu
    obtain ⟨y, hy⟩ := h2.self_of_nhds
    have ht' : fc (el e l n) d.x (realPt y) = realPt t := by rw [hy]; exact ht
    obtain ⟨σ', h3, h4⟩ := hW.inside h2 y hy.symm
    have hy1 := hzt o ho y hy.symm
    refine ⟨σ', ?_, fun hm => ?_⟩
    · have hre := N59_1Fin.re_cont R hy.symm
      have h5 := (hre.eventually (fc_mono hF hy1 ht')).filter_mono (nhdsWithin_le_nhds (s := Iio o))
      filter_upwards [h5, h3, hnear.filter_mono nhdsWithin_le_nhds] with u h6 h7 h8 t' h9
      obtain ⟨y', hy'⟩ := (hiff u h8).1 ⟨t', h9.symm⟩
      have h10 := h7 y' hy'.symm
      rw [← hy', show (value (realPt y')).re = y' from Complex.ofReal_re y'] at h6
      have h11 : y' ≠ y := fun e3 => by rw [e3, sub_self, mul_zero] at h10; exact lt_irrefl _ h10
      have h12 := h6 h11 t' (by rw [hy']; exact h9)
      have h13 : t' - t = (t' - t) / (y' - y) * (y' - y) := by field_simp [sub_ne_zero.2 h11]
      have h14 : σ'.sign * (t - t') = (t' - t) / (y' - y) * (σ'.sign * (y - y')) := by linear_combination -σ'.sign * h13
      rw [h14]; exact mul_pos h12 h10
    · have hyc : y ∉ (bs d p.K v).changes := fun h6 => hm (chg hF hd.e hy1 ht' h6)
      have h6 := reading_le hK (h4 hyc)
      rwa [((hF.hgt hd.e ht').2 hyc).2] at h6
  · intro h1 t ht
    obtain ⟨y, hy⟩ := (hiff o ho).1 ⟨t, ht.symm⟩
    have ht' : fc (el e l n) d.x (realPt y) = realPt t := by rw [hy]; exact ht
    refine chg hF hd.e (hzt o ho y hy.symm) ht' (hW.ends ⟨?_, fun h2 => h1.2 ?_⟩ y hy.symm)
    · filter_upwards [h1.1, hnear.filter_mono nhdsWithin_le_nhds] with u hu hu' using (hiff u hu').1 hu
    · filter_upwards [h2, hnear.filter_mono nhdsWithin_le_nhds] with u hu hu' using (hiff u hu').2 hu

end IGBlueprint.Lib.N72_6Fin.Cel
