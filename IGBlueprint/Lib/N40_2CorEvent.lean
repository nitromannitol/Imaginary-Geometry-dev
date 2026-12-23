import IGBlueprint.Lib.N40_2CorShort
import IGBlueprint.Lib.N40_2CorGen
import IGBlueprint.Lib.N28_1FinSide
import IGBlueprint.Lib.N28_1FinGood

/-!
# Node 40.2, corrected form: the short window rule as a measurable event

`WinEvent j c` says on rational times that every short window with small oscillation after the start
satisfies the window rule, with source gap `V j 0 + c - W 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Cor
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N28_1Fin

/-- Small oscillation, on rational times. -/
def Calm (d : ℚ) : Set Radial :=
  {r | ∀ u : ℚ, (u : ℝ) ∈ Icc (0 : ℝ) d → |r.W (u : ℝ).toNNReal - r.W 0| ≤ 1/128}

/-- Simplicity of the lifted tip on the window, on rational times. -/
def SepEvent (d : ℚ) : Set Radial :=
  {r | ∀ b e : ℚ, 0 < b → b < e → e < d → ∃ n : ℕ, ∀ s t : ℚ,
    (s : ℝ) ∈ Icc (0 : ℝ) b → (t : ℝ) ∈ Icc (e : ℝ) d →
    1/((n : ℝ)+1) ≤ ‖liftM (s : ℝ).toNNReal r.W - liftM (t : ℝ).toNNReal r.W‖}

/-- Contacts on the window lie strictly beyond the source, on rational times. -/
def MargEvent (j : ℕ) (c : ℝ) (d : ℚ) : Set Radial :=
  {r | ∀ b : ℚ, 0 < b → b < d → ∃ n : ℕ, ∀ t : ℚ, (t : ℝ) ∈ Icc (b : ℝ) d →
    1/((n : ℝ)+1) ≤ marginC (r.V j 0 + c - r.W 0) (liftZ (t : ℝ).toNNReal r.W)}

def WinEvent (j : ℕ) (c : ℝ) : Set Radial :=
  {r | ∀ d : ℚ, 0 < d → (d : ℝ) < 1/65536 → r ∈ Calm d → r ∈ SepEvent d ∩ MargEvent j c d}

theorem measurableSet_winEvent (j : ℕ) (c : ℝ) : MeasurableSet (WinEvent j c) := by
  have hz (t : ℝ≥0) : Measurable fun r : Radial => liftZ t r.W := (measurable_liftZ _).comp N20_1R.measurable_W
  have hm (t : ℝ≥0) : Measurable fun r : Radial => liftM t r.W := (measurable_liftM _).comp N20_1R.measurable_W
  have hx : Measurable fun r : Radial => r.V j 0 + c - r.W 0 :=
    ((measurable_force j 0).add_const c).sub (measurable_driver 0)
  have h1 (d : ℚ) : MeasurableSet (Calm d) := by
    have : Calm d = ⋂ u : ℚ, ⋂ (_ : (u : ℝ) ∈ Icc (0 : ℝ) d),
        {r : Radial | |r.W (u : ℝ).toNNReal - r.W 0| ≤ 1/128} := by
      ext r; simp only [Calm, mem_ofPred_eq, mem_iInter]
    rw [this]
    exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
      measurableSet_le (((measurable_driver _).sub (measurable_driver _)).abs) measurable_const
  have h2 (d : ℚ) : MeasurableSet (SepEvent d) := by
    have : SepEvent d = ⋂ b : ℚ, ⋂ e : ℚ, ⋂ (_ : 0 < b), ⋂ (_ : b < e), ⋂ (_ : e < d), ⋃ n : ℕ,
        ⋂ s : ℚ, ⋂ t : ℚ, ⋂ (_ : (s : ℝ) ∈ Icc (0 : ℝ) b), ⋂ (_ : (t : ℝ) ∈ Icc (e : ℝ) d),
          {r : Radial | 1/((n : ℝ)+1) ≤ ‖liftM (s : ℝ).toNNReal r.W - liftM (t : ℝ).toNNReal r.W‖} := by
      ext r; simp only [SepEvent, mem_ofPred_eq, mem_iInter, mem_iUnion]
    rw [this]
    refine MeasurableSet.iInter fun b => MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun n =>
      MeasurableSet.iInter fun s => MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le measurable_const ((hm _).sub (hm _)).norm
  have h3 (d : ℚ) : MeasurableSet (MargEvent j c d) := by
    have : MargEvent j c d = ⋂ b : ℚ, ⋂ (_ : 0 < b), ⋂ (_ : b < d), ⋃ n : ℕ,
        ⋂ t : ℚ, ⋂ (_ : (t : ℝ) ∈ Icc (b : ℝ) d),
          {r : Radial | 1/((n : ℝ)+1) ≤ marginC (r.V j 0 + c - r.W 0) (liftZ (t : ℝ).toNNReal r.W)} := by
      ext r; simp only [MargEvent, mem_ofPred_eq, mem_iInter, mem_iUnion]
    rw [this]
    refine MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iUnion fun n => MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => ?_
    refine measurableSet_le measurable_const ?_
    exact (Complex.measurable_im.comp (hz _)).abs.max (((Complex.measurable_re.comp (hz _)).sub hx).max
      ((hx.sub_const _).sub (Complex.measurable_re.comp (hz _))))
  have he : WinEvent j c = ⋂ d : ℚ, ⋂ (_ : 0 < d), ⋂ (_ : (d : ℝ) < 1/65536),
      ((Calm d)ᶜ ∪ (SepEvent d ∩ MargEvent j c d)) := by
    ext r
    simp only [WinEvent, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [he]
  exact MeasurableSet.iInter fun d => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (h1 d).compl.union ((h2 d).inter (h3 d))

variable {r : Radial} {j : ℕ} {c : ℝ} {X : Angle}

theorem liftM_tip (hA : AllGen r.W) (t : ℝ≥0) :
    liftM t r.W = Complex.I * radialCoverTip r.W t - Complex.I * radialCoverTip r.W 0 :=
  liftM_eq (L := fun t => Complex.I * radialCoverTip r.W t) hA.cont hA.gen0
    (continuous_const.mul (continuous_coverTip hA)) (fun t => radialCoverTip_exp hA.cont (hA.gen0 t)) t

theorem liftM_dist (hA : AllGen r.W) (s t : ℝ≥0) :
    ‖liftM s r.W - liftM t r.W‖ = ‖radialCoverTip r.W s - radialCoverTip r.W t‖ := by
  rw [liftM_tip hA, liftM_tip hA, sub_sub_sub_cancel_right, ← mul_sub, norm_mul, Complex.norm_I, one_mul]

theorem calm_all (hA : AllGen r.W) {d : ℚ} (hd : 0 < d) (h : r ∈ Calm d) :
    ∀ u ≤ (d : ℝ).toNNReal, |r.W u - r.W 0| ≤ 1/128 := by
  intro u hu
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hub : (u : ℝ) ≤ d := by rw [← Real.coe_toNNReal _ hd'.le]; exact NNReal.coe_le_coe.2 hu
  have hf : Continuous fun x : ℝ => -|r.W x.toNNReal - r.W 0| :=
    ((hA.cont.comp continuous_real_toNNReal).sub continuous_const).abs.neg
  have := abs_window_ge (a := 0) (b := d) hf (by simpa using hd') (m := -(1/128))
    (fun t ht => neg_le_neg (h t (by simpa using ht))) (t := u) ⟨by simp, hub⟩
  simpa only [neg_le_neg_iff, Real.toNNReal_coe] using this

/-- The rule on all short windows gives the event. -/
theorem mem_winEvent (hA : AllGen r.W) (hX : X 0 = r.V j 0 + c - r.W 0)
    (h : ∀ δ : ℝ≥0, (δ : ℝ) < 1/65536 → (∀ u ≤ δ, |r.W u - r.W 0| ≤ 1/128) → WindowRule r.W X 0 δ) :
    r ∈ WinEvent j c := by
  intro d hd hdl hc
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdc : ((d : ℝ).toNNReal : ℝ) = d := Real.coe_toNNReal _ hd'.le
  obtain ⟨h1, h2⟩ := h _ (by rw [hdc]; exact hdl) (calm_all hA hd hc)
  rw [N23_1Fin.shiftW_zero] at h1 h2
  refine ⟨?_, ?_⟩
  · intro b e hb hbe hed
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hbe' : (b : ℝ) < e := by exact_mod_cast hbe
    have hed' : (e : ℝ) < d := by exact_mod_cast hed
    let F : ℝ × ℝ → ℝ := fun x => ‖radialCoverTip r.W x.1.toNNReal - radialCoverTip r.W x.2.toNNReal‖
    have hL := continuous_coverTip hA
    have hF : Continuous F := ((hL.comp (continuous_real_toNNReal.comp continuous_fst)).sub
      (hL.comp (continuous_real_toNNReal.comp continuous_snd))).norm
    obtain ⟨x, hx, hmin⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) b ×ˢ Icc (e : ℝ) d)).exists_isMinOn
      ⟨(0, (e : ℝ)), ⟨⟨le_rfl, hb'.le⟩, ⟨le_rfl, hed'.le⟩⟩⟩ hF.continuousOn
    have hpos : 0 < F x := by
      apply norm_pos_iff.2
      rw [sub_ne_zero]
      intro he
      have h3 := congrArg NNReal.toReal (h1 (Real.toNNReal_le_toNNReal (by linarith [hx.1.2]))
        (Real.toNNReal_le_toNNReal hx.2.2) he)
      rw [Real.coe_toNNReal _ hx.1.1, Real.coe_toNNReal _ (by linarith [hx.2.1])] at h3
      linarith [hx.1.2, hx.2.1]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    refine ⟨n, fun s t hs ht => ?_⟩
    rw [liftM_dist hA]
    exact hn.le.trans (hmin (show ((s : ℝ), (t : ℝ)) ∈ Icc (0 : ℝ) b ×ˢ Icc (e : ℝ) d from ⟨hs, ht⟩))
  · intro b hb hbd
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hbd' : (b : ℝ) < d := by exact_mod_cast hbd
    rw [← hX]
    let G : ℝ → ℝ := fun t => marginC (X 0) (radialCoverTip r.W t.toNNReal - r.W 0)
    have hG : Continuous G := (continuous_marginC _).comp
      (((continuous_coverTip hA).comp continuous_real_toNNReal).sub continuous_const)
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hbd'.le) hG.continuousOn
    have hpos : 0 < G m := by
      by_contra! hle
      have h3 : |(radialCoverTip r.W m.toNNReal - r.W 0).im| ≤ 0 := (le_max_left _ _).trans hle
      have h4 := ((le_max_left _ _).trans
        (le_max_right |(radialCoverTip r.W m.toNNReal - r.W 0).im| _)).trans hle
      have h5 := ((le_max_right _ _).trans
        (le_max_right |(radialCoverTip r.W m.toNNReal - r.W 0).im| _)).trans hle
      have him : (radialCoverTip r.W m.toNNReal).im = 0 := by
        have := abs_nonpos_iff.1 h3
        simpa using this
      have h6 := h2 m.toNNReal (Real.toNNReal_pos.2 (hb'.trans_le hm.1)) (Real.toNNReal_le_toNNReal hm.2)
        (radialCoverTip r.W m.toNNReal).re (Complex.ext (by simp) (by simpa using him))
      simp only [Complex.sub_re, Complex.ofReal_re] at h4 h5
      rcases h6 with h6 | h6
      · linarith [h6.1]
      · linarith [h6.2]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    refine ⟨n, fun t ht => ?_⟩
    rw [liftZ_eq hA]
    exact hn.le.trans (hmin ht)

/-- The event gives the rule on rational windows. -/
theorem rule_of_mem (hA : AllGen r.W) (hX : X 0 = r.V j 0 + c - r.W 0) (h : r ∈ WinEvent j c)
    {d : ℚ} (hd : 0 < d) (hdl : (d : ℝ) < 1/65536) (hosc : ∀ u ≤ (d : ℝ).toNNReal, |r.W u - r.W 0| ≤ 1/128) :
    WindowRule r.W X 0 (d : ℝ).toNNReal := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdc : ((d : ℝ).toNNReal : ℝ) = d := Real.coe_toNNReal _ hd'.le
  have hle {u : ℝ≥0} (hu : u ≤ (d : ℝ).toNNReal) : (u : ℝ) ≤ d := by
    rw [← hdc]; exact NNReal.coe_le_coe.2 hu
  obtain ⟨h1, h2⟩ := h d hd hdl fun u hu => hosc _ (Real.toNNReal_le_toNNReal hu.2)
  have hL := (continuous_coverTip hA).comp continuous_real_toNNReal
  have key (s t : ℝ≥0) (hst : s < t) (ht : t ≤ (d : ℝ).toNNReal) :
      radialCoverTip r.W s ≠ radialCoverTip r.W t := by
    intro he
    have hst' : (s : ℝ) < t := NNReal.coe_lt_coe.2 hst
    obtain ⟨e, he1, he2⟩ := exists_rat_btwn hst'
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn he1
    have hb0 : (0 : ℝ) < b := s.coe_nonneg.trans_lt hb1
    obtain ⟨n, hn⟩ := h1 b e (by exact_mod_cast hb0) (by exact_mod_cast hb2)
      (by exact_mod_cast he2.trans_le (hle ht))
    have h3 : ∀ p : ℚ, (p : ℝ) ∈ Icc (0 : ℝ) b →
        1/((n : ℝ)+1) ≤ ‖radialCoverTip r.W (p : ℝ).toNNReal - radialCoverTip r.W t‖ := by
      intro p hp
      have := abs_window_ge (a := e) (b := d)
        (f := fun x : ℝ => ‖radialCoverTip r.W (p : ℝ).toNNReal - radialCoverTip r.W x.toNNReal‖)
        (continuous_const.sub hL).norm (he2.trans_le (hle ht)) (m := 1/((n : ℝ)+1))
        (fun x hx => by have := hn p x hp hx; rwa [liftM_dist hA] at this) (t := t) ⟨he2.le, hle ht⟩
      simpa only [Real.toNNReal_coe] using this
    have h4 := abs_window_ge (a := 0) (b := b)
      (f := fun x : ℝ => ‖radialCoverTip r.W x.toNNReal - radialCoverTip r.W t‖)
      (hL.sub continuous_const).norm (by simpa using hb0) (m := 1/((n : ℝ)+1))
      (fun x hx => h3 x (by simpa using hx)) (t := s) ⟨by simp, hb1.le⟩
    simp only [Real.toNNReal_coe, he, sub_self, norm_zero] at h4
    have : (0 : ℝ) < 1/((n : ℝ)+1) := by positivity
    linarith
  refine ⟨?_, ?_⟩
  · rw [N23_1Fin.shiftW_zero]
    intro s hs t ht he
    rcases lt_trichotomy s t with h3 | h3 | h3
    · exact (key s t h3 ht he).elim
    · exact h3
    · exact (key t s h3 hs he.symm).elim
  · intro u hu0 hu x hx
    rw [N23_1Fin.shiftW_zero] at hx
    have hu0' : (0 : ℝ) < u := NNReal.coe_pos.2 hu0
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hu0'
    have hbd : (b : ℝ) < d := hb2.trans_le (hle hu)
    obtain ⟨n, hn⟩ := h2 b (by exact_mod_cast hb1) (by exact_mod_cast hbd)
    rw [← hX] at hn
    have h3 := abs_window_ge (a := b) (b := d)
      (f := fun t : ℝ => marginC (X 0) (radialCoverTip r.W t.toNNReal - r.W 0))
      ((continuous_marginC _).comp (hL.sub continuous_const)) hbd (m := 1/((n : ℝ)+1))
      (fun t ht => by have := hn t ht; rwa [liftZ_eq hA] at this) (t := u) ⟨hb2.le, hle hu⟩
    have hsm := radialCoverTip_small hA.cont (hA.gen0 u) (κ := 1/128) (by norm_num) (by norm_num) (by
      have := hle hu
      norm_num at hdl ⊢; linarith) fun v hv => hosc v (hv.trans hu)
    have hpos : (0 : ℝ) < 1/((n : ℝ)+1) := by positivity
    have hpi := Real.pi_gt_three
    simp only [Real.toNNReal_coe, hx, marginC, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_self, abs_zero] at h3
    have h4 := (Complex.abs_re_le_norm _).trans hsm
    rw [hx, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at h4
    obtain ⟨h5, h6⟩ := abs_le.1 h4
    rcases le_max_iff.1 h3 with h7 | h7
    · linarith
    · rcases le_max_iff.1 h7 with h8 | h8
      · left; constructor <;> linarith
      · right; constructor <;> linarith

end IGBlueprint.Lib.N40_2Cor
