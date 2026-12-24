import IGBlueprint.Lib.N79_1WordSimple
import IGBlueprint.Lib.N23_1FinInject

/-!
# Simplicity of the lifted radial tip with a force point on either side

The argument of nodes 23.1 and 40.2 with two force processes, the gaps of the first and of the last mark.
A contact window lies beyond one of the two, and away from the start on one side only, since the two
force points are never both at the driver from opposite sides.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1S

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_2Fin
open IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N21_1Pair RadSew

/-! ### The events on rational windows -/

/-- Positive at the allowed places of a contact, seen from the driver. -/
def room (x y t : ℝ) : ℝ :=
  min (min (min (t+π) (π-t)) (min |t-(x-2*π)| |t-y|)) (max (y-2*π-t) (t-x))

def margin2 (x y : ℝ) (z : ℂ) : ℝ := max |z.im| (room x y z.re)

theorem continuous_margin2 : Continuous fun p : ℝ × ℝ × ℂ => margin2 p.1 p.2.1 p.2.2 := by
  unfold margin2 room; fun_prop

theorem room_pos_iff {W Xl Xu : Angle} {s : ℝ≥0} (hl : Xl s ∈ Icc (0 : ℝ) (2*π)) (hu : Xu s ∈ Icc (0 : ℝ) (2*π))
    (c : ℝ) : 0 < room (Xl s) (Xu s) (c-W s) ↔ Up W Xl Xu s c ∨ Low W Xl Xu s c := by
  have hpi := Real.pi_pos
  obtain ⟨hl1, hl2⟩ := hl
  obtain ⟨hu1, hu2⟩ := hu
  unfold room Up Low
  simp only [lt_min_iff, lt_max_iff, abs_pos, sub_ne_zero]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5 | h5⟩
    · exact Or.inr ⟨by linarith, by linarith, fun e => h3 (by rw [e]; ring)⟩
    · exact Or.inl ⟨by linarith, by linarith, fun e => h4 (by rw [e]; ring)⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨⟨⟨by linarith, by linarith⟩, fun e => by linarith, fun e => h3 (by linarith)⟩, Or.inr (by linarith)⟩
    · exact ⟨⟨⟨by linarith, by linarith⟩, fun e => h3 (by linarith), fun e => by linarith⟩, Or.inl (by linarith)⟩

def MargEvent2 (j k : ℕ) (c c' : ℝ) (d : ℚ) : Set Radial :=
  {r | ∀ b : ℚ, 0 < b → b < d → ∃ n : ℕ, ∀ t : ℚ, (t : ℝ) ∈ Icc (b : ℝ) d →
    1/((n : ℝ)+1) ≤ margin2 (r.V j 0 + c - r.W 0) (r.V k 0 + c' - r.W 0) (liftZ (t : ℝ).toNNReal r.W)}

def WinEvent2 (j k : ℕ) (c c' : ℝ) : Set Radial :=
  {r | ∀ d : ℚ, 0 < d → (d : ℝ) < 1/65536 → r ∈ Calm d → r ∈ SepEvent d ∩ MargEvent2 j k c c' d}

variable {r : Radial} {j k : ℕ} {c c' : ℝ} {Xl Xu : Angle}

theorem measurableSet_winEvent2 (j k : ℕ) (c c' : ℝ) : MeasurableSet (WinEvent2 j k c c') := by
  have hz (t : ℝ≥0) : Measurable fun r : Radial => liftZ t r.W := (measurable_liftZ _).comp N20_1R.measurable_W
  have hm (t : ℝ≥0) : Measurable fun r : Radial => liftM t r.W := (measurable_liftM _).comp N20_1R.measurable_W
  have hx : Measurable fun r : Radial => r.V j 0 + c - r.W 0 :=
    ((measurable_force j 0).add_const c).sub (measurable_driver 0)
  have hy : Measurable fun r : Radial => r.V k 0 + c' - r.W 0 :=
    ((measurable_force k 0).add_const c').sub (measurable_driver 0)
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
  have h3 (d : ℚ) : MeasurableSet (MargEvent2 j k c c' d) := by
    have : MargEvent2 j k c c' d = ⋂ b : ℚ, ⋂ (_ : 0 < b), ⋂ (_ : b < d), ⋃ n : ℕ,
        ⋂ t : ℚ, ⋂ (_ : (t : ℝ) ∈ Icc (b : ℝ) d),
          {r : Radial | 1/((n : ℝ)+1) ≤ margin2 (r.V j 0 + c - r.W 0) (r.V k 0 + c' - r.W 0)
            (liftZ (t : ℝ).toNNReal r.W)} := by
      ext r; simp only [MargEvent2, mem_ofPred_eq, mem_iInter, mem_iUnion]
    rw [this]
    refine MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iUnion fun n => MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le measurable_const
      (continuous_margin2.measurable.comp (hx.prodMk (hy.prodMk (hz _))))
  have he : WinEvent2 j k c c' = ⋂ d : ℚ, ⋂ (_ : 0 < d), ⋂ (_ : (d : ℝ) < 1/65536),
      ((Calm d)ᶜ ∪ (SepEvent d ∩ MargEvent2 j k c c' d)) := by
    ext r
    simp only [WinEvent2, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [he]
  exact MeasurableSet.iInter fun d => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (h1 d).compl.union ((h2 d).inter (h3 d))

/-- The rule on all short windows gives the event. -/
theorem mem_winEvent2 (hA : AllGen r.W) (hX : Xl 0 = r.V j 0 + c - r.W 0) (hY : Xu 0 = r.V k 0 + c' - r.W 0)
    (hXm : Xl 0 ∈ Icc (0 : ℝ) (2*π)) (hYm : Xu 0 ∈ Icc (0 : ℝ) (2*π))
    (h : ∀ δ : ℝ≥0, (δ : ℝ) < 1/65536 → (∀ u ≤ δ, |r.W u - r.W 0| ≤ 1/128) → Rule r.W Xl Xu 0 δ) :
    r ∈ WinEvent2 j k c c' := by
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
    rw [← hX, ← hY]
    let G : ℝ → ℝ := fun t => margin2 (Xl 0) (Xu 0) (radialCoverTip r.W t.toNNReal - r.W 0)
    have hG : Continuous G := continuous_margin2.comp (continuous_const.prodMk (continuous_const.prodMk
      (((continuous_coverTip hA).comp continuous_real_toNNReal).sub continuous_const)))
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hbd'.le) hG.continuousOn
    have hpos : 0 < G m := by
      by_contra! hle
      have h3 : |(radialCoverTip r.W m.toNNReal - r.W 0).im| ≤ 0 := (le_max_left _ _).trans hle
      have h4 := (le_max_right |(radialCoverTip r.W m.toNNReal - r.W 0).im| _).trans hle
      have him : (radialCoverTip r.W m.toNNReal).im = 0 := by
        have := abs_nonpos_iff.1 h3
        simpa using this
      have h6 := h2 m.toNNReal (Real.toNNReal_pos.2 (hb'.trans_le hm.1)) (Real.toNNReal_le_toNNReal hm.2)
        (radialCoverTip r.W m.toNNReal).re (Complex.ext (by simp) (by simpa using him))
      have h7 := (room_pos_iff (W := r.W) (Xl := Xl) (Xu := Xu) hXm hYm _).2 h6
      simp only [Complex.sub_re, Complex.ofReal_re] at h4
      exact absurd h4 (not_le.2 h7)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    refine ⟨n, fun t ht => ?_⟩
    rw [liftZ_eq hA]
    exact hn.le.trans (hmin ht)

/-- The event gives the rule on rational windows. -/
theorem rule_of_mem2 (hA : AllGen r.W) (hX : Xl 0 = r.V j 0 + c - r.W 0) (hY : Xu 0 = r.V k 0 + c' - r.W 0)
    (hXm : Xl 0 ∈ Icc (0 : ℝ) (2*π)) (hYm : Xu 0 ∈ Icc (0 : ℝ) (2*π)) (h : r ∈ WinEvent2 j k c c')
    {d : ℚ} (hd : 0 < d) (hdl : (d : ℝ) < 1/65536) (hosc : ∀ u ≤ (d : ℝ).toNNReal, |r.W u - r.W 0| ≤ 1/128) :
    Rule r.W Xl Xu 0 (d : ℝ).toNNReal := by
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
    rw [← hX, ← hY] at hn
    have h3 := abs_window_ge (a := b) (b := d)
      (f := fun t : ℝ => margin2 (Xl 0) (Xu 0) (radialCoverTip r.W t.toNNReal - r.W 0))
      (continuous_margin2.comp (continuous_const.prodMk (continuous_const.prodMk (hL.sub continuous_const))))
      hbd (m := 1/((n : ℝ)+1)) (fun t ht => by have := hn t ht; rwa [liftZ_eq hA] at this) (t := u) ⟨hb2.le, hle hu⟩
    have hpos : (0 : ℝ) < 1/((n : ℝ)+1) := by positivity
    simp only [Real.toNNReal_coe, hx, margin2, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_self, abs_zero] at h3
    refine (room_pos_iff (W := r.W) (Xl := Xl) (Xu := Xu) hXm hYm x).1 ?_
    rcases le_max_iff.1 h3 with h7 | h7
    · linarith
    · exact hpos.trans_le h7

/-! ### The contact rule along the whole path -/

/-- The window avoids one of the two sides, or starts at time zero. -/
def Side (W Xl Xu : Angle) (r δ : ℝ≥0) : Prop :=
  r = 0 ∨ (∀ u : ℝ≥0, 0 < u → u ≤ δ → ∀ c : ℝ, radialCoverTip (shiftW W r) u = c → Up W Xl Xu r c) ∨
    (∀ u : ℝ≥0, 0 < u → u ≤ δ → ∀ c : ℝ, radialCoverTip (shiftW W r) u = c → Low W Xl Xu r c)

/-- Every capacity time is interior to a window from an arbitrarily close earlier time. -/
def Contact (W Xl Xu : Angle) : Prop :=
  ∀ t₀ : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ r δ : ℝ≥0, (r = 0 ∧ t₀ = 0 ∨ r < t₀) ∧ (t₀ : ℝ)-ε < r ∧ t₀ < r+δ ∧
    Rule W Xl Xu r δ ∧ Side W Xl Xu r δ

/-- On a short window with small oscillation, a force point away from the driver is not passed. -/
theorem side_of_far {W Xl Xu : Angle} (hA : AllGen W) {s d : ℝ≥0} {κ : ℝ} (hκ : 0 < κ) (hκ80 : κ ≤ 1/80)
    (hd : (d : ℝ) ≤ κ^2) (hosc : ∀ u ≤ d, |shiftW W s u - shiftW W s 0| ≤ κ) (hR : Rule W Xl Xu s d)
    (hfar : 100*κ ≤ Xl s ∨ Xu s ≤ 2*π-100*κ) : Side W Xl Xu s d := by
  have hAs : AllGen (shiftW W s) := N28_1Fin.allGen_shift hA s
  have near (u : ℝ≥0) (hu : u ≤ d) (c : ℝ) (hc : radialCoverTip (shiftW W s) u = c) : |c - W s| ≤ 61*κ := by
    have h := radialCoverTip_small hAs.cont (hAs.gen0 u) hκ hκ80
      ((NNReal.coe_le_coe.2 hu).trans hd) fun v hv => hosc v (hv.trans hu)
    have h0 : shiftW W s 0 = W s := by unfold shiftW; rw [add_zero]
    rw [hc, h0] at h
    have h1 := (Complex.abs_re_le_norm _).trans h
    simpa using h1
  rcases hfar with h | h
  · right; right
    intro u hu0 hu c hc
    refine (hR.2 u hu0 hu c hc).resolve_left fun hU => ?_
    have h1 := (abs_le.1 (near u hu c hc)).2
    linarith [hU.1]
  · right; left
    intro u hu0 hu c hc
    refine (hR.2 u hu0 hu c hc).resolve_right fun hL => ?_
    have h1 := (abs_le.1 (near u hu c hc)).1
    linarith [hL.2.1]

/-- The events at rational cuts give the contact rule. -/
theorem contact_of_events2 (hA : AllGen r.W) (hX : ∀ t, Xl t = r.V j t + c - r.W t)
    (hY : ∀ t, Xu t = r.V k t + c' - r.W t) (hXm : ∀ t, Xl t ∈ Icc (0 : ℝ) (2*π))
    (hYm : ∀ t, Xu t ∈ Icc (0 : ℝ) (2*π)) (hXc : Continuous Xl) (hYc : Continuous Xu)
    (hsep : ∀ t, 0 < t → 0 < Xl t ∨ Xu t < 2*π)
    (h : ∀ s : ℚ, r.rest (s : ℝ).toNNReal ∈ WinEvent2 j k c c') : Contact r.W Xl Xu := by
  intro t₀ ε hε
  have hfar : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1/128 ∧ ∃ η : ℝ, 0 < η ∧
      (t₀ = 0 ∨ ∀ s : ℝ≥0, dist s t₀ < η → 100*κ ≤ Xl s ∨ Xu s ≤ 2*π-100*κ) := by
    by_cases ht : t₀ = 0
    · exact ⟨1/128, by norm_num, le_rfl, 1, one_pos, Or.inl ht⟩
    rcases hsep t₀ (pos_iff_ne_zero.2 ht) with hm | hm
    · refine ⟨min (Xl t₀/200) (1/128), lt_min (by positivity) (by norm_num), min_le_right _ _, ?_⟩
      obtain ⟨η, hη, h⟩ := Metric.continuous_iff.1 hXc t₀ (Xl t₀/2) (by positivity)
      refine ⟨η, hη, Or.inr fun s hs => Or.inl ?_⟩
      have h1 := h s hs
      rw [Real.dist_eq] at h1
      have h2 := (abs_lt.1 h1).1
      linarith [min_le_left (Xl t₀/200) (1/128 : ℝ)]
    · have hm' : 0 < 2*π-Xu t₀ := by linarith
      refine ⟨min ((2*π-Xu t₀)/200) (1/128), lt_min (by positivity) (by norm_num), min_le_right _ _, ?_⟩
      obtain ⟨η, hη, h⟩ := Metric.continuous_iff.1 hYc t₀ ((2*π-Xu t₀)/2) (by positivity)
      refine ⟨η, hη, Or.inr fun s hs => Or.inr ?_⟩
      have h1 := h s hs
      rw [Real.dist_eq] at h1
      have h2 := (abs_lt.1 h1).2
      linarith [min_le_left ((2*π-Xu t₀)/200) (1/128 : ℝ)]
  obtain ⟨κ, hκ, hκ128, η, hη, hfar⟩ := hfar
  have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t₀+1)).uniformContinuousOn_of_continuous hA.cont.continuousOn
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1 huc κ hκ
  let τ : ℝ := min (min (δ/2) (1/131072)) (min (κ^2) η)
  have hτ0 : 0 < τ := lt_min (lt_min (half_pos hδ) (by norm_num)) (lt_min (by positivity) hη)
  have hτδ : τ < δ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hτκ : τ ≤ 1/131072 := (min_le_left _ _).trans (min_le_right _ _)
  have hτsq : τ ≤ κ^2 := (min_le_right _ _).trans (min_le_left _ _)
  have hτη : τ ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s, hsq, hst, hsε, hsτ⟩ : ∃ s : ℚ, 0 ≤ s ∧ ((s = 0 ∧ t₀ = 0) ∨ (s : ℝ) < t₀) ∧ (t₀ : ℝ)-ε < s ∧
      (t₀ : ℝ) < s+τ := by
    by_cases ht : t₀ = 0
    · exact ⟨0, le_rfl, Or.inl ⟨rfl, ht⟩, by rw [ht]; simpa using hε, by rw [ht]; simpa using hτ0⟩
    · have ht' : (0 : ℝ) < t₀ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
      obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show max 0 (max ((t₀ : ℝ)-ε) (t₀-τ)) < (t₀ : ℝ) from
        max_lt ht' (max_lt (by linarith) (by linarith)))
      have h0 := (le_max_left _ _).trans_lt hs1
      have h1 := ((le_max_left _ _).trans (le_max_right 0 _)).trans_lt hs1
      have h2 := ((le_max_right _ _).trans (le_max_right 0 _)).trans_lt hs1
      exact ⟨s, by exact_mod_cast h0.le, Or.inr hs2, h1, by linarith⟩
  have hs0 : (0 : ℝ) ≤ s := by exact_mod_cast hsq
  let s' := (s : ℝ).toNNReal
  have hs' : (s' : ℝ) = s := Real.coe_toNNReal _ hs0
  have hst' : s' ≤ t₀ := by
    rw [← NNReal.coe_le_coe, hs']
    rcases hst with h | h
    · rw [h.1, h.2]; simp
    · exact h.le
  obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (show max 0 ((t₀ : ℝ)-s) < τ from max_lt hτ0 (by linarith))
  have hd0 : (0 : ℝ) < d := (le_max_left _ _).trans_lt hd1
  have hdt := (le_max_right 0 _).trans_lt hd1
  have hdc : ((d : ℝ).toNNReal : ℝ) = d := Real.coe_toNNReal _ hd0.le
  have hAr : AllGen (r.rest s').W := N28_1Fin.allGen_shift hA s'
  have hoscκ : ∀ u ≤ (d : ℝ).toNNReal, |(r.rest s').W u - (r.rest s').W 0| ≤ κ := by
    intro u hu
    have hu' : (u : ℝ) ≤ d := by rw [← hdc]; exact NNReal.coe_le_coe.2 hu
    have hu1 : u ≤ 1 := NNReal.coe_le_coe.1 (by rw [NNReal.coe_one]; linarith)
    have h := hδc (s'+u) ⟨zero_le, add_le_add hst' hu1⟩ s' ⟨zero_le, hst'.trans (by simp)⟩ (by
      rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg u.coe_nonneg]
      linarith)
    rw [Real.dist_eq] at h
    simpa only [Radial.rest, add_zero] using h.le
  have hosc : ∀ u ≤ (d : ℝ).toNNReal, |(r.rest s').W u - (r.rest s').W 0| ≤ 1/128 :=
    fun u hu => (hoscκ u hu).trans hκ128
  have hR := rule_of_mem2 (Xl := fun t => Xl (s'+t)) (Xu := fun t => Xu (s'+t)) hAr
    (by simpa only [Radial.rest] using hX (s'+0)) (by simpa only [Radial.rest] using hY (s'+0))
    (by simpa only [add_zero] using hXm s') (by simpa only [add_zero] using hYm s') (h s)
    (by exact_mod_cast hd0) (by linarith) hosc
  have hR' : Rule r.W Xl Xu s' (d : ℝ).toNNReal := by
    unfold Rule Up Low at hR ⊢
    rw [N23_1Fin.shiftW_zero] at hR
    simp only [add_zero, Radial.rest] at hR
    exact hR
  refine ⟨s', (d : ℝ).toNNReal, ?_, by rw [hs']; exact hsε, ?_, hR', ?_⟩
  · rcases hst with h | h
    · left
      refine ⟨?_, h.2⟩
      change ((s : ℚ) : ℝ).toNNReal = 0
      rw [h.1]; simp
    · right
      rw [← NNReal.coe_lt_coe, hs']; exact h
  · rw [← NNReal.coe_lt_coe, NNReal.coe_add, hs', hdc]; linarith
  · rcases hfar with ht | hfar
    · left
      exact le_antisymm (ht ▸ hst') zero_le
    · refine side_of_far hA hκ (hκ128.trans (by norm_num)) ?_ hoscκ hR' (hfar s' ?_)
      · rw [hdc]; linarith
      · rw [NNReal.dist_eq, hs', abs_sub_comm, abs_of_nonneg (by rw [← hs']; exact sub_nonneg.2 (NNReal.coe_le_coe.2 hst'))]
        linarith

/-! ### Injectivity of the lifted tip -/

variable {W X Xl Xu : Angle}

/-- Contact windows, from arbitrarily close earlier times up to the given time, whose contacts satisfy `P`. -/
def Past (W : Angle) (P : ℝ≥0 → ℝ → Prop) : Prop :=
  ∀ t₀ : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ r δ : ℝ≥0, (r = 0 ∧ t₀ = 0 ∨ r < t₀) ∧ (t₀ : ℝ)-ε < r ∧ t₀ ≤ r+δ ∧
    ∀ u : ℝ≥0, 0 < u → u ≤ δ → ∀ c : ℝ, radialCoverTip (shiftW W r) u = c → P r c

theorem past_of (h : Contact W Xl Xu) {P : ℝ≥0 → ℝ → Prop} (hP : ∀ r c, Up W Xl Xu r c ∨ Low W Xl Xu r c → P r c) :
    Past W P := fun t ε hε => by
  obtain ⟨r, δ, h1, h2, h3, h4, -⟩ := h t ε hε
  exact ⟨r, δ, h1, h2, h3.le, fun u hu0 hu c hc => hP r c (h4.2 u hu0 hu c hc)⟩

/-- Accesses between the two force points do not read points of the strand. -/
theorem exclude_middle (hA : AllGen W) (hFl : ForceEq W Xl) (hFu : ForceEq W Xu) {s r : ℝ≥0} (hsr : s ≤ r)
    (hi : InjOn (radialCoverTip W) (Iic r)) {y : ℝ} (hy1 : W r+Xl r < y) (hy2 : y < W r+Xu r) (m : ℤ) :
    radialCoverInv W r y ≠ radialCoverTip W s+2*π*m := by
  intro he
  have hpi := Real.pi_pos
  have hbd {u : ℝ} (hu : u ∈ Icc (s : ℝ) r) : s ≤ u.toNNReal ∧ u.toNNReal ≤ r :=
    ⟨by rw [←Real.toNNReal_coe (r := s)]; exact Real.toNNReal_le_toNNReal hu.1,Real.toNNReal_le_iff_le_coe.2 hu.2⟩
  have hu0 {u : ℝ} (hu : u ∈ Icc (s : ℝ) r) : 0 ≤ u := s.coe_nonneg.trans hu.1
  have hrs : (s : ℝ) ≤ r := NNReal.coe_le_coe.2 hsr
  have hself : (coverStep W r r y).re = y := by rw [coverStep_self hA r (by simp),Complex.ofReal_re]
  let Y : ℝ → ℝ := fun u => (coverStep W u.toNNReal r y).re-W u.toNNReal
  have hYr : Y r = y-W r := by simp only [Y, Real.toNNReal_coe, hself]
  have hYc : ContinuousOn Y (Icc (s : ℝ) r) :=
    (continuousOn_backre hA r y le_rfl).sub (hA.cont.comp continuous_real_toNNReal).continuousOn
  have hXc : ContinuousOn (fun u : ℝ => Xl u.toNNReal) (Icc (s : ℝ) r) :=
    (hFl.cont.comp continuous_real_toNNReal).continuousOn
  have hZc : ContinuousOn (fun u : ℝ => Xu u.toNNReal) (Icc (s : ℝ) r) :=
    (hFu.cont.comp continuous_real_toNNReal).continuousOn
  have key : ∀ u ∈ Icc (s : ℝ) r, Xl u.toNNReal < Y u ∧ Y u < Xu u.toNNReal := by
    by_contra! hcon
    obtain ⟨u₀, hu₀, hu₀'⟩ := hcon
    let g : ℝ → ℝ := fun u => min (Y u-Xl u.toNNReal) (Xu u.toNNReal-Y u)
    have hgc : ContinuousOn g (Icc (s : ℝ) r) := (hYc.sub hXc).inf (hZc.sub hYc)
    let B := Icc (s : ℝ) r ∩ {u | g u ≤ 0}
    have hBc : IsClosed B := hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hBk : IsCompact B := isCompact_Icc.of_isClosed_subset hBc inter_subset_left
    have h0 : u₀ ∈ B := by
      refine ⟨hu₀, ?_⟩
      change min (Y u₀-Xl u₀.toNNReal) (Xu u₀.toNNReal-Y u₀) ≤ (0:ℝ)
      rcases lt_or_ge (Xl u₀.toNNReal) (Y u₀) with h | h
      · exact (min_le_right _ _).trans (sub_nonpos.2 (hu₀' h))
      · exact (min_le_left _ _).trans (sub_nonpos.2 h)
    obtain ⟨v, hvB, hmax⟩ := hBk.exists_isMaxOn ⟨u₀, h0⟩ continuousOn_id
    have hvS : v ∈ Icc (s : ℝ) r := hvB.1
    set ρ := min (Y r-Xl r) (Xu r-Y r) with hρ
    have hρ0 : 0 < ρ := lt_min (by rw [hYr]; linarith) (by rw [hYr]; linarith)
    have hvr : v < r := by
      refine lt_of_le_of_ne hvS.2 fun h => ?_
      have h1 : g v ≤ 0 := hvB.2
      rw [h] at h1
      simp only [g, Real.toNNReal_coe] at h1
      exact absurd (hρ ▸ h1) (not_le.2 hρ0)
    have hout : ∀ u ∈ Ioc v r, Xl u.toNNReal < Y u ∧ Y u < Xu u.toNNReal := by
      intro u hu
      have huS : u ∈ Icc (s : ℝ) r := ⟨hvS.1.trans hu.1.le, hu.2⟩
      have h1 : ¬ g u ≤ 0 := fun h => not_lt_of_ge (hmax ⟨huS, h⟩) hu.1
      obtain ⟨h2, h3⟩ := lt_min_iff.1 (not_le.1 h1)
      exact ⟨by linarith, by linarith⟩
    have hge : ∀ u ∈ Ioc v r, ρ ≤ g u := by
      intro u hu
      have hsub : ∀ w ∈ Icc u (r : ℝ), w ∈ Ioc v r := fun w hw => ⟨hu.1.trans_le hw.1, hw.2⟩
      have huS : u ∈ Icc (s : ℝ) r := ⟨hvS.1.trans hu.1.le, hu.2⟩
      have him : ∀ w ∈ Icc u (r : ℝ), (coverStep W w.toNNReal r y).im = 0 := fun w hw => by
        have h := hbd (show w ∈ Icc (s : ℝ) r from ⟨huS.1.trans hw.1, hw.2⟩)
        exact back_real hA he h.1 h.2
      have h1 := gap_mono_right hA hFl r y (hu0 huS) hu.2 le_rfl him fun w hw =>
        ⟨(hout w (hsub w hw)).1, (hout w (hsub w hw)).2.trans_le (hFu.mem _).2⟩
      have h2 := gap_mono_left hA hFu r y (hu0 huS) hu.2 le_rfl him fun w hw =>
        ⟨(hFl.mem _).1.trans_lt (hout w (hsub w hw)).1, (hout w (hsub w hw)).2⟩
      simp only [Real.toNNReal_coe] at h1 h2
      refine le_min ((min_le_left _ _).trans ?_) ((min_le_right _ _).trans ?_)
      · simpa only [Y, Real.toNNReal_coe] using h1
      · simpa only [Y, Real.toNNReal_coe] using h2
    have hlim : ρ ≤ g v := by
      have hsub : Ioc v r ⊆ Icc (s : ℝ) r := fun u hu => ⟨hvS.1.trans hu.1.le, hu.2⟩
      have hne : (𝓝[Ioc v (r : ℝ)] v).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hvr.ne]
        exact left_mem_Icc.2 hvr.le
      exact ge_of_tendsto ((hgc v hvS).mono_left (nhdsWithin_mono v hsub))
        (eventually_mem_nhdsWithin.mono hge)
    exact absurd (hlim.trans hvB.2) (not_le.2 hρ0)
  have hsS : (s : ℝ) ∈ Icc (s : ℝ) r := ⟨le_rfl, hrs⟩
  have h1 := key s hsS
  have hst := back_start hA hsr hi he
  have hY : Y s = 2*π*m := by
    simp only [Y, Real.toNNReal_coe, hst]; ring
  rw [hY, Real.toNNReal_coe] at h1
  have h2 : (0 : ℝ) < 2*π*m := (hFl.mem s).1.trans_lt h1.1
  have h3 : 2*π*m < 2*π := h1.2.trans_le (hFu.mem s).2
  have h4 : (0 : ℝ) < m := by nlinarith
  have h5 : (m : ℝ) < 1 := by nlinarith
  have h4' : 0 < m := by exact_mod_cast h4
  have h5' : m < 1 := by exact_mod_cast h5
  omega

/-- Accesses strictly between the force and the next lifted tip do not read
points of the strand itself. -/
theorem exclude_right2 (hA : AllGen W) (hF : ForceEq W X) (hC : Past W fun r c => W r ≤ c ∨ c < W r+X r-2*π) {s r : ℝ≥0} (hsr : s ≤ r)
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
    have hd := hrule (u.toNNReal-r₁) (tsub_pos_of_lt hr₁u) (tsub_le_iff_left.2 hr₁δ) _ hct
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
    · linarith
    · linarith
  · intro a ha b hb hab hin
    exact gap_mono_right hA hF r y (hu0 ha) hab hb.2 (fun u hu => by
      have h := hbd (show u ∈ Icc (s : ℝ) r from ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩)
      exact back_real hA he h.1 h.2) hin

/-- Accesses strictly between a lifted tip and the force do not read points
of the next strand. -/
theorem exclude_left2 (hA : AllGen W) (hF : ForceEq W X) (hC : Past W fun r c => c ≤ W r ∨ W r+X r < c) {s r : ℝ≥0} (hsr : s ≤ r)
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
    have hd := hrule (u.toNNReal-r₁) (tsub_pos_of_lt hr₁u) (tsub_le_iff_left.2 hr₁δ) _ hct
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
    · linarith
    · linarith
  · intro a ha b hb hab hin
    have h := gap_mono_left hA hF r y (hu0 ha) hab hb.2 (fun u hu => by
      have h := hbd (show u ∈ Icc (s : ℝ) r from ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩)
      exact back_real hA he h.1 h.2) (fun u hu => ⟨by linarith [(hin u hu).2],by linarith [(hin u hu).1]⟩)
    linarith

/-- One contact window extends simplicity of the lifted strand. -/
theorem injOn_extend2 (hA : AllGen W) (hFl : ForceEq W Xl) (hFu : ForceEq W Xu) (hC : Contact W Xl Xu) {r δ : ℝ≥0}
    (hi : InjOn (radialCoverTip W) (Iic r)) (hR : Rule W Xl Xu r δ) (hS : Side W Xl Xu r δ) :
    InjOn (radialCoverTip W) (Iic (r+δ)) := by
  have hpi := Real.pi_pos
  have hXl := hFl.mem r
  have hXu := hFu.mem r
  have hCr : Past W fun r c => W r ≤ c ∨ c < W r+Xu r-2*π := past_of hC fun t c h => by
    rcases h with h | h
    · exact Or.inl (by linarith [h.1, (hFl.mem t).1])
    · exact Or.inr h.2.1
  have hCl : Past W fun r c => c ≤ W r ∨ W r+Xl r < c := past_of hC fun t c h => by
    rcases h with h | h
    · exact Or.inr h.1
    · exact Or.inl (by linarith [h.2.1, (hFu.mem t).2])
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
      · rcases h.2.2.lt_or_gt with h3 | h3
        · exact exclude_middle hA hFl hFu har hi h.1 h3 0 h0
        · exact exclude_right2 hA hFu hCr har hi h3 (by linarith [h.2.1]) (by simpa using h0)
      · have hd := (radialCoverInv_spec hA.cont (hA.gen0 r)).2.2.2.2.2.2
          ((radialCoverTip (shiftW W r) (b-r)).re : ℂ) 1
        rw [h0] at hd
        have h1 : radialCoverInv W r (((radialCoverTip (shiftW W r) (b-r)).re+2*π : ℝ) : ℂ) =
            radialCoverTip W a+2*π*(1 : ℤ) := by
          push_cast at hd ⊢
          simpa using hd
        have h3 : (radialCoverTip (shiftW W r) (b-r)).re+2*π ≠ W r+Xl r := fun e => h.2.2 (by linarith)
        rcases h3.lt_or_gt with h3 | h3
        · refine exclude_left2 hA hFl hCl har hi (by linarith [h.1]) h3 ?_
          simpa using h1
        · exact exclude_middle hA hFl hFu har hi h3 (by linarith [h.2.1]) 1 h1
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
          by_cases hr0 : r = 0
          · subst hr0
            rw [radialCoverInv_zero hA.cont (hA.gen0 0) (by simp), radialCoverInv_zero hA.cont (hA.gen0 0) (by simp)] at hval
            exact hne hval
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
          have hside : (Up W Xl Xu r ca ∧ Up W Xl Xu r cb) ∨ (Low W Xl Xu r ca ∧ Low W Xl Xu r cb) := by
            rcases hS with h | h | h
            · exact absurd h hr0
            · exact Or.inl ⟨h _ (tsub_pos_of_lt hra) huaδ _ hca, h _ hub hubδ _ hcb⟩
            · exact Or.inr ⟨h _ (tsub_pos_of_lt hra) huaδ _ hca, h _ hub hubδ _ hcb⟩
          rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h3 : W r < min ca cb := lt_min (by linarith [h1.1,hXl.1]) (by linarith [h2.1,hXl.1])
            have h4 : max ca cb < W r+π := max_lt h1.2.1 h2.2.1
            have h5 : (0 : ℝ) < j := by by_contra! hn; nlinarith
            have h6 : (j : ℝ) < 1 := by by_contra! hn; nlinarith
            have h5' : 0 < j := by exact_mod_cast h5
            have h6' : j < 1 := by exact_mod_cast h6
            omega
          · have h3 : W r-π < min ca cb := lt_min h1.1 h2.1
            have h4 : max ca cb < W r := max_lt (by linarith [h1.2.1,hXu.2]) (by linarith [h2.2.1,hXu.2])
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

/-- **The lifted radial tip never returns**, with a force point on either side. -/
theorem coverTip_injective2 (hA : AllGen W) (hFl : ForceEq W Xl) (hFu : ForceEq W Xu) (hC : Contact W Xl Xu) :
    Function.Injective (radialCoverTip W) := by
  have hall (T : ℝ≥0) : InjOn (radialCoverTip W) (Iic T) := by
    let S : Set ℝ≥0 := {t | t ≤ T ∧ InjOn (radialCoverTip W) (Iic t)}
    have h0 : (0 : ℝ≥0) ∈ S := ⟨bot_le,fun a ha b hb _ => by
      rw [show a = 0 from le_antisymm ha bot_le,show b = 0 from le_antisymm hb bot_le]⟩
    have hbdd : BddAbove S := ⟨T,fun t ht => ht.1⟩
    obtain ⟨r,δ,hr,-,hrδ,hR,hRs⟩ := hC (sSup S) 1 one_pos
    have hri : InjOn (radialCoverTip W) (Iic r) := by
      rcases hr with h | h
      · rw [h.1]
        exact h0.2
      · obtain ⟨t,ht,hrt⟩ := exists_lt_of_lt_csSup ⟨0,h0⟩ h
        exact ht.2.mono (Iic_subset_Iic.2 hrt.le)
    have hsup : InjOn (radialCoverTip W) (Iic (sSup S)) :=
      (injOn_extend2 hA hFl hFu hC hri hR hRs).mono (Iic_subset_Iic.2 hrδ.le)
    obtain ⟨p,η,hp,-,hpη,hP,hPs⟩ := hC (sSup S) 1 one_pos
    have hp' : p ≤ sSup S := by
      rcases hp with h | h
      · rw [h.1, h.2]
      · exact h.le
    have hext := injOn_extend2 hA hFl hFu hC (hsup.mono (Iic_subset_Iic.2 hp')) hP hPs
    by_contra hn
    have hlt : p+η < T := by
      by_contra! h
      exact hn (hext.mono (Iic_subset_Iic.2 h))
    exact absurd (le_csSup hbdd (show p+η ∈ S from ⟨hlt.le,hext⟩)) (not_le_of_gt hpη)
  intro a b he
  exact hall (max a b) (le_max_left a b) (le_max_right a b) he

/-! ### The law -/

variable {q μ : ℝ} {a : CircleWord} {r : Radial}

theorem Ends.cut (h : Ends a) {t : ℝ≥0} (ho : (r.atCut a t).ordered) : Ends (r.atCut a t) where
  ord := ho
  lt := by rw [cutWord_length]; exact h.lt
  pre n := by rw [pre_cut]; exact h.pre n
  suf n := by rw [suf_cut]; exact h.suf n

/-- The gaps of two force points are never at the two ends of the circle at a positive time. -/
theorem sep_of_le {W Xl Xu : Angle} (hFl : ForceEq W Xl) (hFu : ForceEq W Xu) (h : ∀ t, Xl t ≤ Xu t)
    (t : ℝ≥0) (ht : 0 < t) : 0 < Xl t ∨ Xu t < 2*π := by
  by_contra! hcon
  have h1 : Xl t = 0 := le_antisymm hcon.1 (hFl.mem t).1
  have h2 : Xu t = 2*π := le_antisymm (hFu.mem t).2 hcon.2
  have anti (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      Xu b.toNNReal - Xl b.toNNReal ≤ Xu a.toNNReal - Xl a.toNNReal := by
    have hb := ha.trans hab
    have e1 := hFu.integral ha hb
    have e2 := hFl.integral ha hb
    have h3 := intervalIntegral.integral_mono_ae_restrict hab (hFu.integrable ha hb) (hFl.integrable ha hb) (by
      filter_upwards [hFu.ae_mem ha hb, hFl.ae_mem ha hb] with u hu hl
      exact cot_half_le hl hu (h _))
    linarith
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  have hfull : ∀ u ∈ Icc (0 : ℝ) t, Xl u.toNNReal = 0 := by
    intro u hu
    have h3 := anti u t hu.1 hu.2
    rw [Real.toNNReal_coe, h1, h2, sub_zero] at h3
    have h4 := (hFu.mem u.toNNReal).2
    have h5 := (hFl.mem u.toNNReal).1
    linarith
  have h3 := (hFl.ae_mem le_rfl ht'.le).and (ae_restrict_mem (measurableSet_Icc (a := (0 : ℝ)) (b := t)))
  have hne : (volume.restrict (Icc (0 : ℝ) t)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero]
    exact not_le.2 ht'
  have : (ae (volume.restrict (Icc (0 : ℝ) t))).NeBot := ae_neBot.2 hne
  obtain ⟨u, hu1, hu2⟩ := h3.exists
  exact absurd (hfull u hu2) hu1.1.ne'

/-- Generation, the force equations and the order of the two extreme gaps. -/
theorem ae_forces (hq : ordinary q) (h : Ends a) (μ : ℝ) :
    ∀ᵐ r ∂radial q μ a, AllGen r.W ∧ (∀ i : a.Idx, ForceEq r.W (r.gap a i)) ∧
      ∀ t, r.gap a (N79_1S.lo h) t ≤ r.gap a (N79_1S.hi h) t := by
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls h.legal
  filter_upwards [ae_rg (μ := μ) hq.1 hε hcl, ae_radialValidityEvent (μ := μ) hq.1 h.legal.1] with r h1 h2
  have hA : AllGen r.W := allGen_of_event h1.good.life ⟨h1.good.contW, h1.good.contV⟩ h2
  obtain ⟨B, -, -, hrun, hW⟩ := h1.good.run
  refine ⟨hA, fun i => ⟨hrun.cont _, hrun.mem _, hrun.nc _, fun t => ?_⟩, fun t => ?_⟩
  · have e1 := hrun.eq i t
    have e2 := hW t
    have e3 : ∑ i, a.ρ i / 2 * cotInt (r.gap a i) t = (∑ i, a.ρ i * cotInt (r.gap a i) t) / 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e3] at e1
    linarith
  · have ho := (h1.good.cut t).ord
    have hle : cutLabel r a t (N79_1S.lo h) ≤ cutLabel r a t (N79_1S.hi h) := by
      rw [Fin.le_def, cutLabel_val, cutLabel_val]; exact Nat.zero_le _
    have := ho.1 hle
    rwa [cutLabel_gap, cutLabel_gap] at this

/-- **The lifted tip of a word with legal ends is simple, almost surely.** -/
theorem ae_simple2 (hq : ordinary q) (h : Ends a) (μ : ℝ) :
    ∀ᵐ r ∂radial q μ a, AllGen r.W ∧ Function.Injective (radialCoverTip r.W) := by
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls h.legal
  have hC : ∀ᵐ r ∂radial q μ a, ∀ t, Ends (r.atCut a t) ∧
      (∀ hl : Ends (r.atCut a t), (r.atCut a t).offset (N79_1S.lo hl) = a.offset (N79_1S.lo h) ∧
        (r.atCut a t).offset (N79_1S.hi hl) = a.offset (N79_1S.hi h)) ∧
      (r.atCut a t).data.length = a.data.length := by
    filter_upwards [ae_rg (μ := μ) hq.1 hε hcl] with r hr t
    refine ⟨h.cut (hr.good.cut t).ord, fun hl => ⟨?_, ?_⟩, cutWord_length _ _ _⟩
    · have e : N79_1S.lo hl = cutLabel r a t (N79_1S.lo h) := by
        ext; rw [cutLabel_val]; rfl
      rw [e, cutLabel_offset]
    · have e : N79_1S.hi hl = cutLabel r a t (N79_1S.hi h) := by
        ext; rw [cutLabel_val]
        change (r.atCut a t).data.length - 1 = a.data.length - 1
        rw [cutWord_length]
      rw [e, cutLabel_offset]
  have hev : ∀ᵐ r ∂radial q μ a, ∀ s : ℚ, r.rest (s : ℝ).toNNReal ∈
      WinEvent2 0 (a.data.length - 1) (a.offset (N79_1S.lo h)) (a.offset (N79_1S.hi h)) := by
    refine ae_all_iff.2 fun s => ae_rest (C := fun b => Ends b ∧
      (∀ hl : Ends b, b.offset (N79_1S.lo hl) = a.offset (N79_1S.lo h) ∧
        b.offset (N79_1S.hi hl) = a.offset (N79_1S.hi h)) ∧ b.data.length = a.data.length)
      hq.1 h.legal (measurableSet_winEvent2 _ _ _ _) hC ?_ _
    rintro b ⟨hb, hoff, hlen⟩
    filter_upwards [ae_forces hq hb μ, ae_short2 hq hb μ] with r h1 h2
    refine mem_winEvent2 (Xl := r.gap b (N79_1S.lo hb)) (Xu := r.gap b (N79_1S.hi hb)) h1.1 ?_ ?_
      ((h1.2.1 _).mem 0) ((h1.2.1 _).mem 0) h2
    · rw [← (hoff hb).1]; rfl
    · rw [← (hoff hb).2, ← hlen]; rfl
  filter_upwards [ae_forces hq h μ, hev] with r h1 h2
  obtain ⟨hA, hF, hle⟩ := h1
  have hFl := hF (N79_1S.lo h)
  have hFu := hF (N79_1S.hi h)
  refine ⟨hA, coverTip_injective2 hA hFl hFu ?_⟩
  exact contact_of_events2 hA (c := a.offset (N79_1S.lo h)) (c' := a.offset (N79_1S.hi h)) (j := 0)
    (k := a.data.length - 1) (fun t => rfl) (fun t => rfl) hFl.mem hFu.mem hFl.cont hFu.cont
    (sep_of_le hFl hFu hle) h2

end IGBlueprint.Lib.N79_1S
