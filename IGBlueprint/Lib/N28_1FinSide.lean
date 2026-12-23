import IGBlueprint.Lib.N28_1FinOrder
import IGBlueprint.Lib.N23_1FinPlane

/-! A measurable event on radial paths which says that the contacts of a
short lifted window lie strictly beyond the force, and its transfer to all
rational cuts of the plane ray. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin WinDet

/-! ### Turning the driver by whole turns -/

theorem cis_add_turn (x : ℝ) (k : ℤ) : cis (x+2*π*k) = cis x := by
  unfold cis
  push_cast
  rw [show ((x : ℂ)+2*π*k)*Complex.I = x*Complex.I+(k : ℂ)*(2*π*Complex.I) by ring,Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem radialCoverInv_congr {W V : Angle} {t : ℝ≥0} (h : radialInv W t = radialInv V t) :
    radialCoverInv W t = radialCoverInv V t := by
  funext z
  unfold radialCoverInv radialCoverLog
  rw [h]

/-- Whole turns of the driver move the lifted tip by the same turns. -/
theorem coverTip_add_turn {W V : Angle} {k : ℤ} (h : ∀ t, V t = W t+2*π*k) {t : ℝ≥0} (hW : Continuous W)
    (hg : diskGenerated W t) : radialCoverTip V t = radialCoverTip W t+2*π*k := by
  have hc : ∀ t, cis (V t) = cis (W t) := fun t => by rw [h t,cis_add_turn]
  have hi : radialInv V t = radialInv W t := congrFun (N20_0.radial_geometry_of_cis hc).2.2.1 t
  unfold radialCoverTip
  rw [radialCoverInv_congr hi,h t]
  have h1 := (radialCoverInv_spec hW hg).2.2.2.2.2.2 (W t : ℂ) k
  push_cast
  exact h1

/-! ### The event -/

/-- The lifted tip relative to the starting driver, read measurably. -/
def liftZ (t : ℝ≥0) (g : Angle) : ℂ := -Complex.I*liftM t g

theorem measurable_liftZ (t : ℝ≥0) : Measurable (liftZ t) := measurable_const.mul (measurable_liftM t)

theorem liftZ_eq {W : Angle} (hA : AllGen W) (t : ℝ≥0) : liftZ t W = radialCoverTip W t-W 0 := by
  unfold liftZ
  rw [liftM_eq (L := fun t => Complex.I*radialCoverTip W t) hA.cont hA.gen0
    (continuous_const.mul (continuous_coverTip hA)) (fun t => radialCoverTip_exp hA.cont (hA.gen0 t)),
    radialCoverTip_zero hA.cont (hA.gen0 0)]
  linear_combination (-(radialCoverTip W t)+W 0)*Complex.I_mul_I

/-- Distance of a lifted point from the closed set of wrong contacts. -/
def marginC (x : ℝ) (z : ℂ) : ℝ := max |z.im| (max (z.re-x) (x-2*π-z.re))

theorem continuous_marginC (x : ℝ) : Continuous (marginC x) :=
  Complex.continuous_im.abs.max ((Complex.continuous_re.sub continuous_const).max
    (continuous_const.sub Complex.continuous_re))

/-- On short windows with small oscillation, contacts lie strictly beyond
the force. -/
def SideEvent : Set Radial :=
  {r | ∀ a b : ℚ, 0 < a → a < b → (b : ℝ) ≤ (1/80)^2 →
    (∀ u : ℚ, (u : ℝ) ∈ Icc (0 : ℝ) b → |r.W (u : ℝ).toNNReal-r.W 0| ≤ 1/80) →
    ∃ n : ℕ, ∀ t : ℚ, (t : ℝ) ∈ Icc (a : ℝ) b →
      1/((n : ℝ)+1) ≤ marginC (r.V 0 0-r.W 0) (liftZ (t : ℝ).toNNReal r.W)}

theorem measurable_driver (t : ℝ≥0) : Measurable fun r : Radial => r.W t :=
  (measurable_pi_apply t).comp N20_1R.measurable_W

theorem measurable_force (i : ℕ) (t : ℝ≥0) : Measurable fun r : Radial => r.V i t :=
  (measurable_pi_apply t).comp ((measurable_pi_apply i).comp N20_1Z.measurable_V)

theorem measurableSet_sideEvent : MeasurableSet SideEvent := by
  have he : SideEvent = ⋂ a : ℚ, ⋂ b : ℚ, ⋂ (_ : 0 < a), ⋂ (_ : a < b), ⋂ (_ : (b : ℝ) ≤ (1/80)^2),
      ({r : Radial | ∀ u : ℚ, (u : ℝ) ∈ Icc (0 : ℝ) b → |r.W (u : ℝ).toNNReal-r.W 0| ≤ 1/80}ᶜ ∪
      ⋃ n : ℕ, ⋂ t : ℚ, ⋂ (_ : (t : ℝ) ∈ Icc (a : ℝ) b),
        {r : Radial | 1/((n : ℝ)+1) ≤ marginC (r.V 0 0-r.W 0) (liftZ (t : ℝ).toNNReal r.W)}) := by
    ext r
    simp only [SideEvent,mem_ofPred_eq,mem_iInter,mem_union,mem_compl_iff,mem_iUnion,imp_iff_not_or]
  rw [he]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.union ?_ ?_
  · have h : {r : Radial | ∀ u : ℚ, (u : ℝ) ∈ Icc (0 : ℝ) b → |r.W (u : ℝ).toNNReal-r.W 0| ≤ 1/80} =
        ⋂ u : ℚ, ⋂ (_ : (u : ℝ) ∈ Icc (0 : ℝ) b), {r : Radial | |r.W (u : ℝ).toNNReal-r.W 0| ≤ 1/80} := by
      ext r
      simp only [mem_ofPred_eq,mem_iInter]
    rw [h]
    refine (MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ => ?_).compl
    exact measurableSet_le (((measurable_driver _).sub (measurable_driver _)).abs) measurable_const
  · refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => ?_
    have hz : Measurable fun r : Radial => liftZ (t : ℝ).toNNReal r.W := (measurable_liftZ _).comp N20_1R.measurable_W
    have hx : Measurable fun r : Radial => r.V 0 0-r.W 0 := (measurable_force 0 0).sub (measurable_driver 0)
    refine measurableSet_le measurable_const ?_
    exact (Complex.measurable_im.comp hz).abs.max (((Complex.measurable_re.comp hz).sub hx).max
      ((hx.sub_const _).sub (Complex.measurable_re.comp hz)))

/-! ### Its probability -/

/-- The strict contact rule on a window at the start. -/
theorem windowRule_zero {W V : Angle} (hA : AllGen W) (hgap : ∀ t, V t-W t ∈ Icc 0 (2*π))
    (hgeo : ∀ (s pole : ℚ), 0 ≤ s → ∀ (k : ℤ) (n : ℕ),
      let s' := (s : ℝ).toNNReal
      AvoidsMod pole (V s') →
      ∀ T : ℝ, 0 < T → T < 1 →
      (∀ a ∈ Icc 0 T, Yp (1/((n : ℝ)+1)/4) ((pole : ℝ)-wOf W s' 0-2*π*k)
        (wOf W s') a ∈ Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1))) →
      RadialWindowGeometry (shiftW W s') pole ((pole : ℝ)-wOf W s' 0-2*π*k) (V s'-W s') T)
    {b : ℝ≥0} (hb : 0 < b) (hbκ : (b : ℝ) ≤ (1/80)^2) (hosc : ∀ r ≤ b, |W r-W 0| ≤ 1/80) :
    WindowRule W (fun t => V t-W t) 0 b := by
  have hpi := Real.pi_gt_three
  have hs0 : ((0 : ℚ) : ℝ).toNNReal = 0 := by simp
  have hW0 : shiftW W 0 = W := N23_1Fin.shiftW_zero W
  have hb0 : (0 : ℝ) < b := NNReal.coe_pos.2 hb
  obtain ⟨pole,k,n,hav,hpole,hin⟩ := exists_window_pole hA.cont hb0
    (by norm_num at hbκ; linarith) (fun v hv => by
      refine (hosc v.toNNReal (Real.toNNReal_le_iff_le_coe.2 hv.2)).trans_lt (by linarith)) (V 0)
  have hw0' : wOf W 0 0 = W 0 := by simp only [wOf,Real.toNNReal_zero,hW0]
  have hw0 : wOf W 0 = fun r => W r.toNNReal := by funext r; simp only [wOf,hW0]
  have hg := hgeo 0 pole le_rfl k n
  simp only [hs0,hw0'] at hg
  have hg' := hg hav b hb0 (by norm_num at hbκ; linarith) (by rw [hw0]; exact hin)
  have hin0 := hin 0 ⟨le_rfl,hb0.le⟩
  have hn1 : 1/((n : ℝ)+1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  rw [Yp_zero (w := fun r => W r.toNNReal) (hA.cont.comp continuous_real_toNNReal)
    (by positivity) (by linarith)] at hin0
  exact windowRule_of_geometry hA hgap (κ := 1/80) (by norm_num) le_rfl hbκ
    (fun r hr => by rw [zero_add]; exact hosc r hr) hpole hin0 hg'

theorem mem_sideEvent {r : Radial} (hA : AllGen r.W)
    (hrule : ∀ b : ℝ≥0, 0 < b → (b : ℝ) ≤ (1/80)^2 → (∀ u ≤ b, |r.W u-r.W 0| ≤ 1/80) →
      WindowRule r.W (fun t => r.V 0 t-r.W t) 0 b) : r ∈ SideEvent := by
  intro a b ha hab hb hosc
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hb0 : (0 : ℝ) < b := ha'.trans hab'
  have hbc : ((b : ℝ).toNNReal : ℝ) = b := Real.coe_toNNReal _ hb0.le
  have hosc' : ∀ u ≤ (b : ℝ).toNNReal, |r.W u-r.W 0| ≤ 1/80 := by
    intro u hu
    have hub : (u : ℝ) ≤ b := by rw [←hbc]; exact NNReal.coe_le_coe.2 hu
    have hcl : IsClosed {x : ℝ | |r.W x.toNNReal-r.W 0| ≤ 1/80} :=
      isClosed_le ((hA.cont.comp continuous_real_toNNReal).sub continuous_const).abs continuous_const
    have hd : Icc (0 : ℝ) b ⊆ closure (Icc (0 : ℝ) b ∩ range ((↑) : ℚ → ℝ)) := by
      have h1 : Ioo (0 : ℝ) b ⊆ closure (Ioo (0 : ℝ) b ∩ range ((↑) : ℚ → ℝ)) :=
        Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
      have h2 := closure_mono h1
      rw [closure_Ioo hb0.ne,closure_closure] at h2
      exact h2.trans (closure_mono (inter_subset_inter_left _ Ioo_subset_Icc_self))
    have h := closure_minimal (s := Icc (0 : ℝ) b ∩ range ((↑) : ℚ → ℝ)) (fun x hx => by
      obtain ⟨hx,q,rfl⟩ := hx
      exact hosc q hx) hcl (hd ⟨u.coe_nonneg,hub⟩)
    simpa only [mem_ofPred_eq,Real.toNNReal_coe] using h
  have hR := hrule _ (Real.toNNReal_pos.2 hb0) (by rw [hbc]; exact hb) hosc'
  let G : ℝ → ℝ := fun t => marginC (r.V 0 0-r.W 0) (radialCoverTip r.W t.toNNReal-r.W 0)
  have hG : Continuous G := (continuous_marginC _).comp
    (((continuous_coverTip hA).comp continuous_real_toNNReal).sub continuous_const)
  obtain ⟨m,hm,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab'.le) hG.continuousOn
  have hpos : 0 < G m := by
    by_contra! hle
    have h1 : |(radialCoverTip r.W m.toNNReal-r.W 0).im| ≤ 0 := (le_max_left _ _).trans hle
    have h2 := ((le_max_left _ _).trans (le_max_right |(radialCoverTip r.W m.toNNReal-r.W 0).im| _)).trans hle
    have h3 := ((le_max_right _ _).trans (le_max_right |(radialCoverTip r.W m.toNNReal-r.W 0).im| _)).trans hle
    have him : (radialCoverTip r.W m.toNNReal).im = 0 := by
      have := abs_nonpos_iff.1 h1
      simpa using this
    have hW0 : shiftW r.W 0 = r.W := N23_1Fin.shiftW_zero r.W
    have h4 := hR.2 m.toNNReal (Real.toNNReal_pos.2 (ha'.trans_le hm.1)) (Real.toNNReal_le_toNNReal hm.2)
      (radialCoverTip r.W m.toNNReal).re (by rw [hW0]; exact Complex.ext (by simp) (by simpa using him))
    simp only [Complex.sub_re,Complex.ofReal_re] at h2 h3
    rcases h4 with h4 | h4
    · linarith [h4.1]
    · linarith [h4.2]
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hpos
  refine ⟨n,fun t ht => ?_⟩
  rw [liftZ_eq hA]
  exact hn.le.trans (hmin ht)

theorem ae_mem_sideEvent {q ρ μ w x : ℝ} (hq : flowing q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2*π)) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, r ∈ SideEvent := by
  filter_upwards [ae_allGen (μ := μ) (w := w) hq.1 hρ hx,ae_forceEq (μ := μ) (w := w) hq.1 hρ hx,
    ae_radial_window_geometry (μ := μ) (w := w) hq hρ hx] with r hA hF hgeo
  exact mem_sideEvent hA fun b hb hbκ hosc => windowRule_zero hA hF.mem hgeo hb hbκ hosc

/-! ### Transfer to the plane ray -/

/-- The reciprocal law is the one-force law with the force moved by one
turn. -/
theorem radial_reciprocal_map {q ρ μ w v : ℝ} (hρ : -2 < ρ) (hx : v+2*π-w ∈ Icc 0 (2*π)) :
    (radial q μ (CircleWord.reciprocal w v ρ)).map (N20_1R.Sh (2*π)) = OneRadial q ρ μ w (v+2*π-w) := by
  have hone : CircleWord.one w (w+(v+2*π-w)) ρ = N20_1R.a1 w (v+2*π) ρ 0 := by
    change (⟨w,[(w+(v+2*π-w),ρ,0)]⟩ : CircleWord) = ⟨w,[(v+2*π,ρ,0)]⟩
    rw [show w+(v+2*π-w) = v+2*π by ring]
  have h1 : RadialLaw q μ (N20_1R.a1 w (v - -(2*π)) ρ 0) (OneRadial q ρ μ w (v+2*π-w)) := by
    rw [sub_neg_eq_add,←hone]
    exact OneUnique.radialLaw_radial hρ hx
  have h2 := N20_1R.radialLaw_shift (k := 1) (k' := 0) (by push_cast; ring) h1
  have hR : RadialLaw q μ (N20_1R.a1 w v ρ 1) (radial q μ (CircleWord.reciprocal w v ρ)) :=
    Classical.epsilon_spec ⟨_,h2⟩
  have h3 := N20_1R.radialLaw_shift (c := 2*π) (k := 0) (k' := 1) (v := v+2*π) (by push_cast; ring)
    (show RadialLaw q μ (N20_1R.a1 w (v+2*π-2*π) ρ 1) _ by rw [add_sub_cancel_right]; exact hR)
  rw [←hone] at h3
  exact OneUnique.radialLaw_unique hρ hx h3 (OneUnique.radialLaw_radial hρ hx)

/-- The reciprocal path at a cut with the force counted in the same turn as
in the one-force law. -/
def inn (a : PlaneRay) (s : ℝ) : Radial := N20_1R.Sh (2*π) (a.inward s)

theorem inn_W (a : PlaneRay) (s : ℝ) : (inn a s).W = (a.inward s).W := rfl

theorem inn_V (a : PlaneRay) (s : ℝ) (t : ℝ≥0) : (inn a s).V 0 t-(inn a s).W t = 2*π-a.X (s+t) := by
  simp only [inn,N20_1R.Sh,PlaneRay.inward,ite_true]
  ring

/-- Any measurable radial event which holds for every one-force law holds for
the reciprocal paths at all rational cuts. -/
theorem ae_inn_mem {q ρ μ : ℝ} (hρ : -2 < ρ) {P : Measure PlaneRay} (hP : PlaneLaw q ρ μ P)
    {S : Set Radial} (hS : MeasurableSet S)
    (hr : ∀ w x, x ∈ Icc (0 : ℝ) (2*π) → ∀ᵐ r ∂OneRadial q ρ (-μ) w x, r ∈ S) :
    ∀ᵐ a ∂P, ∀ s : ℚ, inn a (s : ℝ) ∈ S := by
  obtain ⟨-,hgen,hall⟩ := hP
  refine ae_all_iff.2 fun s => ?_
  obtain ⟨-,-,-,-,-,-,hK⟩ := hall (s : ℝ)
  have hm := N20_1R.measurable_Sh (2*π)
  let B : Set Radial := N20_1R.Sh (2*π) ⁻¹' Sᶜ
  have hBm : MeasurableSet B := hm hS.compl
  have h1 := hK univ B MeasurableSet.univ hBm
  have hnull : P {a | a.inward (s : ℝ) ∈ B} = 0 := by
    have he : {a : PlaneRay | a.inward (s : ℝ) ∈ B} =
        {a | a.record ρ (s : ℝ) ∈ univ ∧ a.inward (s : ℝ) ∈ B} := by ext a; simp
    rw [he]
    refine h1.trans ?_
    rw [preimage_univ,Measure.restrict_univ,lintegral_congr_ae (g := fun _ => 0) ?_,lintegral_zero]
    filter_upwards [hgen] with a ha
    obtain ⟨-,-,-,hs⟩ := ha.1 (s : ℝ)
    have hX := (hs (s : ℝ) le_rfl).1
    have hx : a.v (s : ℝ)+2*π-a.w (s : ℝ) ∈ Icc 0 (2*π) := by
      unfold PlaneRay.v
      unfold fullTurn at hX
      constructor <;> linarith [hX.1,hX.2]
    calc radial q (-μ) (CircleWord.reciprocal (a.w s) (a.v s) ρ) B
      _ = ((radial q (-μ) (CircleWord.reciprocal (a.w s) (a.v s) ρ)).map (N20_1R.Sh (2*π))) Sᶜ :=
        (Measure.map_apply hm hS.compl).symm
      _ = OneRadial q ρ (-μ) (a.w s) (a.v s+2*π-a.w s) Sᶜ := by rw [radial_reciprocal_map hρ hx]
      _ = 0 := by
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [hr (a.w s) _ hx] with r h1 h2
        exact h2 h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with a ha
  by_contra hn
  exact ha hn

end IGBlueprint.Lib.N28_1Fin
