import IGBlueprint.Lib.N28_1FinSide
import IGBlueprint.Lib.N21_3Third
import IGBlueprint.Lib.N21_3Drive

/-! The almost sure properties of the plane ray used for its loops, and the
flow equations of the reciprocal paths at all real cuts. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin

/-- The properties of one sample. -/
structure GoodPlane (e : PlaneRay) : Prop where
  gen : e.generated
  ne : ∀ t, e.η t ≠ 0
  lift : ∃ l : ℝ → ℂ, Continuous l ∧ Function.Injective l ∧ ∀ t, Complex.exp (l t) = e.η t
  passive : ∀ c, N21_3.PassiveFrom e.U e.X c
  simple : ∀ s : ℚ, (e.inward (s : ℝ)).W ∈ SimpleLiftEvent
  side : ∀ s : ℚ, inn e (s : ℝ) ∈ SideEvent

theorem ae_goodPlane {p : Seed} (hp : p.good) (hq : p.q < 4) : ∀ᵐ e ∂p.rayLaw, GoodPlane e := by
  have hP := N24_5.planeLaw_rayLaw hp
  filter_upwards [ae_injective_logLift hp hq,N21_3.ae_passive p hp,
    ae_inward_mem hp.2 hP measurableSet_simpleLiftEvent fun w x hx =>
      ae_mem_simpleLiftEvent (μ := -p.μ) (w := w) ⟨hp.1,hq⟩ hp.2 hx,
    ae_inn_mem hp.2 hP measurableSet_sideEvent fun w x hx =>
      ae_mem_sideEvent (μ := -p.μ) (w := w) ⟨hp.1,hq⟩ hp.2 hx] with e h1 h2 h3 h4
  exact ⟨h1.1,h1.2.1,h1.2.2,h2.2,h3,h4⟩

theorem cis_inward (e : PlaneRay) (s : ℝ) (t : ℝ≥0) : cis ((e.inward s).W t) = cis (-e.U (s+t)) := by
  have h := N21_3.cis_neg_inward e s t
  have hc (x : ℝ) : cis (-x) = (cis x)⁻¹ := by
    unfold cis
    rw [←Complex.exp_neg]
    congr 1
    push_cast
    ring
  rw [hc] at h
  rw [hc,←h,inv_inv]

/-- Later parts of a reciprocal driver are the later reciprocal driver, up to
whole turns. -/
theorem shift_inward (e : PlaneRay) (s : ℝ) (u : ℝ≥0) :
    ∃ k : ℤ, ∀ t, shiftW (e.inward s).W u t = (e.inward (s+u)).W t+2*π*k := by
  have h0 : cis (shiftW (e.inward s).W u 0) = cis ((e.inward (s+u)).W 0) := by
    simp only [shiftW,add_zero]
    rw [cis_inward,cis_inward]
    simp
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h0
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,
    add_zero,Complex.add_im,Complex.intCast_re,Complex.intCast_im,zero_mul,Complex.mul_re,Complex.re_ofNat,
    Complex.im_ofNat,sub_zero] at him
  refine ⟨k,fun t => ?_⟩
  have h1 : shiftW (e.inward s).W u t = shiftW (e.inward s).W u 0-(e.U (s+u+t)-e.U (s+u)) := by
    simp only [shiftW,PlaneRay.inward,add_zero]
    push_cast
    rw [show s+((u : ℝ)+t) = s+u+t by ring]
    ring
  have h2 : (e.inward (s+u)).W t = (e.inward (s+u)).W 0-(e.U (s+u+t)-e.U (s+u)) := by
    simp only [PlaneRay.inward,NNReal.coe_zero,add_zero,sub_self,sub_zero]
  rw [h1,h2,him]
  ring

variable {e : PlaneRay}

/-- All restarts of a reciprocal path are generated. -/
theorem inward_allGen (hg : e.generated) (s : ℝ) : AllGen (e.inward s).W := by
  have hgen (s : ℝ) (t : ℝ≥0) : diskGenerated (e.inward s).W t := by
    obtain ⟨-,hv,hl⟩ := N29_1.inward_good_at hg s
    exact hv.2 t (by rw [hl]; exact ENNReal.coe_lt_top)
  have hc (u : ℝ≥0) (t : ℝ≥0) : cis (shiftW (e.inward s).W u t) = cis ((e.inward (s+u)).W t) := by
    obtain ⟨k,hk⟩ := shift_inward e s u
    rw [hk,cis_add_turn]
  refine ⟨(N29_1.inward_good_at hg s).1,fun u t => ?_,fun u => ?_⟩
  · exact (N20_0.diskGenerated_of_cis (hc u) t).2 (hgen (s+u) t)
  · rw [(N20_0.radial_geometry_of_cis (hc u)).2.2.2]
    obtain ⟨-,hv,hl⟩ := N29_1.inward_good_at hg (s+u)
    have h : {v : ℝ≥0 | (v : ℝ≥0∞) < (e.inward (s+u)).life} = univ := by ext v; simp [hl]
    exact continuousOn_univ.1 (h ▸ hv.1)

/-- The angle from the driver to the force in the reciprocal chart. -/
def gapOf (e : PlaneRay) (s : ℝ) (t : ℝ≥0) : ℝ := 2*π-e.X (s+t)

theorem inward_W0 (e : PlaneRay) (s : ℝ) : (e.inward s).W 0 = e.w s := by
  simp only [PlaneRay.inward,NNReal.coe_zero,add_zero,sub_self,sub_zero]

theorem inward_forceEq {s : ℝ} (h : N21_3.PassiveFrom e.U e.X s) : ForceEq (e.inward s).W (gapOf e s) := by
  obtain ⟨h1,-,h3⟩ := h
  refine ⟨continuous_const.sub h1,fun t => ?_,fun t => N21_3.noCollisionTime_reflect (h3 t).2.1,fun t => ?_⟩
  · have h4 := (h3 t).1
    simp only [gapOf]
    constructor <;> linarith [h4.1,h4.2]
  · have h4 := (h3 t).2.2
    simp only [Real.sqrt_one,one_mul,NNReal.coe_zero,add_zero,mul_zero,zero_mul,sub_zero,zero_add] at h4
    have h5 : cotInt (gapOf e s) t = -cotInt (fun t : ℝ≥0 => e.X (s+t)) t := by
      unfold cotInt gapOf
      rw [←intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ => ?_
      exact N21_3.cot_two_pi_sub _
    rw [h5]
    simp only [gapOf,PlaneRay.inward,NNReal.coe_zero,add_zero,sub_self,sub_zero]
    linarith

theorem abs_window_ge {f : ℝ → ℝ} (hf : Continuous f) {a b : ℚ} (hab : (a : ℝ) < b) {m : ℝ}
    (h : ∀ t : ℚ, (t : ℝ) ∈ Icc (a : ℝ) b → m ≤ f t) {t : ℝ} (ht : t ∈ Icc (a : ℝ) b) : m ≤ f t := by
  have hd : Icc (a : ℝ) b ⊆ closure (Icc (a : ℝ) b ∩ range ((↑) : ℚ → ℝ)) := by
    have h1 : Ioo (a : ℝ) b ⊆ closure (Ioo (a : ℝ) b ∩ range ((↑) : ℚ → ℝ)) :=
      Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
    have h2 := closure_mono h1
    rw [closure_Ioo hab.ne,closure_closure] at h2
    exact h2.trans (closure_mono (inter_subset_inter_left _ Ioo_subset_Icc_self))
  exact closure_minimal (s := Icc (a : ℝ) b ∩ range ((↑) : ℚ → ℝ)) (fun x hx => by
    obtain ⟨hx,q,rfl⟩ := hx
    exact h q hx) (isClosed_le continuous_const hf) (hd ht)

theorem continuous_U (hg : e.generated) : Continuous e.U := continuous_iff_continuousAt.2 fun t =>
  ((hg (t+1)).2.1 t (by simp)).continuousAt (Iic_mem_nhds (by linarith))

theorem exists_rat_between_add (c : ℝ) {a b : ℝ} (hab : a < b) : ∃ q : ℚ, a < c+q ∧ c+q < b := by
  obtain ⟨q,h1,h2⟩ := exists_rat_btwn (show a-c < b-c by linarith)
  exact ⟨q,by linarith,by linarith⟩

/-- **Contacts are strictly beyond the force** at every real cut. -/
theorem inward_sideRule (h : GoodPlane e) (s : ℝ) : SideRule (e.inward s).W (gapOf e s) := by
  intro v hv ε hε
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 hv
  have hUc := continuous_U h.gen
  obtain ⟨δ,hδ,hosc⟩ := Metric.continuousAt_iff.1 (hUc.continuousAt (x := s+v)) (1/160) (by norm_num)
  let δ' := min (δ/2) (min ((1/80)^2/2) (min (ε/2) (v/2)))
  have hδ' : 0 < δ' := by positivity
  have hδ1 : δ' < δ := (min_le_left _ _).trans_lt (by linarith)
  have hδ2 : 2*δ' ≤ (1/80)^2 := by
    have : δ' ≤ (1/80)^2/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδ3 : δ' < ε := ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
  have hδ4 : δ' < v := ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (by linarith)
  obtain ⟨c,hc1,hc2⟩ := exists_rat_btwn (show s+v-δ' < s+v by linarith)
  obtain ⟨b,hb1,hb2⟩ := exists_rat_btwn (show s+v-c < δ' by linarith)
  obtain ⟨a,ha1,ha2⟩ := exists_rat_btwn (show (0 : ℝ) < s+v-c by linarith)
  have hosc2 (x : ℝ) (h1 : (c : ℝ) ≤ x) (h2 : x ≤ c+b) : |e.U x-e.U c| ≤ 1/80 := by
    have h3 := hosc (x := x) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    have h4 := hosc (x := (c : ℝ)) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq] at h3 h4
    have h5 := abs_sub_le (e.U x) (e.U (s+v)) (e.U c)
    rw [abs_sub_comm (e.U (s+v))] at h5
    linarith
  have hA := inward_allGen h.gen s
  have hAc := inward_allGen h.gen (c : ℝ)
  let r : ℝ≥0 := ⟨c-s,by linarith⟩
  have hr : (r : ℝ) = c-s := rfl
  have hrv : r < v := NNReal.coe_lt_coe.1 (by rw [hr]; linarith)
  have hsr : s+(r : ℝ) = c := by rw [hr]; ring
  have hvr : ((v-r : ℝ≥0) : ℝ) = s+v-c := by rw [NNReal.coe_sub hrv.le,hr]; ring
  refine ⟨r,hrv,by rw [hr]; linarith,fun x hx => ?_⟩
  have hosc3 : ∀ u : ℝ≥0, (u : ℝ) ≤ b → |(e.inward (c : ℝ)).W u-(e.inward (c : ℝ)).W 0| ≤ 1/80 := by
    intro u hu
    have h1 : (e.inward (c : ℝ)).W u-(e.inward (c : ℝ)).W 0 = -(e.U (c+u)-e.U c) := by
      simp only [PlaneRay.inward,NNReal.coe_zero,add_zero,sub_self,sub_zero]
      ring
    rw [h1,abs_neg]
    exact hosc2 _ (by linarith [u.coe_nonneg]) (by linarith)
  have hab : (a : ℝ) < b := ha2.trans hb1
  obtain ⟨n,hn⟩ := h.side c a b (by exact_mod_cast ha1) (by exact_mod_cast hab) (by linarith) fun u hu =>
    hosc3 _ (by rw [Real.coe_toNNReal _ hu.1]; exact hu.2)
  have hV : (inn e c).V 0 0-(inn e c).W 0 = gapOf e s r := by
    rw [inn_V,gapOf,hsr,NNReal.coe_zero,add_zero]
  have hcont : Continuous fun t : ℝ => marginC (gapOf e s r) (radialCoverTip (e.inward (c : ℝ)).W t.toNNReal-(e.inward (c : ℝ)).W 0) :=
    (continuous_marginC _).comp (((continuous_coverTip hAc).comp continuous_real_toNNReal).sub continuous_const)
  have hm := abs_window_ge hcont hab (fun t ht => by
    have h1 := hn t ht
    rw [hV,inn_W,liftZ_eq hAc] at h1
    exact h1) (t := s+v-c) ⟨ha2.le,hb1.le⟩
  obtain ⟨k,hk⟩ := shift_inward e s r
  rw [hsr] at hk
  have htip := coverTip_add_turn hk hAc.cont (hAc.gen0 (v-r))
  have hW0 := hk 0
  simp only [shiftW,add_zero] at hW0
  have hvr' : (s+v-c).toNNReal = v-r := by rw [←hvr,Real.toNNReal_coe]
  rw [hvr'] at hm
  have hz : radialCoverTip (e.inward (c : ℝ)).W (v-r)-(e.inward (c : ℝ)).W 0 = ((x-(e.inward s).W r : ℝ) : ℂ) := by
    have h1 : radialCoverTip (e.inward (c : ℝ)).W (v-r) = (x : ℂ)-2*π*k := by rw [←hx,htip]; ring
    rw [h1,hW0]
    push_cast
    ring
  have hnear := radialCoverTip_small hAc.cont (hAc.gen0 (v-r)) (κ := 1/80) (by norm_num) le_rfl
    (by rw [hvr]; linarith) (fun u hu => hosc3 u (by
      have h1 := NNReal.coe_le_coe.2 hu
      rw [hvr] at h1
      linarith))
  rw [hz,Complex.norm_real,Real.norm_eq_abs] at hnear
  rw [hz] at hm
  unfold marginC at hm
  rw [Complex.ofReal_im,abs_zero,Complex.ofReal_re] at hm
  have hpos : (0 : ℝ) < 1/((n : ℝ)+1) := by positivity
  obtain ⟨h1,h2⟩ := abs_le.1 hnear
  have hpi := Real.pi_gt_three
  rcases lt_max_iff.1 (hpos.trans_le hm) with h3 | h3
  · exact absurd h3 (lt_irrefl _)
  · rcases lt_max_iff.1 h3 with h4 | h4
    · exact Or.inl ⟨by linarith,by linarith⟩
    · exact Or.inr ⟨by linarith,by linarith⟩

/-- The lifted reciprocal strand is simple at every real cut. -/
theorem inward_coverTip_injective (h : GoodPlane e) (s : ℝ) :
    Function.Injective (radialCoverTip (e.inward s).W) := by
  obtain ⟨c,-,hc⟩ := exists_rat_btwn (show s-1 < s by linarith)
  have hAc := inward_allGen h.gen (c : ℝ)
  have hA := inward_allGen h.gen s
  let r : ℝ≥0 := ⟨s-c,by linarith⟩
  have hcr : (c : ℝ)+(r : ℝ) = s := by change (c : ℝ)+(s-c) = s; ring
  have hi := injective_of_mem (L := fun t => Complex.I*radialCoverTip (e.inward (c : ℝ)).W t) hAc.cont hAc.gen0
    (continuous_const.mul (continuous_coverTip hAc)) (fun t => radialCoverTip_exp hAc.cont (hAc.gen0 t)) (h.simple c)
  obtain ⟨k,hk⟩ := shift_inward e c r
  rw [hcr] at hk
  intro a b hab
  have h1 (a : ℝ≥0) := coverTip_step hAc (le_self_add : r ≤ r+a)
  simp only [add_tsub_cancel_left,coverTip_add_turn hk hA.cont (hA.gen0 _)] at h1
  have h2 : Complex.I*radialCoverTip (e.inward (c : ℝ)).W (r+a) = Complex.I*radialCoverTip (e.inward (c : ℝ)).W (r+b) := by
    rw [h1 a,h1 b,hab]
  exact add_left_cancel (hi h2)

end IGBlueprint.Lib.N28_1Fin
