import IGBlueprint.Lib.N24_3FinFam
import IGBlueprint.Lib.N30_1PastRadial
import IGBlueprint.Lib.N29_1Near

/-! # Node 24.3: transitions along a ray and the image clock

Transitions between nested hulls compose and are unique. Those of a geometric ray are its inward
radial maps; short ones open only boundary points near the driver. The capacity of the image trace
is a continuous strictly increasing clock tending to `-∞`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)
open IGBlueprint.Lib.N24_5Scale (cis_add cis_fracTurn)

theorem closed_of_open {ψ φ : ℂ → ℂ} (h1 : ContinuousOn ψ (closedBall 0 1)) (h2 : ContinuousOn φ (closedBall 0 1))
    (h : ∀ y : ℂ, ‖y‖ < 1 → ψ y = φ y) {y : ℂ} (hy : ‖y‖ ≤ 1) : ψ y = φ y := by
  have h3 : EqOn ψ φ (ball 0 1) := fun y hy => h y (by simpa using hy)
  exact h3.of_subset_closure h1 h2 ball_subset_closedBall (by rw [closure_ball _ one_ne_zero]) (by simpa using hy)

namespace Trans
variable {K₁ K₂ K₃ : Set ℂ} {ψ φ : ℂ → ℂ}

theorem comp (t : Trans K₁ K₂ ψ) (s : Trans K₂ K₃ φ) : Trans K₁ K₃ (fun y => ψ (φ y)) where
  cont := t.cont.comp s.cont fun y hy => by simpa using s.le (by simpa using hy)
  maps y hy := t.maps _ (s.maps y hy)
  zero := by rw [s.zero,t.zero]
  ne y hy h0 := t.ne _ (s.le hy) (s.ne y hy h0)
  rel y hy h0 := by rw [t.rel _ (s.le hy) (s.ne y hy h0),s.rel y hy h0]

theorem refl (K : Set ℂ) : Trans K K (fun y => y) :=
  ⟨continuousOn_id,fun _ h => h,rfl,fun _ _ h => h,fun _ _ _ => rfl⟩

theorem unique (h : Hull K₁) (t : Trans K₁ K₂ ψ) (s : Trans K₁ K₂ φ) {y : ℂ} (hy : ‖y‖ ≤ 1) : ψ y = φ y := by
  refine closed_of_open t.cont s.cont (fun y hy => ?_) hy
  rcases eq_or_ne y 0 with rfl | h0
  · rw [t.zero,s.zero]
  · rw [t.eq_J h (mem_punc.2 ⟨hy,h0⟩),s.eq_J h (mem_punc.2 ⟨hy,h0⟩)]

theorem diskStep (h₁ : Hull K₁) (h₂ : Hull K₂) (t : Trans K₁ K₂ ψ) : DiskStep ψ (capOf K₂ - capOf K₁) := by
  have hd := t.diff h₁ h₂
  refine ⟨hd,t.cont,t.maps,t.zero,t.ne,?_⟩
  have hb : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ one_pos
  have h0 : HasDerivAt ψ (deriv ψ 0) 0 := (hd.differentiableAt hb).hasDerivAt
  have hR : HasDerivAt (R K₁) (deriv (R K₁) 0) (ψ 0) := by
    rw [t.zero]; exact (h₁.R_diff.differentiableAt hb).hasDerivAt
  have hR₂ : HasDerivAt (R K₂) (deriv (R K₂) 0) 0 := (h₂.R_diff.differentiableAt hb).hasDerivAt
  have h1 : (fun y => R K₁ (ψ y)) =ᶠ[𝓝 0] R K₂ := by
    filter_upwards [hb] with y hy
    have hy1 : ‖y‖ < 1 := by simpa using hy
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [t.zero,h₁.R_zero,h₂.R_zero]
    · rw [h₁.R_eq (mem_punc.2 ⟨t.maps y hy1,t.ne y hy1.le hy0⟩),h₂.R_eq (mem_punc.2 ⟨hy1,hy0⟩),t.rel y hy1.le hy0]
  have h2 := (hR.comp (0 : ℂ) h0).unique (hR₂.congr_of_eventuallyEq h1)
  rw [h₁.R_deriv,h₂.R_deriv] at h2
  rw [show -(capOf K₂ - capOf K₁) = capOf K₁ + -capOf K₂ by ring,Real.exp_add,Complex.ofReal_mul,← h2,← mul_assoc,
    ← Complex.ofReal_mul,← Real.exp_add]
  simp

/-- Equal capacities force equal exterior domains. -/
theorem ext_eq (h₁ : Hull K₁) (h₂ : Hull K₂) (t : Trans K₁ K₂ ψ) (hc : capOf K₂ = capOf K₁) : ext K₂ = ext K₁ := by
  have s := t.diskStep h₁ h₂
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hder : deriv ψ 0 = 1 := by rw [s.der,hc]; simp
  have h1 := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div (f := ψ) (c := 0) (z₀ := 0) (R₁ := 1) (R₂ := 1) s.diff
    (fun y hy => by rw [s.zero]; simpa using (s.maps y (by simpa using hy)).le) h0 (by rw [dslope_same,hder]; simp)
  have h2 : ∀ y ∈ (puncDisc : Set ℂ), F K₂ y = F K₁ y := fun y hy => by
    have h3 := mem_punc.1 hy
    have h4 : ψ y = y := by
      have := h1 (show y ∈ ball (0 : ℂ) 1 by simpa using h3.1)
      simpa [s.zero,hder] using this
    rw [← t.rel y h3.1.le h3.2,h4]
  rw [← h₁.F_image,← h₂.F_image]
  exact image_congr h2

end Trans

theorem capOf_congr {K K' : Set ℂ} (h : ext K = ext K') : capOf K = capOf K' := by
  have h1 : unboundedComp K = unboundedComp K' := by
    have hp : ∀ K : Set ℂ, pole ∈ (pt '' K)ᶜ := fun K => by
      rintro ⟨z,-,hz⟩; exact OnePoint.coe_ne_infty z hz
    have hu : ∀ K : Set ℂ, pole ∈ unboundedComp K := fun K => mem_connectedComponentIn (hp K)
    ext x
    induction x using OnePoint.rec with
    | infty => exact iff_of_true (hu K) (hu K')
    | coe z => exact Set.ext_iff.1 h z
  unfold capOf reciprocalDisk
  rw [h1]

/-- Capacity is at most the radius. -/
theorem Hull.cap_le {K : Set ℂ} (h : Hull K) {ρ : ℝ} (hρ : K ⊆ closedBall 0 ρ) : Real.exp (capOf K) ≤ ρ := by
  set e : ℂ := (Real.exp (capOf K) : ℂ)
  let k : ℂ → ℂ := fun w => if w = 0 then e else w*F K w
  have hk0 : k 0 = e := ite_eq_left rfl
  have hk : ∀ w : ℂ, w ≠ 0 → k w = w*F K w := fun w hw => ite_eq_right hw
  have hest : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖k w - e‖ ≤ 5*Real.exp (capOf K)*‖w‖ := fun w hw => by
    rcases eq_or_ne w 0 with rfl | h0
    · simp [hk0]
    · have h1 : k w - e = w*(F K w - e/w) := by rw [hk w h0]; field_simp
      rw [h1,norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (h.F_est hw h0) (norm_nonneg _)
  have hc0 : ContinuousAt k 0 := by
    rw [ContinuousAt,hk0,tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun w : ℂ => 5*Real.exp (capOf K)*‖w‖) (𝓝 0) (𝓝 0) := by
      have := (continuous_norm (E := ℂ)).tendsto 0 |>.const_mul (5*Real.exp (capOf K))
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with w hw using hest w (by simpa using hw)
  have hcont : ContinuousOn k (closedBall 0 1) := fun w hw => by
    rcases eq_or_ne w 0 with rfl | h0
    · exact hc0.continuousWithinAt
    · have h1 : ContinuousWithinAt (fun w => w*F K w) (closedBall 0 1) w := by
        refine continuousWithinAt_id.mul ((h.F_cont w ⟨hw,h0⟩).mono_of_mem_nhdsWithin ?_)
        exact inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds h0)
      refine h1.congr_of_eventuallyEq ?_ (hk w h0)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds h0)] with v hv using hk v hv
  have hd : DifferentiableOn ℂ k (ball 0 1) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds 0 one_pos)).1 ⟨fun w hw => ?_,hc0⟩
    have hp : w ∈ (puncDisc : Set ℂ) := mem_punc.2 ⟨by simpa using hw.1,hw.2⟩
    have h1 := differentiableAt_id.mul (h.F_diff.differentiableAt (N21_3.isOpen_puncDisc.mem_nhds hp))
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_compl_singleton.mem_nhds hw.2] with v hv using hk v hv
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1) (f := k) (C := ρ) isBounded_ball
    ⟨hd,by rw [closure_ball _ one_ne_zero]; exact hcont⟩ (fun w hw => by
      rw [frontier_ball _ one_ne_zero,mem_sphere_zero_iff_norm] at hw
      have h0 : w ≠ 0 := by rintro rfl; simp at hw
      rw [hk w h0,norm_mul,hw,one_mul]
      simpa using hρ (h.F_circle hw)) (z := 0) (subset_closure (mem_ball_self one_pos))
  rw [hk0,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  exact h1

/-! ### Transitions of a ray -/

theorem cis_neg_frac (x : ℝ) : cis (-fracTurn x) = cis (-x) := by rw [← conj_cis,cis_fracTurn,conj_cis]

theorem cis_inward (e : PlaneRay) (s : ℝ) (t : ℝ≥0) : cis ((e.inward s).W t) = cis (-e.U (s+t)) := by
  show cis (-fracTurn (e.U s) - (e.U (s+t) - e.U s)) = _
  rw [sub_eq_add_neg,cis_add,cis_neg_frac,← cis_add]; congr 1; ring

def psi (e : PlaneRay) (s t : ℝ) : ℂ → ℂ := radialInv (e.inward s).W (t-s).toNNReal

variable {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T)
include hg

theorem inward_cont {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) :
    ContinuousOn (fun r : ℝ => (e.inward s).W r.toNNReal) (Icc 0 ((t-s).toNNReal : ℝ)) := by
  rw [Real.coe_toNNReal _ (sub_nonneg.2 hst)]
  have h1 : ContinuousOn (fun r : ℝ => e.w s - (e.U (s+r) - e.U s)) (Icc 0 (t-s)) :=
    continuousOn_const.sub ((hg.2.1.comp (continuous_const.add continuous_id).continuousOn fun r hr => by
      show s+r ≤ T; linarith [hr.2]).sub continuousOn_const)
  refine h1.congr fun r hr => ?_
  show e.w s - (e.U (s+(r.toNNReal : ℝ)) - e.U s) = _
  rw [Real.coe_toNNReal _ hr.1]

theorem step_e {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) :
    diskGenerated (e.inward s).W (t-s).toNNReal ∧
    e.inv s (pt ((e.inward s).tip (t-s).toNNReal)) = pt (e.η t) ∧
    ∀ z ∈ closure D, e.inv t (pt z) = e.inv s (pt (psi e s t z)) := by
  have h1 : s + ((t-s).toNNReal : ℝ) = t := by rw [Real.coe_toNNReal _ (sub_nonneg.2 hst)]; ring
  have h2 := (hg.2.2.2 s (hst.trans ht)).2.2.2 (t-s).toNNReal (by rw [h1]; exact ht)
  obtain ⟨h3,h4,h5⟩ := h2
  rw [h1] at h4 h5
  exact ⟨h3,h4,h5⟩

theorem trans_e {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) : Trans (e.trace s) (e.trace t) (psi e s t) := by
  obtain ⟨h1,-,h3⟩ := step_e hg hst ht
  have hs := hull_trace hg (hst.trans ht)
  have ht' := hull_trace hg ht
  have hc := inward_cont hg hst ht
  have hcont : ContinuousOn (psi e s t) (closedBall 0 1) := by rw [← closure_D]; exact h1.1
  have hmaps : ∀ y : ℂ, ‖y‖ < 1 → ‖psi e s t y‖ < 1 := fun y hy => by
    have h4 := h1.2.2.1.mapsTo (show y ∈ D by show y ∈ ball _ _; simpa using hy)
    have h5 : psi e s t y ∈ ball (0 : ℂ) 1 := RadSew.radialDomain_subset_D h4
    simpa using h5
  have hle : ∀ y : ℂ, ‖y‖ ≤ 1 → ‖psi e s t y‖ ≤ 1 := fun y hy => by
    have h4 : MapsTo (psi e s t) (closure (ball 0 1)) (closure (ball 0 1)) :=
      MapsTo.closure_of_continuousOn (fun y hy => by simpa using hmaps y (by simpa using hy))
        (by rw [closure_ball _ one_ne_zero]; exact hcont)
    rw [closure_ball _ one_ne_zero] at h4
    simpa using h4 (show y ∈ closedBall 0 1 by simpa using hy)
  have hrel : ∀ y : ℂ, ‖y‖ ≤ 1 → mapOf (e.trace t) (pt y) = mapOf (e.trace s) (pt (psi e s t y)) := fun y hy => by
    rw [mapOf_trace hg ht,mapOf_trace hg (hst.trans ht)]
    exact h3 y (by rw [closure_D]; simpa using hy)
  have hne : ∀ y : ℂ, ‖y‖ ≤ 1 → y ≠ 0 → psi e s t y ≠ 0 := fun y hy h0 h => by
    have h4 := hrel y hy
    rw [h,hs.spec.2.1,ht'.mapOf_eq hy h0] at h4
    exact OnePoint.coe_ne_infty _ h4
  refine ⟨hcont,hmaps,radialInv_zero hc,hne,fun y hy h0 => ?_⟩
  have h4 := hrel y hy
  rw [ht'.mapOf_eq hy h0,hs.mapOf_eq (hle y hy) (hne y hy h0)] at h4
  exact (OnePoint.coe_injective h4).symm

theorem tip_e {s t : ℝ} (hst : s ≤ t) (ht : t ≤ T) : F (e.trace s) (psi e s t (cis (-e.U t))) = e.η t := by
  obtain ⟨-,h2,-⟩ := step_e hg hst ht
  have h1 : s + ((t-s).toNNReal : ℝ) = t := by rw [Real.coe_toNNReal _ (sub_nonneg.2 hst)]; ring
  have h3 : (e.inward s).tip (t-s).toNNReal = psi e s t (cis (-e.U t)) := by
    show radialInv _ _ (cis _) = _
    rw [cis_inward,h1]; rfl
  have tr := trans_e hg hst ht
  have hn := norm_cis' (-e.U t)
  have h0 : cis (-e.U t) ≠ 0 := by intro h; simp [h] at hn
  rw [h3,← mapOf_trace hg (hst.trans ht),(hull_trace hg (hst.trans ht)).mapOf_eq (tr.le hn.le) (tr.ne _ hn.le h0)] at h2
  exact OnePoint.coe_injective h2

theorem F_driver {s : ℝ} (hs : s ≤ T) : F (e.trace s) (cis (-e.U s)) = e.η s := by
  have h1 := tip_e hg le_rfl hs
  have h2 := (trans_e hg le_rfl hs).unique (hull_trace hg hs) (Trans.refl _) (norm_cis' (-e.U s)).le
  rwa [h2] at h1

theorem psi_comp {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) (hw : w ≤ T) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    psi e u w y = psi e u v (psi e v w y) :=
  (trans_e hg (huv.trans hvw) hw).unique (hull_trace hg (huv.trans (hvw.trans hw)))
    ((trans_e hg huv (hvw.trans hw)).comp (trans_e hg hvw hw)) hy

theorem psi_near {u v κ : ℝ} (huv : u ≤ v) (hv : v ≤ T) (hκ : 0 < κ) (hκ4 : κ ≤ 1/4) (hd : v-u ≤ κ^2)
    (hosc : ∀ r ∈ Icc u v, |e.U r - e.U u| ≤ κ) {y : ℂ} (hy : ‖y‖ ≤ 1) : ‖psi e u v y - y‖ ≤ 20*κ := by
  set c := (v-u).toNNReal
  have hc : (c : ℝ) = v-u := Real.coe_toNNReal _ (sub_nonneg.2 huv)
  let W' : Angle := fun t => (e.inward u).W (min t c)
  have hW' : Continuous W' := by
    have h1 := inward_cont hg huv hv
    have h2 : Continuous fun t : ℝ≥0 => ((min t c : ℝ≥0) : ℝ) := by fun_prop
    have h3 := h1.comp_continuous h2 fun t => ⟨NNReal.coe_nonneg _,NNReal.coe_le_coe.2 (min_le_right _ _)⟩
    refine h3.congr fun t => ?_
    simp only [Function.comp_def,Real.toNNReal_coe,W']
  have heq : radialInv W' c = psi e u v :=
    (N30_1PastRadial.radial_congr_past (fun t ht => by simp only [W']; rw [min_eq_left ht.2])).2.2.1
  have h1 := N29_1.radialInv_near_of_osc hW' hκ hκ4 (by rw [hc]; exact hd) (fun r hr => by
    have hrc : r.toNNReal ≤ c := Real.toNNReal_le_iff_le_coe.2 hr.2
    simp only [W',min_eq_left hrc,min_eq_left (zero_le (a := c))]
    show |e.w u - (e.U (u+(r.toNNReal : ℝ)) - e.U u) - (e.w u - (e.U (u+((0 : ℝ≥0) : ℝ)) - e.U u))| ≤ κ
    rw [Real.coe_toNNReal _ hr.1,NNReal.coe_zero,add_zero]
    have := hosc (u+r) ⟨by linarith [hr.1],by linarith [hr.2,hc]⟩
    rw [← abs_neg] at this
    convert this using 2; ring)
  rw [heq] at h1
  have h2 : MapsTo (fun y => psi e u v y - y) (closure (ball 0 1)) (closure (closedBall 0 (20*κ))) :=
    MapsTo.closure_of_continuousOn (fun y hy => by simpa using h1 y hy)
      (by rw [closure_ball _ one_ne_zero]; exact (trans_e hg huv hv).cont.sub continuousOn_id)
  rw [closure_ball _ one_ne_zero,isClosed_closedBall.closure_eq] at h2
  simpa using h2 (show y ∈ closedBall 0 1 by simpa using hy)

/-- Uniform oscillation of the driver on short intervals ending at a fixed time. -/
theorem osc_e {v : ℝ} (hv : v ≤ T) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > 0, ∀ u r, v-δ < u → u ≤ v → r ∈ Icc u v → |e.U r - e.U u| ≤ κ := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousWithinAt_iff.1 (hg.2.1 v hv) (κ/2) (half_pos hκ)
  refine ⟨δ,hδ,fun u r h1 h2 h3 => ?_⟩
  have h4 := h (x := r) (h3.2.trans hv) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [h3.1,h3.2])
  have h5 := h (x := u) (h2.trans hv) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  have h6 := dist_triangle_right (e.U r) (e.U u) (e.U v)
  rw [← Real.dist_eq]; linarith

/-- Boundary points opened by a short transition are near the driver. -/
theorem loc_e {v : ℝ} (hv : v ≤ T) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ u, u ≤ v → v-u < δ → ∀ x : ℂ, ‖x‖ = 1 →
    ‖psi e u v x‖ < 1 → ‖x-cis (-e.U v)‖ < ε := by
  obtain ⟨κ,hκ,hκ4,hκε⟩ : ∃ κ > 0, κ ≤ 1/4 ∧ 43*κ < ε :=
    ⟨min (1/4) (ε/44),by positivity,min_le_left _ _,by have := min_le_right (1/4) (ε/44); linarith⟩
  obtain ⟨δ,hδ,hosc⟩ := osc_e hg hv hκ
  refine ⟨min δ (κ^2),by positivity,fun u huv hd x hx hlt => ?_⟩
  have hd1 : v-u < δ := hd.trans_le (min_le_left _ _)
  have hd2 : v-u < κ^2 := hd.trans_le (min_le_right _ _)
  have hu := hull_trace hg (huv.trans hv)
  have hvH := hull_trace hg hv
  have tr := trans_e hg huv hv
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hp : psi e u v x ∈ (puncDisc : Set ℂ) := mem_punc.2 ⟨hlt,tr.ne x hx.le hx0⟩
  have h1 : F (e.trace u) (psi e u v x) ∈ e.trace v := by rw [tr.rel x hx.le hx0]; exact hvH.F_circle hx
  have h2 := Hull.ext_disjoint (hu.F_mem hp)
  obtain ⟨r,hr,hr'⟩ : ∃ r ∈ Icc u v, e.η r = F (e.trace u) (psi e u v x) := by
    rcases h1 with h1 | ⟨r,hr,hr'⟩
    · exact absurd (h1 ▸ hu.zero) h2
    · refine ⟨r,⟨?_,hr⟩,hr'⟩
      by_contra! h
      exact h2 (hr' ▸ mem_insert_of_mem _ ⟨r,h.le,rfl⟩)
  have hrT := hr.2.trans hv
  have hn := norm_cis' (-e.U r)
  have h0 : cis (-e.U r) ≠ 0 := by intro h; simp [h] at hn
  have trr := trans_e hg hr.1 hrT
  have h3 := tip_e hg hr.1 hrT
  have h4 : psi e u r (cis (-e.U r)) ∈ (puncDisc : Set ℂ) := by
    refine mem_punc.2 ⟨lt_of_le_of_ne (trr.le hn.le) fun h => ?_,trr.ne _ hn.le h0⟩
    have := hu.F_circle h
    rw [h3,hr'] at this
    exact h2 this
  have h5 : psi e u r (cis (-e.U r)) = psi e u v x := hu.F_inj h4 hp (by rw [h3,hr'])
  have h6 := psi_near hg huv hv hκ hκ4 hd2.le (fun r hr => hosc u r (by linarith) huv hr) hx.le
  have h7 := psi_near hg hr.1 hrT hκ hκ4 (by linarith [hr.2]) (fun r' hr'' => hosc u r' (by linarith) huv
    ⟨hr''.1,hr''.2.trans hr.2⟩) hn.le
  have h8 : ‖cis (-e.U r) - cis (-e.U v)‖ ≤ 2*κ := by
    have h9 : ‖cis (-e.U r) - cis (-e.U v)‖ ≤ |(-e.U r) - (-e.U v)| := by
      have h10 : cis (-e.U r) - cis (-e.U v) = cis (-e.U v)*(cis ((-e.U r)-(-e.U v)) - 1) := by
        rw [mul_sub,← cis_add,mul_one]; congr 2; ring
      rw [h10,norm_mul,norm_cis',one_mul]
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (-e.U r)-(-e.U v))
      rw [mul_comm] at this
      exact this
    have h11 := hosc u r (by linarith) huv hr
    have h12 := hosc u v (by linarith) huv ⟨huv,le_rfl⟩
    refine h9.trans ?_
    rw [abs_le] at *
    constructor <;> linarith [h11.1,h11.2,h12.1,h12.2]
  rw [h5] at h7
  calc _ = ‖-(psi e u v x - x) + (psi e u v x - cis (-e.U r)) + (cis (-e.U r) - cis (-e.U v))‖ := by congr 1; ring
    _ ≤ _ := norm_add₃_le
    _ < ε := by rw [norm_neg]; linarith

theorem hconv_trace {s : ℝ} (hs : s ≤ T) {u : ℕ → ℝ} (hu : ∀ n, u n ≤ T) (h : Tendsto u atTop (𝓝 s)) :
    HConv (fun n => e.trace (u n)) (e.trace s) := by
  intro ε hε
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousWithinAt_iff.1 (hg.2.2.1 s hs) (ε/2) (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.1 h δ hδ] with n hn
  rw [Real.dist_eq,abs_lt] at hn
  have key : ∀ r ≤ T, |r-s| < δ → dist (e.η r) (e.η s) < ε/2 := fun r hr h => hc hr h
  constructor
  · rintro z (rfl | ⟨r,hr,rfl⟩)
    · exact ⟨0,mem_insert _ _,by simpa using hε⟩
    · rcases le_or_gt r s with h1 | h1
      · exact ⟨_,mem_insert_of_mem _ ⟨r,h1,rfl⟩,by simpa using hε⟩
      · refine ⟨e.η s,mem_insert_of_mem _ ⟨s,self_mem_Iic,rfl⟩,(key r (hr.trans (hu n)) ?_).trans (half_lt_self hε)⟩
        have : r ≤ u n := hr
        rw [abs_lt]; constructor <;> linarith
  · rintro y (rfl | ⟨r,hr,rfl⟩)
    · exact ⟨0,mem_insert _ _,by simpa using hε⟩
    · rcases le_or_gt r (u n) with h1 | h1
      · exact ⟨_,mem_insert_of_mem _ ⟨r,h1,rfl⟩,by simpa using hε⟩
      · have hr' : r ≤ s := hr
        refine ⟨e.η (u n),mem_insert_of_mem _ ⟨u n,self_mem_Iic,rfl⟩,?_⟩
        have h2 := key (u n) (hu n) (abs_lt.2 hn)
        have h3 := key r (hr'.trans hs) (by rw [abs_lt]; constructor <;> linarith)
        have := dist_triangle_right (e.η (u n)) (e.η r) (e.η s)
        linarith

end IGBlueprint.Lib.N24_3Fin
