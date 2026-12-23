import IGBlueprint.Lib.N28_1FinClose

/-! Accesses of an exterior chart followed backward in time. An access on
one side of the force stays strictly on this side until its point was drawn,
and then it is the tip, reached from this side. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_6Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_1Fin

/-! ### Radial flow -/

section Radial
variable {W X : Angle}

/-- The angle at time `u` of the access `y` of time `d`, seen from the driver. -/
def gapAt (W : Angle) (d : ℝ≥0) (y u : ℝ) : ℝ := (coverStep W u.toNNReal d y).re-W u.toNNReal

theorem continuousOn_gapAt (hA : AllGen W) (d : ℝ≥0) (y : ℝ) : ContinuousOn (gapAt W d y) (Icc 0 d) :=
  (continuousOn_backre hA d y le_rfl).sub (hA.cont.comp continuous_real_toNNReal).continuousOn

theorem gapAt_end (hA : AllGen W) (d : ℝ≥0) (y : ℝ) : gapAt W d y d = y-W d := by
  unfold gapAt
  rw [Real.toNNReal_coe,coverStep_self hA d (by simp),Complex.ofReal_re]

/-- A continuous function which misses two levels after time zero stays
between them. -/
theorem stay_after {g : ℝ → ℝ} {T a b : ℝ} (hg : ContinuousOn g (Icc 0 T)) (hT : g T ∈ Ioo a b)
    (ha : ∀ u ∈ Ioc 0 T, g u ≠ a) (hb : ∀ u ∈ Ioc 0 T, g u ≠ b) : ∀ u ∈ Ioc 0 T, g u ∈ Ioo a b := by
  intro u hu
  have hsub : Icc u T ⊆ Ioc 0 T := fun x hx => ⟨hu.1.trans_le hx.1,hx.2⟩
  have hc := hg.mono fun x hx => Ioc_subset_Icc_self (hsub hx)
  constructor
  · by_contra! h
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc hu.2 hc (show a ∈ Icc (g u) (g T) from ⟨h,hT.1.le⟩)
    exact ha x (hsub hx) he
  · by_contra! h
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hu.2 hc (show b ∈ Icc (g T) (g u) from ⟨hT.2.le,h⟩)
    exact hb x (hsub hx) he

variable (hA : AllGen W) (hF : ForceEq W X) {d : ℝ≥0} {y : ℝ}
    (him : ∀ u ∈ Icc (0 : ℝ) d, (coverStep W u.toNNReal d y).im = 0)
    (hne : ∀ u ∈ Ioc (0 : ℝ) d, ∀ k : ℤ, gapAt W d y u ≠ 2*π*k)
include hA hF him hne

/-- Accesses beyond the force stay beyond it. -/
theorem side_upper (hy : y-W d ∈ Ioo (X d) (2*π)) : gapAt W d y 0 ∈ Ioc (X 0) (2*π) := by
  have hc := continuousOn_gapAt hA d y
  have hst := stay_after (a := 0) (b := 2*π) hc (by rw [gapAt_end hA]; exact ⟨(hF.mem d).1.trans_lt hy.1,hy.2⟩)
    (fun u hu => by simpa using hne u hu 0) (fun u hu => by simpa using hne u hu 1)
  have hXc : Continuous fun u : ℝ => X u.toNNReal := hF.cont.comp continuous_real_toNNReal
  constructor
  · by_contra! h0
    have h1 := no_separation (f := fun u => gapAt W d y u-X u.toNNReal) d.coe_nonneg (hc.sub hXc.continuousOn)
      (by simp only [Real.toNNReal_zero]; linarith) (fun a ha hpos => by
        have ha0 : 0 < a := by
          refine lt_of_le_of_ne ha.1 fun h => ?_
          subst h
          have h2 := hpos 0 ⟨le_rfl,ha.2⟩
          simp only [Real.toNNReal_zero] at h2
          linarith
        exact gap_mono_right hA hF d y ha.1 ha.2 le_rfl (fun u hu => him u ⟨ha.1.trans hu.1,hu.2⟩) fun u hu =>
          ⟨by have := hpos u hu; unfold gapAt at this; linarith,(hst u ⟨ha0.trans_le hu.1,hu.2⟩).2⟩)
    simp only [gapAt_end hA,Real.toNNReal_coe] at h1
    linarith [hy.1]
  · rcases d.coe_nonneg.eq_or_lt with h0 | h0
    · have h1 := gapAt_end hA d y
      rw [←h0] at h1
      rw [h1]; exact hy.2.le
    · have hcl : closure (Ioc (0 : ℝ) d) = Icc (0 : ℝ) d := closure_Ioc h0.ne
      have h1 := (hc 0 ⟨le_rfl,h0.le⟩).mono Ioc_subset_Icc_self
      exact (isClosed_Iic (a := 2*π)).closure_subset_iff.2 (image_subset_iff.2 fun u hu => (hst u hu).2.le)
        (h1.mem_closure_image (by rw [hcl]; exact ⟨le_rfl,h0.le⟩))

/-- Accesses before the force stay before it. -/
theorem side_lower (hy : y-W d ∈ Ioo 0 (X d)) : gapAt W d y 0 ∈ Ico 0 (X 0) := by
  have hc := continuousOn_gapAt hA d y
  have hst := stay_after (a := 0) (b := 2*π) hc (by rw [gapAt_end hA]; exact ⟨hy.1,hy.2.trans_le (hF.mem d).2⟩)
    (fun u hu => by simpa using hne u hu 0) (fun u hu => by simpa using hne u hu 1)
  have hXc : Continuous fun u : ℝ => X u.toNNReal := hF.cont.comp continuous_real_toNNReal
  constructor
  · rcases d.coe_nonneg.eq_or_lt with h0 | h0
    · have h1 := gapAt_end hA d y
      rw [←h0] at h1
      rw [h1]; exact hy.1.le
    · have hcl : closure (Ioc (0 : ℝ) d) = Icc (0 : ℝ) d := closure_Ioc h0.ne
      have h1 := (hc 0 ⟨le_rfl,h0.le⟩).mono Ioc_subset_Icc_self
      exact (isClosed_Ici (a := (0 : ℝ))).closure_subset_iff.2 (image_subset_iff.2 fun u hu => (hst u hu).1.le)
        (h1.mem_closure_image (by rw [hcl]; exact ⟨le_rfl,h0.le⟩))
  · by_contra! h0
    have h1 := no_separation (f := fun u => X u.toNNReal-gapAt W d y u) d.coe_nonneg (hXc.continuousOn.sub hc)
      (by simp only [Real.toNNReal_zero]; linarith) (fun a ha hpos => by
        have ha0 : 0 < a := by
          refine lt_of_le_of_ne ha.1 fun h => ?_
          subst h
          have h2 := hpos 0 ⟨le_rfl,ha.2⟩
          simp only [Real.toNNReal_zero] at h2
          linarith
        exact gap_mono_left hA hF d y ha.1 ha.2 le_rfl (fun u hu => him u ⟨ha.1.trans hu.1,hu.2⟩) fun u hu =>
          ⟨(hst u ⟨ha0.trans_le hu.1,hu.2⟩).1,by have := hpos u hu; unfold gapAt at this; linarith⟩)
    simp only [gapAt_end hA,Real.toNNReal_coe] at h1
    linarith [hy.2]

end Radial

/-- Real accesses which change their order had a common point. -/
theorem meet {W : Angle} (hA : AllGen W) {d : ℝ≥0} {y y' : ℝ} (hyy : y < y')
    (him : ∀ u ∈ Icc (0 : ℝ) d, (coverStep W u.toNNReal d y).im = 0)
    (him' : ∀ u ∈ Icc (0 : ℝ) d, (coverStep W u.toNNReal d y').im = 0)
    (h0 : gapAt W d y' 0 ≤ gapAt W d y 0) : ∃ u ∈ Icc (0 : ℝ) d, coverStep W u.toNNReal d y = coverStep W u.toNNReal d y' := by
  have hc : ContinuousOn (fun u => gapAt W d y' u-gapAt W d y u) (Icc 0 d) :=
    (continuousOn_gapAt hA d y').sub (continuousOn_gapAt hA d y)
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc d.coe_nonneg hc (show (0 : ℝ) ∈ Icc _ _ from
    ⟨by linarith,by rw [gapAt_end hA,gapAt_end hA]; linarith⟩)
  refine ⟨u,hu,Complex.ext ?_ ((him u hu).trans (him' u hu).symm)⟩
  simp only [gapAt] at he
  linarith

/-! ### The plane ray -/

variable {e : PlaneRay}

/-- The reciprocal driver without normalization of its first value. -/
def drv (e : PlaneRay) (s : ℝ) : Angle := fun r => -e.U (s+r)

theorem cis_drv (e : PlaneRay) (s : ℝ) (r : ℝ≥0) : cis ((e.inward s).W r) = cis (drv e s r) := cis_inward e s r

theorem cis_w (e : PlaneRay) (s : ℝ) : cis (e.w s) = cis (-e.U s) := by
  have h := cis_drv e s 0
  rwa [inward_W0,drv,NNReal.coe_zero,add_zero] at h

theorem shift_drv (e : PlaneRay) (s : ℝ) (u : ℝ≥0) : shiftW (drv e s) u = drv e (s+u) := by
  funext r
  simp only [shiftW,drv,NNReal.coe_add,add_assoc]

theorem inv_drv (e : PlaneRay) (s : ℝ) : radialInv (e.inward s).W = radialInv (drv e s) :=
  (N20_0.radial_geometry_of_cis (cis_drv e s)).2.2.1

theorem drv_allGen (hg : e.generated) (s : ℝ) : AllGen (drv e s) := by
  refine ⟨((continuous_U hg).comp (continuous_const.add NNReal.continuous_coe)).neg,fun u t => ?_,fun u => ?_⟩
  · rw [shift_drv]
    exact (N20_0.diskGenerated_of_cis (cis_drv e _) t).1 ((inward_allGen hg _).gen0 t)
  · rw [shift_drv,←(N20_0.radial_geometry_of_cis (cis_drv e (s+u))).2.2.2]
    exact (inward_allGen hg _).tip0

theorem drv_forceEq {s : ℝ} (h : N21_3.PassiveFrom e.U e.X s) : ForceEq (drv e s) (gapOf e s) := by
  have h1 := inward_forceEq h
  refine ⟨h1.cont,h1.mem,h1.coll,fun t => ?_⟩
  have h2 := h1.eqn t
  simp only [PlaneRay.inward,drv,NNReal.coe_zero,add_zero,sub_self,sub_zero] at h2 ⊢
  linarith

/-- The access `θ` of time `t` read at the earlier time `c+u`. -/
def bk (e : PlaneRay) (c t θ u : ℝ) : ℂ := coverStep (drv e c) u.toNNReal (t-c).toNNReal θ

section Window
variable {c t : ℝ} (hct : c ≤ t)
include hct

theorem coe_len : ((t-c).toNNReal : ℝ) = t-c := Real.coe_toNNReal _ (sub_nonneg.2 hct)

/-- One boundary point in the charts of all earlier times. -/
theorem inv_bk (hg : e.generated) (θ : ℝ) {u : ℝ} (hu : u ∈ Icc 0 (t-c)) :
    e.inv t (cpt θ) = e.inv (c+u) (pt (Complex.exp (Complex.I*bk e c t θ u))) := by
  let v : ℝ≥0 := ⟨t-(c+u),by linarith [hu.2]⟩
  have hv : c+u+(v : ℝ) = t := by change c+u+(t-(c+u)) = t; ring
  have hd : (t-c).toNNReal-u.toNNReal = v := NNReal.coe_injective (by
    rw [NNReal.coe_sub (Real.toNNReal_le_toNNReal hu.2),coe_len hct,Real.coe_toNNReal _ hu.1]
    change t-c-u = t-(c+u); ring)
  have h := (step_at hg (c+u) v).2.2 (cis θ) (RadSew.mem_closure_D_cis θ)
  rw [hv] at h
  rw [cpt,h]
  congr 2
  unfold bk
  rw [coverStep_exp (drv_allGen hg c) (by simp),hd,shift_drv,Real.coe_toNNReal _ hu.1,←inv_drv,
    ←N23_1Fin.cis_eq_exp]
  rfl

omit hct in
theorem bk_im (hg : e.generated) (θ u : ℝ) : 0 ≤ (bk e c t θ u).im := coverStep_im (drv_allGen hg c) (by simp)

/-- A point drawn before the time `c+u` is read there on the circle. -/
theorem bk_real (hg : e.generated) {θ : ℝ} {z : ℂ} (hz : e.inv t (cpt θ) = pt z) {u : ℝ} (hu : u ∈ Icc 0 (t-c))
    (hzc : z ∈ e.trace (c+u)) : (bk e c t θ u).im = 0 := by
  by_contra hne
  have hD : Complex.exp (Complex.I*bk e c t θ u) ∈ D := exp_mem_D_iff.2 (lt_of_le_of_ne (bk_im hg θ u) (Ne.symm hne))
  have h1 := (N24_5Ray.atTip_of_generated hg (c+u)).1.1.1.2.2.1.mapsTo (mem_image_of_mem pt hD)
  rw [←inv_bk hct hg θ hu,hz] at h1
  exact connectedComponentIn_subset _ _ h1 (mem_image_of_mem pt hzc)

/-- The access is the tip exactly when its point is drawn. -/
theorem bk_tip (h : GoodPlane e) {θ : ℝ} {z : ℂ} (hz : e.inv t (cpt θ) = pt z) {u : ℝ} (hu : u ∈ Icc 0 (t-c))
    (hzc : z ∈ e.trace (c+u)) :
    (∃ k : ℤ, gapAt (drv e c) (t-c).toNNReal θ u = 2*π*k) ↔ e.η (c+u) = z := by
  have him := bk_real hct h.gen hz hu hzc
  have hre : bk e c t θ u = (((bk e c t θ u).re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using him)
  have hinv := inv_bk hct h.gen θ hu
  rw [hre,mul_comm,←N28_1Fin.cis_eq_exp,hz] at hinv
  have hd : drv e c u.toNNReal = -e.U (c+u) := by simp only [drv,Real.coe_toNNReal _ hu.1]
  have hg : gapAt (drv e c) (t-c).toNNReal θ u = (bk e c t θ u).re+e.U (c+u) := by
    unfold gapAt bk; rw [hd]; ring
  rw [hg]
  constructor
  · rintro ⟨k,hk⟩
    rw [show (bk e c t θ u).re = -e.U (c+u)+2*π*k by linarith,cis_add_turn,←cis_w] at hinv
    exact OnePoint.coe_injective ((N24_5Ray.atTip_of_generated h.gen (c+u)).2.symm.trans hinv.symm)
  · intro he
    rw [←he] at hinv
    have h1 := access_unique h (c+u) (cis_mem_circle _) hinv.symm
    rw [cis_w] at h1
    obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨k,?_⟩
    have h2 := congrArg Complex.im hk
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,
      add_zero,Complex.add_im,Complex.intCast_re,Complex.intCast_im,zero_mul,Complex.mul_re,Complex.re_ofNat,
      Complex.im_ofNat,sub_zero] at h2
    linarith

end Window

end IGBlueprint.Lib.N29_6Fin
