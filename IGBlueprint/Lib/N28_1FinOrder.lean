import IGBlueprint.Lib.N23_1FinInject

/-! Contacts of a simple radial strand with the circle, read backwards along
the flow. A contact is a collision of the driver with the force. If the
force starts at the driver, all contacts lie on its side and move away in
the order of time. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin

/-- From arbitrarily close earlier times, a real contact lies strictly beyond
the force. -/
def SideRule (W X : Angle) : Prop :=
  ∀ v : ℝ≥0, 0 < v → ∀ ε : ℝ, 0 < ε → ∃ r : ℝ≥0, r < v ∧ (v : ℝ)-ε < r ∧
    ∀ c : ℝ, radialCoverTip (shiftW W r) (v-r) = c →
      (W r+X r < c ∧ c < W r+π) ∨ (W r-π < c ∧ c < W r+X r-2*π)

/-- The lifted tip at `v` read at the earlier time `u`, relative to the
driver. -/
def backGap (W : Angle) (v : ℝ≥0) (u : ℝ) : ℝ := (coverStep W u.toNNReal v (W v)).re-W u.toNNReal

variable {W X : Angle}

section Back

variable (hA : AllGen W) {v : ℝ≥0}
include hA

theorem back_read {u : ℝ≥0} (hu : u ≤ v) : radialCoverInv W u (coverStep W u v (W v)) = radialCoverTip W v := by
  rw [←coverInv_step hA hu (by simp)]
  rfl

theorem back_real_of_circle (hv : radialTip W v ∈ circle) {u : ℝ≥0} (hu : u ≤ v) :
    (coverStep W u v (W v)).im = 0 := by
  have hz := coverStep_im hA (u := u) (v := v) (z := (W v : ℂ)) (by simp)
  by_contra hne
  have hpos : coverStep W u v (W v) ∈ H := lt_of_le_of_ne hz (Ne.symm hne)
  have h := (radialCoverInv_bijOn hA.cont (hA.gen0 u)).mapsTo hpos
  change Complex.exp (Complex.I*radialCoverInv W u (coverStep W u v (W v))) ∈ radialDomain W u at h
  rw [back_read hA hu,radialCoverTip_exp hA.cont (hA.gen0 v)] at h
  exact traceSet_disjoint (hA.gen0 u) (Or.inl hv) h

theorem back_coe_of_circle (hv : radialTip W v ∈ circle) {u : ℝ≥0} (hu : u ≤ v) :
    coverStep W u v (W v) = ((coverStep W u v (W v)).re : ℂ) :=
  Complex.ext (by simp) (by simpa using back_real_of_circle hA hv hu)

theorem backGap_continuousOn : ContinuousOn (backGap W v) (Icc 0 v) :=
  (continuousOn_backre hA v (W v) le_rfl).sub (hA.cont.comp continuous_real_toNNReal).continuousOn

theorem backGap_end : backGap W v v = 0 := by
  unfold backGap
  rw [Real.toNNReal_coe,coverStep_self hA v (by simp),Complex.ofReal_re,sub_self]

/-- The backward image never meets the lifted driver before `v`. -/
theorem backGap_ne (hv : radialTip W v ∈ circle) (hi : ∀ u < v, radialTip W u ≠ radialTip W v) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) v) (k : ℤ) : backGap W v u ≠ 2*π*k := by
  intro h
  have huv : u.toNNReal < v := (Real.toNNReal_lt_iff_lt_coe hu.1).2 hu.2
  have h1 := back_read hA huv.le
  rw [back_coe_of_circle hA hv huv.le,show (coverStep W u.toNNReal v (W v)).re = W u.toNNReal+2*π*k by
    unfold backGap at h; linarith] at h1
  have h2 := (radialCoverInv_spec hA.cont (hA.gen0 u.toNNReal)).2.2.2.2.2.2 (W u.toNNReal : ℂ) k
  push_cast at h1
  rw [h2] at h1
  apply hi _ huv
  rw [←radialCoverTip_exp hA.cont (hA.gen0 u.toNNReal),←radialCoverTip_exp hA.cont (hA.gen0 v),←h1]
  change Complex.exp (Complex.I*radialCoverTip W u.toNNReal) =
    Complex.exp (Complex.I*(radialCoverTip W u.toNNReal+2*π*k))
  rw [show Complex.I*(radialCoverTip W u.toNNReal+2*π*k) =
    Complex.I*radialCoverTip W u.toNNReal+(k : ℂ)*(2*π*Complex.I) by ring,Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem rule_at (hv : radialTip W v ∈ circle) {r : ℝ≥0} (hr : r < v)
    (h : ∀ c : ℝ, radialCoverTip (shiftW W r) (v-r) = c →
      (W r+X r < c ∧ c < W r+π) ∨ (W r-π < c ∧ c < W r+X r-2*π)) :
    (X r < backGap W v r ∧ backGap W v r < π) ∨ (-π < backGap W v r ∧ backGap W v r < X r-2*π) := by
  have h1 := h _ ((tip_step r v hr.le).trans (back_coe_of_circle hA hv hr.le))
  unfold backGap
  rw [Real.toNNReal_coe]
  rcases h1 with h1 | h1
  · left; constructor <;> linarith [h1.1,h1.2]
  · right; constructor <;> linarith [h1.1,h1.2]

/-- **A contact is a collision.** -/
theorem contact_collision (hF : ForceEq W X) (hS : SideRule W X) (hv0 : 0 < v) (hv : radialTip W v ∈ circle) :
    X v = 0 ∨ X v = 2*π := by
  by_contra! hne
  have h0 := lt_of_le_of_ne (hF.mem v).1 (Ne.symm hne.1)
  have h1 := lt_of_le_of_ne (hF.mem v).2 hne.2
  let m := min (X v) (2*π-X v)/2
  have hm : 0 < m := half_pos (lt_min h0 (by linarith))
  have hm1 : 2*m ≤ X v := by simp only [m]; linarith [min_le_left (X v) (2*π-X v)]
  have hm2 : 2*m ≤ 2*π-X v := by simp only [m]; linarith [min_le_right (X v) (2*π-X v)]
  obtain ⟨δ,hδ,hδc⟩ := Metric.continuousOn_iff.1 (backGap_continuousOn hA (v := v)) v ⟨v.coe_nonneg,le_rfl⟩ m hm
  obtain ⟨ε,hε,hεc⟩ := Metric.continuous_iff.1 hF.cont v m hm
  obtain ⟨r,hrv,hrε,hr⟩ := hS v hv0 (min δ ε) (lt_min hδ hε)
  have hrv' : (r : ℝ) < v := NNReal.coe_lt_coe.2 hrv
  have hd : dist (r : ℝ) v < min δ ε := by
    rw [Real.dist_eq,abs_sub_comm,abs_of_pos (by linarith)]
    linarith
  have h2 := hδc r ⟨r.coe_nonneg,hrv'.le⟩ (hd.trans_le (min_le_left _ _))
  have h3 := hεc r (hd.trans_le (min_le_right _ _))
  rw [backGap_end hA,Real.dist_eq,sub_zero] at h2
  rw [Real.dist_eq] at h3
  have h2' := abs_lt.1 h2
  have h3' := abs_lt.1 h3
  rcases rule_at hA hv hrv hr with h | h
  · linarith [h.1,h2'.2,h3'.1]
  · linarith [h.2,h2'.1,h3'.2]

omit hA in
/-- A continuous function on a half-open interval that misses two levels stays
between them. -/
theorem stay_between {g : ℝ → ℝ} {T a b r : ℝ} (hg : ContinuousOn g (Icc 0 T)) (hr : r ∈ Ico 0 T)
    (hgr : g r ∈ Ioo a b) (ha : ∀ u ∈ Ico 0 T, g u ≠ a) (hb : ∀ u ∈ Ico 0 T, g u ≠ b) :
    ∀ u ∈ Ico 0 T, g u ∈ Ioo a b := by
  intro u hu
  have hsub : uIcc r u ⊆ Ico 0 T := by
    intro x hx
    rcases le_total r u with h | h
    · rw [uIcc_of_le h] at hx; exact ⟨hr.1.trans hx.1,hx.2.trans_lt hu.2⟩
    · rw [uIcc_of_ge h] at hx; exact ⟨hu.1.trans hx.1,hx.2.trans_lt hr.2⟩
  have hiv := intermediate_value_uIcc (hg.mono fun x hx => Ico_subset_Icc_self (hsub hx))
  constructor
  · by_contra! h
    obtain ⟨x,hx,he⟩ := hiv (show a ∈ uIcc (g r) (g u) by rw [uIcc_of_ge (h.trans hgr.1.le)]; exact ⟨h,hgr.1.le⟩)
    exact ha x (hsub hx) he
  · by_contra! h
    obtain ⟨x,hx,he⟩ := hiv (show b ∈ uIcc (g r) (g u) by rw [uIcc_of_le (hgr.2.le.trans h)]; exact ⟨hgr.2.le,h⟩)
    exact hb x (hsub hx) he

omit hA in
/-- Two gaps whose difference does not grow while it is positive cannot
separate from a common value. -/
theorem no_separation {f : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hf : ContinuousOn f (Icc 0 r)) (h0 : f 0 ≤ 0)
    (hm : ∀ a ∈ Icc 0 r, (∀ u ∈ Icc a r, 0 < f u) → f r ≤ f a) : f r ≤ 0 := by
  by_contra! hpos
  let S := {u ∈ Icc 0 r | f u ≤ 0}
  have hSc : IsCompact S := by
    have : S = Icc 0 r ∩ f ⁻¹' Iic 0 := rfl
    rw [this]
    exact isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  have hSn : S.Nonempty := ⟨0,⟨le_rfl,hr⟩,h0⟩
  have hs := hSc.sSup_mem hSn
  set s := sSup S
  have hsr : s < r := lt_of_le_of_ne hs.1.2 (fun h => by have := hs.2; rw [h] at this; linarith)
  have hafter : ∀ u ∈ Ioc s r, 0 < f u := by
    intro u hu
    by_contra! h
    exact absurd (le_csSup hSc.bddAbove ⟨⟨hs.1.1.trans hu.1.le,hu.2⟩,h⟩) (not_le_of_gt hu.1)
  have hlim : Tendsto f (𝓝[Ioc s r] s) (𝓝 (f s)) :=
    (hf s hs.1).mono_left (nhdsWithin_mono _ fun u hu => ⟨hs.1.1.trans hu.1.le,hu.2⟩)
  have : (𝓝[Ioc s r] s).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT hsr]
    infer_instance
  have h := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun a ha =>
    hm a ⟨hs.1.1.trans ha.1.le,ha.2⟩ fun u hu => hafter u ⟨ha.1.trans_le hu.1,hu.2⟩)
  linarith [hs.2]

variable (hF : ForceEq W X) (hS : SideRule W X)
include hF hS

/-- With the force just to the right of the driver, contacts are on the right. -/
theorem backGap_right (h0 : X 0 = 0) (hv0 : 0 < v) (hv : radialTip W v ∈ circle)
    (hi : ∀ u < v, radialTip W u ≠ radialTip W v) : ∀ u ∈ Ico (0 : ℝ) v, backGap W v u ∈ Ioo 0 (2*π) := by
  have hpi := Real.pi_pos
  obtain ⟨r,hrv,-,hr⟩ := hS v hv0 1 one_pos
  have hrI : (r : ℝ) ∈ Ico (0 : ℝ) v := ⟨r.coe_nonneg,NNReal.coe_lt_coe.2 hrv⟩
  have hne := fun u hu k => backGap_ne hA hv hi (u := u) hu k
  rcases rule_at hA hv hrv hr with h | h
  · exact stay_between (backGap_continuousOn hA) hrI ⟨(hF.mem r).1.trans_lt h.1,by linarith [h.2]⟩
      (fun u hu => by simpa using hne u hu 0) (fun u hu => by simpa using hne u hu 1)
  · exfalso
    have hall := stay_between (backGap_continuousOn hA) hrI (a := -(2*π)) (b := 0)
      ⟨by linarith [h.1],by linarith [h.2,(hF.mem r).2]⟩
      (fun u hu => by simpa using hne u hu (-1)) (fun u hu => by simpa using hne u hu 0)
    have hXc : Continuous fun u : ℝ => X u.toNNReal := hF.cont.comp continuous_real_toNNReal
    have hd (u : ℝ) : coverStep W u.toNNReal v ((W v+2*π : ℝ) : ℂ) = coverStep W u.toNNReal v (W v)+2*π := by
      have h := coverStep_deck hA (u := u.toNNReal) (v := v) (W v : ℂ) 1
      push_cast at h ⊢
      simpa using h
    have hre (u : ℝ) : (coverStep W u.toNNReal v ((W v+2*π : ℝ) : ℂ)).re-W u.toNNReal = backGap W v u+2*π := by
      rw [hd,Complex.add_re]
      unfold backGap
      simp only [Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,Complex.ofReal_re,Complex.ofReal_im]
      ring
    have h1 := no_separation (f := fun u => X u.toNNReal-(backGap W v u+2*π)) hrI.1
      (hXc.continuousOn.sub (((backGap_continuousOn hA).mono (Icc_subset_Icc_right hrI.2.le)).add continuousOn_const))
      (by
        have h2 := (hall 0 ⟨le_rfl,hrI.1.trans_lt hrI.2⟩).1
        simp only [Real.toNNReal_zero,h0]
        linarith) (fun a ha hpos => by
        have h2 := gap_mono_left hA hF v (W v+2*π) ha.1 ha.2 hrI.2.le (fun u hu => by
          have huv : u.toNNReal ≤ v := Real.toNNReal_le_iff_le_coe.2 (hu.2.trans hrI.2.le)
          rw [hd,Complex.add_im,back_real_of_circle hA hv huv]
          simp) (fun u hu => by
          have h3 := hall u ⟨ha.1.trans hu.1,hu.2.trans_lt hrI.2⟩
          have h4 := hpos u hu
          rw [hre]
          constructor <;> linarith [h3.1])
        rw [hre,hre] at h2
        exact h2)
    simp only [Real.toNNReal_coe] at h1
    linarith [h.2]

/-- With the force just to the left of the driver, contacts are on the left. -/
theorem backGap_left (h0 : X 0 = 2*π) (hv0 : 0 < v) (hv : radialTip W v ∈ circle)
    (hi : ∀ u < v, radialTip W u ≠ radialTip W v) : ∀ u ∈ Ico (0 : ℝ) v, backGap W v u ∈ Ioo (-(2*π)) 0 := by
  have hpi := Real.pi_pos
  obtain ⟨r,hrv,-,hr⟩ := hS v hv0 1 one_pos
  have hrI : (r : ℝ) ∈ Ico (0 : ℝ) v := ⟨r.coe_nonneg,NNReal.coe_lt_coe.2 hrv⟩
  have hne := fun u hu k => backGap_ne hA hv hi (u := u) hu k
  rcases rule_at hA hv hrv hr with h | h
  · exfalso
    have hall := stay_between (backGap_continuousOn hA) hrI (a := 0) (b := 2*π)
      ⟨(hF.mem r).1.trans_lt h.1,by linarith [h.2]⟩
      (fun u hu => by simpa using hne u hu 0) (fun u hu => by simpa using hne u hu 1)
    have hXc : Continuous fun u : ℝ => X u.toNNReal := hF.cont.comp continuous_real_toNNReal
    have h1 := no_separation (f := fun u => backGap W v u-X u.toNNReal) hrI.1
      (((backGap_continuousOn hA).mono (Icc_subset_Icc_right hrI.2.le)).sub hXc.continuousOn)
      (by
        have h2 := (hall 0 ⟨le_rfl,hrI.1.trans_lt hrI.2⟩).2
        simp only [Real.toNNReal_zero,h0]
        linarith) (fun a ha hpos => by
        exact gap_mono_right hA hF v (W v) ha.1 ha.2 hrI.2.le (fun u hu =>
          back_real_of_circle hA hv (Real.toNNReal_le_iff_le_coe.2 (hu.2.trans hrI.2.le))) (fun u hu => by
          have h3 := hall u ⟨ha.1.trans hu.1,hu.2.trans_lt hrI.2⟩
          have h4 := hpos u hu
          exact ⟨by unfold backGap at h4; linarith,h3.2⟩))
    simp only [Real.toNNReal_coe] at h1
    linarith [h.1]
  · exact stay_between (backGap_continuousOn hA) hrI (a := -(2*π)) (b := 0)
      ⟨by linarith [h.1],by linarith [h.2,(hF.mem r).2]⟩
      (fun u hu => by simpa using hne u hu (-1)) (fun u hu => by simpa using hne u hu 0)

end Back

theorem coverTip_eq_backGap (hA : AllGen W) {v : ℝ≥0} (hv : radialTip W v ∈ circle) :
    radialCoverTip W v = ((W 0+backGap W v 0 : ℝ) : ℂ) := by
  have h1 : coverStep W 0 v (W v) = radialCoverTip W v := by
    unfold coverStep
    rw [N23_1Fin.shiftW_zero,tsub_zero]
    rfl
  have h2 := back_coe_of_circle hA hv (u := 0) bot_le
  rw [h1] at h2
  rw [h2]
  unfold backGap
  rw [Real.toNNReal_zero,h1]
  push_cast
  ring

/-- **Contacts keep the order of the backward images.** -/
theorem contact_order (hA : AllGen W) {u v : ℝ≥0} (huv : u < v) (hu : radialTip W u ∈ circle)
    (hv : radialTip W v ∈ circle) (hne : radialTip W u ≠ radialTip W v) :
    (0 < backGap W v u → backGap W u 0 < backGap W v 0) ∧ (backGap W v u < 0 → backGap W v 0 < backGap W u 0) := by
  have huv' : (u : ℝ) < v := NNReal.coe_lt_coe.2 huv
  let f : ℝ → ℝ := fun a => backGap W v a-backGap W u a
  have hf : ContinuousOn f (Icc 0 u) :=
    ((backGap_continuousOn hA).mono (Icc_subset_Icc_right huv'.le)).sub (backGap_continuousOn hA)
  have hfu : f u = backGap W v u := by simp only [f,backGap_end hA,sub_zero]
  have hnz : ∀ a ∈ Icc (0 : ℝ) u, f a ≠ 0 := by
    intro a ha h
    have hau : a.toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.2 ha.2
    have h1 : (coverStep W a.toNNReal v (W v)).re = (coverStep W a.toNNReal u (W u)).re := by
      simp only [f,backGap] at h
      linarith
    have h2 : coverStep W a.toNNReal v (W v) = coverStep W a.toNNReal u (W u) := by
      rw [back_coe_of_circle hA hv (hau.trans huv.le),back_coe_of_circle hA hu hau,h1]
    have h3 := back_read hA (hau.trans huv.le)
    rw [h2,back_read hA hau] at h3
    apply hne
    rw [←radialCoverTip_exp hA.cont (hA.gen0 u),←radialCoverTip_exp hA.cont (hA.gen0 v),h3]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) u := ⟨le_rfl,u.coe_nonneg⟩
  have hiv := intermediate_value_Icc u.coe_nonneg hf
  have hiv' := intermediate_value_Icc' u.coe_nonneg hf
  constructor
  · intro h
    by_contra! hn
    obtain ⟨a,ha,he⟩ := hiv (show (0 : ℝ) ∈ Icc (f 0) (f u) from ⟨by simp only [f]; linarith,by rw [hfu]; exact h.le⟩)
    exact hnz a ha he
  · intro h
    by_contra! hn
    obtain ⟨a,ha,he⟩ := hiv' (show (0 : ℝ) ∈ Icc (f u) (f 0) from ⟨by rw [hfu]; exact h.le,by simp only [f]; linarith⟩)
    exact hnz a ha he

end IGBlueprint.Lib.N28_1Fin
