import IGBlueprint.Lib.N4_6TipClass
import InteractingSLE.Spec.Sec7.SideHeightGeom
import InteractingSLE.Spec.Sec5.Prop51HQNoContact

/-! At a genuine new real record, the untouched forward bank is represented
by an alive interval in the post-stop chart. The real image tends to zero at
the record from the forward side; this is an access common to both receiving
charts, including at highly irregular incoming arcs. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N4_6ForwardBank

open InteractingSLE MartChar.RealFlow
open QuantumZipper (H Hbar fwdMapInv)

/-- If the force image at the record equals the driver, and the force images
strictly beyond it do not, all those points are alive. -/
theorem alive_ahead {W : ℝ → ℝ} (hW : Continuous W) {t x : ℝ} (ht : 0 ≤ t)
    (hrec : ∀ y, rightImg W y t = W t ↔ y ≤ x) {y : ℝ} (hy : x < y) : Alive W y t := by
  have hxy : rightImg W x t < rightImg W y t := by
    rw [(hrec x).2 le_rfl]
    exact lt_of_le_of_ne (le_rightImg hW y ht) (fun h => hy.not_ge ((hrec y).1 h.symm))
  obtain ⟨z,hxz,hza,hzlt⟩ := exists_lt_of_rightImg_lt hW ht hxy
  have hzle : z ≤ y := by
    by_contra! hyz
    exact not_lt_of_ge (rightImg_le_gImg hW ht hyz hza) hzlt
  exact hza.of_le hW hzle ht

/-- The forward real bank maps to the outgoing side and has image tending to
the normalized opening point at the record. -/
theorem forward_right_limit {W : ℝ → ℝ} (hW : Continuous W) {t x : ℝ} (ht : 0 ≤ t)
    (hrec : ∀ y, rightImg W y t = W t ↔ y ≤ x) :
    Tendsto (fun y => rightImg W y t - W t) (𝓝[Set.Ioi x] x) (𝓝 0) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro r hr
    exact Eventually.of_forall fun y => hr.trans_le (sub_nonneg.2 (le_rightImg hW y ht))
  · intro r hr
    have hx : rightImg W x t < W t+r := by rw [(hrec x).2 le_rfl]; linarith
    obtain ⟨z,hxz,hza,hzt⟩ := exists_lt_of_rightImg_lt hW ht hx
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hxz)] with y hy
    have h := (rightImg_le_gImg hW ht hy hza).trans_lt hzt
    linarith

/-- On that forward bank the boundary extension of the inverse Loewner map
returns the original real point. -/
theorem forward_right_inverse {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {t x y : ℝ} (ht : 0 ≤ t) (hB : HasBdryLimits (fwdMapInv W t))
    (hrec : ∀ z, rightImg W z t = W t ↔ z ≤ x) (hy : x < y) :
    0 < rightImg W y t - W t ∧
      extendFrom H (fwdMapInv W t) ((rightImg W y t - W t : ℝ) : ℂ) = (y : ℂ) := by
  have hal := alive_ahead hW ht hrec hy
  have hne : rightImg W y t ≠ W t := fun he => hy.not_ge ((hrec y).1 he)
  refine ⟨sub_pos.2 (lt_of_le_of_ne (le_rightImg hW y ht) hne.symm),?_⟩
  have hsol := WangWu.isForwardSol_of_alive hW hal
  have he := Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hB hW hW0 ht (by simp [Hbar] : (y : ℂ) ∈ Hbar) hsol
  have hgi : rightImg W y t - W t = cflow W y t := by
    rw [rightImg_eq_gImg hW ht hal]
    unfold gImg
    ring
  rw [hgi]
  exact he

/-- Every first positive real record of a finite Loewner trace has the above
forward-bank access. -/
theorem right_record_access {W : ℝ → ℝ} {η : ℝ → ℂ} {T t x : ℝ}
    (hW : Continuous W) (hW0 : W 0 = 0) (hη : IsLoewnerTraceLT W T η)
    (ht0 : 0 < t) (htT : t < T) (hx : 0 < x) (hxt : η t = (x : ℂ))
    (hfirst : ∀ r ∈ Ico 0 t, η r ≠ (x : ℂ)) :
    Tendsto (fun y => rightImg W y t - W t) (𝓝[Set.Ioi x] x) (𝓝 0) ∧
    ∀ y > x, 0 < rightImg W y t - W t ∧
      extendFrom H (fwdMapInv W t) ((rightImg W y t-W t : ℝ) : ℂ) = (y : ℂ) := by
  have hrec := Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt hW hW0 hη ht0 htT hx hxt hfirst
  have hηt := Theorem14.SB.Vo.isLoewnerTraceLT_mono hη htT.le
  have hc : ContinuousOn η (Icc 0 t) := hη.2.1.mono fun r hr => ⟨hr.1,hr.2.trans_lt htT⟩
  have hB := TraceClose.hasBdryLimits_of_isLoewnerTraceLT hηt hW hW0 ht0 hc
  exact ⟨forward_right_limit hW ht0.le hrec,fun y hy => forward_right_inverse hW hW0 ht0.le hB hrec hy⟩

/-- The reflected left bank has the corresponding access at its negative
record point. -/
theorem left_record_access {W : ℝ → ℝ} {η : ℝ → ℂ} {T t x : ℝ}
    (hW : Continuous W) (hW0 : W 0 = 0) (hη : IsLoewnerTraceLT W T η)
    (ht0 : 0 < t) (htT : t < T) (hx : x < 0) (hxt : η t = (x : ℂ))
    (hfirst : ∀ r ∈ Ico 0 t, η r ≠ (x : ℂ)) :
    Tendsto (fun y => -rightImg (-W) (-y) t - W t) (𝓝[Set.Iio x] x) (𝓝 0) ∧
    ∀ y < x, -rightImg (-W) (-y) t - W t < 0 ∧
      extendFrom H (fwdMapInv W t) ((-rightImg (-W) (-y) t-W t : ℝ) : ℂ) = (y : ℂ) := by
  have hη' := Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη
  have htip : LP.reflectC (η t) = ((-x : ℝ) : ℂ) := by
    rw [hxt]
    apply Complex.ext <;> simp [LP.reflectC]
  have hmin (r : ℝ) (hr : r ∈ Ico 0 t) : LP.reflectC (η r) ≠ ((-x : ℝ) : ℂ) := by
    intro he
    apply hfirst r hr
    have hh1 := congrArg Complex.re he
    have hh2 := congrArg Complex.im he
    simp [LP.reflectC] at hh1 hh2
    exact Complex.ext hh1 hh2
  have hrec := Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt hW.neg (by simp [hW0]) hη'
    ht0 htT (neg_pos.2 hx) htip hmin
  have hneg : Tendsto (fun y : ℝ => -y) (𝓝[Set.Iio x] x) (𝓝[Set.Ioi (-x)] (-x)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun y hy => show -y ∈ Ioi (-x) from neg_lt_neg (show y < x from hy)⟩
  have hlim := ((forward_right_limit hW.neg ht0.le hrec).comp hneg).neg
  have hlim' : Tendsto (fun y => -rightImg (-W) (-y) t-W t) (𝓝[Set.Iio x] x) (𝓝 0) := by
    convert hlim using 1
    · funext y
      change -rightImg (-W) (-y) t - W t = -(rightImg (-W) (-y) t - (-W) t)
      simp only [Pi.neg_apply]
      ring
    · simp
  refine ⟨hlim',fun y hy => ?_⟩
  have hal := alive_ahead hW.neg ht0.le hrec (neg_lt_neg hy)
  have hyne : rightImg (-W) (-y) t ≠ (-W) t := fun he => (neg_lt_neg hy).not_ge ((hrec (-y)).1 he)
  have hle := lt_of_le_of_ne (le_rightImg hW.neg (-y) ht0.le) hyne.symm
  have hηt := Theorem14.SB.Vo.isLoewnerTraceLT_mono hη htT.le
  have hc : ContinuousOn η (Icc 0 t) := hη.2.1.mono fun r hr => ⟨hr.1,hr.2.trans_lt htT⟩
  have hB := TraceClose.hasBdryLimits_of_isLoewnerTraceLT hηt hW hW0 ht0 hc
  exact ⟨by simp only [Pi.neg_apply] at hle; linarith,Sec5.Prop51H.extendFrom_eq_of_alive_neg hW hW0 ht0.le hB hal⟩

/-- Beyond a positive first real contact the original forward flow is alive. -/
theorem right_record_live {W : ℝ → ℝ} {η : ℝ → ℂ} {T t x : ℝ}
    (hW : Continuous W) (hW0 : W 0 = 0) (hη : IsLoewnerTraceLT W T η)
    (ht0 : 0 < t) (htT : t < T) (hx : 0 < x) (hxt : η t = (x : ℂ))
    (hfirst : ∀ r ∈ Ico 0 t, η r ≠ (x : ℂ)) {y : ℝ} (hy : x < y) :
    ∃ u, QuantumZipper.IsForwardSol W (y : ℂ) t u := by
  have hrec := Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt hW hW0 hη ht0 htT hx hxt hfirst
  exact ⟨_,WangWu.isForwardSol_of_alive hW (alive_ahead hW ht0.le hrec hy)⟩

/-- Beyond a negative first real contact the original forward flow is alive. -/
theorem left_record_live {W : ℝ → ℝ} {η : ℝ → ℂ} {T t x : ℝ}
    (hW : Continuous W) (hW0 : W 0 = 0) (hη : IsLoewnerTraceLT W T η)
    (ht0 : 0 < t) (htT : t < T) (hx : x < 0) (hxt : η t = (x : ℂ))
    (hfirst : ∀ r ∈ Ico 0 t, η r ≠ (x : ℂ)) {y : ℝ} (hy : y < x) :
    ∃ u, QuantumZipper.IsForwardSol W (y : ℂ) t u := by
  have hη' := Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη
  have htip : LP.reflectC (η t) = ((-x : ℝ) : ℂ) := by
    rw [hxt]
    apply Complex.ext <;> simp [LP.reflectC]
  have hmin (r : ℝ) (hr : r ∈ Ico 0 t) : LP.reflectC (η r) ≠ ((-x : ℝ) : ℂ) := by
    intro he
    apply hfirst r hr
    have h1 := congrArg Complex.re he
    have h2 := congrArg Complex.im he
    simp [LP.reflectC] at h1 h2
    exact Complex.ext (by simpa using h1) (by simpa using h2)
  have he := right_record_live hW.neg (by simp [hW0]) hη' ht0 htT (neg_pos.2 hx) htip hmin (neg_lt_neg hy)
  apply (InteractingSLE.LP.exists_isForwardSol_neg_iff (W := W) (z := (y : ℂ)) (T := t)).1
  simpa [LP.reflectC] using he

end IGBlueprint.Lib.N4_6ForwardBank
