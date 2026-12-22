import IGBlueprint.Lib.N11_1FinCapTr
import IGBlueprint.Lib.N11_1FinUni

/-! # Node 11.1, `CapDensity`: the cut-offs across the gates

`U` is the common side, `F` the row of gates: the left halves of the gates are in `U`, and in the domain `D`
the set `U` is bounded by the crosscuts `re = 0` of the gates (`Shape`). The function `ch` is `1` on `U` and
goes to zero in the right halves of the gates. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace Function
open LQGMetric QuantumZipper QuantumZipper.K3
open InteractingSLE.LocalSets
open IGBlueprint.Lib.N11_1FinCov
open scoped ENNReal

namespace IGBlueprint.Lib.N11_1FinCap

theorem exists_hcut' {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 4) (n : ℕ) :
    ∃ (L : ℝ) (θ : ℝ → ℝ), HCut (cells n 4) (ccells n q) θ L ∧ ∀ x ∈ cells n p, θ x = 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨p, q, hp, hpq⟩
  have hf0 : ∀ x, q ≤ |x| → f x = 0 := fun x hx =>
    f.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hx)
  have hfd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := f.contDiff
  have hd0 : ∀ x, 4 ≤ |x| → deriv f x = 0 := fun x hx => by
    have h1 : (f : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
      have h2 : ∀ᶠ y in 𝓝 x, q < |y| :=
        continuous_abs.continuousAt.eventually (lt_mem_nhds (by linarith))
      exact h2.mono fun y hy => hf0 y hy.le
    rw [h1.deriv_eq]
    simp
  have hcd : Continuous (deriv f) := hfd.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (f.hasCompactSupport.deriv).exists_bound_of_continuous hcd
  refine ⟨max C 1, row n f, ⟨isCompact_ccells _ _, ccells_sub n hq, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ContDiff.sum fun i _ => hfd.comp (contDiff_id.sub contDiff_const)
  · exact row_abs (fun x hx => hf0 x (by linarith)) zero_le_one fun x => by
      rw [abs_of_nonneg f.nonneg]
      exact f.le_one
  · intro x hx
    refine Finset.sum_eq_zero fun i _ => hf0 _ ?_
    by_contra hcon
    exact hx (mem_ccells.2 ⟨i, by linarith⟩)
  · intro x
    have h1 : deriv (row n f) x = row n (deriv f) x := by
      have h2 : HasDerivAt (row n f) (row n (deriv f) x) x := by
        refine HasDerivAt.fun_sum fun i _ => ?_
        have h3 : HasDerivAt f (deriv f (x - 10 * i)) (x - 10 * i) :=
          (hfd.differentiable (by simp) _).hasDerivAt
        exact h3.comp_sub_const x (10 * (i : ℝ))
      exact h2.deriv
    rw [h1]
    exact row_abs hd0 (by positivity) (fun y => (hC y).trans (le_max_left _ _)) x
  · intro x hx
    obtain ⟨i, hi⟩ := mem_cells.1 hx
    rw [row_eq (fun x hx => hf0 x (by linarith)) (hi.trans (by linarith))]
    exact f.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact hi.le)

/-- The common side `U` in the domain `D` with its row of gates `F`. -/
structure Shape (n : ℕ) (U : Set ℂ) (F : ℂ → ℂ) (D : Set ℂ) : Prop where
  gated : Gated (cells n 4) 1 F D
  openD : IsOpen D
  openU : IsOpen U
  sub : U ⊆ D
  bd : ∀ z ∈ D, z ∈ closure U → z ∉ U → ∃ ξ ∈ box (cells n 4) 0 1, F ξ = z ∧ ∃ i : Fin n, ξ.re = 10 * i
  side : ∀ ξ ∈ box (cells n 4) 0 1, ∀ i : Fin n, |ξ.re - 10 * i| < 4 → (F ξ ∈ U ↔ ξ.re < 10 * i)

/-- The common side with the gates up to `a`. -/
def Rg (n : ℕ) (U : Set ℂ) (F : ℂ → ℂ) (a : ℝ) : Set ℂ := U ∪ F '' box (cells n a) 0 1

/-- The observed parts of the gates. -/
def sl (n : ℕ) : Set ℝ := ⋃ i : Fin n, Ioo (10 * (i : ℝ) + 1) (10 * i + 3)

theorem mem_sl {n : ℕ} {x : ℝ} : x ∈ sl n ↔ ∃ i : Fin n, 1 < x - 10 * i ∧ x - 10 * i < 3 := by
  simp only [sl, mem_iUnion, mem_Ioo]
  exact exists_congr fun i => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩

theorem sl_sub (n : ℕ) : sl n ⊆ cells n 3 := fun x hx => by
  obtain ⟨i, h1, h2⟩ := mem_sl.1 hx
  exact mem_cells.2 ⟨i, abs_lt.2 ⟨by linarith, h2⟩⟩

theorem isOpen_sl (n : ℕ) : IsOpen (sl n) := isOpen_iUnion fun _ => isOpen_Ioo

open Classical in
/-- One on `U`, and the cut-off of the gates off `U`. -/
def ch (n : ℕ) (U : Set ℂ) (F : ℂ → ℂ) (θ : ℝ → ℝ) (z : ℂ) : ℝ :=
  if z ∈ U then 1 else cutF (cells n 4) 1 F θ z

variable {n : ℕ} {U D : Set ℂ} {F : ℂ → ℂ} {θ θ' : ℝ → ℝ} {L L' p q p' q' a : ℝ}

theorem ch_U {z : ℂ} (hz : z ∈ U) : ch n U F θ z = 1 := ite_eq_left hz

theorem ch_off {z : ℂ} (hz : z ∉ U) : ch n U F θ z = cutF (cells n 4) 1 F θ z := ite_eq_right hz

namespace Shape

variable (H : Shape n U F D)
include H

theorem open_img {A : Set ℝ} (hA : IsOpen A) (hs : A ⊆ cells n 4) : IsOpen (F '' box A 0 1) :=
  (H.gated.conf (isOpen_box hA 0 1) (box_mono hs 0 1)).isOpen_target

theorem open_Rg (ha : a ≤ 4) : IsOpen (Rg n U F a) :=
  H.openU.union (H.open_img (isOpen_cells n a) (cells_mono n ha))

theorem Rg_sub (ha : a ≤ 4) : Rg n U F a ⊆ D :=
  union_subset H.sub ((image_mono (box_mono (cells_mono n ha) 0 1)).trans H.gated.maps.image_subset)

/-- The values of the cut-off of the gates near a point of a gate. -/
theorem near_gate {ξ : ℂ} (hξ : ξ ∈ box (cells n 4) 0 1) {S : Set ℝ} (hS : S ∈ 𝓝 ξ.re) :
    ∀ᶠ v in 𝓝 (F ξ), ∃ x ∈ S, cutF (cells n 4) 1 F θ v = θ x := by
  obtain ⟨S', h1, h2, h3⟩ := mem_nhds_iff.1 hS
  have ho : IsOpen (F '' box (S' ∩ cells n 4) 0 1) :=
    H.open_img (h2.inter (isOpen_cells n 4)) inter_subset_right
  filter_upwards [ho.mem_nhds ⟨ξ, ⟨⟨h3, hξ.1⟩, hξ.2⟩, rfl⟩] with v hv
  obtain ⟨ζ, hζ, rfl⟩ := hv
  exact ⟨ζ.re, h1 hζ.1.1, cutF_apply H.gated ⟨hζ.1.2, hζ.2⟩⟩

theorem far_gate (hc : HCut (cells n 4) (ccells n q) θ L) {z : ℂ} (hz : z ∈ D)
    (h : z ∉ F '' box (ccells n q) 0 1) : ∀ᶠ v in 𝓝 z, cutF (cells n 4) 1 F θ v = 0 := by
  filter_upwards [H.gated.closed_image H.openD hc.compact hc.sub hz h] with v hv
  exact cutF_zero hc hv

/-- Near the closure of `U` the cut-off is one. -/
theorem ch_one (hp : 0 < p) (h1 : ∀ x ∈ cells n p, θ x = 1) {z : ℂ} (hz : z ∈ D) (hzU : z ∈ closure U) :
    ch n U F θ =ᶠ[𝓝 z] 1 := by
  by_cases h : z ∈ U
  · filter_upwards [H.openU.mem_nhds h] with v hv using ch_U hv
  · obtain ⟨ξ, hξ, rfl, i, hi⟩ := H.bd z hz hzU h
    have hS : cells n p ∈ 𝓝 ξ.re := (isOpen_cells n p).mem_nhds (mem_cells.2 ⟨i, by rw [hi]; simpa⟩)
    filter_upwards [H.near_gate (θ := θ) hξ hS] with v hv
    by_cases hvU : v ∈ U
    · exact ch_U hvU
    · obtain ⟨x, hx, e⟩ := hv
      rw [ch_off hvU, e, h1 x hx, Pi.one_apply]

/-- Off the closure of `U` it is the cut-off of the gates. -/
theorem ch_cutF {z : ℂ} (hzU : z ∉ closure U) : ch n U F θ =ᶠ[𝓝 z] cutF (cells n 4) 1 F θ := by
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzU] with v hv
  exact ch_off fun h => hv (subset_closure h)

/-- Near a point of `U` or of the gates below `p` it is one. -/
theorem ch_one' (hp : 0 < p) (hp4 : p ≤ 4) (h1 : ∀ x ∈ cells n p, θ x = 1) {z : ℂ} (hz : z ∈ Rg n U F p) :
    ch n U F θ =ᶠ[𝓝 z] 1 := by
  by_cases hzU : z ∈ closure U
  · exact H.ch_one hp h1 (H.Rg_sub hp4 hz) hzU
  · rcases hz with h | ⟨ξ, hξ, rfl⟩
    · exact absurd (subset_closure h) hzU
    · filter_upwards [H.ch_cutF (θ := θ) hzU, H.near_gate (θ := θ) (box_mono (cells_mono n hp4) 0 1 hξ)
        ((isOpen_cells n p).mem_nhds hξ.1)] with v h2 h3
      obtain ⟨x, hx, e⟩ := h3
      rw [h2, e, h1 x hx, Pi.one_apply]

/-- Off `U` and the closed gates below `q` it is zero. -/
theorem ch_zero (hc : HCut (cells n 4) (ccells n q) θ L) (hq : 0 < q) {z : ℂ} (hz : z ∈ D)
    (h : z ∉ U) (h' : z ∉ F '' box (ccells n q) 0 1) : ch n U F θ =ᶠ[𝓝 z] 0 := by
  have hzU : z ∉ closure U := fun hcl => by
    obtain ⟨ξ, hξ, rfl, i, hi⟩ := H.bd z hz hcl h
    exact h' ⟨ξ, ⟨mem_ccells.2 ⟨i, by rw [hi]; simpa using hq.le⟩, hξ.2⟩, rfl⟩
  filter_upwards [H.ch_cutF (θ := θ) hzU, H.far_gate hc hz h'] with v h2 h3
  rw [h2, h3, Pi.zero_apply]

theorem ch_smooth (hc : HCut (cells n 4) (ccells n q) θ L) (hp : 0 < p) (h1 : ∀ x ∈ cells n p, θ x = 1)
    {z : ℂ} (hz : z ∈ D) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ch n U F θ) z := by
  by_cases hzU : z ∈ closure U
  · exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq (H.ch_one hp h1 hz hzU)
  · exact (cutF_smooth H.gated H.openD hc hz).congr_of_eventuallyEq (H.ch_cutF hzU)

theorem ch_fderiv (hp : 0 < p) (h1 : ∀ x ∈ cells n p, θ x = 1) {z : ℂ} (hz : z ∈ D) :
    ‖fderiv ℝ (ch n U F θ) z‖ ≤ ‖fderiv ℝ (cutF (cells n 4) 1 F θ) z‖ := by
  by_cases hzU : z ∈ closure U
  · have h : ch n U F θ =ᶠ[𝓝 z] fun _ => 1 := H.ch_one hp h1 hz hzU
    rw [h.fderiv_eq]
    simp
  · rw [(H.ch_cutF hzU).fderiv_eq]

/-- **The cut-off.** -/
theorem cut (hc : HCut (cells n 4) (ccells n q) θ L) (hp : 0 < p) (h1 : ∀ x ∈ cells n p, θ x = 1)
    (hq : 0 < q) (hqa : q < a) (ha : a ≤ 4) :
    Cut D (Rg n U F a) (ch n U F θ) (L ^ 2 * (1 ^ 2 * (2 * Real.pi))) := by
  have hz0 : ∀ z ∈ D, z ∉ Rg n U F a → ch n U F θ =ᶠ[𝓝 z] 0 := fun z hz hza =>
    H.ch_zero hc hq hz (fun h => hza (Or.inl h))
      fun h => hza (Or.inr (image_mono (box_mono (ccells_sub n hqa) 0 1) h))
  have hk := cutF_cut H.gated H.openD hc H.openD subset_rfl
    ((image_mono (box_mono hc.sub 0 1)).trans H.gated.maps.image_subset)
  refine ⟨fun z => ?_, fun z hz => (H.ch_smooth hc hp h1 hz).differentiableAt (by simp), fun f hf => ?_,
    fun z hz hzV => ?_, hk.nonneg, fun f hf => ?_⟩
  · by_cases hz : z ∈ U
    · rw [ch_U hz, abs_one]
    · rw [ch_off hz]; exact hk.le z
  · have hts : tsupport (fun w => ch n U F θ w * f w) ⊆ tsupport f :=
      tsupport_mul_subset_right (f := ch n U F θ) (g := f)
    refine ⟨contDiff_iff_contDiffAt.2 fun w => ?_, hf.2.1.mul_left, fun w hw => ?_⟩
    · by_cases hw : w ∈ tsupport f
      · exact (H.ch_smooth hc hp h1 (hf.2.2 hw)).mul hf.1.contDiffAt
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hw] with v hv
        rw [hv, Pi.zero_apply, mul_zero]
    · by_contra hcon
      refine notMem_tsupport_iff_eventuallyEq.2 ?_ hw
      filter_upwards [hz0 w (hf.2.2 (hts hw)) hcon] with v hv
      simp only [Pi.zero_apply]
      rw [hv, Pi.zero_apply, zero_mul]
  · have h : ch n U F θ =ᶠ[𝓝 z] fun _ => 0 := hz0 z hz hzV
    rw [h.fderiv_eq]
    simp
  · refine le_trans (lintegral_mono_set (H.Rg_sub ha)) (le_trans ?_ (hk.bound f hf))
    refine setLIntegral_mono' H.openD.measurableSet fun z hz => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (H.ch_fderiv hp h1 hz) 2)
      (sq_nonneg _)

/-- The gradient of the cut-off is square integrable. -/
theorem ch_int (hc : HCut (cells n 4) (ccells n q) θ L) (hp : 0 < p) (h1 : ∀ x ∈ cells n p, θ x = 1)
    (hq : 0 < q) : IntegrableOn (fun z => ‖fderiv ℝ (ch n U F θ) z‖ ^ 2) D := by
  refine ⟨((measurable_fderiv ℝ _).norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg _)]
  have h2 := cutF_lintegral H.gated H.openD hc H.openD subset_rfl
    ((image_mono (box_mono hc.sub 0 1)).trans H.gated.maps.image_subset) fun _ => 1
  have h3 : ∫⁻ z in D, ENNReal.ofReal (‖fderiv ℝ (ch n U F θ) z‖ ^ 2) ≤
      ∫⁻ z in D, ENNReal.ofReal (‖fderiv ℝ (cutF (cells n 4) 1 F θ) z‖ ^ 2 * 1) := by
    refine setLIntegral_mono' H.openD.measurableSet fun z hz => ENNReal.ofReal_le_ofReal ?_
    rw [mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) (H.ch_fderiv hp h1 hz) 2
  refine (h3.trans_eq h2).trans_lt ?_
  refine lt_of_le_of_lt (setLIntegral_mono' (measurableSet_box hc.compact.measurableSet 0 1)
    (g := fun _ => ENNReal.ofReal (L ^ 2)) fun z _ => ENNReal.ofReal_le_ofReal ?_) ?_
  · rw [mul_one, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc.slope _) 2
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((volume_box_ccells n hq.le).trans_lt ENNReal.ofReal_lt_top)

/-- The difference of two cut-offs lives in the observed parts. -/
theorem ch_diff (hc : HCut (cells n 4) (ccells n q) θ L) (hc' : HCut (cells n 4) (ccells n q') θ' L')
    (hp : 1 < p) (hp' : 1 < p') (h1 : ∀ x ∈ cells n p, θ x = 1) (h1' : ∀ x ∈ cells n p', θ' x = 1)
    (hq : 0 < q) (hq' : 0 < q') (hq3 : q < 3) (hq3' : q' < 3) (hpq : p ≤ 4) (hpq' : p' ≤ 4) {f : ℂ → ℝ}
    (hf : f ∈ zeroSpace D) :
    (fun z => (ch n U F θ' z - ch n U F θ z) * f z) ∈ zeroSpace (F '' box (sl n) 0 1) := by
  have hts : tsupport (fun w => (ch n U F θ' w - ch n U F θ w) * f w) ⊆ tsupport f :=
    tsupport_mul_subset_right (f := fun w => ch n U F θ' w - ch n U F θ w) (g := f)
  refine ⟨contDiff_iff_contDiffAt.2 fun w => ?_, hf.2.1.mul_left, fun w hw => ?_⟩
  · by_cases hw : w ∈ tsupport f
    · exact ((H.ch_smooth hc' (by linarith) h1' (hf.2.2 hw)).sub
        (H.ch_smooth hc (by linarith) h1 (hf.2.2 hw))).mul hf.1.contDiffAt
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hw] with v hv
      rw [hv, Pi.zero_apply, mul_zero]
  · by_contra hcon
    have hwD := hf.2.2 (hts hw)
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hw
    suffices h : ch n U F θ' =ᶠ[𝓝 w] ch n U F θ by
      filter_upwards [h] with v hv
      rw [hv, sub_self, zero_mul, Pi.zero_apply]
    by_cases h2 : w ∈ Rg n U F (min p p')
    · have h3 : w ∈ Rg n U F p := h2.imp_right
        (image_mono (box_mono (cells_mono n (min_le_left _ _)) 0 1) ·)
      have h4 : w ∈ Rg n U F p' := h2.imp_right
        (image_mono (box_mono (cells_mono n (min_le_right _ _)) 0 1) ·)
      exact (H.ch_one' (by linarith) hpq' h1' h4).trans (H.ch_one' (by linarith) hpq h1 h3).symm
    · have hU : w ∉ U := fun h => h2 (Or.inl h)
      have hout : ∀ r, r < 3 → w ∉ F '' box (ccells n r) 0 1 := by
        rintro r hr ⟨ξ, hξ, rfl⟩
        obtain ⟨i, hi⟩ := mem_ccells.1 hξ.1
        have hξ4 : ξ ∈ box (cells n 4) 0 1 := ⟨ccells_sub n (by linarith) hξ.1, hξ.2⟩
        have h5 : ¬ ξ.re < 10 * i := fun h => hU ((H.side ξ hξ4 i (by linarith)).2 h)
        have h6 : ¬ |ξ.re - 10 * i| < min p p' := fun h =>
          h2 (Or.inr ⟨ξ, ⟨mem_cells.2 ⟨i, h⟩, hξ.2⟩, rfl⟩)
        rw [abs_of_nonneg (by linarith)] at h6 hi
        have h7 : 1 < min p p' := lt_min hp hp'
        exact hcon ⟨ξ, ⟨mem_sl.2 ⟨i, by linarith, by linarith⟩, hξ.2⟩, rfl⟩
      exact (H.ch_zero hc' hq' hwD hU (hout q' hq3')).trans (H.ch_zero hc hq hwD hU (hout q hq3)).symm

/-- Where the first cut-off does not vanish the second is one. -/
theorem ch_sep (hc : HCut (cells n 4) (ccells n q) θ L) (hq : 0 < q) (hqp : q < p') (hp' : p' ≤ 4)
    (h1' : ∀ x ∈ cells n p', θ' x = 1) {z : ℂ} (hz : z ∈ D) :
    ch n U F θ =ᶠ[𝓝 z] 0 ∨ ch n U F θ' =ᶠ[𝓝 z] 1 := by
  by_cases h : z ∈ Rg n U F p'
  · exact Or.inr (H.ch_one' (by linarith) hp' h1' h)
  · exact Or.inl (H.ch_zero hc hq hz (fun hU => h (Or.inl hU))
      fun hm => h (Or.inr (image_mono (box_mono (ccells_sub n hqp) 0 1) hm)))

end Shape

end IGBlueprint.Lib.N11_1FinCap
