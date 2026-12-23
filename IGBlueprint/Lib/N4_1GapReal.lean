import IGBlueprint.Lib.N4_1GapFlow
import InteractingSLE.Spec.Sec7.Lemma71BStop

/-! # Node 4.1, fact 6 (c): real points of two stages with one history

* `off_closure_transfer`: a flat point is off the closed hull for one launch if it is for the
  other one.
* `flow_mono`: the real flow is strictly increasing on the points which are not swallowed.
* `img_transfer`: an increasing continuous map which carries the real flow of one driver to the
  one of another driver carries the geometric image of a force point to the one of its partner. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal
open QuantumZipper (fwdMap fwdHull IsForwardSol)
open InteractingSLE.MartChar.RealFlow

namespace IGBlueprint.Lib.N4_1Gap

open IGBlueprint IGBlueprint.Lib.N4_1

theorem off_closure_transfer {N : Nest} {A B : Launch} (hN : N.valid) (hA : A.valid N)
    (hB : B.valid N) {K K' : Set ℂ} (hK' : K' ⊆ QuantumZipper.H)
    (h : ∀ z ∈ points N.outer.inside, localCoord A.embed z ∈ K ↔ localCoord B.embed z ∈ K')
    {x : ℝ} (hx : x ∈ Ioo N.outer.l N.outer.r) (hoff : (A.wall x : ℂ) ∉ closure K) :
    (B.wall x : ℂ) ∉ closure K' := by
  have hev : ∀ᶠ z in 𝓝[QuantumZipper.H] (x : ℂ), localCoord A.embed z ∉ K :=
    ((tendsto_local hN hA hx).mono_right nhdsWithin_le_nhds).eventually
      (Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hoff)
        fun z hz h => hz (subset_closure h))
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨ρ, hρ, hball⟩ := hev
  obtain ⟨ε, hε, him⟩ := half_ball_image hN hB hx hρ
  intro hcl
  obtain ⟨w, hw, hwd⟩ := Metric.mem_closure_iff.1 hcl ε hε
  obtain ⟨z, hz, hzO, rfl⟩ := him w (by rwa [mem_ball, dist_comm]) (hK' hw)
  exact hball ⟨hz, inside_le_hWin hN.2.2.1 hzO⟩ ((h z hzO).2 hw)

/-! ### The real flow -/

section Flow

variable {W : ℝ → ℝ} {T : ℝ} (hW : Continuous W) (hW0 : W 0 = 0) (hT : 0 ≤ T)
include hW hW0 hT

theorem alive_iff {x : ℝ} (hx : x ≠ 0) :
    (∃ u, IsForwardSol W (x : ℂ) T u) ↔ (x : ℂ) ∉ closure (fwdHull W T) :=
  ⟨fun h => InteractingSLE.RealContact.Term.notMem_closure_fwdHull_of_alive hW hT h,
    fun h => InteractingSLE.Supp8.BHMean.exists_isForwardSol_of_notMem_closure hW hW0 hT h hx⟩

omit hW hT in
theorem ne_zero_of_alive {x : ℝ} (hT : 0 ≤ T) (h : ∃ u, IsForwardSol W (x : ℂ) T u) : x ≠ 0 := by
  rintro rfl
  obtain ⟨u, hu⟩ := h
  have h0 := hu.2 0 ⟨le_rfl, hT⟩
  apply h0.1
  rw [h0.2, hW0]
  simp

theorem right_flow {x : ℝ} (hx : 0 < x) (h : ∃ u, IsForwardSol W (x : ℂ) T u) :
    Alive W x T ∧ gImg W x T = (fwdMap W T x).re + W T := by
  have hx' : W 0 < x := by rwa [hW0]
  refine ⟨(InteractingSLE.Certify2426.exists_isForwardSol_iff_alive hW hx').1 h, ?_⟩
  rw [InteractingSLE.Certify2426.re_fwdMap_eq_cflow hW hx' hT h, gImg, add_comm]

theorem left_flow {x : ℝ} (hx : x < 0) (h : ∃ u, IsForwardSol W (x : ℂ) T u) :
    Alive (fun s => -W s) (-x) T ∧
      gImg (fun s => -W s) (-x) T = -((fwdMap W T x).re + W T) := by
  have hx' : x < W 0 := by rwa [hW0]
  have hx2 : -W 0 < -x := by linarith
  refine ⟨(InteractingSLE.Certify2426.exists_isForwardSol_iff_alive hW.neg hx2).1
    (InteractingSLE.Certify2426.exists_isForwardSol_neg_iff.1 h), ?_⟩
  rw [InteractingSLE.Certify2426.re_fwdMap_eq_neg_cflow hW hx' hT h, gImg]
  ring

omit hT in
theorem alive_right_iff {x : ℝ} (hx : 0 < x) :
    Alive W x T ↔ ∃ u, IsForwardSol W (x : ℂ) T u :=
  (InteractingSLE.Certify2426.exists_isForwardSol_iff_alive hW (by rwa [hW0])).symm

omit hT in
theorem alive_left_iff {x : ℝ} (hx : x < 0) :
    Alive (fun s => -W s) (-x) T ↔ ∃ u, IsForwardSol W (x : ℂ) T u :=
  ((InteractingSLE.Certify2426.exists_isForwardSol_neg_iff).trans
    (InteractingSLE.Certify2426.exists_isForwardSol_iff_alive hW.neg
      (show -W 0 < -x by rw [hW0]; linarith))).symm

/-- **The real flow is strictly increasing.** -/
theorem flow_mono {x y : ℝ} (hxy : x < y) (hx : ∃ u, IsForwardSol W (x : ℂ) T u)
    (hy : ∃ u, IsForwardSol W (y : ℂ) T u) : (fwdMap W T x).re < (fwdMap W T y).re := by
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  rcases (ne_zero_of_alive hW0 hT hx).lt_or_gt with h | h
  · rcases (ne_zero_of_alive hW0 hT hy).lt_or_gt with h' | h'
    · obtain ⟨-, e1⟩ := left_flow hW hW0 hT h hx
      obtain ⟨ha, e2⟩ := left_flow hW hW0 hT h' hy
      have hWn : Continuous fun s => -W s := hW.neg
      have := (cflow_lt_and_sub_le hWn ha (neg_lt_neg hxy) hT hTT).1
      simp only [gImg] at e1 e2
      linarith
    · exact ((real_flow hW hW0 hx hTT).2.2 h).trans ((real_flow hW hW0 hy hTT).2.1 h')
  · obtain ⟨ha, e1⟩ := right_flow hW hW0 hT h hx
    obtain ⟨-, e2⟩ := right_flow hW hW0 hT (h.trans hxy) hy
    have := (cflow_lt_and_sub_le hW ha hxy hT hTT).1
    simp only [gImg] at e1 e2
    linarith

end Flow

/-! ### Geometric images of force points -/

theorem img_transfer {W W' : ℝ → ℝ} (hW : Continuous W) (hW' : Continuous W') {t t' : ℝ}
    (ht : 0 ≤ t) (ht' : 0 ≤ t') {g h F : ℝ → ℝ} {x r : ℝ} (hxr : x < r)
    (hg : StrictMonoOn g (Icc x r)) (hgc : ContinuousOn g (Icc x r))
    (hh : StrictMonoOn h (Icc x r)) (hhc : ContinuousOn h (Icc x r))
    (hr : Alive W (g r) t)
    (hal : ∀ ξ ∈ Ioc x r, Alive W (g ξ) t ↔ Alive W' (h ξ) t')
    (hval : ∀ ξ ∈ Ioc x r, Alive W (g ξ) t → F (gImg W (g ξ) t) = gImg W' (h ξ) t')
    (hF : MonotoneOn F (Icc (W t) (gImg W (g r) t)))
    (hFc : ContinuousOn F (Icc (W t) (gImg W (g r) t))) :
    F (rightImg W (g x) t) = rightImg W' (h x) t' := by
  have hx : x ∈ Icc x r := left_mem_Icc.2 hxr.le
  have hrr : r ∈ Icc x r := right_mem_Icc.2 hxr.le
  have hrr' : r ∈ Ioc x r := ⟨hxr, le_rfl⟩
  have hr' : Alive W' (h r) t' := (hal r hrr').1 hr
  have hmono : ∀ {V : ℝ → ℝ}, Continuous V → ∀ {τ y y' : ℝ}, 0 ≤ τ → Alive V y τ → y ≤ y' →
      gImg V y τ ≤ gImg V y' τ := by
    intro V hV τ y y' hτ hy hyy
    rcases hyy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have := (cflow_lt_and_sub_le hV hy hlt hτ ⟨hτ, le_rfl⟩).1
      simp only [gImg]
      linarith
  set v := rightImg W (g x) t with hv
  have hvm : v ∈ Icc (W t) (gImg W (g r) t) :=
    ⟨le_rightImg hW _ ht, rightImg_le_gImg hW ht (hg hx hrr hxr) hr⟩
  have hmem : ∀ ξ ∈ Ioc x r, Alive W (g ξ) t → gImg W (g ξ) t ∈ Icc (W t) (gImg W (g r) t) :=
    fun ξ hξ ha => ⟨(ha.lt_gImg hW ⟨ht, le_rfl⟩).le,
      hmono hW ht ha (hg.monotoneOn ⟨hξ.1.le, hξ.2⟩ hrr hξ.2)⟩
  have hpre : ∀ {k : ℝ → ℝ}, StrictMonoOn k (Icc x r) → ContinuousOn k (Icc x r) → ∀ y,
      k x < y → y ≤ k r → ∃ ξ ∈ Ioc x r, k ξ = y := by
    intro k _ hkc y h1 h2
    obtain ⟨ξ, hξ, he⟩ := intermediate_value_Icc hxr.le hkc ⟨h1.le, h2⟩
    refine ⟨ξ, ⟨lt_of_le_of_ne hξ.1 fun e => ?_, hξ.2⟩, he⟩
    rw [← e] at he
    exact h1.ne he
  refine le_antisymm (le_csInf (imgSet_nonempty hW' _ ht') ?_) (le_of_forall_pos_le_add ?_)
  · rintro _ ⟨y, hy, hya, rfl⟩
    rcases le_or_gt y (h r) with hle | hgt
    · obtain ⟨ξ, hξ, rfl⟩ := hpre hh hhc y hy hle
      have ha := (hal ξ hξ).2 hya
      rw [← hval ξ hξ ha]
      exact hF hvm (hmem ξ hξ ha)
        (rightImg_le_gImg hW ht (hg hx ⟨hξ.1.le, hξ.2⟩ hξ.1) ha)
    · refine (hF hvm (hmem r hrr' hr) hvm.2).trans ?_
      rw [hval r hrr' hr]
      exact hmono hW' ht' hr' hgt.le
  · intro η hη
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousOn_iff.1 hFc v hvm η hη
    obtain ⟨y, hy, hya, hyv⟩ := exists_lt_of_rightImg_lt hW ht (show v < v + δ by linarith)
    have key : ∃ ξ ∈ Ioc x r, Alive W (g ξ) t ∧ gImg W (g ξ) t < v + δ := by
      rcases le_or_gt y (g r) with hle | hgt
      · obtain ⟨ξ, hξ, rfl⟩ := hpre hg hgc y hy hle
        exact ⟨ξ, hξ, hya, hyv⟩
      · exact ⟨r, hrr', hr, (hmono hW ht hr hgt.le).trans_lt hyv⟩
    obtain ⟨ξ, hξ, ha, hlt⟩ := key
    have hge : v ≤ gImg W (g ξ) t := rightImg_le_gImg hW ht (hg hx ⟨hξ.1.le, hξ.2⟩ hξ.1) ha
    have h1 := hd _ (hmem ξ hξ ha) (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
    rw [Real.dist_eq] at h1
    have h2 := (abs_lt.1 h1).2
    have h3 := rightImg_le_gImg hW' ht' (hh hx ⟨hξ.1.le, hξ.2⟩ hξ.1) ((hal ξ hξ).1 ha)
    rw [← hval ξ hξ ha] at h3
    linarith

end IGBlueprint.Lib.N4_1Gap
