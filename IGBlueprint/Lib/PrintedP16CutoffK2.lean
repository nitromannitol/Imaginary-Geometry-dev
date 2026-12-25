import IGBlueprint.Lib.PrintedP16CutoffPieces
import IGBlueprint.Lib.PrintedP16CutoffK1
import IGBlueprint.Lib.PrintedP16CutoffReflect
import IGBlueprint.Lib.N30_1PastGeometry

/-!
# Components cut off by the path: the situation at the cut, and the first good points

`atCutOf` leads from the hypotheses of the theorems to those of the pieces. `k2` is the piece `K2`:
the rest of the path is a continuum in the closed disk, and a boundary point whose value the path
does not visit after the time `t` is good at that time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.PrintedIV.Cutoff

open IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (hull_trace ray_trace trans_e step_e mapOf_trace)

theorem atCutOf : AtCutOf := by
  intro e s V F hg hV hF
  obtain ⟨-, -, S, hS, hl, hx, hc⟩ := k1 e s V hg hV
  have h0 : F 0 ∈ V := hF.2.2.2 ▸ mem_image_of_mem F (mem_D.2 (by simp))
  rw [hl _ h0]
  exact ⟨hS, N30_1PastGeometry.geometricTo_mono hg hS, V, hc, hF, hl, hx⟩

theorem AtCut.mapsTo {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S) :
    ∀ x ∈ D, F x ∈ e.exterior t := fun x hx => by
  obtain ⟨-, V, -, hF, -, hx'⟩ := h
  exact hx' t ht (hF.2.2.2 ▸ mem_image_of_mem F hx)

theorem AtCut.tendsto {e : PlaneRay} {F : ℂ → ℂ} {S : ℝ} (h : AtCut e F S) {Z : ℂ}
    (hZ : Z ∈ circle) : Tendsto F (𝓝[D] Z) (𝓝 (F Z)) := by
  obtain ⟨-, V, -, hF, -⟩ := h
  exact (hF.1 Z (circle_subset_closure hZ)).mono_left (nhdsWithin_mono _ subset_closure)

theorem AtCut.boundary {e : PlaneRay} {F : ℂ → ℂ} {S : ℝ} (h : AtCut e F S) {Z : ℂ}
    (hZ : Z ∈ circle) : F Z ∈ e.trace S := by
  obtain ⟨-, V, hV, hF, -⟩ := h
  exact boundary_mem hV.1 hF hZ

/-- The tip of the inward chain in the closed disk, and its place in the plane. -/
theorem tip_facts {e : PlaneRay} {S t : ℝ} (hg : e.geometricTo S) {u : ℝ≥0} (hu : t + u ≤ S) :
    ‖(e.inward t).tip u‖ ≤ 1 ∧ (e.inward t).tip u ≠ 0 ∧
      N24_3Fin.F (e.trace t) ((e.inward t).tip u) = e.η (t + u) := by
  have hle : t ≤ t + u := le_add_of_nonneg_right u.2
  have h1 : (t + u - t).toNNReal = u := by rw [add_sub_cancel_left]; exact Real.toNNReal_coe
  have h2 : (e.inward t).tip u = N24_3Fin.psi e t (t + u) (cis (-e.U (t + u))) := by
    show radialInv (e.inward t).W u (cis ((e.inward t).W u)) = _
    rw [N24_3Fin.cis_inward, N24_3Fin.psi, h1]
  have tr := trans_e hg hle hu
  have hn := norm_cis_one (-e.U (t + u))
  rw [h2]
  exact ⟨tr.le hn.le, tr.ne _ hn.le (Complex.exp_ne_zero _), N24_3Fin.tip_e hg hle hu⟩

/-- The chart map in the disk: its place, and the way back. -/
theorem AtCut.psi_mem {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S) {x : ℂ}
    (hx : x ∈ D) : (‖psi e F t x‖ < 1 ∧ psi e F t x ≠ 0) ∧
      N24_3Fin.F (e.trace t) (psi e F t x) = F x := by
  have hK := hull_trace h.1 ht.le
  obtain ⟨-, hex, hj⟩ := ray_trace h.1 ht.le
  have hm : F x ∈ N24_3Fin.ext (e.trace t) := hex ▸ h.mapsTo ht x hx
  rw [psi, hj]
  exact ⟨N24_3Fin.mem_punc.1 (hK.J_mem hm), hK.F_J hm⟩

theorem AtCut.psi_diff {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S) :
    DifferentiableOn ℂ (psi e F t) D := by
  have hK := hull_trace h.1 ht.le
  obtain ⟨-, hex, hj⟩ := ray_trace h.1 ht.le
  have hm : ∀ x ∈ D, F x ∈ N24_3Fin.ext (e.trace t) := fun x hx => hex ▸ h.mapsTo ht x hx
  obtain ⟨-, V, -, hF, -⟩ := h
  exact (hK.J_diff.comp hF.2.1 hm).congr fun x _ => by rw [psi, hj, Function.comp_apply]

theorem AtCut.psi_inj {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S) :
    InjOn (psi e F t) D := fun x hx y hy hxy => by
  have h1 := (h.psi_mem ht hx).2
  rw [hxy, (h.psi_mem ht hy).2] at h1
  obtain ⟨-, V, -, hF, -⟩ := h
  exact hF.2.2.1 hx hy h1.symm

/-- The extension has the limit of the chart map as its value. -/
theorem tendsto_ext {g G : ℂ → ℂ} {N : Set ℂ} (hN : IsOpen N) (hG : DifferentiableOn ℂ G N)
    (hE : EqOn G g (N ∩ D)) {Z : ℂ} (hZ : Z ∈ N) : Tendsto g (𝓝[D] Z) (𝓝 (G Z)) := by
  refine (((hG.differentiableAt (hN.mem_nhds hZ)).continuousAt.tendsto).mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hZ)]
    with x hx hxN using hE ⟨hxN, hx⟩

/-- The inverse chart sends a boundary value of `psi` on the circle back to that of `F`. -/
theorem AtCut.back {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S) {Z y : ℂ}
    (hZ : Z ∈ circle) (hy : ‖y‖ = 1) (hlim : Tendsto (psi e F t) (𝓝[D] Z) (𝓝 y)) :
    N24_3Fin.F (e.trace t) y = F Z := by
  have hK := hull_trace h.1 ht.le
  have := neBot_circle hZ
  have hy0 : y ≠ 0 := norm_ne_zero_iff.1 (by rw [hy]; exact one_ne_zero)
  have hb : ∀ᶠ x in 𝓝[D] Z, psi e F t x ∈ closedBall (0 : ℂ) 1 \ {0} := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h1 := (h.psi_mem ht hx).1
    exact ⟨mem_closedBall_zero_iff.2 h1.1.le, h1.2⟩
  refine tendsto_nhds_unique ((hK.F_cont _ ⟨mem_closedBall_zero_iff.2 hy.le, hy0⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hlim, hb⟩)) ((h.tendsto hZ).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (h.psi_mem ht hx).2.symm

/-- If the values of `F` near `Z` on the circle lie on the path before `t`, `psi` extends at `Z`. -/
theorem AtCut.extend {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S) {Z : ℂ}
    (hZ : Z ∈ circle) {r : ℝ} (hr : 0 < r) (hold : ∀ W ∈ circle ∩ ball Z r, F W ∈ e.trace t) :
    ∃ (N : Set ℂ) (G : ℂ → ℂ), IsOpen N ∧ Z ∈ N ∧ DifferentiableOn ℂ G N ∧
      EqOn G (psi e F t) (N ∩ D) ∧ ∀ x ∈ N ∩ circle, G x ∈ circle := by
  obtain ⟨u, rfl⟩ : ∃ u : ℝ, cis u = Z := by
    refine ⟨Z.arg, ?_⟩
    have h1 := Complex.norm_mul_exp_arg_mul_I Z
    rwa [mem_sphere_zero_iff_norm.1 hZ, Complex.ofReal_one, one_mul] at h1
  obtain ⟨N, G, hNo, huN, hGd, hGe, hG1⟩ := extend_of_norm (g := psi e F t) hr
    ((h.psi_diff ht).mono inter_subset_left) (fun x hx => (h.psi_mem ht hx.1).1.2)
    fun W hW => norm_psi_tendsto h.1 ht.le (h.mapsTo ht) (h.tendsto hW.1) (hold W hW)
  exact ⟨N, G, hNo, huN, hGd, hGe, fun x hx => mem_sphere_zero_iff_norm.2 (hG1 x hx)⟩

theorem rest_index {t S : ℝ} (ht : t ≤ S) :
    {u : ℝ≥0 | t + u ≤ S} = Icc 0 (S - t).toNNReal := by
  ext u
  have h1 : u ≤ (S - t).toNNReal ↔ (u : ℝ) ≤ S - t := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sub_nonneg.2 ht)]
  constructor
  · intro h
    have h2 : t + (u : ℝ) ≤ S := h
    exact ⟨bot_le, h1.2 (by linarith)⟩
  · intro h
    have h2 := h1.1 h.2
    show t + (u : ℝ) ≤ S
    linarith

theorem k2 : K2 := by
  intro e F S t h ht
  have hg := h.1
  have hK := hull_trace hg ht.le
  have hc : ContinuousOn (e.inward t).tip {u : ℝ≥0 | t + u ≤ S} := (hg.2.2.2 t ht.le).2.2.1
  refine ⟨?_, ⟨?_, ?_⟩, ?_, fun y hy => ⟨?_, ?_⟩, fun Z hZ hZF => ?_⟩
  · unfold rest
    rw [rest_index ht.le] at hc ⊢
    exact isCompact_Icc.image_of_continuousOn hc
  · exact ⟨_, mem_image_of_mem _ (show t + ((0 : ℝ≥0) : ℝ) ≤ S by simpa using ht.le)⟩
  · unfold rest
    rw [rest_index ht.le] at hc ⊢
    exact isPreconnected_Icc.image _ hc
  · rintro _ ⟨u, hu, rfl⟩
    rw [N24_3Fin.closure_D]
    exact mem_closedBall_zero_iff.2 (tip_facts hg hu).1
  · rintro ⟨u, hu, rfl⟩
    exact ⟨e.η (t + u), mem_insert_of_mem _ ⟨t + u, hu, rfl⟩,
      ((hg.2.2.2 t ht.le).2.2.2 u hu).2.1.symm⟩
  · rintro ⟨w, hw, hwe⟩
    have hy1 := mem_D.1 hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [(N24_3Fin.ray_spec hg ht.le).2.1] at hwe
      exact OnePoint.coe_ne_infty _ hwe
    have hyp := N24_3Fin.mem_punc.2 ⟨hy1, hy0⟩
    rw [← mapOf_trace hg ht.le, hK.mapOf_eq hy1.le hy0] at hwe
    have hwF : w = N24_3Fin.F (e.trace t) y := OnePoint.coe_injective hwe
    have hwt : w ∉ e.trace t := hwF ▸ N24_3Fin.Hull.ext_disjoint (hK.F_mem hyp)
    rcases hw with rfl | ⟨r, hr, rfl⟩
    · exact absurd (mem_insert _ _) hwt
    have htr : t < r := lt_of_not_ge fun hrt => hwt (mem_insert_of_mem _ ⟨r, hrt, rfl⟩)
    have hu : t + ((r - t).toNNReal : ℝ) = r := by
      rw [Real.coe_toNNReal _ (sub_nonneg.2 htr.le)]; ring
    have hrS : t + ((r - t).toNNReal : ℝ) ≤ S := hu.le.trans hr
    obtain ⟨h1, h2, h3⟩ := tip_facts hg hrS
    rw [hu, hwF] at h3
    refine ⟨(r - t).toNNReal, hrS, ?_⟩
    have h4 : ‖(e.inward t).tip (r - t).toNNReal‖ < 1 := lt_of_le_of_ne h1 fun h5 => by
      have h6 := hK.F_circle h5
      rw [h3, ← hwF] at h6
      exact hwt h6
    exact hK.F_inj (N24_3Fin.mem_punc.2 ⟨h4, h2⟩) hyp h3
  -- the last part: a boundary point which the path does not visit after `t`
  have hcI : IsCompact (e.η '' Icc t S) :=
    isCompact_Icc.image_of_continuousOn (hg.2.2.1.mono Icc_subset_Iic_self)
  have hFc : ContinuousWithinAt F (closure D) Z := by
    obtain ⟨-, V, -, hF, -⟩ := h
    exact hF.1 Z (circle_subset_closure hZ)
  obtain ⟨r, hr, hrF⟩ := Metric.mem_nhdsWithin_iff.1 (hFc (hcI.isClosed.isOpen_compl.mem_nhds hZF))
  have hold : ∀ W ∈ circle ∩ ball Z r, F W ∈ e.trace t := fun W hW => by
    rcases h.boundary hW.1 with h0 | ⟨v, hv, hvW⟩
    · rw [h0]; exact mem_insert _ _
    · have hvt : v ≤ t := not_lt.1 fun htv =>
        hrF ⟨hW.2, circle_subset_closure hW.1⟩ ⟨v, ⟨htv.le, hv⟩, hvW⟩
      exact mem_insert_of_mem _ ⟨v, hvt, hvW⟩
  obtain ⟨N, G, hNo, hZN, hGd, hGe, hG1⟩ := h.extend ht hZ hr hold
  refine ⟨hZ, N, G, hNo, hZN, hGd, hGe, hG1, ?_⟩
  rintro ⟨v, hv, hvG⟩
  have hback := h.back ht hZ (mem_sphere_zero_iff_norm.1 (hG1 _ ⟨hZN, hZ⟩))
    (tendsto_ext hNo hGd hGe hZN)
  rw [← hvG, (tip_facts hg hv).2.2] at hback
  exact hZF ⟨t + v, ⟨le_add_of_nonneg_right v.2, hv⟩, hback⟩

end IGBlueprint.PrintedIV.Cutoff
