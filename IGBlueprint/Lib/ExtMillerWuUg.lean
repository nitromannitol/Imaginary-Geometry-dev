import IGBlueprint.Lib.ExtMillerWuPk
import InteractingSLE.Spec.Supplement.SB2YiShift

/-!
# Miller–Wu, intersection dimension: a point of the arc of a pocket at a later time

A point `F y ∈ ℍ` of the boundary of a component `D` of the complement of the trace is `η t₀`. At times `τ` slightly
later, `D` is not swallowed (`Pk.free_later`), and `F y` is the boundary value of the inverse map at a real point
whose half disc is mapped into `D` (`Pk.up_point`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE InteractingSLE.Sec5.Aux61TwoS
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {F : ℂ → ℂ} {D : Set ℂ} {τ : ℝ}

/-- A later point of the trace is off the hull. -/
theorem Smp.later (S : Smp W η) (hτ : 0 ≤ τ) {t : ℝ} (ht : τ < t) (hH : η t ∈ QuantumZipper.H) :
    η t ∉ fwdHull W τ := by
  have h := (Theorem14.SB.Sx.shift_facts S.tr S.c S.z hτ ht.le (S.inj.mono Icc_subset_Ici_self)).2.2.2 (t - τ)
    (by linarith) le_rfl (by rwa [add_sub_cancel])
  have := Theorem14.GW2TipSystem.Gm.mem_diff_of_shiftTip_mem_H S.tr S.c S.z hτ (by linarith : 0 ≤ t - τ) h.1
  rw [add_sub_cancel] at this
  exact this.2

theorem Smp.cl (S : Smp W η) (_hτ : 0 ≤ τ) : IsClosed (η '' Icc 0 τ) :=
  (isCompact_Icc.image_of_continuousOn (S.tr.2.1.mono Icc_subset_Ici_self)).isClosed

namespace Pk

variable (K : Pk η F D)
include K

/-- A component with a later point on its boundary is not swallowed. -/
theorem free (S : Smp W η) (hτ : 0 ≤ τ) {t : ℝ} (ht : τ < t) (hH : η t ∈ QuantumZipper.H) (hcl : η t ∈ closure D) :
    ∀ z ∈ D, z ∉ fwdHull W τ := by
  have hO := QuantumZipper.FwdHolo.isOpen_compl_fwdHull S.c hτ
  obtain ⟨w, hw, hwD⟩ := mem_closure_iff.1 hcl _ hO ⟨hH, S.later hτ ht hH⟩
  intro z hz hzK
  have hA := (S.cl hτ).closure_eq
  have hsub : D ⊆ QuantumZipper.H \ closure (η '' Icc 0 τ) := by
    rw [hA]
    exact fun v hv => ⟨(K.sub hv).1, fun h => (K.sub hv).2 (image_mono Icc_subset_Ici_self h)⟩
  rw [S.tr.2.2 τ hτ] at hzK
  have hb := hzK.2.resolve_left fun h => (hsub hz).2 h
  have hDc : IsPreconnected D := by
    obtain ⟨z₀, -, h⟩ := K.comp; rw [h]; exact isPreconnected_connectedComponentIn
  refine hw.2 ?_
  rw [S.tr.2.2 τ hτ]
  refine ⟨hw.1, Or.inr ?_⟩
  rwa [← connectedComponentIn_eq (hDc.subset_connectedComponentIn hz hsub hwD)]

theorem F_cl {y : ℂ} (hy : y ∈ Hbar) : F y ∈ closure D := by
  rw [← K.img]
  have h1 : y ∈ closure QuantumZipper.H := by rw [closure_H]; exact hy
  exact ((K.cont y hy).mono H_sub_Hbar).mem_closure_image h1

/-- A boundary value in `ℍ` is a point of the trace. -/
theorem on_trace {y : ℝ} (hcl : IsClosed (η '' Ici 0)) (hy : F y ∈ QuantumZipper.H) : ∃ t, 0 ≤ t ∧ η t = F y := by
  by_contra hn
  have h1 : F y ∈ QuantumZipper.H \ η '' Ici 0 := ⟨hy, fun ⟨t, ht, h⟩ => hn ⟨t, ht, h⟩⟩
  have hO : IsOpen (QuantumZipper.H \ η '' Ici 0) := QuantumZipper.isOpen_H.sdiff hcl
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hO _ h1
  obtain ⟨w, hw, hwD⟩ := mem_closure_iff.1 (K.F_cl (of_mem_Hbar y)) _ isOpen_ball (mem_ball_self hr)
  have h2 := K.sub_of_meet (convex_ball _ r).isPreconnected hb hw hwD (mem_ball_self hr)
  rw [← K.img] at h2
  obtain ⟨q, hq, he⟩ := h2
  have := K.inj (H_sub_Hbar hq) (of_mem_Hbar y) he
  rw [this] at hq
  exact lt_irrefl _ (show (0 : ℝ) < (y : ℂ).im from hq)

/-- **The arc point at a later time.** -/
theorem up_point (S : Smp W η) (hτ : 0 ≤ τ) {y t₀ : ℝ} (hy : F y ∈ QuantumZipper.H) (ht₀ : 0 ≤ t₀)
    (he : η t₀ = F y) (hlt : t₀ < τ) (hfree : ∀ z ∈ D, z ∉ fwdHull W τ) :
    ∃ x : ℝ, x ≠ 0 ∧ Fb W τ x = F y ∧ ∃ δ > 0, (∀ z ∈ QuantumZipper.H ∩ ball (x : ℂ) δ, fwdMapInv W τ z ∈ D) ∧
      ∀ x' : ℝ, (x' : ℂ) ∈ ball (x : ℂ) δ → 0 < (Fb W τ x').im := by
  obtain ⟨C, hC⟩ := S.Fb_sub hτ
  have hne := FiniteEndpoint.neBot_nhdsWithin_H (z := (y : ℂ)) (by simp)
  set 𝒰 := Ultrafilter.of (𝓝[QuantumZipper.H] (y : ℂ))
  have h𝒰 : (𝒰 : Filter ℂ) ≤ 𝓝[QuantumZipper.H] (y : ℂ) := Ultrafilter.of_le _
  set w : ℂ → ℂ := fun q => fwdMap W τ (F q) with hw
  have hH : ∀ᶠ q in (𝒰 : Filter ℂ), q ∈ QuantumZipper.H := h𝒰 self_mem_nhdsWithin
  have hFlim : Tendsto F (𝒰 : Filter ℂ) (𝓝 (F y)) :=
    ((K.cont y (of_mem_Hbar y)).mono H_sub_Hbar).tendsto.mono_left h𝒰
  have hD : ∀ q ∈ QuantumZipper.H, F q ∈ D := fun q hq => by rw [← K.img]; exact mem_image_of_mem F hq
  have hmem : ∀ q ∈ QuantumZipper.H, F q ∈ QuantumZipper.H \ fwdHull W τ := fun q hq =>
    ⟨(K.sub (hD q hq)).1, hfree _ (hD q hq)⟩
  have hwH : ∀ q ∈ QuantumZipper.H, w q ∈ QuantumZipper.H := fun q hq =>
    QuantumZipper.FwdHolo.mapsTo_fwdMap S.c hτ (hmem q hq)
  have hinv : ∀ q ∈ QuantumZipper.H, fwdMapInv W τ (w q) = F q := fun q hq =>
    QuantumZipper.RS.fwdMapInv_fwdMap S.c S.z hτ (hmem q hq)
  have hbd : ∀ᶠ q in (𝒰 : Filter ℂ), w q ∈ closedBall (F y) (C + 1) ∩ Hbar := by
    filter_upwards [hH, hFlim (ball_mem_nhds _ one_pos)] with q hq h1
    refine ⟨?_, H_sub_Hbar (hwH q hq)⟩
    have h2 := hC _ (H_sub_Hbar (hwH q hq))
    rw [Fb_H S.c S.z hτ (hwH q hq), hinv q hq] at h2
    rw [mem_closedBall_iff_norm]
    have h3 : ‖F q - F y‖ < 1 := mem_ball_iff_norm.1 h1
    calc ‖w q - F y‖ = ‖(F q - F y) - (F q - w q)‖ := by congr 1; ring
      _ ≤ ‖F q - F y‖ + ‖F q - w q‖ := norm_sub_le _ _
      _ ≤ C + 1 := by linarith
  have hcpt : IsCompact (closedBall (F y) (C + 1) ∩ Hbar) := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨x, hx, hxl⟩ := hcpt.ultrafilter_le_nhds (𝒰.map w) (le_principal_iff.2 hbd)
  have hxl' : Tendsto w (𝒰 : Filter ℂ) (𝓝[Hbar] x) := tendsto_nhdsWithin_iff.2 ⟨hxl, hbd.mono fun q hq => hq.2⟩
  have hFx : Fb W τ x = F y := by
    refine tendsto_nhds_unique ((S.Fb_cont hτ x hx.2).tendsto.comp hxl') (hFlim.congr' ?_)
    filter_upwards [hH] with q hq
    show F q = Fb W τ (w q)
    rw [Fb_H S.c S.z hτ (hwH q hq), hinv q hq]
  have hKt : F y ∈ fwdHull W τ := by
    rw [S.tr.2.2 τ hτ]
    exact ⟨hy, Or.inl (subset_closure ⟨t₀, ⟨ht₀, hlt.le⟩, he⟩)⟩
  have hxi : x.im = 0 := by
    by_contra hn
    have hxH : x ∈ QuantumZipper.H := lt_of_le_of_ne hx.2 (Ne.symm hn)
    have h1 := (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull S.c S.z hτ hxH).2
    rw [← Fb_H S.c S.z hτ hxH, hFx] at h1
    exact h1 hKt
  have hxr : x = ((x.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hxi])
  rw [hxr] at hFx
  have hx0 : x.re ≠ 0 := by
    intro h0
    have h1 := S.tp_eq hτ le_rfl
    rw [show tp W τ 0 = 0 from (S.tp_tr hτ).1, add_zero] at h1
    rw [h0, Complex.ofReal_zero, h1, ← he] at hFx
    exact hlt.ne' (S.inj hτ ht₀ hFx)
  obtain ⟨δ, hδ, h1, -, h3⟩ := S.half_disc hτ hx0 (by rw [hFx]; exact hy)
  refine ⟨x.re, hx0, hFx, δ, hδ, ?_, h3⟩
  rw [← hxr] at h1 ⊢
  obtain ⟨q, hq1, hq2⟩ := (hH.and (hxl (ball_mem_nhds x hδ))).exists
  have hpc : IsPreconnected (fwdMapInv W τ '' (QuantumZipper.H ∩ ball x δ)) :=
    (((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected).image _
      ((QuantumZipper.RS.differentiableOn_fwdMapInv S.c S.z hτ).continuousOn.mono inter_subset_left)
  have h5 := K.sub_of_meet hpc (by rintro _ ⟨z, hz, rfl⟩; exact h1 z hz)
    (mem_image_of_mem _ ⟨hwH q hq1, hq2⟩) (by rw [hinv q hq1]; exact hD q hq1)
  exact fun z hz => h5 (mem_image_of_mem _ hz)

end Pk

end IGBlueprint.Lib.ExtMillerWu
