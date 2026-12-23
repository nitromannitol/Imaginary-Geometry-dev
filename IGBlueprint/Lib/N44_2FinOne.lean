import IGBlueprint.Lib.N44_2FinSpt
import IGBlueprint.Lib.N43_5FinPie
import IGBlueprint.Lib.N46_2FinMeaA

/-!
# Node 44.2, step `EdgeStep`: the boundary of the part which is not swallowed

`Frame`: the two arms of a seed, read in the frame of the target `e`, and the path `X` at the time `t` when it has swallowed exactly the part
which the arms separate from `e`. `one_access`: the seed is seen at one point. `Frame.inner`: between the edges the boundary values are dense
in the arms.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N43_5Fin (Arcs off off2 cont isComp_pt compl_cont isClosed_cont connected_cont_diff isClosed_trace')
open SupercriticalConformalCovariance (IsConformalBijection)

variable {z : ℂ} {L R : Curve} {V : Set ℂ}

/-- **The seed has one access.** -/
theorem one_access (a : Arcs z L R) (hV : IsComp (off2 L R) V) {f : SphereMap} (hf : Extended f half (pt '' V)) {x y : ℝ}
    (hx : f (realPt x) = pt z) (hy : f (realPt y) = pt z) : x = y := by
  have hU : IsComp (cont L R)ᶜ (pt '' V) := by rw [compl_cont]; exact isComp_pt hV
  have hle : (accesses (f ∘ HydroBdry.T.symm) (pt z)).encard ≤ 1 := by
    have h := SectorSeparation.accesses_le (isClosed_cont L R) hU (N46_2Fin.disc_ext hf) (pt z)
      (by rw [N15_3Acc.componentsOf_eq (connected_cont_diff a)]; exact finite_singleton _)
    rwa [N15_3Acc.componentsOf_eq (connected_cont_diff a), encard_singleton] at h
  have key : ∀ x : ℝ, f (realPt x) = pt z → HydroBdry.T (realPt x) ∈ accesses (f ∘ HydroBdry.T.symm) (pt z) := fun x hx => by
    refine ⟨?_, by rw [Function.comp_apply, Homeomorph.symm_apply_apply]; exact hx⟩
    have hne : (x : ℂ) + I ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this
    rw [show HydroBdry.T (realPt x) = pt (QuantumZipper.CA.cayley x) from HydroBdry.T_pt hne]
    refine mem_image_of_mem pt ?_
    rw [circle, mem_sphere_iff_norm, sub_zero]
    exact N4_5.norm_cayley_ofReal x
  have h := HydroBdry.T.injective ((encard_le_one_iff.1 hle) _ _ (key x hx) (key y hy))
  exact_mod_cast (OnePoint.coe_injective h : (x : ℂ) = y)

/-- **The two arms of a seed and the path**, in the frame of the target `e`. -/
structure Frame (X : HalfPath) (t : ℝ≥0) (e : ℝ) (z : ℂ) (L R : Curve) (p p' : ℝ) : Prop where
  va : X.valid
  ne : e ≠ 0
  arcs : Arcs z L R
  footL : L.finish = realPt p
  footR : R.finish = realPt p'
  lt : p < p'
  out : e < p ∨ p' < e
  offL : realPt e ∉ L.trace
  offR : realPt e ∉ R.trace
  roughL : ∀ q : ℚ, realPt q ∉ L.trace
  roughR : ∀ q : ℚ, realPt q ∉ R.trace
  comp : IsComp (off2 L R) (Ve X t e)
  dense : ∀ v ∈ X.track t, v ∈ closure (X.track t ∩ H)

variable {X : HalfPath} {t : ℝ≥0} {e p p' : ℝ}

namespace Frame

theorem ext (G : Frame X t e z L R p p') : Extended (fr X t e) half (pt '' Ve X t e) := fr_ext G.va G.ne

theorem conf (G : Frame X t e z L R p p') : IsConformalBijection (Fe X t e) H (Ve X t e) := Fe_conf G.va G.ne

theorem sub (G : Frame X t e z L R p p') : Ve X t e ⊆ off2 L R := SphereTopology.isComp_subset G.comp

/-- The boundary values at finite points. -/
theorem val (G : Frame X t e z L R p p') {y : ℝ} (hn : Fi X t y ≠ -e) : fr X t e (realPt y) = pt (Fe X t e y) := (Fe_val G.va (by simp) hn).1

theorem bdry (G : Frame X t e z L R p p') {y : ℝ} (hn : Fi X t y ≠ -e) : Fe X t e y ∈ closure (Ve X t e) ∧ Fe X t e y ∉ Ve X t e := by
  have hne : (𝓝[H] (y : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    have h1 : (y : ℂ) ∈ QuantumZipper.Hbar := by show 0 ≤ (y : ℂ).im; simp
    rwa [← InteractingSLE.closure_H] at h1)
  refine ⟨mem_closure_of_tendsto (Fe_lim G.va hn) ?_, fun h => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with v hv using G.conf.2.mapsTo hv
  · obtain ⟨v, hv, h1⟩ := h
    rw [(Fe_val G.va (by simp) hn).2] at h1
    have h2 : v = Fi X t y := psi_inj G.ne (H_ne' hv.1) hn h1
    have h3 := (Fi_bdry G.va y (t := t))
    rw [h2] at hv
    rcases h3.2.2 with h | h
    · have h4 : 0 < (Fi X t y).im := hv.1
      rw [h] at h4; exact lt_irrefl _ h4
    · exact track_hull (X := X) h hv

theorem im_nonneg (G : Frame X t e z L R p p') {y : ℝ} (hn : Fi X t y ≠ -e) : 0 ≤ (Fe X t e y).im := by
  have h1 : Fe X t e y ∈ closure H := closure_mono ((G.sub).trans sdiff_subset) (G.bdry hn).1
  have h2 : closure H = {z : ℂ | 0 ≤ z.im} := InteractingSLE.closure_H
  rw [h2] at h1; exact h1

/-- A boundary value in the half-plane lies on an arm. -/
theorem on_arm (G : Frame X t e z L R p p') {y : ℝ} (hn : Fi X t y ≠ -e) (hy : Fe X t e y ∈ H) : Fe X t e y ∈ L.finiteTrace ∨ Fe X t e y ∈ R.finiteTrace := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := G.bdry hn
  exact SphereTopology.frontier_subset_compl_of_isComp (N43_5Fin.isOpen_off2 L R) G.comp ⟨h1, fun h' => h2 (interior_subset h')⟩ ⟨hy, fun h' => h'.elim h.1 h.2⟩

/-- The continuity at a finite value. -/
theorem contAt (G : Frame X t e z L R p p') {y : ℝ} (hn : Fi X t y ≠ -e) : ContinuousAt (fun y : ℝ => Fe X t e y) y ∧ ∀ᶠ y' : ℝ in 𝓝 y, Fi X t y' ≠ -e := by
  have h0 : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝 y) (𝓝[{z | 0 ≤ z.im}] (y : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.tendsto y, Eventually.of_forall fun v => by simp⟩
  exact ⟨(Fe_contAt G.va (by simp) hn).tendsto.comp h0, h0.eventually (((Fi_nearId G.va t).cont y (by simp : (0:ℝ) ≤ (y : ℂ).im)).eventually_ne hn)⟩

/-- The boundary values are not constant on an interval. -/
theorem ne_const (G : Frame X t e z L R p p') {α β : ℝ} (h : α < β) (hn : ∀ y ∈ Ioo α β, Fi X t y ≠ -e) (v : ℂ) : ∃ u ∈ Ioo α β, Fe X t e u ≠ v := by
  obtain ⟨u₁, hu₁⟩ := nonempty_Ioo.2 h
  have hI := Fi_nearId G.va t
  obtain ⟨u₂, hu₂, h2⟩ := InteractingSLE.exists_ne_of_injOn hI.diff hI.cont hI.inj h (Fi X t u₁)
  by_contra hcon
  push Not at hcon
  have h3 := (hcon u₂ hu₂).trans (hcon u₁ hu₁).symm
  rw [(Fe_val G.va (by simp) (hn _ hu₁)).2, (Fe_val G.va (by simp) (hn _ hu₂)).2] at h3
  exact h2 (psi_inj G.ne (hn _ hu₂) (hn _ hu₁) h3)

/-- In each interval there is a finite value. -/
theorem fin_val (G : Frame X t e z L R p p') {α β : ℝ} (h : α < β) : ∃ α' β', α ≤ α' ∧ α' < β' ∧ β' ≤ β ∧ ∀ y ∈ Ioo α' β', Fi X t y ≠ -e := by
  have hI := Fi_nearId G.va t
  obtain ⟨u, hu, h2⟩ := InteractingSLE.exists_ne_of_injOn hI.diff hI.cont hI.inj h (-e : ℂ)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 ((G.contAt h2).2.and (isOpen_Ioo.mem_nhds hu))
  have h3 : ∀ y ∈ Ioo (max α (u - δ)) (min β (u + δ)), y ∈ ball u δ := fun y hy => by
    rw [Real.ball_eq_Ioo]; exact ⟨(le_max_right _ _).trans_lt hy.1, hy.2.trans_le (min_le_right _ _)⟩
  exact ⟨max α (u - δ), min β (u + δ), le_max_left _ _, max_lt (lt_min h (by linarith [hu.1])) (lt_min (by linarith [hu.2]) (by linarith)), min_le_left _ _,
    fun y hy => (hb (h3 y hy)).1⟩

end Frame

end IGBlueprint.Lib.N44_2Fin
