import IGBlueprint.Lib.N66_3FinUsdDbl
import IGBlueprint.Lib.N10_3FinC2
import IGBlueprint.Lib.N36_2FinUni

/-!
# Node 66.3, used part: the double regions form a measurable set of paths

A point is off the filled union exactly if a compact connected set joins it to the lower half-plane off the path and the lap. So `{Y | x ∈ Gs s Y}` is closed,
and `Dbl s Y` can be tested on countably many discs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N66_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (wp wp_wc wc_wp wp_ne wp_cont half_ne half_wc wp_half)
open IGBlueprint.Lib.N59_2Fin (wc)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {s : Side}

/-- A point off the filled union is joined to the lower half-plane by a compact connected set off the path and the lap. -/
theorem off_iff {Y : Curve} {x : Sph} : x ∉ Gs s Y ↔ ∃ P : Set Sph, IsClosed P ∧ IsPreconnected P ∧ x ∈ P ∧ north (-1) ∈ P ∧ Disjoint P (lapS s) ∧
    Disjoint Y.trace P := by
  unfold Gs
  rw [mem_fill]
  have hA : IsClosed (Y.trace ∪ lapS s) := (N64_6Fin.trace_cl Y).union (lapS_closed s)
  constructor
  · intro h
    set V := connectedComponentIn (Y.trace ∪ lapS s)ᶜ (north (-1)) with hV
    have hVo : IsOpen V := hA.isOpen_compl.connectedComponentIn
    have hs : north (-1) ∈ V := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨x, h⟩)
    have hVs : V ⊆ (Y.trace ∪ lapS s)ᶜ := connectedComponentIn_subset _ _
    have hp : ∀ y ∈ V, y ≠ pole := fun y hy e => hVs hy (Or.inr (e ▸ lapS_pole s))
    have hVe : V = pt '' (pt ⁻¹' V) := by
      refine Subset.antisymm (fun y hy => ?_) (image_preimage_subset _ _)
      obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 (hp y hy)
      exact ⟨z, hy, rfl⟩
    have hc : IsPreconnected (pt ⁻¹' V) := by
      refine (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 ?_
      show IsPreconnected (pt '' (pt ⁻¹' V))
      rw [← hVe]; exact isPreconnected_connectedComponentIn
    obtain ⟨a, rfl⟩ := OnePoint.ne_infty_iff_exists.1 (hp x h)
    obtain ⟨P, hPV, hPc, hPp, h1, h2⟩ := N36_2Fin.exists_cpt' (hVo.preimage OnePoint.continuous_coe) hc (a := a) (b := ((-1 : ℝ) : ℂ) * Complex.I) h hs
    refine ⟨pt '' P, (hPc.image OnePoint.continuous_coe).isClosed, hPp.image _ OnePoint.continuous_coe.continuousOn, ⟨a, h1, rfl⟩, ⟨_, h2, rfl⟩, ?_, ?_⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨y, hy, rfl⟩ h3
      exact hVs (hPV hy) (Or.inr h3)
    · refine disjoint_left.2 ?_
      rintro _ h3 ⟨y, hy, rfl⟩
      exact hVs (hPV hy) (Or.inl h3)
  · rintro ⟨P, -, hP, h1, h2, h3, h4⟩
    refine hP.subset_connectedComponentIn h2 (fun y hy => ?_) h1
    rintro (h5 | h5)
    · exact disjoint_left.1 h4 h5 hy
    · exact disjoint_left.1 h3 hy h5

theorem closed_in (s : Side) (x : Sph) : IsClosed {Y : Curve | x ∈ Gs s Y} := by
  have e : {Y : Curve | x ∈ Gs s Y}ᶜ = ⋃ P ∈ {P : Set Sph | IsClosed P ∧ IsPreconnected P ∧ x ∈ P ∧ north (-1) ∈ P ∧ Disjoint P (lapS s)},
      {Y : Curve | Disjoint Y.trace P} := by
    ext Y
    show x ∉ Gs s Y ↔ _
    rw [off_iff, mem_iUnion₂]
    exact ⟨fun ⟨P, h1, h2, h3, h4, h5, h6⟩ => ⟨P, ⟨h1, h2, h3, h4, h5⟩, h6⟩, fun ⟨P, ⟨h1, h2, h3, h4, h5⟩, h6⟩ => ⟨P, h1, h2, h3, h4, h5, h6⟩⟩
  rw [← isOpen_compl_iff, e]
  exact isOpen_biUnion fun P hP => N10_3Fin.isOpen_miss hP.1

/-- A test disc. -/
def Tst (s : Side) (c : ℂ) (k : ℕ) (n : ℤ) (Y : Curve) : Prop := ∀ y ∈ ball c (1 / ((k : ℝ) + 1)), wp y ∈ Gs s Y ∧ wp (y + 2 * π * n) ∈ Gs s Y

theorem meas_tst (s : Side) (c : ℂ) (k : ℕ) (n : ℤ) : MeasurableSet {Y : Curve | Tst s c k n Y} := by
  have e : {Y : Curve | Tst s c k n Y} = ⋂ y ∈ ball c (1 / ((k : ℝ) + 1)), {Y : Curve | wp y ∈ Gs s Y} ∩ {Y : Curve | wp (y + 2 * π * n) ∈ Gs s Y} := by
    ext Y; simp only [mem_iInter]; rfl
  rw [e]
  exact (isClosed_biInter fun y _ => (closed_in s _).inter (closed_in s _)).measurableSet

theorem int_of_ball {G : Set Sph} {c : ℂ} {ε : ℝ} (h : ∀ y ∈ ball c ε, wp y ∈ G) {w : ℂ} (hw : w ∈ ball c ε) : wp w ∈ interior G := by
  rw [mem_interior_iff_mem_nhds]
  have h1 := (N59_2Fin.continuousAt_wc (wp_ne w)).eventually (isOpen_ball.mem_nhds (by rw [wc_wp]; exact hw : wc (wp w) ∈ ball c ε))
  have h2 : {x : Sph | x ≠ pt 0} ∈ 𝓝 (wp w) := isOpen_ne.mem_nhds (wp_ne w)
  filter_upwards [h1, h2] with x h3 h4
  rw [← wp_wc h4]; exact h _ h3

/-- **Double regions are seen on countably many discs.** -/
theorem dbl_iff {Y : Curve} : Dbl s Y ↔ ∃ (i k : ℕ) (n : ℤ), n ≠ 0 ∧ ball (TopologicalSpace.denseSeq ℂ i) (1 / ((k : ℝ) + 1)) ⊆ H ∧
    Tst s (TopologicalSpace.denseSeq ℂ i) k n Y := by
  constructor
  · rintro ⟨x, hx, n, hn, h1, h2⟩
    have hO : IsOpen (H ∩ (wp ⁻¹' interior (Gs s Y) ∩ (fun w => wp (w + 2 * π * n)) ⁻¹' interior (Gs s Y))) :=
      (isOpen_lt continuous_const Complex.continuous_im).inter ((isOpen_interior.preimage wp_cont).inter
        (isOpen_interior.preimage (wp_cont.comp (continuous_id.add continuous_const))))
    have hw : wc x ∈ H ∩ (wp ⁻¹' interior (Gs s Y) ∩ (fun w => wp (w + 2 * π * n)) ⁻¹' interior (Gs s Y)) :=
      ⟨half_wc hx, by show wp (wc x) ∈ interior (Gs s Y); rw [wp_wc (half_ne hx)]; exact h1, h2⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO _ hw
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨_, h3, i, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).inter_open_nonempty (ball (wc x) (1 / ((k : ℝ) + 1))) isOpen_ball
      ⟨wc x, mem_ball_self hk0⟩
    have hs : ball (TopologicalSpace.denseSeq ℂ i) (1 / ((k : ℝ) + 1)) ⊆ ball (wc x) ε := fun y hy => by
      have h4 := dist_triangle y (TopologicalSpace.denseSeq ℂ i) (wc x)
      rw [mem_ball] at h3 hy ⊢; linarith
    refine ⟨i, k, n, hn, fun y hy => (hb (hs hy)).1, fun y hy => ?_⟩
    obtain ⟨-, h5, h6⟩ := hb (hs hy)
    exact ⟨interior_subset (show wp y ∈ interior (Gs s Y) from h5), interior_subset (show wp (y + 2 * π * n) ∈ interior (Gs s Y) from h6)⟩
  · rintro ⟨i, k, n, hn, h1, h2⟩
    set c := TopologicalSpace.denseSeq ℂ i
    have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hc : c ∈ ball c (1 / ((k : ℝ) + 1)) := mem_ball_self hk0
    refine ⟨wp c, wp_half (h1 hc), n, hn, int_of_ball (fun y hy => (h2 y hy).1) hc, ?_⟩
    unfold dk
    rw [wc_wp]
    refine int_of_ball (c := c + 2 * π * n) (ε := 1 / ((k : ℝ) + 1)) (fun y hy => ?_) (mem_ball_self hk0)
    have h3 := (h2 (y - 2 * π * n) (by rw [mem_ball, dist_eq_norm] at hy ⊢; convert hy using 2; ring)).2
    rwa [sub_add_cancel] at h3

/-- **The paths with a double region form a measurable set.** -/
theorem meas_dbl (s : Side) : MeasurableSet {Y : Curve | Dbl s Y} := by
  have e : {Y : Curve | Dbl s Y} = ⋃ (i : ℕ) (k : ℕ) (n : ℤ),
      {Y : Curve | n ≠ 0 ∧ ball (TopologicalSpace.denseSeq ℂ i) (1 / ((k : ℝ) + 1)) ⊆ H ∧ Tst s (TopologicalSpace.denseSeq ℂ i) k n Y} := by
    ext Y
    simp only [mem_iUnion]
    exact dbl_iff
  rw [e]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun n => ?_
  by_cases h1 : n ≠ 0 ∧ ball (TopologicalSpace.denseSeq ℂ i) (1 / ((k : ℝ) + 1)) ⊆ H
  · convert meas_tst s (TopologicalSpace.denseSeq ℂ i) k n using 1
    ext Y; exact ⟨fun h => h.2.2, fun h => ⟨h1.1, h1.2, h⟩⟩
  · convert MeasurableSet.empty using 1
    ext Y; exact ⟨fun h => h1 ⟨h.1, h.2.1⟩, fun h => h.elim⟩

end IGBlueprint.Lib.N66_3Fin
