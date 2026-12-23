import IGBlueprint.Lib.N36_2FinReaPl
import IGBlueprint.Lib.N43_1FinWin
import IGBlueprint.Lib.N43_1FinBase
import IGBlueprint.Lib.N34_5FinDsk
import IGBlueprint.Lib.N27_5KerMove
import IGBlueprint.Lib.N10_9MsFin

/-!
# Node 36.2, step `VisitStep`: a ray in a disk misses a given point

`polar_ae`: for a Gaussian field with a harmonic mean on a window, the ray from `z` up to its exit from a compact window misses a given
point. `polar_lens`: the same for the field in the disk of a fixed lens, as a function of its field in the half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin

variable {k : ℝ}

/-- The ray from `z` for the angle `θ`, read from the field on `w.2`, up to its exit from `w.1`. -/
def cod (k θ : ℝ) (z : ℂ) (w : Window × Window) (g : Fld w.2) : Curve := codeO (sd k) z (θ * (sd k).σ) w.1 w.2 g

theorem cod_congr {θ : ℝ} {z : ℂ} {w : Window × Window} {h h' : Fld w.2} (H : fieldCongr (sd k).r h h') : cod k θ z w h = cod k θ z w h' := by
  unfold cod codeO
  rw [N29_12Fin.fc_move (fun v hv => mem_around.1 hv) H]

theorem meas_cod (hk : flowing k) {θ : ℝ} {z : ℂ} {w : Window × Window} (hw : Pair univ w) (hz : z ∈ points w.1) : Measurable (cod k θ z w) :=
  measurable_codeO (good hk) (exists_version hk) hz hw.ins _

theorem trace_stp {e : PlaneRay} {W : Window} {z x : ℂ} (hn : Nice e) (hz : z ∈ points W) (hW : IsCompact (closure (points W))) :
    (∃ r, pos e z r = x ∧ ∀ r' ≤ r, pos e z r' ∈ points W) → pt x ∈ (stp e W z).trace := by
  rintro ⟨r, hr, h⟩
  obtain ⟨T, h1, h2, h3, h4⟩ := exit_trk hn hz hW
  rw [h4, h3.trace_crv]
  refine mem_image_of_mem pt (mem_insert_of_mem _ ⟨r, ?_, hr⟩)
  by_contra hrT
  exact h2 (h T (not_le.1 hrT).le)

/-- In the plane. -/
theorem polar_plane (hk : flowing k) {w : Window × Window} (hw : Pair univ w) {z x : ℂ} (hz : z ∈ points w.1) (hx : z ≠ x) (θ : ℝ) :
    ∀ᵐ g ∂plaw (sd k), pt x ∉ (cod k θ z w (restrictField w.2 g)).trace := by
  obtain ⟨F, hF⟩ := exists_version hk
  filter_upwards [ae_codeO (θ := θ) hk hF hw hz, ae_ne hk hF θ hx, ae_ray hk hF θ z] with g h1 h2 h3
  obtain ⟨T, -, -, h, h4⟩ := exit_trk (z := z) (W := w.1) h3 hz hw.ins.1
  show pt x ∉ (codeO (sd k) z (θ * (sd k).σ) w.1 w.2 (restrictField w.2 g)).trace
  rw [h1, h4, h.trace_crv]
  rintro ⟨y, hy, e⟩
  rw [OnePoint.coe_injective e] at hy
  rcases hy with hy | ⟨r, -, hr⟩
  · exact hx hy.symm
  · exact h2 r hr

theorem meas_miss {w : Window × Window} (hk : flowing k) (hw : Pair univ w) {z : ℂ} (hz : z ∈ points w.1) (x : ℂ) (θ : ℝ) :
    MeasurableSet {h : Fld w.2 | pt x ∉ (cod k θ z w h).trace} :=
  ((measurable_const.prodMk (meas_cod hk hw hz)) N10_9Fin.measurableSet_on).compl

/-- **A ray misses a given point.** -/
theorem polar_ae (hk : flowing k) {U : Window} (hU : Greenian U) {m : ℂ → ℝ} (hm : Harmonic (points U) m) {w : Window × Window}
    (hw : Pair (points U) w) {z x : ℂ} (hz : z ∈ points w.1) (hx : z ≠ x) (θ : ℝ) :
    ∀ᵐ g ∂gffLaw U m, pt x ∉ (cod k θ z w (restrictField w.2 g)).trace := by
  have hw' : Pair univ w := hw.mono (subset_univ _)
  have hV : insideCompactly w.2 U := hw.inside subset_rfl
  have hV' : w.2 ≤ U := subset_closure.trans hV.2
  have hne : (points w.2).Nonempty := ⟨z, hw.ins.2 (subset_closure hz)⟩
  set Q : Set (Fld w.2) := {h | pt x ∉ (cod k θ z w h).trace} with hQd
  have hQ : MeasurableSet Q := meas_miss hk hw' hz x θ
  have hc : ∀ h h', fieldCongr (sd k).r h h' → (h ∈ Q ↔ h' ∈ Q) := fun h h' H => by
    simp only [hQd, mem_ofPred_eq, cod_congr H]
  have h1 : ∀ᵐ g ∂plaw (sd k), N29_8Prop.pfp (sd k) w.2 g ∈ Q :=
    (polar_plane hk hw' hz hx θ).mono fun g hg => (hc _ _ (N29_8Prop.pfp_rel (good hk) hne g)).1 hg
  have h2 := (ae_map_iff (N29_8Prop.measurable_pfp (good hk) hne le_top).aemeasurable hQ).2 h1
  have h3 := (N29_8Prop.pfp_ac (good hk) hU hm hV hne).ae_le h2
  exact (ae_of_ae_map (N29_8Prop.measurable_pfp (good hk) hne hV').aemeasurable h3).mono fun g hg =>
    (hc _ _ (N29_8Prop.pfp_rel (good hk) hne g)).2 hg

end IGBlueprint.Lib.N36_2Fin
