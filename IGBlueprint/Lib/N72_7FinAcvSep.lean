import IGBlueprint.Lib.N72_7FinAcnPts
import IGBlueprint.Lib.N72_7FinFlmFlo
import IGBlueprint.Lib.N72_7FinAcnNear
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N17_2Chart

/-!
# Node 72.7, `WinStep`: a hit beyond `y` separates `y`

`arc_miss`: if two points of the circle are off the trace and in the closure of the domain, then the arc between them is not hit. `lim_prefix`: the prefixes of a curve for
times which tend to `s`, if they are initial parts of a second curve, have a limit, which is an initial part of the second curve too.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole IsChar)
open IGBlueprint.Lib.N72_2Fin.Fo (w_gen w_tip w_compact w_open w_zero w_dom)

variable {r : Radial}

/-- **The arc between two free points is not hit.** -/
theorem arc_miss (hA : N23_1Fin.AllGen r.W) {t : ℝ≥0} {y z θ : ℝ} (hy : y ∈ Ioo (r.W 0) (r.W 0 + 2 * π)) (hz : z ∈ Ioo (r.W 0) (r.W 0 + 2 * π)) (hθ : θ ∈ Icc y z)
    (h1 : cis y ∈ closure (r.dom t) \ r.trace t) (h2 : cis z ∈ closure (r.dom t) \ r.trace t) : cis θ ∉ r.trace t := by
  have key : ∀ a ∈ Ioo (r.W 0) (r.W 0 + 2 * π), cis a ∈ closure (r.dom t) \ r.trace t → ∃ f : ℝ → ℝ, f 0 = a ∧ IsChar r.W 0 t f := fun a ha h =>
    Flk.char_of_free hA ⟨by linarith [ha.1], by linarith [ha.2]⟩ (fun u hu he => h.2 ⟨u, ⟨zero_le, hu⟩, he⟩) h.1
  obtain ⟨f, f0, hf⟩ := key y hy h1
  obtain ⟨g, g0, hg⟩ := key z hz h2
  exact (N72_0Fin.Loj.arc_free hA hf hg (by rw [f0, g0]; exact hθ)).1

section Lim

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem part_tends (C : Curve) {u : ℕ → ℝ} {a : ℝ} (h : Tendsto u atTop (𝓝 a)) : Tendsto (fun n => C.part 0 (u n)) atTop (𝓝 (C.part 0 a)) := by
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have h1 := N7_3Fin.dist_part C (tendsto_const_nhds (x := (0:ℝ))) h
  simpa only [dist_comm] using h1

theorem arc_tends (hr : Whole r) {s : ℝ≥0} (hs : 0 < s) {u : ℕ → ℝ≥0} (h1 : ∀ n, u n ≤ s) (h : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun n => r.arc (u n)) atTop (𝓝 (r.arc s)) := by
  have hs' : (0 : ℝ) < s := hs
  have e : ∀ n, r.arc (u n) = (r.arc s).part 0 (N47_2Fin.clk r s (u n / s)) := fun n => hr.arc_part hs (h1 n)
  have e1 : r.arc s = (r.arc s).part 0 (N47_2Fin.clk r s 1) := by rw [hr.clk_one hs, N1_1.part_zero_one]
  simp only [e]
  conv => rhs; rw [e1]
  refine part_tends _ (((N47_2Fin.continuous_clk s).tendsto 1).comp ?_)
  have h2 := ((NNReal.continuous_coe.tendsto s).comp h).div_const (s : ℝ)
  rwa [div_self hs'.ne'] at h2

/-- **The limit of initial parts.** -/
theorem lim_prefix (hr : Whole r) {s : ℝ≥0} (hs : 0 < s) {u : ℕ → ℝ≥0} (h1 : ∀ n, u n ≤ s) (h : Tendsto u atTop (𝓝 s)) {C : Curve} (hC : C.trace ⊆ closure half)
    {F : SphereMap} (hF : ContinuousOn F (closure half)) (hp : ∀ n, ∃ τ ∈ Icc (0 : ℝ) 1, r.arc (u n) = (C.part 0 τ).map F) :
    ∃ σ ∈ Icc (0 : ℝ) 1, r.arc s = (C.part 0 σ).map F ∧ ∀ t ∈ Ico 0 σ, ∃ n, F (C.run t) ∈ pt '' r.trace (u n) := by
  choose τ hτ he using hp
  obtain ⟨σ, hσ, φ, hφ, hl⟩ := isCompact_Icc.tendsto_subseq hτ
  have ht : ∀ a ∈ Icc (0 : ℝ) 1, (C.part 0 a).trace ⊆ closure half := fun a ha => (N72_2Fin.Leg.trace_mono ⟨a, ha, rfl⟩).trans hC
  refine ⟨σ, hσ, ?_, fun t ht' => ?_⟩
  · have a1 : Tendsto (fun n => (C.part 0 (τ (φ n))).map F) atTop (𝓝 ((C.part 0 σ).map F)) :=
      ((N17_2Chart.continuousOn_map isClosed_closure.isCompact hF) _ (ht σ hσ)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨part_tends C hl, .of_forall fun n => ht _ (hτ _)⟩)
    have a2 := (arc_tends hr hs h1 h).comp hφ.tendsto_atTop
    refine tendsto_nhds_unique a2 (a1.congr fun n => ?_)
    exact (he _).symm
  · obtain ⟨n, hn⟩ := (hl.eventually (lt_mem_nhds ht'.2)).exists
    refine ⟨φ n, ?_⟩
    rw [← hr.arc_trace, he, tr_map (ht _ (hτ _)) hF, N15_1.trace_part C le_rfl (hτ _).1 (hτ _).2]
    exact ⟨_, ⟨t, ⟨ht'.1, le_of_lt hn⟩, rfl⟩, rfl⟩

end Lim

end IGBlueprint.Lib.N72_7Fin.Acn
