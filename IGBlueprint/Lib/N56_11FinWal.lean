import IGBlueprint.Lib.N56_11FinDefs
import IGBlueprint.Lib.N38_4Fin
import IGBlueprint.Lib.N38_5Fin

/-!
# Node 56.11: a chord seen from its walls

`exists_walls`: a chord with two weights above the critical one is, given its two walls, a chain of critical chords in the gaps (17.3).
`gap_many`: all visits of a repeated point are in one gap. `many_of_piece`: the visits of a piece are visits of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N56_11Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N19_1Rep (ccl)
open IGBlueprint.Lib.N38_1Fin (Vis Many chartStep vis_trace visits_of_many isClosed_vis)
open IGBlueprint.Lib.N38_5Fin (part_vis map_ident crit_map crit_prob fixedStep covered_times piece_sub)
open IGBlueprint.Lib.N17_3Fin
open IGBlueprint.Lib.N56_7Fin (wallSet)

attribute [-instance] curveTopology

variable {K : ℝ} {L R c : Curve} {z : Sph}

local notation "cl" => closure (half : Set Sph)

/-- **The two walls.** -/
theorem exists_walls (hK : narrow K) {l r : ℝ} (hl : crit K < l) (hr : crit K < r) :
    ∃ (Λ : Measure (Curve × Curve)) (θ : Kernel (Curve × Curve) Curve), IsProbabilityMeasure Λ ∧ IsMarkovKernel θ ∧
      (Λ ⊗ₘ θ).map Prod.snd = inChart exchange (adjLaw K l r) ∧
      (∀ᵐ a ∂Λ, independentPieces (θ a) {C | C.gap a.1 a.2} (fun C => inChart C.chart (critical K))) ∧
      ∀ᵐ z ∂Λ ⊗ₘ θ, frontierOrder z.1.1 z.1.2 z.2 := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hk := flow_dual hK
  have hc := N38_4Fin.crit_gt hK
  obtain ⟨Ω, _, _, P, _, h, X, E, F⟩ := N17_1Fin.exists_frame hK.1 (duo_valid (K := K) (l := l) (r := r))
    (N7_1.legal_adj (by linarith) (by linarith)) (duo_word hK0)
  obtain ⟨p1, p2⟩ := wall_legal hK .left hl.le hr.le (by simp) fun _ => hr
  obtain ⟨q1, q2⟩ := wall_legal hK .right hl.le hr.le (fun _ => hl) (by simp)
  have w1 := wall_word (K := K) (l := l) (r := r) .left
  have w2 := wall_word (K := K) (l := l) (r := r) .right
  obtain ⟨Γ, ζ, f1, f2⟩ := first_line hK F .left (by rw [w1]; exact N7_1.legal_adj p1 p2)
  obtain ⟨Δ, ξ, g1, g2⟩ := first_line hK F .right (by rw [w2]; exact N7_1.legal_adj q1 q2)
  have m1 := line_law hK p1 p2 w1 f1
  have m2 := line_law hK q1 q2 w2 g1
  have hw : ∀ᵐ ω ∂P, N17_3Fin.Walls K (duo K l r) X E (fun ω => (lineOf Γ ζ ω, lineOf Δ ξ ω)) ω := by
    filter_upwards [f2, g2, F.front (by linarith [hK.1])] with ω a1 a2 ⟨L, R, a3, a4, a5⟩
    obtain rfl := front_line a1.1 ⟨a3.order.1, a3.order.2.2.1⟩ (a4 ▸ a1.2.2)
    obtain rfl := front_line a2.1 ⟨a3.order.2.1, a3.order.2.2.2.1⟩ (a5 ▸ a2.2.2)
    exact ⟨a1.1, a2.1, a3, a4, a5⟩
  have hv : ∀ᵐ ω ∂P, N17_1Fin.Lined K (duo K l r) E ω := by
    filter_upwards [f2, g2, hw] with ω a1 a2 a3
    exact ⟨fun p hp hn => absurd (a2.2.1 (a3.2.2.2.2.symm ▸ hp)) hn,
      fun p hp _ hn => absurd (a1.2.1 (a3.2.2.2.1.symm ▸ hp)) hn⟩
  have hA := m1.1.prodMk m2.1
  obtain ⟨θ, hθ, e1, e2, e3⟩ := frame_pair hK F hv hA hw
  exact ⟨_, θ, (Measure.isProbabilityMeasure_map_iff hA).2 inferInstance, hθ, e1, e2, e3⟩

/-- **The visits of a repeated point are in one gap.** -/
theorem gap_many (h : frontierOrder L R c) (hc : c.trace ⊆ cl) {k : ℕ} (hk : 2 ≤ k) (hm : Many c k z) :
    ∃ C : Chamber, C.gap L R ∧ Many (C.piece c) k z := by
  have h2 : Many c 2 z := by obtain ⟨δ, hδ, hv⟩ := hm; exact ⟨δ, hδ, N38_1Fin.vis_le hk hv⟩
  have hz : z ∈ c.trace := by obtain ⟨δ, -, hv⟩ := h2; exact vis_trace hv (by norm_num)
  have h1 : z ∉ L.trace ∩ R.trace := fun hZ => by
    have h3 := visits_of_many h2
    rw [h.2.2.2.2.2.2.2.2.2.2.2.1 _ hZ] at h3
    norm_num at h3
  obtain ⟨C, ⟨hC, k1, k2⟩, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2 _ ⟨hz, h1⟩
  have hC' : C.gap L R := hC
  have k3 := (h.2.2.2.2.2.2.2.1.1 C hC).2
  obtain ⟨δ, hδ, hv⟩ := hm
  refine ⟨C, hC, δ, hδ, ?_⟩
  have h1 := part_vis (G := id) (ζ := z) hc continuousOn_id (injOn_id _) k3.2.2.1 (hc hz) k2 (by omega : 1 ≤ k)
    (by rw [map_ident]; exact hv)
  rwa [map_ident] at h1

/-- The visits of a part are visits of the path. -/
theorem vis_of_part (hc : c.trace ⊆ cl) {a b δ : ℝ} (hab : a ≤ b) {k : ℕ}
    (hv : Vis (c.part a b) δ k z) : Vis c δ k z := by
  rw [← map_ident (c.part a b), N17_2Raw.part_map ccl hc continuousOn_id, N38_1Fin.vis_ofRaw] at hv
  obtain ⟨t, h1, h2, h3⟩ := hv
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  refine ⟨fun n => N17_2Raw.pr (a + (b - a) * t n), fun i j hij => ?_, fun i hi => h2 i hi, fun i hi => h3 i hi⟩
  have h4 : (t i : ℝ) ≤ t j := h1 hij
  exact monotone_projIcc _ (by have := mul_le_mul_of_nonneg_left h4 hba; linarith)

theorem many_of_piece (hc : c.trace ⊆ cl) {C : Chamber} (h : C.covered c) {k : ℕ} (hm : Many (C.piece c) k z) : Many c k z := by
  obtain ⟨δ, hδ, hv⟩ := hm
  exact ⟨δ, hδ, vis_of_part hc (covered_times h).2.1.le hv⟩

/-! ### Measurable events -/

/-- Repeated points in a closed set. -/
theorem isClosed_in {F : Set Sph} (hF : IsClosed F) (δ : ℝ) (k : ℕ) : IsClosed {c : Curve | ∃ z ∈ F, Vis c δ k z} := by
  have h2 : IsClosed {p : Curve × Sph | p.2 ∈ F ∧ Vis p.1 δ k p.2} := (hF.preimage continuous_snd).inter (isClosed_vis δ k)
  convert isClosedMap_fst_of_compactSpace _ h2 using 1
  ext c
  exact ⟨fun ⟨z, h⟩ => ⟨(c, z), h, rfl⟩, by rintro ⟨⟨c', z⟩, h, rfl⟩; exact ⟨z, h⟩⟩

theorem many_iff_nat {k : ℕ} : Many c k z ↔ ∃ j : ℕ, Vis c (1 / ((j : ℝ) + 1)) k z := by
  constructor
  · rintro ⟨δ, hδ, hv⟩
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
    exact ⟨j, N56_7Fin.vis_scale hj.le hv⟩
  · rintro ⟨j, hv⟩; exact ⟨_, by positivity, hv⟩

/-- Repeated points in an open set. -/
theorem measurable_open {U : Set Sph} (hU : IsOpen U) (k : ℕ) : MeasurableSet {c : Curve | ∃ z ∈ U, Many c k z} := by
  let _ := CurveBorel.sphMetric
  obtain ⟨F, hF, -, hFU, -⟩ := hU.exists_iUnion_isClosed
  convert MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun j : ℕ => (isClosed_in (hF n) (1 / ((j : ℝ) + 1)) k).measurableSet using 1
  ext c
  simp only [mem_ofPred_eq, mem_iUnion, many_iff_nat, ← hFU]
  constructor
  · rintro ⟨z, ⟨n, hn⟩, j, hv⟩; exact ⟨n, j, z, hn, hv⟩
  · rintro ⟨n, j, z, hn, hv⟩; exact ⟨z, ⟨n, hn⟩, j, hv⟩

theorem measurable_at (z : Sph) (k : ℕ) : MeasurableSet {c : Curve | Many c k z} := by
  convert MeasurableSet.iUnion fun j : ℕ => (isClosed_in (isClosed_singleton (x := z)) (1 / ((j : ℝ) + 1)) k).measurableSet using 1
  ext c
  simp only [mem_ofPred_eq, mem_iUnion, many_iff_nat, mem_singleton_iff, exists_eq_left]

end IGBlueprint.Lib.N56_11Fin
