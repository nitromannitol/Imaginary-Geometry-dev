import IGBlueprint.Lib.N72_7FinFkrDefs
import IGBlueprint.Lib.N72_11FinLate
import IGBlueprint.Lib.N72_3FinRooGrm

/-!
# Node 72.7, `SideP`: the order of the visits

`chord_stage`: the path of a field is the path of a stage. `fill_order`: at the critical weight, when the path is at `Q > 0`, it has visited all points of `(0, Q)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Ksi

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_7Fin.Fkr (Wc cp)

/-- **The path of a field is the path of a stage.** -/
theorem chord_stage {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.legal) :
    ∀ᵐ g ∂w.field K, ∃ a : Stage, a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.life = ⊤ ∧ graphPath K w g = a.path := by
  have hk : 0 < K := by linarith
  have h1 : ∀ᵐ p ∂coupled K w, p.1.generated ∧ Continuous p.1.W ∧ p.1.W 0 = 0 ∧ p.1.life = ⊤ := by
    have h := N72_2Fin.Leg.stage_right hK hw
    rw [← N15_6.coupled_fst hk hw.1] at h
    exact (ae_of_ae_map measurable_fst.aemeasurable h).mono fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  have h2 : ∀ᵐ p ∂coupled K w, N47_2Fin.jointGraph ((K,w),p.2) = p.1.path :=
    ae_of_ae_map (N37_3.aemeasurable_pathPair hk hw.1) (N57_2Fin.graph_ae hk hw.1)
  obtain ⟨f, hf⟩ := N72_11Fin.ae_stage hk hw.1 (h1.and h2)
  filter_upwards [hf, N66_3Fin.graph_joint hk hw] with g h3 h4
  exact ⟨f g, h3.1.1, h3.1.2.1, h3.1.2.2.1, h3.1.2.2.2, h4.trans h3.2⟩

/-- **A point which is visited is visited before the points beyond it.** -/
theorem before {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0) (hl : a.life = ⊤) {Q y v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hy : y ∈ Ioo 0 Q)
    (hQ : a.path.run v = realPt Q) (hm : realPt y ∈ a.path.trace) : ∃ t ∈ Icc (0 : ℝ) v, a.path.run t = realPt y := by
  have hl0 : 0 < a.life := by rw [hl]; exact ENNReal.zero_lt_top
  have hv1 : v < 1 := hv.2.lt_of_ne fun h => by
    rw [h, N59_1Fin.path_one hg] at hQ
    unfold Stage.endPoint at hQ
    rw [ite_eq_left hl] at hQ
    exact N42_1Fin.realPt_ne_pole Q hQ.symm
  obtain ⟨T, -, hT, hrT⟩ := N4_6LandingDensity.exists_alive_time_of_run hg hW hW0 hl0 ⟨hv.1, hv1⟩
  obtain ⟨t, ht, e⟩ := hm
  have ht1 : t < 1 := ht.2.lt_of_ne fun h => by
    rw [h, N59_1Fin.path_one hg] at e
    unfold Stage.endPoint at e
    rw [ite_eq_left hl] at e
    exact N42_1Fin.realPt_ne_pole y e.symm
  by_contra! hno
  have hgt := hg.1
  rw [hl] at hgt
  obtain ⟨T', -, -, h2⟩ := N4_6LandingDensity.exists_alive_time_of_run hg hW hW0 hl0 ⟨ht.1, ht1⟩
  have e1 : a.η T = (Q : ℂ) := OnePoint.coe_injective (hrT.symm.trans hQ)
  have e2 : a.η T' = (y : ℂ) := OnePoint.coe_injective (h2.symm.trans e)
  refine InteractingSLE.Theorem14.GW4Leaf.trace_ne_of_real_swallowed hW hW0 hgt e1 (Or.inr hy) (fun s hs e3 => ?_) T' e2
  have h5 := N4_6ClockAlive.run_cl_eq hg (N4_6PrefixGeom.clock_raw_pos_alive hg hW hW0 hl0) s
  refine hno (StrongMarkov.cl a s) ⟨(StrongMarkov.cl_mem a s).1, hT ▸ StrongMarkov.cl_mono a hs⟩ ?_
  rw [h5, e3]; rfl

/-- **At the critical weight the points of the line are visited in order.** -/
theorem fill_order {K : ℝ} (hK : 4 < K) : ∀ᵐ g ∂(Wc K).field K, ∀ Q v : ℝ, v ∈ Icc (0 : ℝ) 1 → (cp K g).run v = realPt Q → ∀ y ∈ Ioo 0 Q,
    ∃ t ∈ Icc (0 : ℝ) v, (cp K g).run t = realPt y := by
  have hw : (Wc K).legal := ExtMillerWu.legal_right (by unfold crit; linarith)
  have hk : 0 < K := by linarith
  have h1 : ∀ᵐ g ∂(Wc K).field K, Side.right.physicalRay ⊆ (cp K g).trace := by
    have h := N72_3Fin.Roo.fill_crit hK
    have h2 := N9_4Fin.field_chord (w := Wc K) hk hw.1
    have h3 : ∀ᵐ c ∂(((Wc K).field K).map (graphPath K (Wc K))), Side.right.physicalRay ⊆ c.trace := by rw [h2.2]; exact h
    exact ae_of_ae_map h2.1.aemeasurable h3
  filter_upwards [h1, chord_stage hK hw] with g h2 ⟨a, a1, a2, a3, a4, a5⟩ Q v hv hQ y hy
  have h3 : realPt y ∈ (cp K g).trace := h2 ⟨y, show 0 < (1 : ℝ) * y by linarith [hy.1], rfl⟩
  unfold cp at hQ h3 ⊢
  rw [a5] at hQ h3 ⊢
  exact before a1 a2 a3 a4 hv hy hQ h3

end IGBlueprint.Lib.N72_7Fin.Ksi
