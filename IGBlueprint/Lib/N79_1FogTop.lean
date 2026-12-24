import IGBlueprint.Lib.N79_1FogGap
import IGBlueprint.Lib.N79_1ForceTip
import IGBlueprint.Lib.N25_6DiskKernelSurvival

/-!
# Node 79.1, second line: `ForeGapStep` from the three open parts

The law of the triple (gap, path, field) is disintegrated over the gap. By `fibre_law` almost every fibre is the disk kernel of the word of the gap, so
it is `L (fore p v x)`, and the statement on the sample goes over.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fog

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_2Fin IGBlueprint.Lib.N24_2Fin
open IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N79_1FollowedTransfer

theorem fore_legal {p : PairParameters} (hp : p.good) (v : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 (2 * π)) : (fore p v x).legal :=
  (forceWord_ends (right_gt hp) (left_gt hp) (by rw [add_sub_cancel_left]; exact Ioo_subset_Icc_self hx)).legal

/-- The kernel of the statement is the disk kernel. -/
theorem kernel_eq {p : PairParameters} (hp : p.good) {L : CircleWord → Measure DiskPair}
    (hL : N21_1Parts.DiskKernelsBody p.q 0 (cst p) L) {a : CircleWord} (ha : a.legal) : L a = diskK p.q 0 (cst p) a :=
  (n24_2 p.q 0 (cst p) a hp.1.1 ha (L a) (N25_6.legal_disk_kernel_survival hp.1.1 hL ha)).2

/-- **`ForeGapStep` from the path, the field and the rays.** -/
theorem foreGapStep_of (h1 : ForePathStep) (h2 : ForeFieldStep) (h3 : ForeRunStep) : N79_1Fof.ForeGapStep := by
  intro p hp L hL v Ω hΩ hΩD Z hZ
  obtain ⟨Y, hYm, hY⟩ := h1 p hp v
  obtain ⟨φ, hφm, hφ, hJ⟩ := h2 p hp v Y hYm hY
  have hR := h3 p hp v Y φ hYm hφm hY hφ hJ Ω hΩ hΩD Z hZ
  have i0 : IsProbabilityMeasure (wpField (ps p).r) := (Classical.epsilon_spec
    (N21_2.existsUnique_isWPField_seed (ps_good hp)).exists : IsWPField (wpField (ps p).r)).1
  have hT : Measurable (trip p Y φ) := (measurable_gap hp).prodMk (hYm.prodMk hφm)
  have hC : ∀ᵐ k ∂wpField (ps p).r, (trip p Y φ k).2.1 ∈ N21_3.Cset :=
    hY.mono fun k hk => ⟨hk.marked.1.1, hk.marked.1.2.1⟩
  set μ : Measure (ℝ × DiskPair) := (wpField (ps p).r).map (trip p Y φ) with hμ
  have iμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 i0
  have a1 : ∀ᵐ z ∂μ, z.1 ∈ Ioo 0 (2 * π) ∧ Marked z.2.1 (fore p v z.1) :=
    ae_push hp hT hC (q := fun z => z.1 ∈ Ioo 0 (2 * π) ∧ Marked z.2.1 (fore p v z.1)) (hY.mono fun k hk => ⟨hk.mem, hk.marked⟩)
  have a2 : ∀ᵐ z ∂μ, ∀ t : ℝ≥0, 0 < t → radialTip z.2.1.W t ∈ Ω → Clause p.q ((fore p v z.1).strength p.q) Ω Z z.2.1.W z.2.2 t :=
    ae_push hp hT hC (q := fun z => ∀ t : ℝ≥0, 0 < t → radialTip z.2.1.W t ∈ Ω →
      Clause p.q ((fore p v z.1).strength p.q) Ω Z z.2.1.W z.2.2 t) hR
  obtain ⟨κ, hκ, hG⟩ := exists_givenL_code (P := μ) (S := RadialCode × DiskField) (F := Prod.fst) (G := Prod.snd) measurable_fst measurable_snd
    (c := fun y : DiskPair => (encodeRadial y.1, y.2)) (d := fun c => (decodeRadial c.1, c.2))
    ((measurable_encodeRadial.comp measurable_fst).prodMk measurable_snd)
    ((measurable_decodeRadial.comp measurable_fst).prodMk measurable_snd)
    (a1.mono fun z hz => Prod.ext (decodeRadial_encode ⟨hz.2.1.1, hz.2.1.2.1⟩) rfl)
  have hν : μ.map Prod.fst = (wpField (ps p).r).map (gap p) := Measure.map_map measurable_fst hT
  set ν : Measure ℝ := μ.map Prod.fst with hνd
  have iν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 iμ
  have hμν : μ = ν ⊗ₘ κ := by
    have h := hG.map_eq
    rwa [show (fun z : ℝ × DiskPair => (z.1, z.2)) = id from rfl, Measure.map_id] at h
  rw [hμν] at a1 a2
  have b0 : ∀ᵐ x ∂ν, x ∈ Ioo 0 (2 * π) := by
    filter_upwards [Measure.ae_ae_of_ae_compProd a1] with x hx
    obtain ⟨y, hy⟩ := hx.exists
    exact hy.1
  have b1 : ∀ᵐ x ∂ν, κ x = diskK p.q 0 (cst p) (fore p v x) :=
    fibre_law hp.1.1 (b0.mono fun x hx => fore_legal hp v hx) (a1.mono fun _ h => h.2) fun m n => hμν ▸ hJ _
  refine (hν ▸ gap_ac hp : volume.restrict (Ioo 0 (2 * π)) ≪ ν).ae_le ?_
  filter_upwards [b0, b1, Measure.ae_ae_of_ae_compProd a2] with x c0 c1 c2
  have : L (forceWord (v + x) v p.right p.left) = κ x := (kernel_eq hp hL (fore_legal hp v c0)).trans c1.symm
  rw [this]
  exact c2

end IGBlueprint.Lib.N79_1Fog
