import IGBlueprint.Lib.N69_2FinPgmRst
import IGBlueprint.Lib.N62_6FinObj
import IGBlueprint.Lib.N62_6FinFlw
import IGBlueprint.Lib.N65_1FinMrk
import IGBlueprint.Lib.N72_4FinFstWin

/-!
# Node 69.2, `PortGerm`: a boundary line is a flow stage

`line_flw`: almost surely the boundary line from a fixed real point with a fixed angle is one flow stage (`Flw`), if its word is ready. The data `b'` may
differ from `b` at the changes of `b`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N42_1Fin (Reg turnW)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N62_6Fin (mvf mvf_law)
open QuantumZipper (Hbar)

variable {k : ℝ} {C : Set Sample} {b b' : Steps} {A : Curve} {G : SphereMap} {X : Stage} {v : Word}

/-- **The clock of a path.** -/
theorem path_clk (hX : Reg v X) (hl : 0 < X.life) (hc : ContinuousOn G (closure half)) (hi : InjOn G X.path.trace) (h : X.path.map G = A)
    (hA : A.Simple) : ∃ κ, Clk A G X 0 1 κ := by
  obtain ⟨τ, R, hrun⟩ := N62_8Fin.stage_clock hX hl 0
  obtain ⟨φ, hφ⟩ := map_param hA le_rfl one_pos le_rfl (hc.mono (N4_1.trace_path_subset hX.gen)) hi (reg_simple hX hl)
    (h.trans (N1_1.part_zero_one A).symm)
  have h01' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsurj : ∀ t : ℝ, ∃ s, t ∈ Icc (0:ℝ) 1 → s ∈ Icc (0 : ℝ) 1 ∧ φ s = t := fun t => by
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · obtain ⟨s, h2, h3⟩ := hφ.surj ht; exact ⟨s, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose ψ hψ using hsurj
  have hlt : ∀ t ∈ Ico (0:ℝ) 1, ψ t ∈ Ico (0 : ℝ) 1 := fun t ht => by
    obtain ⟨h2, h3⟩ := hψ t ⟨ht.1, ht.2.le⟩
    refine ⟨h2.1, h2.2.lt_of_ne fun e => ht.2.ne ?_⟩
    rw [← h3, e, hφ.one]
  refine ⟨fun t => τ (ψ t), le_rfl, one_pos, le_rfl, fun s hs t ht hst ht1 => ?_, ?_, fun t ht => R.lt _ (hlt t ht), fun t ht ht1 => (R.lt _ (hlt t ⟨ht.1, ht1⟩)).le,
    fun t ht ht1 => ?_, fun T hT => ?_, ?_⟩
  · refine R.mono (hlt s ⟨hs.1, hst.trans ht1⟩) (hlt t ⟨ht.1, ht1⟩) ?_
    by_contra hc
    have h4 := hφ.mono.monotoneOn (hψ t ht).1 (hψ s hs).1 (not_lt.1 hc)
    rw [(hψ t ht).2, (hψ s hs).2] at h4
    exact absurd hst (not_lt.2 h4)
  · show τ (ψ 0) = 0
    rw [← R.zero]; congr 1
    exact hφ.mono.injOn (hψ 0 h01').1 h01' ((hψ 0 h01').2.trans hφ.zero.symm)
  · show A.run t = G (pt (X.η (τ (ψ t))))
    rw [← hrun _ (hlt t ⟨ht.1, ht1⟩), ← hφ.run _ (hψ t ht).1, (hψ t ht).2]
  · obtain ⟨u, hu, rfl⟩ := R.surj T hT
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
    have h2 : φ u ∈ Ico (0:ℝ) 1 := by
      constructor
      · have h3 := hφ.mono.monotoneOn h01' hu' hu.1; rwa [hφ.zero] at h3
      · have h3 := hφ.mono hu' h11 hu.2; rwa [hφ.one] at h3
    refine ⟨φ u, h2, ?_⟩
    show τ (ψ (φ u)) = τ u
    congr 1
    exact hφ.mono.injOn (hψ _ ⟨h2.1, h2.2.le⟩).1 hu' (hψ _ ⟨h2.1, h2.2.le⟩).2
  · rw [← hφ.one, hφ.run 1 h11, path_one hX.gen]

theorem cst_trace (z : Sph) : (Curve.const z).trace = {z} := DefectA06.trace_const z

/-- The instruction of a line: the angle `φ`, without tests. -/
def lnT (φ : ℝ) : BoundaryTurn := ⟨φ, .left, fun _ _ => ⊤, fun _ _ => ⊤⟩

/-- The word of the line from `y`, from the cleaned data. -/
def lnW (k : ℝ) (b : Steps) (y φ : ℝ) : Word := turnW k ((b.moved y).word k 0 0) ((lnT φ).θ - 0)

theorem lnW_paired (hk : flowing k) (hb : b.valid) (hb' : b'.valid) (he : ∀ y ∉ b.changes, b'.value y = b.value y) (y φ : ℝ) :
    (lnW k b' y φ).ordered ∧ paired k (lnW k b' y φ) = paired k (b.word k y φ) := by
  have ho : (lnW k b' y φ).ordered := N42_1Fin.turnW_ordered (N5_2.word_ordered _ k 0 0) _
  refine ⟨ho, N33_1FinBd.paired_eq_of_heights hk.1 ho (N5_2.word_ordered b k y φ)
    (S := {0} ∪ ((b'.moved y).changes : Set ℝ) ∪ (fun x => x + y) ⁻¹' (b.changes : Set ℝ)) ?_ fun x hx => ?_⟩
  · exact ((finite_singleton 0).union (Finset.finite_toSet _)).union (b.changes.finite_toSet.preimage fun a _ b _ h => add_right_cancel h)
  · simp only [mem_union, not_or, mem_singleton_iff, mem_preimage, Finset.mem_coe] at hx
    obtain ⟨⟨h0, h1⟩, h2⟩ := hx
    rw [show (lnW k b' y φ).heights k x = _ from N42_1Fin.turnW_heights hk.1 _ _ h0,
      N5_2Fin.heights_value hk.1 (N47_2Fin.moved_valid hb' y) 0 0 h0 (by rwa [add_zero]), N5_2Fin.heights_value hk.1 hb y φ h0 h2]
    show b'.value (x + 0 + y) + 0 * chi k + (φ - 0) * chi k = _
    rw [add_zero, he _ h2]; ring

/-- What holds for the stage of a field. -/
theorem stage_ae' (hk : flowing k) {w : Word} (hr : w.ready) {E : Set (Word × (Stage × HField))} (hE : ∀ᵐ p ∂coupled k w, (w, p) ∈ E) :
    ∀ᵐ g ∂w.field k, (sampleStage (k, w, g)).path = graphPath k w g ∧ (w, (sampleStage (k, w, g), g)) ∈ E := by
  have a1 : ∀ᵐ q ∂coupled k w, q.1.path = graphPath k w q.2 := by
    have h1 := (N15_6.fieldGraph_graphPath hk.1 hr.1).2
    exact (ae_of_ae_map (N37_3.aemeasurable_pathPair hk.1 hr.1) h1).mono fun q h => h.symm
  have hG : Measurable fun g : HField => (sampleStage (k, w, g), g) :=
    (N42_1Fin.sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).prodMk measurable_id
  have a4 := a1.and hE
  rw [← N40_1Fin.sample_law hk hr] at a4
  exact ae_of_ae_map hG.aemeasurable a4

/-- The line as an image. -/
theorem line_flw (hk : flowing k) (hC : Carrier k C) (hb : b.valid) (hb' : b'.valid) (he : ∀ y ∉ b.changes, b'.value y = b.value y) (y φ : ℝ)
    (hr : (lnW k b' y φ).ready) : ∀ᵐ h ∂b.law, ∃ X κ, Flw k C b' (lnT φ) y (shift h (φ * chi k)) (Curve.const (realPt y)) (b.line k y φ h) 0 1
      (translate ((0 : ℝ) : ℂ)) (Curve.const (realPt 0)) ((b'.moved y).word k 0 0) 0 (fun z => z + (y : ℂ)) (fun _ => 0) X κ := by
  obtain ⟨E, -, h1, h2⟩ := exists_tested hk hC
  obtain ⟨ho, hpair⟩ := lnW_paired hk hb hb' he y φ
  have hP : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  have hgr : graphPath k (lnW k b' y φ) = graphPath k (b.word k y φ) := by
    unfold graphPath FieldGraph; rw [hpair]
  have hfd : b.law.map (mvf k y φ) = (lnW k b' y φ).field k := by
    rw [mvf_law hk hb, ← N37_3.paired_snd hk.1 ho, ← N37_3.paired_snd hk.1 (N5_2.word_ordered b k y φ), hpair]
  have hm : AEMeasurable (mvf k y φ) b.law := by
    obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := y) (θ := φ) (N27_4Fin.gff_law hb)
    obtain ⟨h', hT, -, hA⟩ := N5_2Fin.flow_path hk.1 hF (A := fun ω => completedTrace (Γ ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
    have e : mvf k y φ = h' := funext fun h => N27_4Fin.translate_eq (hT h)
    rw [e]; exact measurable_snd.comp_aemeasurable hA.1
  have h3 := stage_ae' hk hr (h1 _ hr)
  rw [← hfd] at h3
  filter_upwards [ae_of_ae_map hm h3] with h ⟨a1, a2⟩
  set X := sampleStage (k, lnW k b' y φ, mvf k y φ h) with hXd
  have T := h2 _ _ _ a2
  have hG : translate (y : ℂ) ∘ translate ((0 : ℝ) : ℂ) = translate (y : ℂ) := by rw [N42_1Fin.translate_zero]; rfl
  have hA : X.path.map (translate (y : ℂ)) = b.line k y φ h := by
    rw [N62_6Fin.line_chd, a1, hgr]; rfl
  have hcont : ContinuousOn (translate (y : ℂ)) (closure half) := (N5_2.continuous_translate _).continuousOn
  have hinj : InjOn (translate (y : ℂ)) X.path.trace := (N5_2L.translate_injective _).injOn
  have hs : (b.line k y φ h).Simple := by
    rw [← hA]; exact N61_4Fin.map_simple (N4_1.trace_path_subset T.reg.gen) hcont hinj (reg_simple T.reg T.life)
  obtain ⟨κ, hκ⟩ := path_clk T.reg T.life hcont hinj hA hs
  have hst : (b.line k y φ h).run 0 = realPt y := by
    rw [hκ.run 0 ⟨le_rfl, zero_le_one⟩ one_pos, hκ.zero, T.reg.gen.1.1]
    show pt (0 + (y : ℂ)) = _; rw [zero_add]; rfl
  refine ⟨X, κ, hk, ⟨N42_1Fin.fit_initial hk (N47_2Fin.moved_valid hb' y), fun z _ => ?_, plate_add y, tame_add y, fun z => ?_, ?_⟩, fun s x hx u _ _ hm => ?_, ?_, ?_, hs⟩
  · show _ = (translate (y : ℂ) ∘ translate ((0 : ℝ) : ℂ)) (pt z)
    rw [hG]; rfl
  · rw [cst_trace, cst_trace, N15_1.trace_part _ le_rfl le_rfl zero_le_one, Icc_self, image_singleton, hst, union_self,
      mem_singleton_iff, mem_singleton_iff]
    constructor
    · intro e
      have e' : z = y := OnePoint.coe_injective e
      rw [e', sub_self]; rfl
    · intro e
      have e' : z - y = ((0:ℝ) : ℂ) := OnePoint.coe_injective e
      rw [sub_eq_zero.1 (e'.trans Complex.ofReal_zero)]; rfl
  · show _ = (translate (y : ℂ) ∘ translate ((0 : ℝ) : ℂ)) (pt 0)
    rw [hG, hst]; show _ = pt (0 + (y : ℂ)); rw [zero_add]; rfl
  · rw [cst_trace, N42_1Fin.translate_zero] at hm
    exact N7_2Fin.ray_ne hx (N7_3Fin.realPt_inj hm)
  · have e1 : coordField hWin (fun z => z + (y : ℂ)) (fun _ => (0:ℝ)) (chi k) (shift h (φ * chi k)) = mvf k y φ h := by
      have e2 : coordField hWin (fun z => z + (y : ℂ)) (fun _ => (0:ℝ)) (chi k) (shift h (φ * chi k)) = moveField hWin (y : ℂ) 0 (shift h (φ * chi k)) := by
        unfold coordField moveField; congr 1; funext z; ring
      rw [e2, N65_1Fin.move_shift]
      rw [← N72_4Fin.Mg.mvf_turn k y 0 φ h, zero_sub, neg_mul, neg_neg]
      congr 1; unfold moveField mvf; simp only [zero_mul]
    rw [e1]; exact T
  · rw [hG]; exact hκ

end IGBlueprint.Lib.N69_2Fin
