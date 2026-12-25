import IGBlueprint.Lib.N80_4FinChn
import MoT.S13FA

/-! # 13-F, second part: one component of the complement of the ray `y`, read by the library nodes 4.5 and 5.3 -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13F

open IGBlueprint.Lib

variable {γ T x y : ℝ}

attribute [local instance] LQGMetric.standardBorelSpace_distOn

/-! ### Kernels -/

/-- A property of the conditional law of a function of the sample, read under the conditional law of the sample. -/
theorem cond_read {Ω Z W : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace Z]
    [MeasurableSpace W] [MeasurableSpace.CountablyGenerated W] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → Z}
    {Ψ : Ω → W} (hF : Measurable F) (hΨ : Measurable Ψ) {R : Z → Measure W → Prop} (h : Conditional P F Ψ R) :
    ∀ᵐ z ∂P.map F, R z ((condDistrib id F P z).map Ψ) := by
  obtain ⟨K, hK, hR⟩ := h
  have hne : Nonempty W := ⟨Ψ (Classical.arbitrary Ω)⟩
  have h1 := N77_3Fin.Sup.given_dist (P := P) hF.aemeasurable aemeasurable_id
  have h2 := N79_1Fst.given_act h1 (Φ := fun q : Z × Ω => Ψ q.2) (hΨ.comp measurable_snd)
  filter_upwards [hR, IGBlueprint.Root80_4.given_unique P F Ψ K _ hK h2] with z h3 h4
  rwa [h4] at h3

/-- The conditional law of the field given the ray `y`. -/
def base (γ T y : ℝ) [IsProbabilityMeasure (fanData γ T).law] : Kernel Curve HField := condDistrib id (ray γ T y) (fanData γ T).law

/-- Node 4.5 given the ray `y`. -/
theorem read_fields [IsProbabilityMeasure (fanData γ T).law] (hγ : γ ∈ Ioo 0 2) (hy : y ∈ Ioo 0 T) : ∀ᵐ c ∂(fanData γ T).law.map (ray γ T y),
    PocketFields (γ ^ 2) (rayWord T y) c ((base γ T y c).map (frame γ y)) := by
  refine cond_read (measurable_ray hγ hy) (measurable_frame γ y) ?_
  have hp := ray_path hγ hy
  obtain ⟨K, hK, hR⟩ := (n4_5 (γ ^ 2) (rayWord T y) (ordinary_sq hγ) (N5_2.ready_of_legal (rayWord_legal hy))).2.1
  refine ⟨K, N69_3Fin.given_back hp.1 hp.2 hK, ?_⟩
  rw [← hp.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hp.1] at hR
  exact hR

/-- Node 5.3 given the ray `y`. -/
theorem read_second [IsProbabilityMeasure (fanData γ T).law] (hγ : γ ∈ Ioo 0 2) (hy : y ∈ Ioo 0 T) (hx : x ∈ Ioo 0 T) (s : Side) (hs : Beyond s y x) :
    ∀ᵐ c ∂(fanData γ T).law.map (ray γ T y), ReadsSecond (γ ^ 2) s (rayWord T x) (s.select (y - x - 2) (x - y - 2)) c
      ((base γ T y c).map fun h => (ray γ T x h, frame γ x h)) := by
  have hP : IsProbabilityMeasure (fanData γ T).law := inferInstance
  have hl := lam_pos hγ
  refine cond_read (measurable_ray hγ hy) ((measurable_ray hγ hx).prodMk (measurable_frame γ x)) ?_
  have h4 : γ ^ 2 = 4 → ∀ v w : Word, Raywise v ∧ Raywise w := fun h => absurd h (flowing_sq hγ).2.ne
  cases s
  · have hs' : x < y := hs
    have h := (n5_3 _ hP (γ ^ 2) ((y - x) * lam (γ ^ 2)) (ordinary_sq hγ) (mul_pos (sub_pos.2 hs') hl) (rayWord T x)
      (rayWord T y) (rayWord_legal hx) (rayWord_legal hy) (rays_diff γ T x y) (fun h => h4 h _ _) (frame γ x) (ray γ T x)
      (ray γ T y) (ray_path hγ hx) (by
        have := ray_path hγ hy
        convert this using 2 with h
        unfold frame
        rw [shift_shift]; congr 1; ring)).2
    rw [mul_div_cancel_right₀ _ hl.ne'] at h
    exact h
  · have hs' : y < x := hs
    have e : (fun h => shift (frame γ y h) (-((x - y) * lam (γ ^ 2)))) = frame γ x := funext fun h => by
      unfold frame
      rw [shift_shift]; congr 1; ring
    have h := (n5_3 _ hP (γ ^ 2) ((x - y) * lam (γ ^ 2)) (ordinary_sq hγ) (mul_pos (sub_pos.2 hs') hl) (rayWord T y)
      (rayWord T x) (rayWord_legal hy) (rayWord_legal hx) (rays_diff γ T y x) (fun h => h4 h _ _) (frame γ y) (ray γ T y)
      (ray γ T x) (ray_path hγ hy) (by rw [e]; exact ray_path hγ hx)).1
    rw [mul_div_cancel_right₀ _ hl.ne'] at h
    have e2 : (fun ω => (ray γ T x ω, shift (frame γ y ω) (-((x - y) * lam (γ ^ 2))))) =
      fun ω => (ray γ T x ω, frame γ x ω) := funext fun ω => congrArg _ (congrFun e ω)
    rw [e2] at h
    exact h

/-! ### One component -/

theorem measurable_sideField {c : Curve} {p : Pocket} (hp : p.ofChord c) (γ y : ℝ) : Measurable (sideField γ y p) := by
  have h : Measurable fun h : HField => p.inPocket (γ ^ 2) h := by
    have := N5_3Fin.measurable_shifted hp (γ ^ 2) 0
    simpa only [shift_zero] using this
  exact (measurable_shift _).comp h

theorem sub_mem {s : Side} (hx : x ∈ Ioo 0 T) (hs : Beyond s y x) :
    subPos s y x ∈ Ioo 0 (width s T y) := by
  cases s
  · exact ⟨hx.1, hs⟩
  · exact ⟨sub_pos.2 (show y < x from hs), sub_lt_sub_right hx.2 y⟩

/-- The frame of the ray `x` in the component is the frame of the smaller fan. -/
theorem frame_side {c : Curve} {p : Pocket} (hp : p.ofChord c) (h : HField) :
    p.inPocket (γ ^ 2) (frame γ x h) = frame γ (subPos p.side y x) (sideField γ y p h) := by
  unfold frame sideField
  rw [N14_1.inPocket_shift hp, shift_shift]
  congr 1
  cases p.side
  · show _ = -(0 : ℝ) + (1 - x) * lam (γ ^ 2); ring
  · show _ = -(y * lam (γ ^ 2)) + (1 - (x - y)) * lam (γ ^ 2); ring

/-- The word read in a component is the word of the smaller fan. -/
theorem read_cum {p : Pocket} {v : Word}
    (hv : p.readsWord (rayWord T x) v (p.side.select (y - x - 2) (x - y - 2))) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    v.cum s r = (rayWord (width p.side T y) (subPos p.side y x)).cum s r := by
  obtain ⟨-, h1, h2⟩ := hv
  have h3 : ∀ r, 0 < r → v.cum p.side r = (rayWord T x).cum p.side 0 := fun r hr => by
    have hm : p.side.sign * r ∈ p.side.ray := by
      show 0 < p.side.sign * (p.side.sign * r)
      cases p.side <;> simp [Side.sign, hr]
    have h := h2 _ hm
    rw [show |p.side.sign * r| = r by cases p.side <;> simp [Side.sign, abs_of_pos hr]] at h
    rw [h, Pocket.read, cum_rayWord _ _ _ (abs_nonneg _), cum_rayWord _ _ _ le_rfl]
  have h4 : ∀ r, 0 ≤ r → v.cum p.side r = (rayWord T x).cum p.side 0 := fun r hr => by
    rcases hr.eq_or_lt with rfl | hr
    · obtain ⟨r, h5, h6⟩ := ((N27_4.eventually_cum_eq_zero v p.side).and self_mem_nhdsWithin).exists
      rw [← h5, h3 r h6]
    · exact h3 r hr
  rw [cum_rayWord _ _ _ hr]
  rw [cum_rayWord _ _ _ le_rfl] at h4
  have h1 := h1 r hr
  have h4 := h4 r hr
  revert h1 h4
  generalize p.side = t
  intro h1 h4
  cases t <;> cases s
  · exact h4
  · exact h1
  · exact h1.trans (by show x - y - 2 = x - y - 2; rfl)
  · exact h4.trans (by show T - x - 2 = T - y - (x - y) - 2; ring)

/-- **One component and one ray.** -/
theorem pocket_ray (hγ : γ ∈ Ioo 0 2) (hx : x ∈ Ioo 0 T) {c : Curve} {μ : Measure HField}
    {p : Pocket} (hp : p.ofChord c) (hs : Beyond p.side y x)
    (h : ReadsSecond (γ ^ 2) p.side (rayWord T x) (p.side.select (y - x - 2) (x - y - 2)) c
      (μ.map fun h => (ray γ T x h, frame γ x h))) :
    HasLawOn μ (sideField γ y p) (fanData γ (width p.side T y)).law ∧
      ∀ᵐ h ∂μ, p.branch (ray γ T x h) = ray γ (width p.side T y) (subPos p.side y x) (sideField γ y p h) := by
  have hk := (flowing_sq hγ).1
  have hx' := sub_mem hx hs
  obtain ⟨v, hv, hP, -⟩ := h.2.1 p hp rfl
  have hpv : paired (γ ^ 2) v = paired (γ ^ 2) (rayWord (width p.side T y) (subPos p.side y x)) :=
    N27_4.paired_eq_of_cum hk hv.1 (rayWord_legal hx').1 fun s _ hr => read_cum hv s hr
  have hm : Measurable fun h => (ray γ T x h, frame γ x h) := (measurable_ray hγ hx).prodMk (measurable_frame γ x)
  obtain ⟨hP1, hP2⟩ := hP
  rw [hpv] at hP2
  have h1 : AEMeasurable (fun h => (p.branch (ray γ T x h), p.inPocket (γ ^ 2) (frame γ x h))) μ :=
    hP1.comp_aemeasurable hm.aemeasurable
  have h2 : μ.map (fun h => (p.branch (ray γ T x h), p.inPocket (γ ^ 2) (frame γ x h))) =
      paired (γ ^ 2) (rayWord (width p.side T y) (subPos p.side y x)) := by
    rw [← hP2, AEMeasurable.map_map_of_aemeasurable hP1 hm.aemeasurable]; rfl
  have hS := measurable_sideField hp γ y
  refine ⟨⟨hS.aemeasurable, ?_⟩, ?_⟩
  · have h3 : μ.map (fun h => frame γ (subPos p.side y x) (sideField γ y p h)) =
        (rayWord (width p.side T y) (subPos p.side y x)).field (γ ^ 2) := by
      rw [← N37_3.paired_snd hk (rayWord_legal hx').1, ← h2,
        AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h1]
      exact congrArg (fun f => μ.map f) (funext fun h => (frame_side hp h).symm)
    rw [← (frame_law hγ hx').2] at h3
    have hb := measurable_shift (-((1 - subPos p.side y x) * lam (γ ^ 2)))
    have h4 := congrArg (Measure.map fun h : HField => shift h (-((1 - subPos p.side y x) * lam (γ ^ 2)))) h3
    have e : ∀ h : HField, shift (frame γ (subPos p.side y x) h) (-((1 - subPos p.side y x) * lam (γ ^ 2))) = h :=
      fun h => by unfold frame; rw [shift_shift, add_neg_cancel, shift_zero]
    have hf : Measurable fun h => frame γ (subPos p.side y x) (sideField γ y p h) := (measurable_frame _ _).comp hS
    rw [Measure.map_map hb hf, Measure.map_map hb (measurable_frame _ _)] at h4
    have e1 : (fun h : HField => shift h (-((1 - subPos p.side y x) * lam (γ ^ 2)))) ∘
        (fun h => frame γ (subPos p.side y x) (sideField γ y p h)) = sideField γ y p := funext fun h => e _
    have e2 : (fun h : HField => shift h (-((1 - subPos p.side y x) * lam (γ ^ 2)))) ∘ frame γ (subPos p.side y x) = id :=
      funext e
    rw [e1, e2, Measure.map_id] at h4
    exact h4
  · have hG := N15_6.fieldGraph_graphPath hk (rayWord_legal hx').1
    have h3 := hG.2
    rw [← h2] at h3
    filter_upwards [ae_of_ae_map h1 h3] with h h4
    rw [ray_eq hγ hx', ← frame_side hp]
    exact h4.symm

end MoT.S13F
