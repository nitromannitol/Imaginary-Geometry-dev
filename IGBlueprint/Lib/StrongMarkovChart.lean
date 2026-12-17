import IGBlueprint.Lib.StrongMarkovConcat
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N1_2Chart
import QuantumZipper.Proofs.RS.GenerationBasic
import QuantumZipper.Proofs.RS.KoebeLoewnerTime

/-!
# The zipping chart is a chord chart of the remaining domain

For a generated stage `a` with a continuous driver started at `0`, of infinite lifetime, and a time
`t > 0`, the zipping chart `a.zipChart t` is a chord chart from the closed upper half onto the
component `U` of `half \ (a.segment t).trace` that reaches the pole. It sends `pt 0` to the tip
`(a.segment t).finish` and the pole to the pole (**`zipChart_chord`**).

* `U = pt '' (H \ K_t)`, `K_t` the hull at `t`. The hull fills the trace up to `t`
  (`IsFilling` in `generated`), so `H \ K_t` is a component of `H \ η[0,t]`.
* The inverse map `fwdMapInv W t` maps `H` bijectively onto `H \ K_t`
  (`RS.image_fwdMapInv_H`, `RS.injOn_fwdMapInv_H`) and is holomorphic
  (`RS.differentiableOn_fwdMapInv`). On `half` the zipping chart is this map.
* The tip: the boundary extension at `0` is `η t` (Leo's `GB8.exists_restart_trace`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.StrongMarkov

open IGBlueprint

/-- **The zipping chart is a chord chart of the remaining domain.** -/
theorem zipChart_chord {a : Stage} (ha : a ∈ ContStage) (hw0 : a.W 0 = 0) (hg : a.generated)
    (hl : a.life = ⊤) {t : ℝ≥0} (ht : 0 < t) :
    ∃ U, IsComp (half \ (a.segment t).trace) U ∧
      ChordChart (a.zipChart t) U (a.segment t).finish pole := by
  have hW : Continuous a.W := ha.1
  have hη : Continuous a.η := N2_5.continuous_eta_of_generated hg
  set Wr : ℝ → ℝ := fun s => a.W s.toNNReal with hWr_def
  have hWr : Continuous Wr := hW.comp continuous_real_toNNReal
  have hWr0 : Wr 0 = 0 := by simp [hWr_def, hw0]
  have htt : (0 : ℝ) ≤ t := t.2
  have htp : (0 : ℝ) < t := ht
  set A : Set ℂ := a.η '' Icc 0 t with hA
  set K := QuantumZipper.fwdHull Wr t with hK
  have hfill : InteractingSLE.IsFilling K A := hg.1.2.2 t (by rw [hl]; exact ENNReal.coe_lt_top)
  obtain ⟨⟨z, hz, hzc⟩, -⟩ := hfill
  -- the segment as a raw curve and its trace
  let R : RawCurve := ⟨fun u => pt (a.η ((t : ℝ) * (u : ℝ)).toNNReal),
    OnePoint.continuous_coe.comp (hη.comp (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_subtype_val)))⟩
  have hseg : a.segment t = Curve.ofRaw R := N1_2.ofFun_eq_ofRaw (q := R) fun _ => rfl
  have hrange : range R = pt '' A := by
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨a.η ((t : ℝ) * u).toNNReal, ⟨_, ⟨bot_le, ?_⟩, rfl⟩, rfl⟩
      rw [Real.toNNReal_le_iff_le_coe]
      exact mul_le_of_le_one_right htt u.2.2
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨⟨(s : ℝ) / t, div_nonneg s.2 htt, (div_le_one htp).2 (NNReal.coe_le_coe.2 hs.2)⟩, ?_⟩
      show pt (a.η ((t : ℝ) * ((s : ℝ) / t)).toNNReal) = pt (a.η s)
      rw [mul_div_cancel₀ _ htp.ne', Real.toNNReal_coe]
  have htr : (a.segment t).trace = pt '' A := by rw [hseg, N19_2.trace_ofRaw, hrange]
  have hset : half \ (a.segment t).trace = pt '' (QuantumZipper.H \ A) := by
    rw [htr]
    ext p
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hnt⟩
      exact ⟨w, ⟨hw, fun hwA => hnt ⟨w, hwA, rfl⟩⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hwA⟩, rfl⟩
      refine ⟨⟨w, hw, rfl⟩, ?_⟩
      rintro ⟨v, hv, hvw⟩
      exact hwA (OnePoint.coe_injective hvw ▸ hv)
  have hzA : z ∈ QuantumZipper.H \ A := by
    have h := hz
    rw [← hzc] at h
    exact connectedComponentIn_subset _ _ h
  have hpz : pt z ∈ half \ (a.segment t).trace := hset ▸ ⟨z, hzA, rfl⟩
  -- the component
  set U := connectedComponentIn (half \ (a.segment t).trace) (pt z) with hUdef
  have hind : Topology.IsInducing pt := OnePoint.isOpenEmbedding_coe.isInducing
  have hUsub : U ⊆ pt '' (QuantumZipper.H \ A) := hset ▸ connectedComponentIn_subset _ _
  have hU : U = pt '' (QuantumZipper.H \ K) := by
    apply Subset.antisymm
    · intro p hp
      obtain ⟨v, -, rfl⟩ := hUsub hp
      have himg : pt '' (pt ⁻¹' U) = U := image_preimage_eq_of_subset fun q hq => by
        obtain ⟨u, -, rfl⟩ := hUsub hq
        exact ⟨u, rfl⟩
      have hpre : IsPreconnected (pt ⁻¹' U) := by
        rw [← hind.isPreconnected_image, himg]
        exact isPreconnected_connectedComponentIn
      have hsub : pt ⁻¹' U ⊆ QuantumZipper.H \ A := fun u hu => by
        obtain ⟨u', hu', huu⟩ := hUsub hu
        exact OnePoint.coe_injective huu ▸ hu'
      have hzU : z ∈ pt ⁻¹' U := mem_connectedComponentIn hpz
      have h1 := hpre.subset_connectedComponentIn hzU hsub
      rw [hzc] at h1
      exact ⟨v, h1 hp, rfl⟩
    · have hpre : IsPreconnected (pt '' (QuantumZipper.H \ K)) := by
        rw [← hzc]
        exact isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn
      have hsub : pt '' (QuantumZipper.H \ K) ⊆ half \ (a.segment t).trace := by
        rw [hset, ← hzc]
        exact image_mono (connectedComponentIn_subset _ _)
      exact hpre.subset_connectedComponentIn ⟨z, hz, rfl⟩ hsub
  -- the region
  have hAc : IsClosed A :=
    (isCompact_Icc.image hη).isClosed
  have hHo : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
  have hUo : IsOpen U := by
    rw [hU, ← hzc]
    exact OnePoint.isOpenMap_coe _ ((hHo.sdiff hAc).connectedComponentIn)
  have hUc : IsConnected U := isConnected_connectedComponentIn_iff.2 hpz
  -- the chart
  have hZspec := Classical.epsilon_spec (N6_3.ext_unzip hW hw0 hg hl ht)
  set Z := a.zipChart t with hZdef
  have hZc : ContinuousOn Z (closure half) := hZspec.1
  have hZpt : ∀ w ∈ IGBlueprint.H, Z (pt w) = pt (QuantumZipper.fwdMapInv Wr t w) :=
    fun w hw => hZspec.2 w hw
  have hbij : BijOn Z half U := by
    rw [hU]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [hZpt w hw]
      exact ⟨_, QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hWr hWr0 htt hw, rfl⟩
    · rintro _ ⟨w₁, h₁, rfl⟩ _ ⟨w₂, h₂, rfl⟩ h
      rw [hZpt w₁ h₁, hZpt w₂ h₂] at h
      rw [QuantumZipper.RS.injOn_fwdMapInv_H hWr hWr0 htt h₁ h₂ (OnePoint.coe_injective h)]
    · rintro _ ⟨v, hv, rfl⟩
      rw [← QuantumZipper.RS.image_fwdMapInv_H hWr hWr0 htt] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      exact ⟨pt w, ⟨w, hw, rfl⟩, hZpt w hw⟩
  have hdiff : ∀ w, pt w ∈ half → Z (pt w) ≠ pole → DifferentiableAt ℂ (localCoord Z) w := by
    intro w hw _
    have hw' : 0 < w.im := N1_1.pt_mem_half_iff.1 hw
    have hopen : IsOpen {v : ℂ | 0 < v.im} := isOpen_lt continuous_const Complex.continuous_im
    have hev : localCoord Z =ᶠ[𝓝 w] QuantumZipper.fwdMapInv Wr t :=
      Filter.eventually_of_mem (hopen.mem_nhds hw') fun v hv => by
        show value (Z (pt v)) = _
        rw [hZpt v hv]
        rfl
    exact ((QuantumZipper.RS.differentiableOn_fwdMapInv hWr hWr0 htt).differentiableAt
      (hopen.mem_nhds hw')).congr_of_eventuallyEq hev
  -- the two accesses
  have hfold := N6_3.foldChart_zipChart hW hw0 hg hl ht
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := hg.1
    rwa [hl] at h
  have hend : Tendsto (fun s => pt (a.η s)) atTop (𝓝 pole) := by
    have h := PathMeasurable.tendsto_end hg
    simpa [Stage.endPoint, hl] using h
  obtain ⟨-, -, -, -, hext0⟩ :=
    InteractingSLE.Supp8.GB8.exists_restart_trace hW hw0 hγ (norm_tendsto_of_pole hend) t
  refine ⟨U, ⟨pt z, hpz, rfl⟩,
    ⟨⟨N1_2.isRegion_half, ⟨hUo, hUc⟩, hbij, hZc.mono subset_closure, hdiff⟩, hZc⟩, ?_, ?_⟩
  · rw [hseg, N4_3Rep.finish_ofRaw]
    have h0m : pt 0 ∈ closure half := pt_mem_closure_half' (le_refl _)
    rw [← N6_3.foldChart_of_mem Z h0m, hfold]
    show pt (extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv Wr t) (N6_3Inv.foldI 0)) = _
    have hf0 : N6_3Inv.foldI 0 = 0 := Complex.ext (by simp [N6_3Inv.foldI])
      (by simp [N6_3Inv.foldI])
    rw [hf0]
    show pt (extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv (fun r : ℝ => a.W r.toNNReal) t)
      0) = pt (a.η ((t : ℝ) * ((1 : unitInterval) : ℝ)).toNNReal)
    rw [hext0]
    simp
  · rw [← N6_3.foldChart_of_mem Z N1_1.pole_mem_closure_half, hfold]
    rfl

end IGBlueprint.Lib.StrongMarkov
