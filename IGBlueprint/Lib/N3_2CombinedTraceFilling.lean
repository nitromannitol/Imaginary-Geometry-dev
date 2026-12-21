import IGBlueprint.Lib.N3_2CombinedHullIdentity
import InteractingSLE.Spec.Sec5.CrossRestartTrace
import InteractingSLE.Foundations.SLE.SpaceFilling.Swallow

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE QuantumZipper QuantumZipper.CA InteractingSLE.Sec5.CrossRestart
open InteractingSLE.Zhan.Retarget

/-- Transfer the actual source trace filling through the frozen
mapping-out chart and the initial target-normalized Möbius map.
Only the physical interior trace points enter either filling. -/
theorem combined_trace_filling {K A L : Set ℂ} {φ : ℂ→ℂ}
    (hA : IsHPHull A) (hφ : IsMapOut A φ) (hK : IsHPHull K)
    (hd : Disjoint (closure A) (closure K)) (hf : IsFilling K L)
    (hImg : IsHPHull (φ '' K)) {α β O ε : ℝ} (hα : 0<α)
    (hε : 0<ε) (hPole : Disjoint (ball (O:ℂ) ε) (φ '' K)) :
    let M (z : ℂ) := (β:ℂ)+(α:ℂ)/((O:ℂ)-z)
    IsFilling (M '' (φ '' K)) (M '' (φ '' (L∩H))) := by
  intro M
  have hφfill := isFilling_image_mapOut hA hφ hK hd hf
  have hL : φ '' (L∩H)⊆H := by
    rintro w ⟨z,hz,rfl⟩
    have hzK := inter_H_subset_of_isFilling hf hz
    exact hφ.1.2.mapsTo ⟨hz.2,fun hzA=>Set.disjoint_left.1 hd (subset_closure hzA) (subset_closure hzK)⟩
  have hdet : 0<(-β)*O-(β*O+α)*(-1) := by linarith
  have hM (z : ℂ) (hz : z∈H) : realMobius (-β) (β*O+α) (-1) O z=M z := by
    have hp : (O:ℂ)-z≠0 := by
      intro he
      have hi := congrArg Complex.im he
      simp at hi
      exact (show 0<z.im from hz).ne' hi
    dsimp [realMobius,M]
    push_cast
    have he : -(z:ℂ)+O=(O:ℂ)-z := by ring
    rw [he]
    field_simp [hp]
    ring
  have hp : mobPole (-1) O=O := by simp [mobPole]
  have hh := isFilling_image_realMobius hdet (by norm_num : (-1:ℝ)≠0) hImg hε
    (by rwa [hp]) hφfill
  rw [inter_eq_left.2 hL] at hh
  rw [image_congr (fun z hz=>hM z (hImg.1 hz)),image_congr (fun z hz=>hM z (hL hz))] at hh
  exact hh

/-- Capacity reparametrization preserves the generating-trace property
when the actual hull is the filling of the charted source prefix.
The source chart is already continuously extended at its seed. -/
theorem generating_trace_of_capacity_fill {S : ℝ} {v W : ℝ→ℝ} {E : ℝ→ℂ}
    (hv : IsRate v S) (hE : ContinuousOn E (Icc 0 S)) (hE0 : E 0=0)
    (hfill : ∀ s∈Ico 0 S,IsFilling (fwdHull W (clk v s)) (E '' Icc 0 s)) :
    IsGeneratingTrace (fun t=>W t) (ENNReal.ofReal (clk v S))
      (fun t=>E (invClk v t)) := by
  have hC := hv.clk_nonneg ⟨hv.nonneg,le_rfl⟩
  have hMaps : MapsTo (invClk v) (Icc 0 (clk v S)) (Icc 0 S) := fun _ ht=>hv.invClk_mem ht
  have hzero : invClk v 0=0 := by rw [←clk_zero v,hv.invClk_clk ⟨le_rfl,hv.nonneg⟩]
  refine ⟨by simpa [hzero] using hE0,?_,?_⟩
  · apply (hE.comp hv.continuousOn_invClk hMaps).comp continuous_subtype_val.continuousOn
    intro t ht
    exact ⟨t.coe_nonneg,(ENNReal.le_ofReal_iff_toReal_le hC).1 (by simpa using ht)⟩
  · intro t ht
    have ht' : (t:ℝ)<clk v S := (ENNReal.ofReal_lt_ofReal_iff'.1 (by simpa using ht)).1
    let s := invClk v t
    have hs : s∈Icc 0 S := hv.invClk_mem ⟨t.coe_nonneg,ht'.le⟩
    have hclk : clk v s=t := hv.clk_invClk ⟨t.coe_nonneg,ht'.le⟩
    have hs' : s<S := by
      rcases hs.2.eq_or_lt with he|he
      · rw [he] at hclk;linarith
      · exact he
    have hEq : (fun r : ℝ≥0=>E (invClk v r)) '' Icc 0 t=E '' Icc 0 s := by
      ext z
      constructor
      · rintro ⟨r,hr,rfl⟩
        have hri : (r:ℝ)∈Icc 0 (clk v S) := ⟨r.coe_nonneg,(NNReal.coe_le_coe.2 hr.2).trans ht'.le⟩
        refine ⟨invClk v r,⟨(hv.invClk_mem hri).1,?_⟩,rfl⟩
        exact hv.strictMonoOn_invClk.monotoneOn hri ⟨t.coe_nonneg,ht'.le⟩ (NNReal.coe_le_coe.2 hr.2)
      · rintro ⟨q,hq,rfl⟩
        have hqi : q∈Icc 0 S := ⟨hq.1,hq.2.trans hs.2⟩
        refine ⟨(clk v q).toNNReal,⟨bot_le,?_⟩,?_⟩
        · exact Real.toNNReal_le_iff_le_coe.2 ((hv.clk_le_clk hqi hs).2 hq.2 |>.trans hclk.le)
        · rw [Real.coe_toNNReal _ (hv.clk_nonneg hqi),hv.invClk_clk hqi]
    rw [hEq, fwdHull_congr_drive (fun r hr=>by rw [Real.coe_toNNReal r hr]),←hclk]
    exact hfill s ⟨hs.1,hs'⟩

end IGBlueprint.Lib.N3_2
