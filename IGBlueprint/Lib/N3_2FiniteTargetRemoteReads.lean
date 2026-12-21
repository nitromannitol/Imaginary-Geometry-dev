import IGBlueprint.Lib.N3_2FiniteTargetRectangle
import IGBlueprint.Lib.N3_2OriginalForceRead

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE QuantumZipper InteractingSLE.ZhanGT4

/-- The actual right finite-target remote force and its original
derivative factor agree with the total physical reads on the stop. -/
theorem finite_target_right_remote_read {k ρ p : ℝ} (hp : 0<p)
    {w B : ℝ≥0→ℝ} {VL : Fin 0→ℝ≥0→ℝ} {VR : Fin 2→ℝ≥0→ℝ} {ζ : ℝ≥0∞}
    (hP : IsIntegratedSLEPath k Fin.elim0 ![0,p] Fin.elim0 ![ρ,k-6-ρ] w VL VR B ζ)
    (hg : GoodFiniteTargetRight w VL VR B ζ) {S : ℝ≥0} (hS : (S:ℝ≥0∞)<ζ) :
    let W := A1Ref.stopDrv (Strip.extPath w) S
    (∀ s∈Icc (0:ℝ) S,Strip.extPath (VR 1) s=originalTargetRead W p s) ∧
    ∀ s∈Icc (0:ℝ) S,(deriv (fwdMap W s) p).re=
      Real.exp (-∫ u in (0:ℝ)..s,2/(VR 1 u.toNNReal-w u.toNNReal)^2) := by
  intro W
  obtain ⟨hw0,hL0,hR0,hwc,hLc,hRc,hant,hLle,hRle,hmono,hinL,hinR,hwEq,hLeq,hReq,-⟩ := hP
  have hsep (u : ℝ≥0) (hu : u≤S) : VR 1 u≠w u := by
    rcases eq_zero_or_pos u with rfl|hpos
    · rw [hR0 1,hw0]
      simpa using hp.ne'
    · exact (hg.2.1 u hpos ((ENNReal.coe_le_coe.2 hu).trans_lt hS) 1).ne'
  have h := original_force_read_before_stop hwc (hRc 1)
    (p:=p) (fun t ht=>by simpa using hReq t ht (1:Fin 2)) hS hsep
  exact ⟨fun s hs=>(h.1 s hs).symm,h.2⟩

/-- In the original left marginal, translation by the other source
sends the remote target to physical zero and leaves the variational
derivative formula unchanged. -/
theorem finite_target_left_remote_read {k ρ p : ℝ} (hp : 0<p)
    {w B : ℝ≥0→ℝ} {VL : Fin 2→ℝ≥0→ℝ} {VR : Fin 0→ℝ≥0→ℝ} {ζ : ℝ≥0∞}
    (hP : IsIntegratedSLEPath k ![0,-p] Fin.elim0 ![ρ,k-6-ρ] Fin.elim0 w VL VR B ζ)
    (hg : GoodFiniteTargetLeft w VL VR B ζ) {T : ℝ≥0} (hT : (T:ℝ≥0∞)<ζ) :
    let W := fun t=>A1Ref.stopDrv (Strip.extPath w) T t+p
    (∀ s∈Icc (0:ℝ) T,Strip.extPath (VL 1) s+p=originalTargetRead W 0 s) ∧
    ∀ s∈Icc (0:ℝ) T,(deriv (fwdMap W s) 0).re=
      Real.exp (-∫ u in (0:ℝ)..s,2/(VL 1 u.toNNReal-w u.toNNReal)^2) := by
  intro W
  obtain ⟨hw0,hL0,hR0,hwc,hLc,hRc,hant,hLle,hRle,hmono,hinL,hinR,hwEq,hLeq,hReq,-⟩ := hP
  have hsep (u : ℝ≥0) (hu : u≤T) : VL 1 u≠w u := by
    rcases eq_zero_or_pos u with rfl|hpos
    · rw [hL0 1,hw0]
      simpa using hp.ne'
    · exact (hg.2.1 u hpos ((ENNReal.coe_le_coe.2 hu).trans_lt hT) 1).ne
  have h := original_force_read_before_stop hwc (hLc 1)
    (p:= -p) (fun t ht=>by simpa using hLeq t ht (1:Fin 2)) hT hsep
  let V := A1Ref.stopDrv (Strip.extPath w) T
  have hW : (fun t=>W t-p)=V := by funext t;dsimp [W,V];ring
  refine ⟨?_,?_⟩
  · intro s hs
    have he := h.1 s hs
    unfold originalTargetRead at he ⊢
    have hmap := fwdMap_sub_const W p s (-p)
    rw [hW] at hmap
    simp only [Complex.ofReal_neg,neg_add_cancel] at hmap
    rw [←hmap]
    dsimp [W]
    change Strip.extPath (VL 1) s+p=(fwdMap V s (-p)).re+(V s+p)
    linarith
  · intro s hs
    have he := deriv_fwdMap_sub_const_source W p s
    rw [hW] at he
    rw [←he]
    exact h.2 s hs

end IGBlueprint.Lib.N3_2
