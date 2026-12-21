import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.Lib.N4_1PairedPhysicalFill
import IGBlueprint.Lib.N4_1PassiveFlow
import IGBlueprint.Lib.N4_1ActiveImageBuffer

set_option autoImplicit false
noncomputable section
open Set Topology Complex
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper SupercriticalConformalCovariance
namespace IGBlueprint.Lib.N4_1

/-- The two finite generated stages read from the actual physical record
have fillings confined to the inner cap, with the same physical filling. -/
theorem paired_record_hulls {N : Nest} {A B : Launch} (hn : N.valid)
    (ha : A.valid N) (hb : B.valid N) {q : ℝ} (hm : A.matchesOn N q B)
    {d : Curve} (hd : d.trace⊆closure (onSphere N.inner.inside))
    {a b : Stage} (hag : a.generated) (hbg : b.generated)
    (haw : Continuous a.W) (hbw : Continuous b.W)
    (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    {s t : ℝ≥0} (hs : 0<s) (ht : 0<t) (hal : a.life=s) (hbl : b.life=t)
    (hap : a.path=launchRecordMap N A d) (hbp : b.path=launchRecordMap N B d) :
    let Γ := value '' d.trace
    let K₁ := fwdHull (fun r : ℝ => a.W r.toNNReal) s
    let K₂ := fwdHull (fun r : ℝ => b.W r.toNNReal) t
    IsCompact Γ ∧ Γ⊆closure (points N.inner.inside) ∧
      a.η '' Icc 0 s=localCoord A.embed '' Γ ∧ b.η '' Icc 0 t=localCoord B.embed '' Γ ∧
      K₁=fillH (localCoord A.embed '' Γ) ∧ K₂=fillH (localCoord B.embed '' Γ) ∧
      K₁⊆launchClosedCap N A ∧ K₂⊆launchClosedCap N B ∧
      ∀ z∈closure (points N.outer.inside), localCoord A.embed z∈K₁ ↔ localCoord B.embed z∈K₂ := by
  intro Γ K₁ K₂
  obtain ⟨hΓc,hΓ,htraceA⟩ := physical_record_trace hn ha hd
  obtain ⟨_,_,htraceB⟩ := physical_record_trace hn hb hd
  have hA := htraceA hag hs hal hap
  have hB := htraceB hbg ht hbl hbp
  have hηA : IsGeneratingTrace a.W s a.η := hal ▸ hag.1
  have hηB : IsGeneratingTrace b.W t b.η := hbl ▸ hbg.1
  have hKA : K₁=fillH (localCoord A.embed '' Γ) := by
    rw [←hA]; exact closed_generating_hull hs haw ha0 hηA
  have hKB : K₂=fillH (localCoord B.embed '' Γ) := by
    rw [←hB]; exact closed_generating_hull ht hbw hb0 hηB
  have hK₁ : IsHPHull K₁ := isHPHull_fwdHull (haw.comp continuous_real_toNNReal) s.coe_nonneg
  have hK₂ : IsHPHull K₂ := isHPHull_fwdHull (hbw.comp continuous_real_toNNReal) t.coe_nonneg
  have hAC : K₁⊆launchClosedCap N A := by
    rw [hKA]
    exact (fillH_mono (image_mono hΓ)).trans ((le_of_eq (launch_inner_fill hn ha)).trans inter_subset_left)
  have hBC : K₂⊆launchClosedCap N B := by
    rw [hKB]
    exact (fillH_mono (image_mono hΓ)).trans ((le_of_eq (launch_inner_fill hn hb)).trans inter_subset_left)
  refine ⟨hΓc,hΓ,hA,hB,hKA,hKB,hAC,hBC,?_⟩
  rw [hKA,hKB]
  exact paired_physical_fill hn ha hb hm hΓc hΓ (hKA ▸ hK₁) (hKB ▸ hK₂)

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.paired_record_hulls
