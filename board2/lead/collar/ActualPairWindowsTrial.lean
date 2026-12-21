import IGBlueprint.Lib.N4_1LaunchActiveWindows
import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.Lib.N4_1PairedPhysicalFill
import IGBlueprint.Lib.N4_1PassiveFlow
import IGBlueprint.Lib.N4_1ActiveImageBuffer

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper SupercriticalConformalCovariance
namespace IGBlueprint.Lib.N4_1

/-- Actual centered Loewner charts of the two finite record prefixes
produce flat buffered windows, with the exact transition between them. -/
theorem actual_pair_windows {N : Nest} {A B : Launch} (hn : N.valid)
    (ha : A.valid N) (hb : B.valid N)
    {a b : Stage} (hag : a.generated)
    (haw : Continuous a.W) (hbw : Continuous b.W)
    (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    {s t : ℝ≥0} (hs : 0<s) (hal : a.life=s)
    (hK₁ : fwdHull (fun r : ℝ => a.W r.toNNReal) s⊆launchClosedCap N A)
    (hfill : ∀ z∈closure (points N.outer.inside),
      localCoord A.embed z∈fwdHull (fun r : ℝ => a.W r.toNNReal) s ↔
      localCoord B.embed z∈fwdHull (fun r : ℝ => b.W r.toNNReal) t) :
    let f := localCoord A.embed
    let g := localCoord B.embed
    let W₁ := fun r : ℝ => a.W r.toNNReal
    let W₂ := fun r : ℝ => b.W r.toNNReal
    let G₁ := fwdMap W₁ s
    let G₂ := fwdMap W₂ t
    let K₁ := fwdHull W₁ s
    let K₂ := fwdHull W₂ t
    ∃ F : ℂ → ℂ, IsConformalBijection F H (H\K₁) ∧
      (∀ y∈H\K₁,F (G₁ y)=y) ∧
      ∃ O S : Window, points O=H∩F ⁻¹' (f '' points N.outer.inside) ∧
        points S=H∩F ⁻¹' (f '' points N.middle.inside) ∧ points O⊆H ∧ S≤O ∧
        IsCompact (closure (points S)) ∧ closure (points S)∩H⊆points O ∧
        (points S).Nonempty ∧ FlatAt O S id ∧
        ∃ J : ℂ → ℂ, DifferentiableOn ℂ J (points O) ∧ InjOn J (points O) ∧
          MapsTo J (points O) H ∧ FlatAt O S J ∧
          ∀ z∈points N.outer.inside, f z∈H\K₁ →
            G₁ (f z)∈points O ∧ J (G₁ (f z))=G₂ (g z) := by
  intro f g W₁ W₂ G₁ G₂ K₁ K₂
  have hW₁ : Continuous W₁ := haw.comp continuous_real_toNNReal
  have hW₂ : Continuous W₂ := hbw.comp continuous_real_toNNReal
  have hW₁0 : W₁ 0=0 := by simpa [W₁] using ha0
  have hW₂0 : W₂ 0=0 := by simpa [W₂] using hb0
  have hη : IsGeneratingTrace a.W s a.η := hal ▸ hag.1
  obtain ⟨F,hFe,hFc,hFB,hFl⟩ := closed_record_inverse_extension hs haw ha0 hη
  have hF₀ : IsConformalBijection (fwdMapInv W₁ s) H (H\K₁) :=
    isConformalBijection_fwdMapInv hW₁ hW₁0 s.coe_nonneg
  have hF : IsConformalBijection F H (H\K₁) := ⟨hF₀.1.congr hFe,hF₀.2.congr hFe.symm⟩
  have hG₁ : IsConformalBijection G₁ (H\K₁) H := Aux10.isConformalBijection_fwdMap hW₁ hW₁0 s.coe_nonneg
  have hG₂ : IsConformalBijection G₂ (H\K₂) H := Aux10.isConformalBijection_fwdMap hW₂ hW₂0 t.coe_nonneg
  have hE₂ : IsConformalBijection (fwdMapInv W₂ t) H (H\K₂) :=
    isConformalBijection_fwdMapInv hW₂ hW₂0 t.coe_nonneg
  have hFG₁ : ∀ y∈H\K₁, F (G₁ y)=y := by
    intro y hy
    rw [hFe (hG₁.2.mapsTo hy)]
    exact RS.fwdMapInv_fwdMap hW₁ hW₁0 s.coe_nonneg hy
  have hEG₂ : ∀ y∈H\K₂, fwdMapInv W₂ t (G₂ y)=y := fun y hy =>
    RS.fwdMapInv_fwdMap hW₂ hW₂0 t.coe_nonneg hy
  obtain ⟨C,hC⟩ := R18.exists_norm_fwdMapInv_sub_le hW₁ hW₁0 s.coe_nonneg
  have hFbound : ∃ C : ℝ, ∀ z∈H, ‖F z-z‖≤C := ⟨C,fun z hz => by rw [hFe hz]; exact hC z hz⟩
  have hGb := InteractingSLE.RealContact.Term.exists_norm_fwdMap_sub_le hW₂ hW₂0 t.coe_nonneg
  refine ⟨F,hF,hFG₁,?_⟩
  exact launch_active_windows hn ha hb hK₁ hfill
    (isHPHull_fwdHull hW₁ s.coe_nonneg).isOpen (isHPHull_fwdHull hW₂ t.coe_nonneg).isOpen
    hF hFc hFB (fun x => hFl _ (ofReal_im x)) hG₁ hFG₁ hG₂ hE₂ hEG₂ hFbound hGb

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.actual_pair_windows
