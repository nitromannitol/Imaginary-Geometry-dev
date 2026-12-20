import IGBlueprint.Lib.N15_4ActualFlank
import IGBlueprint.Lib.N4_6Zip
import InteractingSLE.Foundations.Loewner.CapacityEstimates

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4
open IGBlueprint InteractingSLE
open QuantumZipper (H fwdMapInv fwdHull)

/-- Keep the actual global frozen driving function as the coordinate of
all subsequent observations. The auxiliary finite-horizon extension
produces a left flank in exactly this coordinate. -/
theorem stage_flank_chart {a : Stage} {w : Word} {k : ℝ} {B : ℝ≥0→ℝ}
    (hg : a.generated) (hW : Continuous a.W)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (a.toDrive.left w) (a.toDrive.right w) B a.life)
    (hi : InjOn a.η {s | (s:ℝ≥0∞)<a.life}) {j : Fin w.left.length} (hj : w.xL j=0)
    (hj₀ : ∀ i : Fin w.left.length,j ≤ i) {t : ℝ≥0} (ht : 0<t) (htL : (t:ℝ≥0∞)<a.life)
    {y r : ℝ} (hy : 0<y) (hyη : a.η t=(y:ℂ)) (htrack : a.track t⊆closedBall 0 r) :
    let W := a.toDrive.realDriver
    ∃ T : ℝ,(t:ℝ)<T ∧ IsLoewnerTraceLT W T (fun s=>a.η s.toNNReal) ∧
      closure (fwdHull W t)⊆closedBall 0 r ∧
      ∃ l r' : ℝ,l<r' ∧ r'<0 ∧ (∀ i,a.toDrive.left w i t-a.W t<l) ∧
        ∀ p∈Ioo l r',extendFrom H (fwdMapInv W t) (p:ℂ)∈H ∧
          extendFrom H (fwdMapInv W t) (p:ℂ)∈a.track t := by
  intro W
  obtain ⟨T,htT,hTL,l,r',hlr,hr',hL,hF⟩ := actual_flank hg hW hp hi hj hj₀ ht htL hy hyη
  have he : EqOn (frozenDrive a.W T) W (Icc 0 T) := fun s hs=>frozenDrive_eq hs
  have hη := hg.1.isLoewnerTraceLT hTL
  have hηγ : IsLoewnerTraceLT W T (fun s=>a.η s.toNNReal) := by
    refine ⟨hη.1,hη.2.1,fun u hu huT=>?_⟩
    rw [←fwdHull_eq_of_eqOn hu huT he]
    exact hη.2.2 u hu huT
  have hEq : (fun s : ℝ=>a.η s.toNNReal) '' Icc 0 (t:ℝ)=a.track t := by
    ext z
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨s.toNNReal,⟨bot_le,Real.toNNReal_le_iff_le_coe.mpr hs.2⟩,rfl⟩
    · rintro ⟨s,hs,rfl⟩
      exact ⟨(s:ℝ),⟨s.coe_nonneg,hs.2⟩,by simp⟩
  have hcompact : IsCompact (a.track t) := isCompact_Icc.image (N2_5.continuous_eta_of_generated hg)
  have hHull : closure (fwdHull W t)⊆closedBall 0 r := by
    rw [hηγ.2.2 t t.coe_nonneg htT,hEq]
    exact closure_minimal (fillH_subset_closedBall_zero (by rw [hcompact.isClosed.closure_eq]; exact htrack)) isClosed_closedBall
  have hInv := fwdMapInv_eq_of_eqOn t.coe_nonneg htT he
  exact ⟨T,htT,hηγ,hHull,l,r',hlr,hr',hL,by simpa only [hInv] using hF⟩

end IGBlueprint.Lib.N15_4
