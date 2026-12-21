import IGBlueprint.Lib.N4_1RecordForceProfile
import IGBlueprint.Lib.N4_1AmbientRecordPhysicalBankGrid
import IGBlueprint.Lib.N4_1GeneratedRecordProtection

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE IGBlueprint Classical
open scoped NNReal ENNReal
open ConformalImage
namespace IGBlueprint.Lib.N4_1

/-- The measured physical bank grid controls the actual centered
canonical profile at every active probe from a generated record. -/
theorem canonical_record_grid_bound {N : Nest} {A : Launch} (hA : A.valid N)
    {q : ℝ} {a : Stage} (hW : Continuous a.W) (hW0 : a.W 0=0)
    {Y : Type} [MeasurableSpace Y] {R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)}
    {d : Y} (hread : R₁ d=(a.life,a.W)) {v : Word}
    {J : Set ℂ} {ψ : ℂ → ℂ} {α : ℂ → ℝ} (hJ : MapsTo (localCoord A.embed) (points N.outer.inside) J)
    {L R : ℝ} {e : ℕ → ℂ}
    {uL uR : ℝ → ℂ}
    (hl : IsForwardSol (Ito.rpath a.W) (A.wall L:ℂ) a.life.toNNReal uL)
    (hr : IsForwardSol (Ito.rpath a.W) (A.wall R:ℂ) a.life.toNNReal uR)
    (hgrid : ambientPhysicalBankGrid e (points N.outer.inside)
      (ambientRecordPassive R₁ d (A.wall L)-(R₁ d).2 (R₁ d).1.toNNReal)
      (ambientRecordPassive R₁ d (A.wall R)-(R₁ d).2 (R₁ d).1.toNNReal)
      (ambientRecordLiveForward R₁ d ∘ localCoord A.embed)
      (fun z => ambientRecordPointTarget q A.word v R₁ R₂ J ψ α (d,localCoord A.embed z))) :
    let b := recordForceStage A.word a
    let T := a.life.toNNReal
    let W := fun t : ℝ => a.W t.toNNReal
    ∀ ε>0, ∃ η>0, ∀ k : ℕ, e k∈points N.outer.inside →
      localCoord A.embed (e k)∈H\fwdHull W T →
      fwdMap W T (localCoord A.embed (e k))∈{z | (gmap W T (A.wall L)).re-W T-η<z.re ∧
        z.re<(gmap W T (A.wall R)).re-W T+η ∧ 0<z.im ∧ z.im<η} →
      |canonicalCenteredDiscrepancy q A b T (ambientReferenceActiveMean q v R₂ d) ψ α
        (fwdMap W T (localCoord A.embed (e k)))|≤ε := by
  intro b T W ε hε
  have hWc : Continuous (R₁ d).2 := by rw [hread]; exact hW
  have hleft : ambientRecordPassive R₁ d (A.wall L)=(gmap W T (A.wall L)).re := by
    have he := ambient_record_passive_read hWc (by rw [hread]; exact hl)
    have hEq : (gmap (Ito.rpath (R₁ d).2) (R₁ d).1.toNNReal (A.wall L)).re=(gmap W T (A.wall L)).re := by
      rw [hread]
      rfl
    exact he.trans hEq
  have hright : ambientRecordPassive R₁ d (A.wall R)=(gmap W T (A.wall R)).re := by
    have he := ambient_record_passive_read hWc (by rw [hread]; exact hr)
    have hEq : (gmap (Ito.rpath (R₁ d).2) (R₁ d).1.toNNReal (A.wall R)).re=(gmap W T (A.wall R)).re := by
      rw [hread]
      rfl
    exact he.trans hEq
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨m,hm⟩ := hgrid n
  refine ⟨1/((m:ℝ)+1),by positivity,fun k hk hact hstrip => ?_⟩
  have hF : ambientRecordLiveForward R₁ d (localCoord A.embed (e k))=fwdMap W T (localCoord A.embed (e k)) := by
    unfold ambientRecordLiveForward ambientLiveForward
    change (if localCoord A.embed (e k)∈H\fwdHull (Ito.rpath (R₁ d).2) (max ((R₁ d).1.toNNReal:ℝ) 0)
      then fwdMap (Ito.rpath (R₁ d).2) (max ((R₁ d).1.toNNReal:ℝ) 0) (localCoord A.embed (e k)) else 0)=_
    rw [hread,max_eq_left T.coe_nonneg]
    change (if localCoord A.embed (e k)∈H\fwdHull W T then fwdMap W T (localCoord A.embed (e k)) else 0)=_
    rw [if_pos hact]
  have hWT : (R₁ d).2 (R₁ d).1.toNNReal=W T := by
    rw [hread]
    change a.W T=a.W (T:ℝ).toNNReal
    rw [Real.toNNReal_coe]
  have hs : (ambientRecordLiveForward R₁ d ∘ localCoord A.embed) (e k)∈
      ambientBankStrip (ambientRecordPassive R₁ d (A.wall L)-(R₁ d).2 (R₁ d).1.toNNReal)
        (ambientRecordPassive R₁ d (A.wall R)-(R₁ d).2 (R₁ d).1.toNNReal) (1/((m:ℝ)+1)) := by
    rw [Function.comp_apply,hF,hleft,hright,hWT]
    exact hstrip
  have h := hm k hk hs
  have hDis := canonical_record_discrepancy_direct (q:=q) hA hW (v:=v) (R₂:=R₂) d hread (ψ:=ψ) (α:=α) hJ (e k) hk
  have hRead := canonical_centered_read (a:=b) (q:=q) (s:=T) (R:=ambientReferenceActiveMean q v R₂ d)
    (ψ:=ψ) (α:=α) hW hW0 hact
  change canonicalLaunchDiscrepancy q A b T (ambientReferenceActiveMean q v R₂ d) ψ α (e k)=
    -ambientRecordPointTarget q A.word v R₁ R₂ J ψ α (d,localCoord A.embed (e k)) at hDis
  rw [hRead] at hDis
  change canonicalCenteredDiscrepancy q A b T (ambientReferenceActiveMean q v R₂ d) ψ α
    (fwdMap W T (localCoord A.embed (e k))) =
      -ambientRecordPointTarget q A.word v R₁ R₂ J ψ α (d,localCoord A.embed (e k)) at hDis
  rw [hDis,abs_neg]
  exact h.trans hn.le

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.canonical_record_grid_bound
