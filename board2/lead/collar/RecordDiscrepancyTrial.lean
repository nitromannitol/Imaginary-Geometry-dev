import IGBlueprint.Lib.N4_1CanonicalPairProfile
import IGBlueprint.Lib.N4_1ClosedStageForce
import IGBlueprint.Lib.N4_1AmbientRecordPointTarget

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex QuantumZipper InteractingSLE IGBlueprint Classical
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Adapt N2_2Integrand

/-- The Borel canonical point-target read agrees at every physical
outer-cap point with the actual stopped-stage discrepancy. -/
theorem canonical_record_discrepancy_read {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {q : ℝ} {N : Nest} {A : Launch} (ha : A.valid N) {v : Word} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ}
    {T : Ω → ℝ≥0} {R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (ω : Ω) (d : Y)
    (hr : R₁ d=((T ω:ℝ≥0∞),fun t => (X ω).W (min t (T ω))))
    (hf : (X ω).toDrive.frozen A.word)
    (hp : IsIntegratedSLEPath q A.word.xL A.word.xR A.word.ρL A.word.ρR (X ω).W
      (fun i => (X ω).toDrive.left A.word i) (fun i => (X ω).toDrive.right A.word i) (B · ω) (X ω).life)
    (hT : 0<T ω) (hle : (T ω:ℝ≥0∞)≤(X ω).life)
    {J : Set ℂ} {ψ : ℂ → ℂ} {α : ℂ → ℝ}
    (hJ : MapsTo (localCoord A.embed) (points N.outer.inside) J) :
    let a := actualStoppedStage (X ω) (T ω)
    let R := ambientReferenceActiveMean q v R₂ d
    ∀ z∈points N.outer.inside,
      canonicalLaunchDiscrepancy q A a (T ω) R ψ α z =
        -ambientRecordPointTarget q A.word v R₁ R₂ J ψ α (d,localCoord A.embed z) := by
  intro a R z hz
  let w := X ω
  let f := localCoord A.embed
  let W := fun r : ℝ => w.W r.toNNReal
  let W' := fun r : ℝ => a.W r.toNNReal
  have hW : Continuous w.W := hf.1
  have hL (i : Fin A.word.left.length) : Continuous (w.toDrive.left A.word i) := hf.2.1 _ _
  have hR (i : Fin A.word.right.length) : Continuous (w.toDrive.right A.word i) := hf.2.1 _ _
  have hW' : Continuous a.W := hW.comp (continuous_const.min continuous_id)
  have he : EqOn W W' (Icc 0 (T ω:ℝ)) := by
    intro r hr
    change w.W r.toNNReal=w.W (min (T ω) r.toNNReal)
    rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr.2)]
  have hHull : fwdHull W (T ω)=fwdHull W' (T ω) :=
    Thm14FromThm13.fwdHull_eq_of_eqOn (hW.comp continuous_real_toNNReal) (hW'.comp continuous_real_toNNReal) (T ω).coe_nonneg he
  have hzH : f z∈H := (embed_pt ha hz).2
  have hRead := ambient_record_point_target_read (v:=v) (R₂:=R₂) (ψ:=ψ) (a₀:=α) ω d hr hp hW hL hR hT hle (hJ hz) hzH
  change ambientRecordPointTarget q A.word v R₁ R₂ J ψ α (d,f z)=
    (if f z∉fwdHull W (T ω) then R (ψ (f z))-ambientActiveMean q A.word (drvW X) (drvL A.word X) (drvR A.word X) T ω (f z)-chi q*α (f z) else 0) at hRead
  rw [hRead]
  by_cases hfz : f z∈fwdHull W (T ω)
  · have hfz' : f z∈fwdHull W' (T ω) := hHull ▸ hfz
    unfold canonicalLaunchDiscrepancy
    change (if f z∈fwdHull W' (T ω) then 0 else _)=_
    rw [if_pos hfz',if_neg (not_not_intro hfz),neg_zero]
  · obtain ⟨hord,hleft,hright⟩ := terminal_force_order hf hp hT hle
    have hactive := active_stage_mean_read (q:=q) (w:=A.word) (W:=drvW X)
      (VL:=drvL A.word X) (VR:=drvR A.word X) (σ:=T) ω w hW rfl
      (fun _ => rfl) (fun _ => rfl) hord hleft hright (show f z∈H\fwdHull W (T ω) from ⟨hzH,hfz⟩)
    have hfz' : f z∉fwdHull W' (T ω) := hHull ▸ hfz
    have hrew : a.reword A.word (T ω)=w.reword A.word (T ω) := by
      unfold Stage.reword
      simp only [a,w,actualStoppedStage,Drive.left,Drive.right,min_self]
    unfold canonicalLaunchDiscrepancy
    change (if f z∈fwdHull W' (T ω) then 0 else _) = _
    rw [if_neg hfz',if_pos hfz,hactive]
    unfold closedLaunchMean
    dsimp only []
    have hmap := Ito.fwdMap_congr_of_eqOn he (z:=f z)
    have hlog := Ito.logDerivFwd_congr_of_eqOn he (T ω).coe_nonneg le_rfl (z:=f z)
    change (a.reword A.word (T ω)).mean q (fwdMap W' (T ω) (f z))-
      chi q*((logDerivFwd W' (T ω) (f z)).im+A.arg z)-R (ψ (f z))+chi q*(α (f z)+A.arg z)=
      -(R (ψ (f z))-((w.reword A.word (T ω)).mean q (fwdMap W (T ω) (f z))-
        chi q*(logDerivFwd W (T ω) (f z)).im)-chi q*α (f z))
    rw [←hmap,←hlog,hrew]
    ring

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.canonical_record_discrepancy_read
