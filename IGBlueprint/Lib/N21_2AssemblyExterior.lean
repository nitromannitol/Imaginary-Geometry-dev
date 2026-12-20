import IGBlueprint.Lib.N21_2SequenceExterior
import IGBlueprint.Lib.N21_2EntranceAssembly

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib LQGMetric

def physicalExterior (e : PlaneRay) (s : ℝ) : Window := win (e.exterior s)

theorem points_physicalExterior {e : PlaneRay} (he : e.generated) (s : ℝ) :
    points (physicalExterior e s)=e.exterior s := by
  have hf := ((he s).2.2.2 s le_rfl).2.1.1
  have ho : IsOpen (e.exterior s) := hf.1.1.2.1.1.preimage OnePoint.continuous_coe
  exact ho.interior_eq

theorem exterior_entrance_zero_le {e : PlaneRay} (he : e.generated) (n : ℕ) :
    entranceWindow 0 ≤ physicalExterior e (-(n:ℝ)) := by
  change points (entranceWindow 0)⊆points (physicalExterior e (-(n:ℝ)))
  rw [points_physicalExterior he]
  exact (show points (entranceWindow 0)⊆points (entranceWindow n) from entranceWindow_mono (Nat.zero_le n)).trans (entranceWindow_subset_exterior he n)

theorem compact_subset_entrance {K : Set ℂ} (hK : IsCompact K) (h0 : (0:ℂ)∉K) :
    ∃ m,K⊆points (entranceWindow m) := by
  apply hK.elim_directed_cover (fun m=>points (entranceWindow m)) (fun m=>(entranceWindow m).isOpen) _ 
    (fun i j=>⟨max i j,entranceWindow_mono (le_max_left _ _),entranceWindow_mono (le_max_right _ _)⟩)
  rw [entranceWindow_union]
  exact fun z hz h=>h0 ((mem_singleton_iff.1 h) ▸ hz)

/-- The assembled plane field agrees, modulo one common height period,
with every absolute disk field on its entire physical exterior. -/
theorem assembly_exterior_eq (p : Seed) (hp : p.good) (x : EntranceSequence) (g : PlaneField)
    (hgen : ∀ n,(sequenceCut n x).1.generated)
    (hT : ∀ n,(x (n+1)).1=(x n).1 ∧
        (x n).2=shift (((sequenceCut n x).1.inward (-((n+1:ℕ):ℝ))).rechart p.a p.σ p.b 1 (x (n+1)).2)
          (normalHeight p (((sequenceCut n x).1.inward (-((n+1:ℕ):ℝ))).W 1)))
    (hF : ∀ n,restrictField (entranceWindow n) g=sequenceField p n x) (n : ℕ) :
    let e := (sequenceCut n x).1
    let V := physicalExterior e (-(n:ℝ))
    reduceField p.r (restrictField V g)=reduceField p.r (physicalAt p (-(n:ℝ)) V (sequenceCut n x)) := by
  intro e V
  have hV : points V=e.exterior (-(n:ℝ)) := points_physicalExterior (hgen n) _
  have h0V : entranceWindow 0 ≤ V := exterior_entrance_zero_le (hgen n) n
  let φ := asTest V entranceAnchor
  have hφ : mass φ=1 := by rw [mass_asTest h0V,mass_entranceAnchor]
  apply reduce_eq_iff_window.mpr
  have hEq : anchorField p.r φ (restrictField V g)=anchorField p.r φ (physicalAt p (-(n:ℝ)) V (sequenceCut n x)) := by
    apply DFunLike.ext
    intro ψ
    have h0 : (0:ℂ)∉tsupport ψ := by
      intro hz
      have this : (0:ℂ)∈points V := ψ.tsupport_subset hz
      rw [hV] at this
      exact N74_1Ray.pt_zero_notMem_unboundedComp (mem_insert 0 _) this
    obtain ⟨j,hj⟩ := compact_subset_entrance ψ.hasCompactSupport h0
    let m := max j n
    have hnm : n ≤ m := le_max_right _ _
    have hψ : tsupport ψ⊆points (entranceWindow m) := hj.trans (entranceWindow_mono (le_max_left _ _))
    let W := V ⊓ entranceWindow m
    have hWV : W≤V := inf_le_left
    have hWm : W≤entranceWindow m := inf_le_right
    have h0W : entranceWindow 0≤W := le_inf h0V (entranceWindow_mono (Nat.zero_le m))
    let χ := asTest W entranceAnchor
    have hχ : mass χ=1 := by rw [mass_asTest h0W,mass_entranceAnchor]
    have hχV : asTest V χ=φ := by
      ext z
      rw [asTest_apply_of_le hWV,asTest_apply_of_le h0W,asTest_apply_of_le h0V]
    have hχm : asTest (entranceWindow m) χ=entranceAnchorAt m := by
      ext z
      rw [asTest_apply_of_le hWm,asTest_apply_of_le h0W,entranceAnchorAt,asTest_apply_of_le (entranceWindow_mono (Nat.zero_le m))]
    let ψW : Test W := ⟨ψ,ψ.contDiff,ψ.hasCompactSupport,fun z hz=>⟨ψ.tsupport_subset hz,hψ hz⟩⟩
    have hψV : asTest V ψW=ψ := by
      ext z
      rw [asTest_apply_of_le hWV]
      rfl
    have hW : points W⊆e.exterior (-(n:ℝ)) := (show points W⊆points V from hWV).trans (le_of_eq hV)
    have hW' : points W⊆(sequenceCut m x).1.exterior (-(m:ℝ)) := (show points W⊆points (entranceWindow m) from hWm).trans (entranceWindow_subset_exterior (hgen m) m)
    have hE := sequence_cut_anchor_eq p hp x hgen hT hχ n m hnm hW
    have hG : restrictField W g=anchorField p.r χ (physicalAt p (-(m:ℝ)) W (sequenceCut m x)) := by
      rw [← restrictField_trans hWm le_top,hF m,sequenceField,← hχm,anchorField_restrict hWm,
        physicalAt_restrict hWm (hgen m) (entranceWindow_subset_exterior (hgen m) m)]
    have hR : restrictField W (anchorField p.r φ (restrictField V g))=
        restrictField W (anchorField p.r φ (physicalAt p (-(n:ℝ)) V (sequenceCut n x))) := by
      have hA : anchorField p.r χ (restrictField W g)=restrictField W g := by
        rw [hG]
        apply anchorField_unique (seed_r_pos hp) hχ
        · exact (fieldCongr_equivalence_window p.r).symm ⟨_,rfl⟩
        · exact anchorField_mem (seed_r_pos hp) hχ _
        · exact anchorField_mem (seed_r_pos hp) hχ _
      rw [← hχV,anchorField_restrict hWV,anchorField_restrict hWV,restrictField_trans hWV le_top,hA,hG,hE,
        physicalAt_restrict hWV (hgen n) (le_of_eq hV)]
    have h := congrArg (fun k : Fld W=>k ψW) hR
    rw [N2_3R.restrictField_apply hWV,N2_3R.restrictField_apply hWV,hψV] at h
    exact h
  apply (fieldCongr_equivalence_window p.r).trans (show fieldCongr p.r (restrictField V g) (anchorField p.r φ (restrictField V g)) from ⟨_,rfl⟩)
  rw [hEq]
  exact (fieldCongr_equivalence_window p.r).symm ⟨_,rfl⟩

end IGBlueprint.Lib.N21_2
