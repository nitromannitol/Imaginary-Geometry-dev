import IGBlueprint.Lib.N21_2PhysicalStoppedGaussian
import IGBlueprint.Lib.N21_2BanksAll

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair N21_3 LQGMetric

/-- A normalized stopped absolute field mean represents the physical bank
profile with the single integer turn fixed by the target ray angle. -/
theorem normalized_mean_represents (p : Seed) (hp : p.good) {e : PlaneRay} (he : e.generated)
    (s : ℝ) (t : ℝ≥0) (hv : (e.inward s).valid)
    {M : ℝ≥0→DiskField}
    (hM : (e.inward s).sealedMeans (e.initial p.ρ s) p.q p.b p.C M)
    (hW : ∀ φ : DiskTest,Continuous (fun t=>M t φ))
    {V : Window} (hV : points V⊆e.exterior (s+1))
    (k : ℤ) (hk : e.U (s+t)-fracTurn (e.U (s+t))=2*π*(k:ℝ)) :
    Represents (shift (pullAdd V (e.jCoord s) (e.chartTerm p s) (M t))
      (normalHeight p ((e.inward s).W t))) (e.outside (s+t))
      (fun z=>e.mean p (s+t) z+(-k:ℤ)*p.r) := by
  have hL : (t:ℝ≥0∞)<(e.inward s).life := ENNReal.coe_lt_top
  obtain ⟨g,hg,hRep⟩ := (hM t hL).2.1
  obtain ⟨j,hj,hBank⟩ := plane_bank_local_turn p hp he s t hv hM hW hg hRep
  let c := normalHeight p ((e.inward s).W t)
  have hc : c=((j:ℝ)-(k:ℝ))*p.r := by
    unfold c
    rw [normalHeight_plane,hk,hj]
    have hπ : (2*π:ℝ)≠0 := by positivity
    field_simp
    ring
  intro φ hφ
  let O : Window := ⟨points V∩e.outside (s+t),V.isOpen.inter (isClosed_trace e (s+t) (he (s+t)).1 (he (s+t)).2.2.1).isOpen_compl⟩
  have hOV : O≤V := inter_subset_left
  let ψ : Test O := ⟨φ,φ.contDiff,φ.hasCompactSupport,fun z hz=>⟨φ.tsupport_subset hz,hφ hz⟩⟩
  have hψ : asTest V ψ=φ := by ext z;rw [asTest_apply_of_le hOV];rfl
  have hV' : points V⊆e.exterior s := hV.trans (plane_exterior_antitone e (by linarith))
  have hO : points O⊆e.exterior s := (show points O⊆points V from hOV).trans hV'
  have hRestr := physicalAt_restrict (p:=p) hOV he hV' (x:=(e,M t))
  change restrictField O (pullAdd V (e.jCoord s) (e.chartTerm p s) (M t))=
    pullAdd O (e.jCoord s) (e.chartTerm p s) (M t) at hRestr
  have hval := congrArg (fun h : Fld O=>h ψ) hRestr
  rw [N2_3R.restrictField_apply hOV,hψ] at hval
  have hD := ((he s).2.2.2 s le_rfl).2.1.1
  have hmap : MapsTo (e.jCoord s) (points O) (points dWin) := by
    intro z hz;rw [points_diskWin];exact (jCoord_mem hD (hO hz)).1
  have hi : InjOn (e.jCoord s) (points O) := fun z hz w hw h=>by rw [← chart_jCoord hD (hO hz),← chart_jCoord hD (hO hw),h]
  have hb := (chartTerm_continuousOn p he s).mono hO
  obtain ⟨P,hPs,hRule,hInt,hJac⟩ := N4_6FieldCompose.pullAdd_rule (U:=dWin) ((differentiableOn_jCoord hD).mono hO) hi hmap hb
  have hS : tsupport (P ψ)⊆(e.inward s).residual t := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := hPs ψ hw
    exact (exterior_outside_iff_residual he s t (hO hz)).1 hz.2
  rw [shift_apply_window,hval,hRule,hRep _ hS,hInt]
  have hI₁ : Integrable (fun z=>g (e.jCoord s z)*ψ z) := N4_6FieldCompose.integrable_mul_test
    (hg.continuousOn.comp ((differentiableOn_jCoord hD).mono hO).continuousOn
      (fun z hz=>(exterior_outside_iff_residual he s t (hO hz)).1 hz.2)) ψ
  have hI₂ := N4_6FieldCompose.integrable_mul_test hb ψ
  have hI₃ : Integrable (ψ : ℂ→ℝ) volume := ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  unfold mass
  change (∫ z,g (e.jCoord s z)*ψ z)+(∫ z,e.chartTerm p s z*ψ z)+c*(∫ z,ψ z)=_
  rw [← integral_add hI₁ hI₂,← integral_const_mul]
  have hI : Integrable (fun z=>g (e.jCoord s z)*ψ z+e.chartTerm p s z*ψ z) := hI₁.add hI₂
  rw [← integral_add hI (hI₃.const_mul _)]
  apply integral_congr_ae
  refine ae_of_all _ fun z=>?_
  by_cases hz : z∈points O
  · have h := (hBank (hV hz.1) hz.2).1
    change g (e.jCoord s z)*φ z+e.chartTerm p s z*φ z+c*φ z=(e.mean p (s+t) z+(-k:ℤ)*p.r)*φ z
    rw [h,hc]
    push_cast
    ring
  · have hzero : φ z=0 := image_eq_zero_of_notMem_tsupport (fun h=>hz (ψ.tsupport_subset h))
    simp [show ψ z=φ z from rfl,hzero]

end IGBlueprint.Lib.N21_2
