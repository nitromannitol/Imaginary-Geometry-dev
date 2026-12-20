import IGBlueprint.Lib.N15_4BufferedPrefix
import IGBlueprint.Lib.N5_2SegmentTransfer
import IGBlueprint.Lib.N5_4

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N15_4
open IGBlueprint N5_2

/-- A positive confined landing of the conditional local graph transfers to
an actual bounded ambient prefix. Each strictly prior point is supplied
by a matched finite physical record, and the boundary endpoint follows
from closedness and the simplicity of the actual ambient curve. -/
theorem local_landing_transfer {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
    {μ : Measure Curve} {C L : Ω→Curve} (hL : HasLawOn Q L μ)
    {J : Set ℝ} {T U : Region} {direct : Prop} (hpos : Positive μ {c | ConfinedLanding c J T U direct})
    {F : SphereMap} (hF : ContinuousOn F (closure half)) {w : Word} (hw : w.ready)
    {V K : Set Sph} (hK : F '' (realPt '' J)⊆K)
    (hpre : ∀ᵐ ω ∂Q,(C ω).Simple ∧ (C ω).start=pt 0 ∧ (C ω).trace⊆closure half ∧
      (L ω).start=pt 0 ∧ (L ω).trace⊆closure half ∧ F (L ω).start=(C ω).start ∧
      ∀ t∈Ioc (0:ℝ) 1,(L ω).run t∈realPt '' J → (L ω).run '' Icc 0 t⊆T →
        (∀ a∈Ioo 0 t,(L ω).run a∉half → (L ω).run a∈U) →
        (direct → (L ω).run '' Ioo 0 t⊆half) →
        (∀ r∈Icc 0 t,F ((L ω).run r)∈V) ∧
        ∀ r∈Ico 0 t,∃ N : Nest, N.valid ∧ ∃ A : Launch,A.valid N ∧
          (⟨w,id,fun _=>0⟩ : Launch).segment N (C ω)=A.segment N (L ω) ∧
          (∀ z∈closure (onSphere N.outer.inside),F (A.embed z)=z) ∧
          ∀ u∈Icc 0 r,F ((L ω).run u)∉N.inner.edge.trace) :
    0<Q {ω | ∃ t∈unitInterval,(C ω).run t∈K ∧ (C ω).run '' Icc 0 t⊆V} := by
  obtain ⟨E,hEm,hE,hEpos⟩ := hpos
  have hEpos' : 0<Q (L ⁻¹' E) := by rw [←Measure.map_apply_of_aemeasurable hL.1 hEm,hL.2]; exact hEpos
  let A := {ω | ∃ t∈unitInterval,(C ω).run t∈K ∧ (C ω).run '' Icc 0 t⊆V}
  have hAE : ∀ᵐ ω ∂Q, ω∈L ⁻¹' E → ω∈A := by
    filter_upwards [hpre] with ω hω hωE
    obtain ⟨hC,hC0,hCH,hL0,hLH,hstart,h⟩ := hω
    obtain ⟨t,ht,htJ,htT,htU,htdirect⟩ := hE hωE
    obtain ⟨hV,hrec⟩ := h t ht htJ htT htU htdirect
    have hpoints (r : ℝ) (hr : r∈Ico 0 t) : F ((L ω).run r)∈(C ω).trace := by
      obtain ⟨N,hN,B,hB,hrecord,hinv,hbefore⟩ := hrec r hr
      exact physical_point_of_common_record (q:=0) hN hw hB hC0 hCH hL0 hLH hrecord hinv
        ⟨hr.1,hr.2.le.trans ht.2⟩ hbefore
    obtain ⟨s,hs,hse,hsub⟩ := bounded_prefix_of_records hC hF hLH hstart ht hpoints hV
    exact ⟨s,hs,by rw [hse]; exact hK (mem_image_of_mem F htJ),hsub⟩
  by_contra! hn
  have hnull : Q A=0 := le_antisymm hn bot_le
  have hEzero : ∀ᵐ ω ∂Q,ω∉L ⁻¹' E := by
    filter_upwards [hAE,measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω hnot hωE
    exact hnot (hω hωE)
  exact hEpos'.ne' (measure_eq_zero_iff_ae_notMem.2 hEzero)

end IGBlueprint.Lib.N15_4
