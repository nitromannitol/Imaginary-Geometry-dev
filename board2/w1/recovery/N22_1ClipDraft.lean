import IGBlueprint.CompactExits
import IGBlueprint.Lib.N30_1PastGeometry
import IGBlueprint.Lib.N21_3Ray

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib

theorem absolute_absolute (e : PlaneRay) (s t : ℝ) :
    (e.absolute s).absolute t=e.absolute (min s t) := by
  cases e
  simp only [PlaneRay.absolute,Function.comp_def,min_assoc,min_left_comm,min_comm]

theorem trace_absolute (e : PlaneRay) (s t : ℝ) :
    (e.absolute s).trace t=e.trace (min s t) := by
  unfold PlaneRay.trace
  congr 1
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨min s u,mem_Iic.2 (le_min (min_le_left _ _) ((min_le_right _ _).trans (mem_Iic.1 hu))),rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u, mem_Iic.2 (le_min_iff.mp (mem_Iic.1 hu)).2, by simp [PlaneRay.absolute,min_eq_right (le_min_iff.mp (mem_Iic.1 hu)).1]⟩

theorem oldPoint_absolute {e : PlaneRay} {s t T x y : ℝ} (hst : s≤t) (ht : t≤T) :
    (e.absolute T).oldPoint s t x y ↔ e.oldPoint s t x y := by
  unfold PlaneRay.oldPoint
  have h (u : ℝ) (hu : u≤T) : (e.absolute T).U u=e.U u := by simp [PlaneRay.absolute,min_eq_right hu]
  simp only [h s (hst.trans ht),h t ht]
  apply exists_congr
  intro g
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact forall₂_congr fun u hu=>by rw [h u (hu.2.trans ht)]

theorem coherentTo_absolute {e : PlaneRay} {T S : ℝ} (he : e.coherentTo T) (hS : S≤T) :
    (e.absolute S).coherentTo S := by
  intro s t hst ht x y hxy
  have h := he s t hst (ht.trans hS) x y ((oldPoint_absolute hst.le ht).1 hxy)
  simpa [PlaneRay.cut,PlaneRay.absolute,min_eq_right (hst.le.trans ht),min_eq_right ht] using h

theorem passiveTo_absolute {e : PlaneRay} {T S : ℝ} (he : e.passiveTo T) (hS : S≤T) :
    (e.absolute S).passiveTo S := by
  refine ⟨coherentTo_absolute he.1 hS,?_⟩
  intro s t hst ht
  have h := he.2 s t hst (ht.trans hS)
  have hOld : ∀ x y,(e.absolute S).oldPoint s t x y ↔ e.oldPoint s t x y := fun _ _=>oldPoint_absolute hst.le ht
  simp only [hOld]
  simpa only [PlaneRay.cut,PlaneRay.absolute,Function.comp_apply,
    min_eq_right (hst.le.trans ht),min_eq_right ht] using h

theorem admissibleTo_absolute {e : PlaneRay} {T S : ℝ} (he : e.admissibleTo T) (hS : S≤T) :
    (e.absolute S).admissibleTo S :=
  ⟨N30_1PastGeometry.geometricTo_absolute he.1 hS,coherentTo_absolute he.2 hS⟩

theorem stoppedAt_restrict {e : PlaneRay} {V O : Window} (hV : 0∈points V)
    (hVO : points V⊆points O) (he : e.stoppedAt O)
    (hc : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0)) :
    e.exitTime V≤e.exitTime O ∧ (e.exitRay V).exitTime V=e.exitTime V ∧
    (e.exitRay V).stoppedAt V := by
  let K := {s | e.η s ∉ points V}
  have hn : K.Nonempty := ⟨e.exitTime O,fun h=>he.1 (hVO h)⟩
  have hb : BddBelow K := by
    obtain ⟨a,ha⟩ := eventually_atBot.1 (h0.eventually (V.isOpen.mem_nhds hV))
    exact ⟨a,fun s hs=>le_of_not_ge fun h=>hs (ha s h)⟩
  have hclosed : IsClosed K := V.isOpen.isClosed_compl.preimage hc
  have hhit : e.η (e.exitTime V) ∉ points V := hclosed.csInf_mem hn hb
  have hprev (s : ℝ) (hs : s<e.exitTime V) : e.η s∈points V := by
    by_contra hh
    exact hs.not_ge (csInf_le hb hh)
  refine ⟨csInf_le hb (fun h=>he.1 (hVO h)),?_⟩
  have hK : {s | (e.exitRay V).η s ∉ points V}=Ici (e.exitTime V) := by
    ext s
    change (e.η (min (e.exitTime V) s) ∉ points V) ↔ e.exitTime V ≤ s
    by_cases hs : e.exitTime V ≤ s
    · simp [min_eq_left hs,hhit,hs]
    · simp [min_eq_right (le_of_not_ge hs),hprev s (lt_of_not_ge hs),hs]
  have htime : (e.exitRay V).exitTime V=e.exitTime V := by
    unfold PlaneRay.exitTime
    rw [hK,csInf_Ici]
    rfl
  refine ⟨htime,?_⟩
  change (e.exitRay V).η ((e.exitRay V).exitTime V) ∉ points V ∧ _
  rw [htime]
  refine ⟨by simpa [PlaneRay.exitRay,PlaneRay.absolute] using hhit,?_ ,?_⟩
  · intro s hs
    simpa [PlaneRay.exitRay,PlaneRay.absolute,min_eq_right hs.le] using hprev s hs
  · change (e.exitRay V).absolute ((e.exitRay V).exitTime V)=e.exitRay V
    rw [htime]
    simp only [PlaneRay.exitRay,absolute_absolute,min_self]

end IGBlueprint.Lib.N22_1
