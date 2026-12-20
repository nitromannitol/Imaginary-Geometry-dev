import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1Nested

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N24_5 N29_2Seq

def hitPast (V : Window) : Set PlaneRay := Good ∩ {e | ∃ t,e.η t∉points V}

theorem measurableSet_hitPast (V : Window) : MeasurableSet (hitPast V) := by
  have he : hitPast V=⋃ n : ℕ,Good ∩ hits (points V)ᶜ (-n) n := by
    ext e
    simp only [hitPast,mem_inter_iff,mem_setOf_eq,mem_iUnion]
    change (e∈Good ∧ {t | e.η t∈(points V)ᶜ}.Nonempty) ↔ _
    rw [nonempty_iff]
    simp only [mem_iUnion]
    constructor
    · rintro ⟨hg,n,hn⟩;exact ⟨n,hg,hn⟩
    · rintro ⟨n,hg,hn⟩;exact ⟨hg,n,hn⟩
  rw [he]
  exact MeasurableSet.iUnion fun n=>measurableSet_good_hits V.isOpen.isClosed_compl _ _

theorem hitPast_absolute_iff {e : PlaneRay} {V : Window} {T s : ℝ}
    (hc : e∈planeCont) (hhit : e.η T∉points V) (hprev : ∀ u < T,e.η u∈points V) :
    e.absolute s∈hitPast V ↔ T ≤ s := by
  have hcl : Continuous (min s) := continuous_const.min continuous_id
  have hg : e.absolute s∈Good := ⟨hc.1.1.comp hcl,hc.1.2.comp hcl,hc.2.comp hcl⟩
  constructor
  · rintro ⟨_,u,hu⟩
    by_contra! hs
    exact hu (hprev _ (lt_of_le_of_lt (min_le_left _ _) hs))
  · intro hs
    exact ⟨hg,T,by simpa [PlaneRay.absolute,min_eq_right hs] using hhit⟩

/-- Reading a stopping time on a smaller stopped ray gives a stopping time
on the original ray. The first exit event is already determined by its
absolute history through the deterministic observation time. -/
theorem recordStop_comp_exit {P : Measure PlaneRay} {V O : Window}
    (hV : 0∈points V) (hVO : points V⊆points O)
    (hP : ∀ᵐ e∂P,e∈planeCont ∧ e.stoppedAt O ∧ Tendsto e.η atBot (𝓝 0))
    {τ : PlaneRay→ℝ} (hτ : RecordStop (P.map (fun e=>e.exitRay V)) PlaneRay.absolute τ)
    (hbound : ∀ᵐ e∂P.map (fun e=>e.exitRay V),τ e≤e.exitTime V) :
    RecordStop P PlaneRay.absolute (fun e=>τ (e.exitRay V)) := by
  have hR := aemeasurable_exitRay measurable_id (hP.mono fun _ h=>h.1) V
  refine ⟨hτ.1.comp_aemeasurable hR,?_⟩
  intro s
  obtain ⟨B,hB,hBE⟩ := hτ.2 s
  obtain ⟨C,hC,rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
  refine ⟨(fun e=>e.absolute s) ⁻¹' (C ∪ hitPast V),MeasurableSpace.measurableSet_comap.2
    ⟨_,hC.union (measurableSet_hitPast V),rfl⟩,?_⟩
  filter_upwards [hP,ae_of_ae_map hR hBE,ae_of_ae_map hR hbound] with e he hE hb
  obtain ⟨ht,hT,hstop⟩ := stoppedAt_restrict hV hVO he.2.1 he.1.1.2 he.2.2
  simp only [id_eq] at hb hE
  rw [hT] at hb
  have hhit : e.η (e.exitTime V)∉points V := by
    have hh := hstop.1
    change (e.exitRay V).η ((e.exitRay V).exitTime V)∉points V at hh
    rw [hT] at hh
    simpa [PlaneRay.exitRay,PlaneRay.absolute] using hh
  have hprev (u : ℝ) (hu : u<e.exitTime V) : e.η u∈points V := by
    have hh := hstop.2.1 u (by rwa [hT])
    simpa [PlaneRay.exitRay,PlaneRay.absolute,min_eq_right hu.le] using hh
  change τ (e.exitRay V) ≤ s ↔ e.absolute s∈C ∪ hitPast V
  rw [mem_union,hitPast_absolute_iff he.1 hhit hprev]
  by_cases h : e.exitTime V ≤ s
  · simp [h,hb.trans h]
  · have hh : (e.exitRay V).absolute s=e.absolute s := by
      simp only [PlaneRay.exitRay,absolute_absolute,min_eq_right (le_of_not_ge h)]
    simpa [h,hh] using hE

end IGBlueprint.Lib.N22_1
