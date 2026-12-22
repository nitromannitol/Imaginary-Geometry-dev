import IGBlueprint.Lib.N25_6TailArc
import IGBlueprint.Lib.N22_1AbsoluteRead
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N22_1

/-- All end clocks have measurable versions on the raw maximal ray
space. They agree simultaneously with the actual clocks on continuous
records. -/
def tailEndVersion (U : Window) (γ : Ray) (n : ℕ) :=
  (planeContinuous (γ n)).exitTime (exhauster U n)

theorem measurable_tailEndVersion (U : Window) (n : ℕ) :
    Measurable (fun γ=>tailEndVersion U γ n) :=
  (measurable_exitTime_version _).comp (measurable_pi_apply n)

theorem tailEndVersion_eq {U : Window} {γ : Ray} (hc : ∀ n,γ n∈planeCont) :
    tailEndVersion U γ=Ray.endTime U γ := by
  funext n
  simp [tailEndVersion,Ray.endTime,planeContinuous,hc n]

/-- A bounded increasing real clock sequence is detected by countably
many integer bounds. Its terminal finite clock is read as the ordinary
limit of its compact exit times. -/
theorem measurableSet_boundedClock {Ω : Type} [MeasurableSpace Ω]
    {E : Ω→ℕ→ℝ} (hE : ∀ n,Measurable (fun ω=>E ω n)) :
    MeasurableSet {ω | BddAbove (range (E ω))} := by
  have he : {ω | BddAbove (range (E ω))}=
      ⋃ j : ℕ, ⋂ n : ℕ,{ω | E ω n≤(j:ℝ)} := by
    ext ω
    simp only [mem_setOf_eq,mem_iUnion,mem_iInter]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨j,hj⟩:=exists_nat_ge a
      exact ⟨j,fun n=>(ha (mem_range_self n)).trans hj⟩
    · rintro ⟨j,hj⟩
      exact ⟨j,by rintro _ ⟨n,rfl⟩;exact hj n⟩
  rw [he]
  exact MeasurableSet.iUnion fun j=>MeasurableSet.iInter fun n=>measurableSet_le (hE n) measurable_const

def tailClockVersion (E : ℕ→ℝ) (s u : ℝ) :=
  if BddAbove (range E) then s+(limUnder atTop E-s)*u else s+u/(1-u)

theorem measurable_tailClockVersion {Ω : Type} [MeasurableSpace Ω]
    {E : Ω→ℕ→ℝ} (hE : ∀ n,Measurable (fun ω=>E ω n)) (s u : ℝ) :
    Measurable (fun ω=>tailClockVersion (E ω) s u) := by
  have hlim : Measurable (fun ω=>limUnder atTop (E ω)) :=
    (StronglyMeasurable.limUnder fun n=>(hE n).stronglyMeasurable).measurable
  unfold tailClockVersion
  exact Measurable.ite (measurableSet_boundedClock hE)
    (measurable_const.add ((hlim.sub_const s).mul_const u)) measurable_const

theorem tailClockVersion_eq {E : ℕ→ℝ} (hE : Monotone E) (s u : ℝ) :
    tailClockVersion E s u=tailClock E s u := by
  unfold tailClockVersion tailClock
  split_ifs with hb
  · rw [(tendsto_atTop_ciSup hE hb).limUnder_eq,iSup]
  · rfl

/-- A measurable least index for any real clock, with a fallback index
when the clock is outside the live interval. -/
def tailIndexVersion (E : ℕ→ℝ) (t : ℝ) :=
  Nat.find (show ∃ n,t≤E n ∨ ¬∃ j,t≤E j from by
    by_cases h : ∃ j,t≤E j
    · obtain ⟨n,hn⟩:=h;exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr h⟩)

theorem measurable_tailIndexVersion {Ω : Type} [MeasurableSpace Ω]
    {E : Ω→ℕ→ℝ} (hE : ∀ n,Measurable (fun ω=>E ω n)) {t : Ω→ℝ}
    (ht : Measurable t) : Measurable (fun ω=>tailIndexVersion (E ω) (t ω)) := by
  apply measurable_find
  intro n
  have hS : MeasurableSet {ω | ∃ j,t ω≤E ω j} := by
    simp only [setOf_exists]
    exact MeasurableSet.iUnion fun j=>measurableSet_le ht (hE j)
  exact (measurableSet_le ht (hE n)).union hS.compl

theorem tailIndexVersion_eq {E : ℕ→ℝ} {t : ℝ} (h : ∃ n,t≤E n) :
    tailIndexVersion E t=sInf {n | t≤E n} := by
  apply le_antisymm
  · apply le_csInf ⟨h.choose,h.choose_spec⟩
    intro n hn
    exact Nat.find_min' _ (Or.inl (show t≤E n from hn))
  · apply Nat.sInf_le
    rcases Nat.find_spec (show ∃ n,t≤E n ∨ ¬∃ j,t≤E j from by exact ⟨h.choose,Or.inl h.choose_spec⟩) with hn|hn
    · exact hn
    · exact (hn h).elim

/-- Measurable physical cursor at a measurable clock on every valid
continuous compact-record sequence. -/
def tailPointVersion (U : Window) (z : ℂ) (γ : Ray) (t : ℝ) :=
  (planeContinuous (γ (tailIndexVersion (tailEndVersion (around U z) γ) t))).η t+z

theorem measurable_tailPointVersion (U : Window) (z : ℂ) {t : Ray→ℝ}
    (ht : Measurable t) : Measurable (fun γ=>tailPointVersion U z γ (t γ)) := by
  let N (γ:Ray):=tailIndexVersion (tailEndVersion (around U z) γ) (t γ)
  have hN := measurable_tailIndexVersion (measurable_tailEndVersion (around U z)) ht
  have hR : Measurable (fun γ:Ray=>γ (N γ)) := by
    exact (show Measurable (fun p : ℕ × Ray=>p.2 p.1) from
      measurable_from_prod_countable_right (fun n=>measurable_pi_apply n)).comp
      (hN.prodMk measurable_id)
  exact ((measurable_planeEval (measurable_planeContinuous.comp hR) (fun _=>planeContinuous_cont _) ht).2.2).add_const z

theorem tailPointVersion_eq {U : Window} {z : ℂ} {γ : Ray} {t : ℝ}
    (hc : ∀ n,γ n∈planeCont) (hl : Ray.live (around U z) γ t) :
    tailPointVersion U z γ t=Ray.atPoint U z γ t := by
  unfold tailPointVersion Ray.atPoint Ray.atClock
  rw [tailEndVersion_eq hc,tailIndexVersion_eq hl]
  simp [planeContinuous,hc,PlaneRay.absolute]

/-- The fixed rational cut's entire absolute marked record and the
unit-time tail both have Borel versions. -/
def tailRecordVersion (U : Window) (s : ℝ) (γ : Ray) : PlaneRay :=
  (planeContinuous (γ (tailIndexVersion (tailEndVersion U γ) s))).absolute s

theorem measurable_tailRecordVersion (U : Window) (s : ℝ) :
    Measurable (tailRecordVersion U s) := by
  let N (γ:Ray):=tailIndexVersion (tailEndVersion U γ) s
  have hN := measurable_tailIndexVersion (measurable_tailEndVersion U) (measurable_const (a:=s))
  have hR : Measurable (fun γ:Ray=>γ (N γ)) :=
    (show Measurable (fun p : ℕ × Ray=>p.2 p.1) from
      measurable_from_prod_countable_right (fun n=>measurable_pi_apply n)).comp
      (hN.prodMk measurable_id)
  exact measurable_absolute_cont (measurable_planeContinuous.comp hR)
    (fun _=>planeContinuous_cont _) measurable_const

theorem tailRecordVersion_eq {U : Window} {γ : Ray} {s : ℝ}
    (hc : ∀ n,γ n∈planeCont) (hl : Ray.live U γ s) :
    tailRecordVersion U s γ=Ray.atClock U γ s := by
  unfold tailRecordVersion Ray.atClock
  rw [tailEndVersion_eq hc,tailIndexVersion_eq hl]
  simp [planeContinuous,hc]

def physicalTailVersion (U : Window) (z x : ℂ) (s : ℝ) (γ : Ray) (u : ℝ) :=
  if u<1 then tailPointVersion U z γ (tailClockVersion (tailEndVersion (around U z) γ) s u) else x

theorem measurable_physicalTailVersion (U : Window) (z x : ℂ) (s u : ℝ) :
    Measurable (fun γ=>physicalTailVersion U z x s γ u) := by
  by_cases hu : u<1
  · simpa [physicalTailVersion,hu] using measurable_tailPointVersion U z
      (measurable_tailClockVersion (measurable_tailEndVersion (around U z)) s u)
  · simpa [physicalTailVersion,hu] using (measurable_const : Measurable (fun _ : Ray=>x))

theorem physicalTailVersion_eq {U : Window} {z x : ℂ} {s : ℝ} {γ : Ray}
    (hc : ∀ n,γ n∈planeCont) (hE : StrictMono (Ray.endTime (around U z) γ))
    (hs : Ray.live (around U z) γ s) {u : ℝ} (hu : u∈Ico 0 1) :
    physicalTailVersion U z x s γ u=
      Ray.atPoint U z γ (tailClock (Ray.endTime (around U z) γ) s u) := by
  unfold physicalTailVersion
  rw [if_pos hu.2,tailEndVersion_eq hc,tailClockVersion_eq hE.monotone]
  have hl : tailClock (Ray.endTime (around U z) γ) s u∈
      {t | s≤t ∧ Ray.live (around U z) γ t} := by
    show tailClock (Ray.endTime (around U z) γ) s u∈{t | s≤t ∧ ∃ n,t≤Ray.endTime (around U z) γ n}
    rw [←show tailClock (Ray.endTime (around U z) γ) s '' Ico 0 1=
      {t | s≤t ∧ ∃ n,t≤Ray.endTime (around U z) γ n} from (tailClock_spec hE hs).2.2.2]
    exact mem_image_of_mem _ hu
  exact tailPointVersion_eq hc hl.2

end IGBlueprint.Lib.N25_6
