import IGBlueprint.Lib.N42_4FinFlw
import IGBlueprint.Lib.N42_1FinInit

/-!
# Node 40.4: the own states are measurable

`Alv k ps m`: the fields for which the switched path is not finished after `m` pieces. `alv_null`: this event is measurable. On it the
chart, the past, the record and the next strand are measurable (`sta_aem`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (MO aem_turn aem_strand aem_life)
open IGBlueprint.Lib.N42_4Fin

variable {k : ℝ} {ps : ℕ → Switch}

/-- The path is not finished after `m` pieces. -/
def Alv (k : ℝ) (ps : ℕ → Switch) (m : ℕ) : Set HField := {g | (sta k ps g m).done = false}

/-- The walk of the first pieces. -/
def wlk (k : ℝ) (ps : ℕ → Switch) (N n : ℕ) (g : HField) : Outward := Outward.atStage k (gapHeights k) (plan (seg ps (N + 1))) g n

theorem wlk_mo (hk : flowing k) (hp : ∀ i, OwnTest.valid (ps i).2 ∧ (ps i).1 ∈ strictAngles) (N n : ℕ) :
    MO (wlk k ps N n) (gapHeights k).law := by
  have hpl : ∀ i ∈ seg ps (N + 1), OwnTest.valid i.2 ∧ i.1 ∈ strictAngles := fun i hi => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi; exact hp j
  have hv := (low_strict (l := seg ps (N + 1)) (by rw [seg_succ]; simp) hpl).1
  have hper : (gapHeights k).permits k (plan (seg ps (N + 1))) := gap_permits hk fun i hi => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact (hpl j hj).2
  obtain ⟨C, _, _, d, Φ, γ, h⟩ := N42_1Fin.inv_all hk (heights_valid _) hv hper n
  exact h.mo

theorem wlk_eq {N m : ℕ} (hm : m ≤ N) {g : HField} (hg : g ∈ Alv k ps m) :
    (wlk k ps N m g).state = sta k ps g m ∧ rcd (wlk k ps N m g).log = (sta k ps g m).record := by
  have ht : (seg ps (N + 1)).take m = seg ps m := seg_take ps (by omega)
  obtain ⟨s1, s2, -, -⟩ := sw_run (k := k) (b := gapHeights k) (seg ps (N + 1)) g m (by rw [seg_len]; omega) (by rw [ht]; exact hg)
  rw [ht] at s1 s2
  exact ⟨s1, s2⟩

/-- The measurable parts of the state on an event where the path is not finished. -/
structure Sm (k : ℝ) (ps : ℕ → Switch) (m : ℕ) (Q : Measure HField) : Prop where
  past : AEMeasurable (fun g => (sta k ps g m).past) Q
  chart : ∀ z ∈ closure half, AEMeasurable (fun g => (sta k ps g m).chart z) Q
  record : AEMeasurable (fun g => (sta k ps g m).record) Q
  turn : ∀ θ, AEMeasurable (fun g => (sta k ps g m).turn k θ) Q
  strand : ∀ θ, AEMeasurable (fun g => (sta k ps g m).strand k θ) Q

theorem sm_of (hk : flowing k) (hp : ∀ i, OwnTest.valid (ps i).2 ∧ (ps i).1 ∈ strictAngles) (m : ℕ)
    (hA : NullMeasurableSet (Alv k ps m) (gapHeights k).law) : Sm k ps m ((gapHeights k).law.restrict (Alv k ps m)) := by
  have h := (wlk_mo hk hp m m).mono (Measure.restrict_le_self (s := Alv k ps m)).absolutelyContinuous
  have he : ∀ᵐ g ∂(gapHeights k).law.restrict (Alv k ps m), g ∈ Alv k ps m := ae_restrict_mem₀ hA
  have hs : ∀ᵐ g ∂(gapHeights k).law.restrict (Alv k ps m), (wlk k ps m m g).state = sta k ps g m := he.mono fun g hg => (wlk_eq le_rfl hg).1
  have hd : ∀ᵐ g ∂(gapHeights k).law.restrict (Alv k ps m), (wlk k ps m m g).state.done = false := by
    filter_upwards [he, hs] with g h1 h2
    rw [h2]; exact h1
  refine ⟨h.past.congr (hs.mono fun g e => congrArg (fun c : SwitchState => c.past) e),
    fun z hz => (h.chart z hz).congr (hs.mono fun g e => congrArg (fun c : SwitchState => c.chart z) e), ?_,
    fun θ => ?_, fun θ => ?_⟩
  · exact (measurable_rcd.comp_aemeasurable h.log).congr (he.mono fun g hg => (wlk_eq le_rfl hg).2)
  · exact (aem_turn (k := k) h (tn (hold θ))).congr (hs.mono fun g e => congrArg (fun c : SwitchState => c.turn k θ) e)
  · exact (aem_strand (k := k) h hd (tn (hold θ))).congr (hs.mono fun g e => congrArg (fun c : SwitchState => c.strand k θ) e)

/-- The next piece runs. -/
def Rns (k : ℝ) (ps : ℕ → Switch) (m : ℕ) : Set HField := {g | (sta k ps g m).runs k (ps m).1}

theorem rns_null {m : ℕ} {Q : Measure HField} (hA : NullMeasurableSet (Alv k ps m) Q) (h : Sm k ps m (Q.restrict (Alv k ps m))) :
    NullMeasurableSet (Rns k ps m) Q := by
  have h1 : NullMeasurableSet {g | ((sta k ps g m).turn k (ps m).1).ready} (Q.restrict (Alv k ps m)) :=
    (h.turn _).nullMeasurableSet_preimage (N42_1Fin.measurableSet_ready measurable_id)
  have e : Rns k ps m = {g | ((sta k ps g m).turn k (ps m).1).ready} ∩ Alv k ps m := by
    ext g; exact and_comm
  rw [e]; exact (nullMeasurableSet_restrict hA).1 h1

theorem alv_null (hk : flowing k) (hp : ∀ i, OwnTest.valid (ps i).2 ∧ (ps i).1 ∈ strictAngles) (m : ℕ) :
    NullMeasurableSet (Alv k ps m) (gapHeights k).law := by
  induction m with
  | zero =>
    have e : Alv k ps 0 = univ := eq_univ_of_forall fun _ => rfl
    rw [e]; exact MeasurableSet.univ.nullMeasurableSet
  | succ m ih =>
    have h := sm_of hk hp m ih
    have h1 := rns_null ih h
    have h2 : NullMeasurableSet {g | cta k (sta k ps g m) (ps m) < ((sta k ps g m).strand k (ps m).1).life}
        ((gapHeights k).law.restrict (Alv k ps m)) :=
      nullMeasurableSet_lt ((hp m).1.1.comp_aemeasurable (h.record.prodMk (h.strand _))) (aem_life (h.strand _))
    have e : Alv k ps (m + 1) = Rns k ps m ∩ ({g | cta k (sta k ps g m) (ps m) < ((sta k ps g m).strand k (ps m).1).life} ∩ Alv k ps m) := by
      ext g
      show (sta k ps g (m + 1)).done = false ↔ _
      rw [sta_succ]
      constructor
      · intro h3
        obtain ⟨h4, h5⟩ := step_live h3
        exact ⟨h4, h5, h4.1⟩
      · rintro ⟨h4, h5, -⟩
        rw [step_eq h4 h5]; rfl
    rw [e]; exact h1.inter ((nullMeasurableSet_restrict ih).1 h2)

/-- **The state is measurable where the path is not finished.** -/
theorem sta_aem (hk : flowing k) (hp : ∀ i, OwnTest.valid (ps i).2 ∧ (ps i).1 ∈ strictAngles) (m : ℕ) :
    Sm k ps m ((gapHeights k).law.restrict (Alv k ps m)) := sm_of hk hp m (alv_null hk hp m)

end IGBlueprint.Lib.N40_4Fin
