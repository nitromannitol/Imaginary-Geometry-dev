import IGBlueprint.Lib.N11_4ScwDef
import IGBlueprint.Lib.N11_4Exterior

/-! # Node 11.4, the middle of a walk: the gate in the chart of a chord is unique -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Scw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

theorem rect_sub_long : rect ⊆ long := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩
theorem withRails_sub_long : withRails ⊆ long := fun _ h => ⟨h.1.le, h.2⟩
theorem rCenter_rect : rCenter ∈ rect := by
  constructor
  · simp [rCenter]
  · constructor <;> norm_num [rCenter]

/-- The rails lie in the closure of the open gate. -/
theorem withRails_closure : withRails ⊆ closure rect := by
  intro z hz
  have h : ∀ t : ℝ, t ∈ Ioo (0 : ℝ) 1 → (⟨z.re, z.im + t * (1/2 - z.im)⟩ : ℂ) ∈ rect := fun t ht => by
    refine ⟨hz.1, ?_, ?_⟩
    · show 0 < z.im + t * (1/2 - z.im)
      nlinarith [hz.2.1, hz.2.2, ht.1, ht.2]
    · show z.im + t * (1/2 - z.im) < 1
      nlinarith [hz.2.1, hz.2.2, ht.1, ht.2]
  have c : Tendsto (fun t : ℝ => (⟨z.re, z.im + t * (1/2 - z.im)⟩ : ℂ)) (𝓝[>] 0) (𝓝 z) := by
    have k : Continuous fun t : ℝ => (⟨z.re, z.im + t * (1/2 - z.im)⟩ : ℂ) := by
      have : (fun t : ℝ => (⟨z.re, z.im + t * (1/2 - z.im)⟩ : ℂ)) = fun t : ℝ => (z.re : ℂ) + ((z.im + t * (1/2 - z.im) : ℝ) : ℂ) * Complex.I := by
        funext t
        apply Complex.ext <;> simp
      rw [this]
      fun_prop
    have e := k.tendsto 0
    simp only [zero_mul, add_zero] at e
    exact e.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto c ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using h t ht

theorem LiftOf.closed {d : ChordData} {g : ℂ → Sph} {G : Gate} (h : LiftOf d g G) : MapsTo G withRails (closure half) := fun q hq => by
  have hr : rect ⊆ withRails := fun _ h => ⟨h.1, h.2.1.le, h.2.2.le⟩
  have k : G q ∈ closure (G '' rect) := ((h.cont q hq).mono hr).mem_closure_image (withRails_closure hq)
  have m : G '' rect ⊆ half := by
    rintro _ ⟨x, hx, rfl⟩
    exact h.maps hx
  exact closure_mono m k

/-- Two lifts of one gate are the same. -/
theorem LiftOf.eq {d : ChordData} (hd : d.good) {g : ℂ → Sph} {G G' : Gate} (h : LiftOf d g G) (h' : LiftOf d g G') : EqOn G G' withRails := by
  have hr : rect ⊆ withRails := fun _ h => ⟨h.1, h.2.1.le, h.2.2.le⟩
  have e : EqOn G G' rect := fun q hq => hd.2.1.1.2.2.1.injOn (h.maps hq) (h'.maps hq) ((h.pic (hr hq)).trans (h'.pic (hr hq)).symm)
  exact e.of_subset_closure h.cont h'.cont hr withRails_closure

theorem not_rect {q : ℂ} (hq : q ∈ withRails \ rect) : q.im = 0 ∨ q.im = 1 := by
  by_contra h
  rw [not_or] at h
  exact hq.2 ⟨hq.1.1, lt_of_le_of_ne hq.1.2.1 (Ne.symm h.1), lt_of_le_of_ne hq.1.2.2 h.2⟩

/-- A lift reads on the rails what every lift reads. -/
theorem LiftOf.read {far : Bool} {δ : ℝ} {d : ChordData} (hd : d.good) {g : ℂ → Sph} (hc : Cuts far δ d g) {G G' : Gate} (h : LiftOf d g G) (h' : LiftOf d g G') :
    ∀ q ∈ withRails \ rect, d.sameReading d (G q) (G' q) := by
  intro q hq
  rw [← h.eq hd h' hq.1]
  refine N11_4Ext.sameReading_boundary d (h.closed hq.1) fun hh => hc.rails q (withRails_sub_long hq.1) (not_rect hq) ?_
  rw [← h.pic hq.1]
  exact mem_image_of_mem _ hh

end IGBlueprint.Lib.N11_4Scw
