import IGBlueprint.Lib.N21_1PairStopRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Restart

/-- Match a restarted radial path to the original state at a finite
stopping time and read it at the original clock. -/
theorem adapted_pasteRadial_atStop {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {T : Ω → ℝ≥0}
    (hT : IsStoppingTime F (fun ω => (T ω : WithTop ℝ≥0)))
    {a : CircleWord} {X Y : Ω → Radial}
    (hXa : Adapted F (fun t ω => (X ω).past t))
    (hYa : Adapted (restartFiltration F T hT) (fun t ω => (Y ω).past t))
    (hXf : ∀ ω, (X ω).frozen a) (hYf : ∀ ω, (Y ω).frozen a)
    (hW : ∀ ω, (Y ω).W 0=(X ω).W (T ω))
    (hV : ∀ ω i, (Y ω).V i 0=(X ω).V i (T ω)) :
    let Z (ω : Ω) := pasteRadial (T ω) (X ω) (Y ω)
    Measurable Z ∧ Adapted F (fun t ω => (Z ω).past t) ∧
      (∀ ω, (Z ω).frozen a ∧ (Z ω).life=⊤) := by
  let Z (ω : Ω) := pasteRadial (T ω) (X ω) (Y ω)
  have hZf (ω : Ω) := pasteRadial_frozen (hXf ω) (hYf ω) (hW ω) (hV ω)
  obtain ⟨hXw,hXv⟩ := radial_adapted_coordinates hXa
  obtain ⟨hYw,hYv⟩ := radial_adapted_coordinates hYa
  have hZw (t : ℝ≥0) : Measurable[F t] (fun ω => (Z ω).W t) :=
    measurable_paste_restart hT hXw hYw (fun ω => (hYf ω).1) t
  have hZv (i : ℕ) (t : ℝ≥0) : Measurable[F t] (fun ω => (Z ω).V i t) :=
    measurable_paste_restart hT (hXv i) (hYv i) (fun ω => (hYf ω).2.1 i) t
  refine ⟨measurable_radial_of_frozen_coordinates
    (fun t => (hZw t).mono (F.le t) le_rfl) (fun i t => (hZv i t).mono (F.le t) le_rfl)
    measurable_const (fun ω => ⟨(hZf ω).1,(hZf ω).2.1⟩),
    adapted_radial_of_coordinates hZw hZv (fun t => by
      change Measurable[F t] (fun _ : Ω => if (⊤:ℝ≥0∞) ≤ (t:ℝ≥0∞) then ⊤ else ⊤)
      simp),fun ω => ⟨hZf ω,rfl⟩⟩

/-- Select an arbitrary restarted path on a stopped-observation event
and use a constant path of the actual cut angles off it. -/
theorem adapted_patch_rawStatePath {Ω : Type} {mΩ : MeasurableSpace Ω}
    {G : Filtration ℝ≥0 mΩ} (a : CircleWord)
    {v : Ω → RawState a} (hv : Measurable[G 0] v)
    {E : Set Ω} (hE : MeasurableSet[G 0] E) {Y : Ω → Radial}
    (hYa : Adapted G (fun t ω => (Y ω).past t)) :
    Adapted G (fun t ω => (if ω∈E then Y ω else rawStatePath a (v ω)).past t) := by
  obtain ⟨hW,hV⟩ := radial_adapted_coordinates hYa
  have hE' (t : ℝ≥0) : MeasurableSet[G t] E := (G.mono (show 0 ≤ t from bot_le)) _ hE
  have hvm (t : ℝ≥0) : Measurable[G t] v := hv.mono (G.mono (show 0 ≤ t from bot_le)) le_rfl
  intro t
  have hm : Measurable[G t] (fun ω => (rawStatePath a (v ω)).past t) := by
    letI : MeasurableSpace Ω := G t
    refine (Measurable.of_eval fun _ => (hvm t).fst).prodMk
      ((Measurable.of_eval fun i => Measurable.of_eval fun s => ?_).prodMk measurable_const)
    by_cases hi : i<a.data.length
    · simp only [rawStatePath,Radial.past,dif_pos hi]
      exact (measurable_pi_apply (⟨i,hi⟩ : a.Idx)).comp (hvm t).snd
    · simp only [rawStatePath,Radial.past,dif_neg hi]
      exact measurable_const
  have he : (fun ω => (if ω∈E then Y ω else rawStatePath a (v ω)).past t)=
      fun ω => if ω∈E then (Y ω).past t else (rawStatePath a (v ω)).past t := by
    funext ω
    by_cases h : ω∈E <;> simp [h]
  change Measurable[G t] (fun ω => (if ω∈E then Y ω else rawStatePath a (v ω)).past t)
  rw [he]
  exact Measurable.ite (hE' t) (hYa t) hm

end IGBlueprint.Lib.N21_1Pair
