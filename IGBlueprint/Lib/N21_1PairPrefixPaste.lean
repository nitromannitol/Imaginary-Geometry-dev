import IGBlueprint.Lib.N21_1PairPrefixCongr
import IGBlueprint.Lib.N21_1PairRestartGlue

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Restart

/-- The angular data sewn at a cut, with continuous extension coordinates
available for further stopping. Its lifetime field is top. -/
def pasteRadial (s : ℝ≥0) (X Y : Radial) : Radial :=
  ⟨fun t => if s ≤ t then Y.W (t-s) else X.W t,
    fun i t => if s ≤ t then Y.V i (t-s) else X.V i t,⊤⟩

theorem pasteRadial_left {s : ℝ≥0} {X Y : Radial}
    (hW : Y.W 0=X.W s) (hV : ∀ i, Y.V i 0=X.V i s)
    (t : ℝ≥0) (ht : t ≤ s) :
    (pasteRadial s X Y).W t=X.W t ∧ ∀ i, (pasteRadial s X Y).V i t=X.V i t := by
  by_cases he : t=s
  · subst t
    simp [pasteRadial,hW,hV]
  · have hlt : ¬s ≤ t := not_le.2 (lt_of_le_of_ne ht he)
    simp [pasteRadial,hlt]

theorem pasteRadial_right (s : ℝ≥0) (X Y : Radial) (t : ℝ≥0) :
    ((pasteRadial s X Y).rest s).W t=Y.W t ∧
      ∀ i, ((pasteRadial s X Y).rest s).V i t=Y.V i t := by
  have h : s ≤ s+t := le_self_add
  simp [Radial.rest,pasteRadial,h]

theorem pasteRadial_frozen {a : CircleWord} {s : ℝ≥0} {X Y : Radial}
    (hX : X.frozen a) (hY : Y.frozen a)
    (hW : Y.W 0=X.W s) (hV : ∀ i, Y.V i 0=X.V i s) :
    (pasteRadial s X Y).frozen a := by
  let Ω := Unit
  have hWc : Continuous (pasteRadial s X Y).W :=
    continuous_paste_restart (τ := fun _ : Ω => s) (X := fun t _ => X.W t) (Y := fun t _ => Y.W t)
      (fun _ => hX.1) (fun _ => hY.1) (fun _ => hW) ()
  have hVc (i : ℕ) : Continuous ((pasteRadial s X Y).V i) :=
    continuous_paste_restart (τ := fun _ : Ω => s) (X := fun t _ => X.V i t) (Y := fun t _ => Y.V i t)
      (fun _ => hX.2.1 i) (fun _ => hY.2.1 i) (fun _ => hV i) ()
  refine ⟨hWc,hVc,fun i hi => ?_,fun t ht => ?_⟩
  · funext t
    simp [pasteRadial,hX.2.2.1 i hi,hY.2.2.1 i hi]
  · exact (ENNReal.coe_ne_top (top_unique ht)).elim

theorem rawPrefix_paste {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {X Y : Radial} {s t : ℝ≥0} (hXf : X.frozen a) (hYf : Y.frozen a)
    (h₁ : RawPrefix q μ a B z X s)
    (h₂ : RawPrefix q μ a (fun u => B (s+u)-B s) (radialRawState a X s) Y t) :
    RawPrefix q μ a B z (pasteRadial s X Y) (s+t) := by
  have hi := h₂.initial (by simp)
  have hW : Y.W 0=X.W s := congrArg Prod.fst hi
  have hV (i : ℕ) : Y.V i 0=X.V i s := by
    by_cases hi' : i<a.data.length
    · exact congrArg (fun v : RawState a => v.2 ⟨i,hi'⟩) hi
    · rw [hYf.2.2.1 i (not_lt.1 hi'),hXf.2.2.1 i (not_lt.1 hi')]
  have hleft := h₁.congr_on (fun u hu => ⟨(pasteRadial_left hW hV u hu).1.symm,
    fun i => ((pasteRadial_left hW hV u hu).2 i).symm⟩)
  have hz : radialRawState a (pasteRadial s X Y) s=radialRawState a X s := by
    exact Prod.ext (pasteRadial_left hW hV s le_rfl).1
      (funext fun i => (pasteRadial_left hW hV s le_rfl).2 i.val)
  have hright := h₂.congr_on (fun u _ => ⟨(pasteRadial_right s X Y u).1.symm,
    fun i => ((pasteRadial_right s X Y u).2 i).symm⟩)
  rw [← hz] at hright
  exact rawPrefix_append (pasteRadial_frozen hXf hYf hW hV) hleft hright

theorem radial_adapted_coordinates {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial}
    (hX : Adapted F (fun t ω => (X ω).past t)) :
    (∀ t, Measurable[F t] (fun ω => (X ω).W t)) ∧
    (∀ i t, Measurable[F t] (fun ω => (X ω).V i t)) := by
  constructor
  · intro t
    have h := (measurable_pi_apply t).comp (hX t).fst
    change Measurable[F t] (fun ω => (X ω).W (min t t)) at h
    simpa only [min_self] using h
  · intro i t
    have h := (measurable_pi_apply t).comp ((measurable_pi_apply i).comp (hX t).snd.fst)
    change Measurable[F t] (fun ω => (X ω).V i (min t t)) at h
    simpa only [min_self] using h

theorem measurable_radial_of_frozen_coordinates {Ω : Type} [MeasurableSpace Ω] {X : Ω → Radial}
    (hmW : ∀ t, Measurable (fun ω => (X ω).W t))
    (hmV : ∀ i t, Measurable (fun ω => (X ω).V i t))
    (hmL : Measurable (fun ω => (X ω).life))
    (hc : ∀ ω, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i)) :
    Measurable X := by
  apply measurable_comap_iff.2
  have he (ω : Ω) : decide (Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i))=true :=
    decide_eq_true (hc ω)
  change Measurable (fun ω => ((X ω).W,(X ω).V,(X ω).life,
    decide (Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i))))
  simp only [he]
  exact (Measurable.of_eval hmW).prodMk ((Measurable.of_eval fun i => Measurable.of_eval (hmV i)).prodMk
    (hmL.prodMk measurable_const))

theorem adapted_radial_of_coordinates {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial}
    (hmW : ∀ t, Measurable[F t] (fun ω => (X ω).W t))
    (hmV : ∀ i t, Measurable[F t] (fun ω => (X ω).V i t))
    (hL : ∀ t, Measurable[F t] (fun ω => if (X ω).life≤(t:ℝ≥0∞) then (X ω).life else ⊤)) :
    Adapted F (fun t ω => (X ω).past t) := by
  intro t
  letI : MeasurableSpace Ω := F t
  exact (Measurable.of_eval fun s => (hmW (min t s)).mono (F.mono (min_le_left _ _)) le_rfl).prodMk
    ((Measurable.of_eval fun i => Measurable.of_eval fun s =>
      (hmV i (min t s)).mono (F.mono (min_le_left _ _)) le_rfl).prodMk (hL t))

end IGBlueprint.Lib.N21_1Pair
