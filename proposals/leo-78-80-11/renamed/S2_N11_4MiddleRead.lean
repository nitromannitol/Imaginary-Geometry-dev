import IGBlueprint.Lib.S2_N11_4Frames
import IGBlueprint.Lib.S2_N11_4StrokeStop

/-!
# The reading maps of the middle comparison of 11.4

The `rd` of `MiddleStmt` is the chord stopped at its first hit of `v` in the second box, at the
level which the record gives, and `phys` is the second projection.  Proved here: the measurability,
and the clauses of `MiddleStmt` on arcs which do not name the set `Kp`.
-/

open Set Filter Topology
open scoped unitInterval

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib

/-- The chord `p.2` stopped at its first hit of `v`, the level read from the record `p.1`. -/
noncomputable def recordStop (e : End) (off : ℝ) (F : BoxData) (p : ((ℝ × ℝ) × Key) × Curve) :
    Curve :=
  stopArc e (p.1.1.2 + off) F p.2

theorem measurable_recordStop (e : End) (off : ℝ) {F : BoxData} (hF : F.box.valid) :
    Measurable (recordStop e off F) := by
  have h0 : Measurable fun p : ((ℝ × ℝ) × Key) × Curve => p.1.1 :=
    measurable_fst.comp measurable_fst
  have h2 : Measurable fun p : ((ℝ × ℝ) × Key) × Curve => (p.1.1.2 + off, p.2) :=
    ((measurable_snd.comp h0).add_const off).prodMk measurable_snd
  have h3 := (measurable_stopArc_level e hF).comp h2
  have e3 : recordStop e off F = (fun q : ℝ × Curve => stopArc e q.1 F q.2) ∘
      fun p : ((ℝ × ℝ) × Key) × Curve => (p.1.1.2 + off, p.2) := funext fun _ => rfl
  rw [e3]
  exact h3

/-- The initial part of a chord which the middle comparison reads. -/
noncomputable def midRead (J₁ : Junction) (κ : Shape) :
    ((ℝ × ℝ) × Key) × Curve → Curve :=
  recordStop J₁.e (J₁.box κ).off (J₁.box κ).F

theorem measurable_midRead (J₁ : Junction) (κ : Shape) (hF : (J₁.box κ).F.box.valid) :
    Measurable (midRead J₁ κ) :=
  measurable_recordStop _ _ hF

/-- What is read is an initial part of the chord. -/
theorem midRead_initial (J₁ : Junction) (κ : Shape) (z : (ℝ × ℝ) × Key) (m : Curve) :
    (midRead J₁ κ (z, m)).Prefix m :=
  ⟨_, Lib.N4_1.firstTime_mem _ _, rfl⟩

/-- A recorded arc is read as itself. -/
theorem midRead_arc {J₀ J₁ : Junction} {κ : Shape} (hF : (J₁.box κ).F.box.valid) {x : MidChord}
    {m : Curve} (h : x.Arc J₀ J₁ κ m) : midRead J₁ κ (x.record J₀ κ, m) = m :=
  stopArc_arc J₁.e _ hF h.simple h.first

/-- A chord which begins with a recorded arc is read as that arc. -/
theorem midRead_of_prefix {J₀ J₁ : Junction} {κ : Shape} (hF : (J₁.box κ).F.box.valid)
    {x : MidChord} {m c : Curve} (h : x.Arc J₀ J₁ κ m) (hpre : m.Prefix c) :
    midRead J₁ κ (x.record J₀ κ, c) = m :=
  stopArc_prefix J₁.e _ hF h.simple hpre h.finish h.first

end IGBlueprint.Lib.N11_4
