import IGBlueprint.Lib.N78_MkvTxt

/-! Node 78.1, the Markov step: the weaker clause at the merge point.

`Continued'` is `Continued` with the clause of `Merged` replaced by `AgreeToBank`: the continuation is the rest of the boundary line, or the two agree up to a
contact of both with the seed line in the open half plane. `LinesLocal'` is `LinesLocal` with `Continued'`; `CutLocal` is not changed. `eq_of_free`, `eq_of_free'`: when
one of the two curves has no such contact after time 0, they are equal. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters)

/-- The curves `A` and `C` are equal, or they agree up to a contact of both with `L` in the open half plane. -/
def AgreeToBank (A C L : Curve) : Prop :=
  C = A ∨ ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1, A.run '' Icc 0 u = C.run '' Icc 0 v ∧ A.run u = C.run v ∧ A.run u ∈ half ∧ A.run u ∈ L.trace

/-- `Continued` with the weaker clause: where the seed line and the boundary line have merged, `Cn h` is the rest of the boundary line at least up to
a contact with the seed line in the open half plane. `Cn h` is the whole continuation, it does not stop there. -/
def Continued' (j σ : Bool) (zm zh : ℂ) (Cn : HField → Curve) : Prop :=
  let w := movingWord p j
  Measurable Cn ∧
  (∀ᵐ h ∂w.field p.q, Merged (graphPath p.q w h) (seedCurve p.q w zm 0 h) →
    AgreeToBank (afterEnd (graphPath p.q w h) (seedCurve p.q w zm 0 h)) (Cn h) (seedCurve p.q w zm 0 h)) ∧
  let K := fun h : HField => (seedLine p.q w zm 0 h, Cn h, seedLine p.q w zh (turn p j σ) h)
  ∃ g : Ray × Curve × Ray → ℂ → ℝ, LocalLines (w.field p.q) id K (lineSet zm zh) g ∧
    ∀ᵐ h ∂w.field p.q, WallValues p.q w (lineSet zm zh (K h)) (g (K h))

/-- `LinesLocal` with `Continued'`. -/
def LinesLocal' : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (zm zh : ℂ), zm ∈ H → zh ∈ H →
    ∃ Cn : HField → Curve, Continued' p j σ zm zh Cn ∧ ∀ C : Set Sph, IsClosed C → CutLocal p j σ zm zh Cn C

/-- **First consequence.** The rest of the boundary line has no contact with the seed line in the open half plane after time 0. -/
theorem AgreeToBank.eq_of_free {A C L : Curve} (h : AgreeToBank A C L) (hA : ∀ s ∈ Ioc (0 : ℝ) 1, A.run s ∈ half → A.run s ∉ L.trace) : C = A := by
  rcases h with h | ⟨u, hu, v, hv, -, -, h1, h2⟩
  · exact h
  · exact absurd h2 (hA u hu h1)

/-- **Second consequence.** The continuation has no contact with the seed line in the open half plane after time 0. -/
theorem AgreeToBank.eq_of_free' {A C L : Curve} (h : AgreeToBank A C L) (hC : ∀ s ∈ Ioc (0 : ℝ) 1, C.run s ∈ half → C.run s ∉ L.trace) : C = A := by
  rcases h with h | ⟨u, hu, v, hv, -, e, h1, h2⟩
  · exact h
  · rw [e] at h1 h2
    exact absurd h2 (hC v hv h1)

/-- The first consequence for the continuation of the seed line. -/
theorem Continued'.eq_afterEnd {j σ : Bool} {zm zh : ℂ} {Cn : HField → Curve} (hC : Continued' p j σ zm zh Cn) :
    ∀ᵐ h ∂(movingWord p j).field p.q, Merged (graphPath p.q (movingWord p j) h) (seedCurve p.q (movingWord p j) zm 0 h) →
      (∀ s ∈ Ioc (0 : ℝ) 1, (afterEnd (graphPath p.q (movingWord p j) h) (seedCurve p.q (movingWord p j) zm 0 h)).run s ∈ half →
        (afterEnd (graphPath p.q (movingWord p j) h) (seedCurve p.q (movingWord p j) zm 0 h)).run s ∉ (seedCurve p.q (movingWord p j) zm 0 h).trace) →
      Cn h = afterEnd (graphPath p.q (movingWord p j) h) (seedCurve p.q (movingWord p j) zm 0 h) :=
  hC.2.1.mono fun _ h1 h2 h3 => (h1 h2).eq_of_free h3

/-- The second consequence for the continuation of the seed line. -/
theorem Continued'.eq_afterEnd' {j σ : Bool} {zm zh : ℂ} {Cn : HField → Curve} (hC : Continued' p j σ zm zh Cn) :
    ∀ᵐ h ∂(movingWord p j).field p.q, Merged (graphPath p.q (movingWord p j) h) (seedCurve p.q (movingWord p j) zm 0 h) →
      (∀ s ∈ Ioc (0 : ℝ) 1, (Cn h).run s ∈ half → (Cn h).run s ∉ (seedCurve p.q (movingWord p j) zm 0 h).trace) →
      Cn h = afterEnd (graphPath p.q (movingWord p j) h) (seedCurve p.q (movingWord p j) zm 0 h) :=
  hC.2.1.mono fun _ h1 h2 h3 => (h1 h2).eq_of_free' h3

/-- The old words give the new ones. -/
theorem Continued.weaken {j σ : Bool} {zm zh : ℂ} {Cn : HField → Curve} (hC : Continued p j σ zm zh Cn) : Continued' p j σ zm zh Cn :=
  ⟨hC.1, hC.2.1.mono fun _ h1 h2 => Or.inl (h1 h2), hC.2.2⟩

theorem LinesLocal.weaken (h : LinesLocal) : LinesLocal' := fun p hp j σ zm zh hm hh => by
  obtain ⟨Cn, h1, h2⟩ := h p hp j σ zm zh hm hh
  exact ⟨Cn, h1.weaken, h2⟩

end IGBlueprint.E3
