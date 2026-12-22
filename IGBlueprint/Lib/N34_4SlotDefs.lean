import IGBlueprint.Lib.N34_4TestDefs
import IGBlueprint.Lib.N27_4_Actual

/-!
# Node 34.4: the slot read in one corridor

`slot44At` is `slot44` with its two disks and policy index exposed. `vrel44` is the same slot read
on the two visible passages of a corridor, with the landing named by two numbers: the clock `uq` of
the observed receiver arc and a time `q` after which the incoming curve first meets that arc. It
does not mention the contact, the radius or the far end of the incoming arc. `clear44` says that
the receiver enters the image of a disk only along its observed arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_4

/-- `slot44` for given disks `M`, `P` and policy index `i`. -/
def slot44At (F : Policy44) (C : GateChart) (e : Side) (M P : Set ℂ) (i : ℕ) (a b : Passage)
    (s t u v r : ℝ) (R : RecordCap) : Prop :=
  R.valid e a b ∧ R.covers a b s t ∧ R.finish < v ∧
  (∀ᶠ x in 𝓝[<] R.incoming, b.pos x ∉ a.pos '' Icc 0 u) ∧
  ∃ f : ℂ → ℂ,
    let K := C.map '' (M ∩ (a.pos '' Icc 0 u ∪ b.pos '' Icc 0 R.incoming))
    Box44 M ∧ M ⊆ points C.cap ∧ M ⊆ Metric.ball (a.pos s) r ∧
    Box44 P ∧ P ⊆ C.map '' interior M ∧
    MapsTo (C.map ∘ f) (closure (halfDisk 4)) (interior P) ∧
    EqOn f R.chart.f (closure (halfDisk 2)) ∧
    ContinuousOn f (closure (halfDisk 4)) ∧ InjOn f (closure (halfDisk 4)) ∧
    DifferentiableOn ℂ f (halfDisk 4) ∧ MapsTo f (closure (halfDisk 4)) (interior M) ∧
    f '' (Complex.ofReal '' (e.opp.ray ∩ Icc (-4) 4)) ⊆ a.pos '' Ioc R.old u ∧
    f '' (Complex.ofReal '' (e.ray ∩ Icc (-4) 4)) ⊆ b.pos '' Ico 0 R.incoming ∧
    Disjoint (f '' halfDisk 4) (a.pos '' Icc 0 u ∪ b.pos '' Icc 0 R.incoming) ∧
    EqOn (C.map ∘ f) (F i (K ∩ P) (C.map (b.pos R.incoming))) (halfDisk 4)

theorem slot44_iff {F : Policy44} {C : GateChart} {e : Side} {a b : Passage}
    {s t u v r : ℝ} {R : RecordCap} :
    slot44 F C e a b s t u v r R ↔ ∃ M P i, slot44At F C e M P i a b s t u v r R := by
  constructor
  · rintro ⟨h1, h2, h3, h4, M, P, i, f, h5⟩
    exact ⟨M, P, i, h1, h2, h3, h4, f, h5⟩
  · rintro ⟨M, P, i, h1, h2, h3, h4, f, h5⟩
    exact ⟨h1, h2, h3, h4, M, P, i, f, h5⟩

theorem slot44At_mono {F : Policy44} {C : GateChart} {e : Side} {M P : Set ℂ} {i : ℕ}
    {a b : Passage} {s t u v r r' : ℝ} {R : RecordCap} (hr : r ≤ r')
    (h : slot44At F C e M P i a b s t u v r R) : slot44At F C e M P i a b s t u v r' R := by
  obtain ⟨h1, h2, h3, h4, f, hK, hsub, hball, hrest⟩ := h
  exact ⟨h1, h2, h3, h4, f, hK, hsub, hball.trans (Metric.ball_subset_ball hr), hrest⟩

/-- A chart on the disk `M` as a function on the plane. -/
def ext44 (M : Set ℂ) (φ : C(M, ℂ)) : ℂ → ℂ := fun z => if h : z ∈ M then φ ⟨z, h⟩ else 0

/-- The slot with disks `M`, `P`, policy index `i` and landing named by `uq`, `q`, read on the
visible passages `a`, `b` and the visible field `w`; `o` is the segment and the field. -/
def vrel44 (F : Policy44) (φ : ℂ → ℂ) (e : Side) (k β : ℝ) (W : Window) (M P : Set ℂ) (i : ℕ)
    (uq q : ℝ) (a b : Passage) (w : Fld W) (o : Curve × Fld (hCap 2)) : Prop :=
  ∃ (R : RecordCap) (f : ℂ → ℂ),
    let K := φ '' (M ∩ (a.pos '' Icc 0 uq ∪ b.pos '' Icc 0 R.incoming))
    R.valid e a b ∧ R.old ≤ uq ∧ q < R.incoming ∧
    (∀ x ∈ Ico q R.incoming, b.pos x ∉ a.pos '' Icc 0 uq) ∧
    M ⊆ points W ∧ InjOn φ M ∧ DifferentiableOn ℂ φ (interior M) ∧ P ⊆ φ '' interior M ∧
    MapsTo (φ ∘ f) (closure (halfDisk 4)) (interior P) ∧
    EqOn f R.chart.f (closure (halfDisk 2)) ∧
    ContinuousOn f (closure (halfDisk 4)) ∧ InjOn f (closure (halfDisk 4)) ∧
    DifferentiableOn ℂ f (halfDisk 4) ∧ MapsTo f (closure (halfDisk 4)) (interior M) ∧
    f '' (Complex.ofReal '' (e.opp.ray ∩ Icc (-4) 4)) ⊆ a.pos '' Ioc R.old uq ∧
    f '' (Complex.ofReal '' (e.ray ∩ Icc (-4) 4)) ⊆ b.pos '' Ico 0 R.incoming ∧
    Disjoint (f '' halfDisk 4) (a.pos '' Icc 0 1 ∪ b.pos '' Icc 0 R.incoming) ∧
    EqOn (φ ∘ f) (F i (K ∩ P) (φ (b.pos R.incoming))) (halfDisk 4) ∧
    o = (R.segment b, coordField (hCap 2) R.chart.f R.arg (chi k) (shift w (β * chi k)))

/-- The reference receiver meets the image of the interior of `M` only on the image of its
observed arc. -/
def clear44 {δ_col : ℝ} (k : ℝ) (e : Side) (g : GatePair) (p : CorridorNestSpec g δ_col)
    (Ψ : Fld p.obsWin → Curve × Curve) (f₀ : HField → ℂ → ℂ) (a₀ : HField → ℂ → ℝ)
    (M : Set ℂ) : Set HField :=
  {h | ∀ t : ℝ≥0, (refReceiver k e g h).η t ∈ f₀ h '' interior M →
    (refReceiver k e g h).η t ∈ f₀ h '' ((boundaryPassage k g.α
      (Ψ (refVisible k e g p f₀ a₀ h)).1).pos '' Icc 0 1)}

end IGBlueprint.Lib.N34_4
