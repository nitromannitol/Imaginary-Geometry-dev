import IGBlueprint.Lib.N11_4TransitionW

/-! Node 11.4: reference completions and the central experiment (IG.tex, proof of lem:stripfactor).

`RefStroke` is what the reference of one stroke is made of. Its fields are functions of records only:
the crossing `s` and, after it, the middle record `m`. `Stroke.Completed` asks for the comparisons of
departure, middle and arrival in the completed domains. `Stroke.Gates` is the domain Markov property at
the two cuts. Together they are `Stroke.ValidW`. `central` is the law of the records of a finite word
of strokes in which every stroke is drawn from its reference. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4

open IGBlueprint

/-- The reference completions of one stroke. -/
structure RefStroke (n : ℕ) where
  /-- The completed domain after the crossing `s`. -/
  mid : Curve → Partition n
  stop : Curve → PrefixStop
  keep : Curve → Set Curve
  /-- The completed arrival domain after the crossing `s` and the middle record `m`. -/
  far : Curve → Curve → ChordData

namespace RefStroke

variable {n : ℕ}

/-- The law of the middle record in the completed domain. -/
def law (A : RefStroke n) (k : ℝ) (s : Curve) : Measure Curve :=
  ((A.mid s).records k (A.stop s)).restrict (A.keep s)

end RefStroke

namespace Stroke

variable {n : ℕ} (T : Stroke n)

/-- The comparisons of one stroke, with the reference side read from records. -/
structure Completed (A : RefStroke n) (F G : BoxData) (k : ℝ) (r : Side → ℝ) (N : ℕ) (B δ H : ℝ) :
    Prop where
  dep : departureW F T.dep r N B δ H
  dom : T.dep.before.d = T.d
  sfin_d : SFinite (T.d.law k)
  sfin_mid : ∀ u, SFinite ((T.cmp u).law k false)
  meas_rec : Measurable fun p : Curve × Curve => T.mrec p.1 p.2
  meas_rest : Measurable fun p : Curve × Curve => T.rest p.1 p.2
  meas_keep : MeasurableSet T.keep
  meas_E : MeasurableSet {q : (Curve × Curve) × Curve | q.2 ∈ T.E q.1}
  mid : ∀ᵐ u ∂T.front F k, Comparison.validW (T.cmp u) N B δ ∧
    (T.cmp u).A true = A.mid (F.box.crossing u) ∧ (T.cmp u).S = A.stop (F.box.crossing u) ∧
    (T.cmp u).keep = A.keep (F.box.crossing u)
  far : ∀ᵐ u ∂T.front F k, ∀ᵐ m ∂(T.cmp u).law k false,
    arrivalW G (T.far u m) r N B δ H ∧ (T.far u m).alt.d = T.Dref (F.box.crossing u) m ∧
    (T.L₂ (u, m)).restrict (T.E (u, m)) = G.outer.complete (T.far u m).before.d k
  ref_far : T.Dref = A.far
  ref_law : ∀ s, T.R s = A.law k s

/-- The domain Markov property at the first hit of `w` and at the cut near `G`. -/
structure Gates (F : BoxData) (k : ℝ) : Prop where
  markov₁ : (((T.d.law k).restrict F.startEvent).map fun c => (F.box.toW c, F.box.fromW c)) =
    T.front F k ⊗ₘ T.L₁
  markov₂ : ∀ᵐ u ∂T.front F k,
    ((T.L₁ u).restrict {c | (u, c) ∈ T.keep}).map (fun c => (T.mrec u c, T.rest u c)) =
      (T.cmp u).law k false ⊗ₘ T.L₂.comap (Prod.mk u) measurable_prodMk_left

variable {T} in
theorem validW_of {A : RefStroke n} {F G : BoxData} {k : ℝ} {r : Side → ℝ} {N : ℕ} {B δ H : ℝ}
    (h : T.Completed A F G k r N B δ H) (g : T.Gates F k) : T.ValidW F G k r N B δ H where
  dep := h.dep
  dom := h.dom
  sfin_d := h.sfin_d
  sfin_mid := h.sfin_mid
  meas_rec := h.meas_rec
  meas_rest := h.meas_rest
  meas_keep := h.meas_keep
  meas_E := h.meas_E
  mid := by
    filter_upwards [h.mid] with u hu
    obtain ⟨hv, hA, hS, hk⟩ := hu
    refine ⟨hv, ?_⟩
    rw [h.ref_law]
    unfold Comparison.law RefStroke.law
    rw [hA, hS, hk]
  far := h.far
  markov₁ := g.markov₁
  markov₂ := g.markov₂

end Stroke

/-- The records `(s,m)` of the first `i` strokes. -/
def Hist : ℕ → Type
  | 0 => Unit
  | i+1 => Hist i × (Curve × Curve)

instance instMeasurableSpaceHist : (i : ℕ) → MeasurableSpace (Hist i)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | i+1 => @Prod.instMeasurableSpace (Hist i) (Curve × Curve) (instMeasurableSpaceHist i) _

/-- One stroke of the word: its two boxes and its reference, which may read all earlier records. -/
structure Step (i : ℕ) where
  gates : ℕ
  F : BoxData
  G : BoxData
  ref : Hist i → RefStroke gates

namespace Step

variable {i : ℕ}

/-- The reference completions depend measurably on the records. -/
structure Measurably (P : Step i) (k : ℝ) : Prop where
  law : Measurable fun p : Hist i × Curve => (P.ref p.1).law k p.2
  far : Measurable fun p : (Hist i × Curve) × Curve => (P.ref p.1.1).far p.1.2 p.2

/-- The reference of one stroke: the fixed opening measure, then the middle in the completed domain.
It is zero if the completions are not measurable. -/
def kernel (P : Step i) (k : ℝ) : Kernel (Hist i) (Curve × Curve) :=
  if h : Measurable fun p : Hist i × Curve => (P.ref p.1).law k p.2 then
    Kernel.const (Hist i) (P.F.base k) ⊗ₖ ⟨fun p => (P.ref p.1).law k p.2, h⟩
  else 0

end Step

/-- The central experiment: the strokes of the word in their order, each from its reference. -/
def central (k : ℝ) (P : (i : ℕ) → Step i) : (K : ℕ) → Measure (Hist K)
  | 0 => @Measure.dirac Unit _ ()
  | K+1 => @Measure.compProd (Hist K) (Curve × Curve) _ _ (central k P K) ((P K).kernel k)

end IGBlueprint.Lib.N11_4
