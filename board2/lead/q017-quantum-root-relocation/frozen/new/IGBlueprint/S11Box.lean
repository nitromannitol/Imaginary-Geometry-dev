import IGBlueprint.BoxData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
abbrev OutsideAux := Curve × Curve
abbrev BoxRecord := Curve × OutsideAux

namespace BoxData

/-- The exterior is stored from v outwards, the auxiliary from w to p. -/
def frontOf (x : BoxRecord) := x.2.1.rev.join x.1

def admitted (F : BoxData) (x : BoxRecord) :=
  F.front (frontOf x) ∧ F.box.crossing (frontOf x) = x.1 ∧
    F.box.toV (frontOf x) = x.2.1.rev ∧ x.2.2.start = x.1.finish ∧
    x.2.2.finish = F.fixed.launch ∧ F.small.follows x.2.2

def ambient (F : BoxData) (k : ℝ) (A : Comparison 1)
    (E : ChordData → Curve → Measure OutsideAux) :=
  joint (F.base k) (E A.alt.d)

/-- The true conditional after first w may be used with arbitrary
further tests, including the check for a later v. -/
def restores (F : BoxData) (k : ℝ) (A : Comparison 1) (ν : Measure BoxRecord) :=
  let μ := A.before.d.law k
  let μ₀ := μ.restrict F.startEvent
  ν.map frontOf = μ₀.map F.box.toW ∧
  ∃ K, Given μ F.box.toW F.box.fromW K ∧
    μ₀ = ν.bind (fun x => (K (frontOf x)).map (frontOf x).join)

def arrivals (F : BoxData) (k : ℝ) (r : Side → ℝ) (N : ℕ) (B δ H p M : ℝ) :=
  ∃ (g : Comparison 2 → Curve → ℝ) (ok : Comparison 2 → Set Curve),
    (∀ A, F.arrival A r N B δ H →
      let μ := F.outer.complete A.alt.d k
      μ univ ≤ 1 ∧ (F.outer.room A.alt.d r δ → p ≤ μ.real univ) ∧
      logDensity (F.outer.complete A.before.d k) μ (g A) ∧
      (∀ᵐ c ∂μ, c ∈ ok A) ∧ ∀ c ∈ ok A, |g A c| ≤ M) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ A D, F.arrival A r N B δ H → F.arrival D r N B δ H →
        A.alt.d = D.alt.d → A.agrees D R → ∀ c ∈ ok A ∩ ok D, |g A c - g D c| < ε

def departures (F : BoxData) (k : ℝ) (r : Side → ℝ) (N : ℕ) (B δ H p M : ℝ) :=
  IsFiniteMeasure (F.base k) ∧
  ∃ (E : ChordData → Curve → Measure OutsideAux)
    (g : Comparison 1 → BoxRecord → ℝ) (ok : Comparison 1 → Set BoxRecord),
    (∀ A, F.departure A r N B δ H →
      Measurable (E A.alt.d) ∧ Measurable (g A) ∧
      (∀ᵐ c ∂F.base k, E A.alt.d c univ ≤ 1 ∧
        (F.openRoute A r δ c → p ≤ (E A.alt.d c).real univ)) ∧
      (∀ᵐ x ∂F.ambient k A E, x ∈ ok A ∧ F.admitted x) ∧
      (∀ x ∈ ok A, |g A x| ≤ M) ∧
      F.restores k A (weight (F.ambient k A E) (Real.exp ∘ g A))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ A D, F.departure A r N B δ H → F.departure D r N B δ H →
        A.alt.d = D.alt.d → A.agrees D R → ∀ x ∈ ok A ∩ ok D, |g A x - g D x| < ε

end BoxData

/-- 11.3. In arrival the local replacement is the finite word in the
flank-cut domain. In departure the same base law works for all inputs.
Local data include the actual exterior and the chosen terminal cap.
The local comparison regions are shared before any central variation. -/
theorem n11_3 (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (hH : 0 < H)
    (N : ℕ) (r : Side → ℝ) (hr : ∀ s, -2 < r s) (F : BoxData) (hf : F.valid N H) :
    ∃ p M : ℝ, 0 < p ∧ 0 < M ∧
      F.arrivals k r N B δ H p M ∧ F.departures k r N B δ H p M := by
  sorry

end IGBlueprint
