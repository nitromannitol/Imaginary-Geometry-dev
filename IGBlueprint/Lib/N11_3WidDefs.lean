import IGBlueprint.S11BoxData
import IGBlueprint.Lib.N11_1WidDefs

/-!
 # Node 11.3 for wider gates: the statement

`arrival'`, `departure'`, `arrivals'`, `departures'` are the texts of `BoxData.arrival`, `BoxData.departure`,
`BoxData.arrivals`, `BoxData.departures` with `Comparison.valid'` for `Comparison.valid` (so with `Gate.clear'` for
`Gate.clear`). Nothing else is changed. 
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_3Wid

open IGBlueprint IGBlueprint.BoxData
open IGBlueprint.Lib.N11_1Wid

/-- `BoxData.arrival` for the wider gates. -/
def arrival' (F : BoxData) (A : Comparison 2) (r : Side → ℝ) (N : ℕ) (B δ H : ℝ) :=
  Comparison.valid' A N B δ ∧ A.bands H ∧ A.shieldsAll F.arrivalArc ∧
  A.before.d.goal = F.point ∧ A.alt.d.goal = F.point ∧ A.before.d.launch ∈ F.box.v ∧
  (∀ t, ∀ u ∈ closure half, (A.A t).d.f u = F.point → u = pole) ∧
  A.alt.d.w.legal ∧ A.alt.d.w.atMostOne ∧
  ∀ s, A.alt.d.w.cum s 0 = 0 ∧ A.alt.d.w.total s = r s

/-- `BoxData.departure` for the wider gates. -/
def departure' (F : BoxData) (A : Comparison 1) (r : Side → ℝ) (N : ℕ) (B δ H : ℝ) :=
  Comparison.valid' A N B δ ∧ A.bands H ∧ A.shieldsAll F.front ∧
  A.before.d.launch = F.point ∧ F.changes A.alt.d r δ ∧
  (∀ c, F.front c → A.alt.d.launch = c.start →
    F.small.beyond A.alt.d (fun _ => 0) δ c) ∧
  ∃ E : Comparison 1, Comparison.valid' E N B δ ∧ E.bands H ∧
    E.before.d = A.alt.d.reverse ∧ E.alt.d = F.fixed ∧ E.shieldsAll F.rear

/-- `BoxData.arrivals` for the wider gates. -/
def arrivals' (F : BoxData) (k : ℝ) (r : Side → ℝ) (N : ℕ) (B δ H p M : ℝ) :=
  ∃ (g : Comparison 2 → Curve → ℝ) (ok : Comparison 2 → Set Curve),
    (∀ A, arrival' F A r N B δ H →
      let μ := F.outer.complete A.alt.d k
      μ univ ≤ 1 ∧ (F.outer.room A.alt.d r δ → p ≤ μ.real univ) ∧
      logDensity (F.outer.complete A.before.d k) μ (g A) ∧
      (∀ᵐ c ∂μ, c ∈ ok A) ∧ ∀ c ∈ ok A, |g A c| ≤ M) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ A D, arrival' F A r N B δ H → arrival' F D r N B δ H →
        A.alt.d = D.alt.d → A.agrees D R → ∀ c ∈ ok A ∩ ok D, |g A c - g D c| < ε

/-- `BoxData.departures` for the wider gates. -/
def departures' (F : BoxData) (k : ℝ) (r : Side → ℝ) (N : ℕ) (B δ H p M : ℝ) :=
  IsFiniteMeasure (F.base k) ∧
  ∃ (E : ChordData → Curve → Measure OutsideAux)
    (g : Comparison 1 → BoxRecord → ℝ) (ok : Comparison 1 → Set BoxRecord),
    (∀ A, departure' F A r N B δ H →
      Measurable (E A.alt.d) ∧ Measurable (g A) ∧
      (∀ᵐ c ∂F.base k, E A.alt.d c univ ≤ 1 ∧
        (F.openRoute A r δ c → p ≤ (E A.alt.d c).real univ)) ∧
      (∀ᵐ x ∂F.ambient k A E, x ∈ ok A ∧ F.admitted x) ∧
      (∀ x ∈ ok A, |g A x| ≤ M) ∧
      F.restores k A (weight (F.ambient k A E) (Real.exp ∘ g A))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ A D, departure' F A r N B δ H → departure' F D r N B δ H →
        A.alt.d = D.alt.d → A.agrees D R → ∀ x ∈ ok A ∩ ok D, |g A x - g D x| < ε

/-! ### The present inputs are among the new ones -/

theorem arrival_wide {F : BoxData} {A : Comparison 2} {r : Side → ℝ} {N : ℕ} {B δ H : ℝ}
    (h : F.arrival A r N B δ H) : arrival' F A r N B δ H :=
  ⟨Comparison.valid.wide h.1, h.2⟩

theorem departure_wide {F : BoxData} {A : Comparison 1} {r : Side → ℝ} {N : ℕ} {B δ H : ℝ}
    (h : F.departure A r N B δ H) : departure' F A r N B δ H := by
  obtain ⟨h1, h2, h3, h4, h5, h6, E, e1, e2⟩ := h
  exact ⟨Comparison.valid.wide h1, h2, h3, h4, h5, h6, E, Comparison.valid.wide e1, e2⟩

theorem arrivals_present {F : BoxData} {r : Side → ℝ} {N : ℕ} {k B δ H p M : ℝ}
    (h : arrivals' F k r N B δ H p M) : F.arrivals k r N B δ H p M := by
  obtain ⟨g, ok, h1, h2⟩ := h
  refine ⟨g, ok, fun A hA => h1 A (arrival_wide hA), fun ε hε => ?_⟩
  obtain ⟨R, hR, h3⟩ := h2 ε hε
  exact ⟨R, hR, fun A D hA hD => h3 A D (arrival_wide hA) (arrival_wide hD)⟩

theorem departures_present {F : BoxData} {r : Side → ℝ} {N : ℕ} {k B δ H p M : ℝ}
    (h : departures' F k r N B δ H p M) : F.departures k r N B δ H p M := by
  obtain ⟨h0, E, g, ok, h1, h2⟩ := h
  refine ⟨h0, E, g, ok, fun A hA => h1 A (departure_wide hA), fun ε hε => ?_⟩
  obtain ⟨R, hR, h3⟩ := h2 ε hε
  exact ⟨R, hR, fun A D hA hD => h3 A D (departure_wide hA) (departure_wide hD)⟩

end IGBlueprint.Lib.N11_3Wid
