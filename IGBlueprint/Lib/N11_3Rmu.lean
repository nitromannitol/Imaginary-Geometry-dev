import IGBlueprint.Lib.N11_3RmuDep
import IGBlueprint.Lib.N14_1FinTrcRomMkv
import IGBlueprint.Lib.N11_3RmuDef

/-!
# Node 11.3 with the repaired clause for the room after a rear segment

`departuresWRt Rt`, `N11_3WRt Rt`: the texts of `departuresW` (`N11_4GateDefs`) and `N11_3WR` (`S2_WallChangeB`) with
any relation `Rt` in place of `Tube.beyond` in `F.openRoute A r δ c`. `n11_3WRt`: true for every `Rt` with the first fact on chords.
`n11_3WU`: the case `Rt = beyondU`, without hypotheses.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_3Rmu

open IGBlueprint IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N14_1FinTrcRom (beyondU markovU)

section
variable (Rt : Tube → ChordData → (Side → ℝ) → ℝ → Curve → Prop)

/-- `departuresW` with `Rt` in place of `Tube.beyond` in `BoxData.openRoute`. -/
def departuresWRt (F : BoxData) (k : ℝ) (r : Side → ℝ) (N : ℕ) (B δ H p M : ℝ) :=
  IsFiniteMeasure (F.base k) ∧
  ∃ (E : ChordData → Curve → Measure OutsideAux)
    (g : Comparison 1 → BoxRecord → ℝ) (ok : Comparison 1 → Set BoxRecord),
    (∀ A, departureW F A r N B δ H →
      Measurable (E A.alt.d) ∧ Measurable (g A) ∧
      (∀ᵐ c ∂F.base k, E A.alt.d c univ ≤ 1 ∧
        ((∀ u, F.rear u → F.segment u = c → Rt F.outer A.alt.d.reverse (r ∘ Side.opp) δ u) →
          p ≤ (E A.alt.d c).real univ)) ∧
      (∀ᵐ x ∂F.ambient k A E, x ∈ ok A ∧ F.admitted x) ∧
      (∀ x ∈ ok A, |g A x| ≤ M) ∧
      F.restores k A (weight (F.ambient k A E) (Real.exp ∘ g A))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ A D, departureW F A r N B δ H → departureW F D r N B δ H →
        A.alt.d = D.alt.d → A.agrees D R → ∀ x ∈ ok A ∩ ok D, |g A x - g D x| < ε

/-- `N11_3WR` with `departuresWRt Rt` in place of `departuresW`. -/
def N11_3WRt : Prop :=
  ∀ (k δ B H : ℝ), ordinary k → 0 < δ → 0 < B → 0 < H →
    ∀ (N : ℕ) (r : Side → ℝ), (∀ s, -2 < r s) → ∀ (F : BoxData), N11_4R.boxValid F N H →
    F.fixed.launch ∉ F.box.w →
    ∃ p M : ℝ, 0 < p ∧ 0 < M ∧
      arrivalsW F k r N B δ H p M ∧ departuresWRt Rt F k r N B δ H p M
end

variable {Rt : Tube → ChordData → (Side → ℝ) → ℝ → Curve → Prop} {F : BoxData} {k δ B H p p' M M' : ℝ} {N : ℕ}
  {r : Side → ℝ}

/-- `boxValid` has the content of `BoxData.valid`: the words of the shared main already have the wider crossings. -/
theorem valid_of_boxValid (h : N11_4R.boxValid F N H) : F.valid N H := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun c hc => h8 c hc, h9⟩

/-- For a positive tolerance the wider gates of 11.3 are those of the shared words. -/
theorem valid'_of {n : ℕ} {C : Comparison n} (hd : 0 < δ) (h : Comparison.validW C N B δ) :
    N11_1Wid.Comparison.valid' C N B δ := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨a, b, c, fun t => ?_, e⟩
  obtain ⟨p, q, g, rest⟩ := d t
  refine ⟨p, q, fun i => ?_, rest⟩
  obtain ⟨g1, g2, g3, g4, x, hx, g5⟩ := g i
  exact ⟨g1, g2, g3, g4, x, hx, (lt_min hd one_pos).trans_le hx.1, g5⟩

theorem departure'_of {A : Comparison 1} (hd : 0 < δ) (h : departureW F A r N B δ H) : N11_3Wid.departure' F A r N B δ H := by
  obtain ⟨a, b, c, d, e, f, E, g, rest⟩ := h
  exact ⟨valid'_of hd a, b, c, d, e, f, E, valid'_of hd g, rest⟩

theorem arrival'_of {A : Comparison 2} (hd : 0 < δ) (h : arrivalW F A r N B δ H) : N11_3Wid.arrival' F A r N B δ H :=
  ⟨valid'_of hd h.1, h.2⟩

theorem arrivalsW_of (hd : 0 < δ) (h : N11_3Wid.arrivals' F k r N B δ H p M) : arrivalsW F k r N B δ H p M := by
  obtain ⟨g, ok, h1, h2⟩ := h
  refine ⟨g, ok, fun A hA => h1 A (arrival'_of hd hA), fun ε hε => ?_⟩
  obtain ⟨R, hR, h3⟩ := h2 ε hε
  exact ⟨R, hR, fun A D hA hD => h3 A D (arrival'_of hd hA) (arrival'_of hd hD)⟩

/-- From the wider gates to the shared words, with smaller `p` and larger `M`. -/
theorem departuresWRt_of (hd : 0 < δ) (h : departuresR Rt F k r N B δ H p M) (hp : p' ≤ p) (hM : M ≤ M') :
    departuresWRt Rt F k r N B δ H p' M' := by
  obtain ⟨h0, E, g, ok, h1, h2⟩ := h
  refine ⟨h0, E, g, ok, fun A hA => ?_, fun ε hε => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1 A (departure'_of hd hA)
    exact ⟨a1, a2, a3.mono fun c hc => ⟨hc.1, fun h => hp.trans (hc.2 h)⟩, a4, fun c hc => (a5 c hc).trans hM, a6⟩
  · obtain ⟨R, hR, h3⟩ := h2 ε hε
    exact ⟨R, hR, fun A D hA hD => h3 A D (departure'_of hd hA) (departure'_of hd hD)⟩

/-- **Node 11.3, for every clause with the first fact on chords.** -/
theorem n11_3WRt (hMk : MarkovR Rt) : N11_3WRt Rt := by
  intro k δ B H hk hd hB _ N r hr F hF hq
  have hf := valid_of_boxValid hF
  obtain ⟨p, M, hp, hM, h1⟩ := N11_3Wid.arrivals k δ B H hk hd hB N r hr F hf
  obtain ⟨p', M', hp', _, h2⟩ := departuresR_of Rt N11_3Fin.markov hMk N11_3Fin.reverse k δ B H hk hd hB N r hr F hf hq
  exact ⟨min p p', max M M', lt_min hp hp', lt_max_of_lt_left hM,
    arrivalsW_of hd (N11_3Wid.arrivals_mono h1 (min_le_left _ _) (le_max_left _ _)),
    departuresWRt_of hd h2 (min_le_right _ _) (le_max_right _ _)⟩

/-- **Node 11.3 with the repaired clause.** No hypotheses. -/
theorem n11_3WU : N11_3WU := n11_3WRt markovU

end IGBlueprint.Lib.N11_3Rmu
