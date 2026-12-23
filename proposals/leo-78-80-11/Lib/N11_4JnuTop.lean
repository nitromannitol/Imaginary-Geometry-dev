import IGBlueprint.Lib.N11_4JnuPrt
import IGBlueprint.Lib.N11_4JnuRdm
import IGBlueprint.Lib.N11_4RdmTop

/-!
# Node 11.4, the join with the repaired rear clause `beyondU`: the node from the parts

`protected_longer_left` of `N11_4JnRec`, `redraw_record_leftC` and `n11_4_ofC` of `N11_4RdmTop`.
Copies with these replacements: `openRoute` becomes `openRouteU`, `Supported` becomes `SupportedU`, `DepartureStmt` becomes
`DepartureStmtU`, and the theorems on 11.3 are those with `beyondU`. The names are the old ones, the name space is new.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Jnu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.Lib.N11_3Rmu (DepartureStmtU openRouteU_mono SingleWU N11_3WU)
open IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Rec IGBlueprint.R11w.Wall IGBlueprint.Root11_4Redraw
open IGBlueprint.R11w.Jn IGBlueprint.R11w.Rdm


/-- **The comparison with the longer tubes**, with all proved parts put in. -/
theorem protected_longer_left (hdep : DepartureStmtU) (harr : ArrivalLocalStmt) (hmid : MiddleStmt)
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) (hU : ReadingsUp k p) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Protected.Admissible p L A →
      ∃ M D₀ : ℝ, 0 < M ∧ 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
          ∀ S : Set Curve, MeasurableSet S →
            p.reference k (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) ≤
              ENNReal.ofReal M * p.reference k (C.mTest L D out true ∩ C.middle L D out ⁻¹' S) :=
  protected_longer (N11_3Rmu.singleWU N11_3Rmu.n11_1W N11_3Rmu.n11_3WU) k hk p
    (protected_stroke hk p hdep harr hmid (pieces_ok hp hk) (readPieces_of (readings_left hk hp hw hU)))

/-- `Jn.redraw_record_leftT` without a hypothesis on the redrawn pieces. -/
theorem redraw_record_leftC (hdep : DepartureStmtU) (harr : ArrivalLocalStmt) (hmid : MiddleStmt)
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (hU : Lib.N11_4ProtectedStroke.ReadingsUp k p) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, R11w.Redrawn.Admissible0 p L A →
      ∃ D₀ : ℝ, 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
          ∀ w ∈ C.wTest p L D, ∀ S : Set Curve, MeasurableSet S →
            p.reference k (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) = 0 →
            p.redraw k (shields w) (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) = 0 :=
  redraw_record_of_wallsC hdep harr hmid Lib.N11_3Rmu.n11_1W Lib.N11_3Rmu.n11_3WU k hk p hp hw
    (R11w.Wall.pastOk hk hp hw (Lib.N11_4ProtectedStroke.pieces_ok hp hk)) (readPieces0_left hk hp hw hU)
    R11w.Wall.wallChange

/-- **Node 11.4 from the statements which are left**: `Jn.n11_4_of` without the hypothesis on the redrawn pieces. -/
theorem n11_4_ofC {Adm : Profile → ℝ → Scheme → Prop}
    (hAdm : ∀ {p L A}, Adm p L A → Lib.N11_4Protected.Admissible p L A)
    (hS : SchemeFor Adm) (hWalk : WalkFor Adm) (hRedraw : RedrawFor Adm) (hDens : DensityRecord)
    (hdep : DepartureStmtU) (harr : ArrivalLocalStmt) (hmid : MiddleStmt)
    (hU : ∀ k p, ordinary k → p.valid → p.one = none → Lib.N11_4ProtectedStroke.ReadingsUp k p)
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∃ (n : ℕ) (a : Fin n → ℝ), coversGates a ∧
      ∀ᶠ L : ℝ in atTop, ∀ T : End → BandTests,
        (∀ e, (T e).valid p e 40 L (fun i => a i * L)) →
        ∃ A : Scheme,
          (∀ e, (A e).valid p e L ∧ (A e).covers p e L (T e)) ∧
          Factorization A p k L := by
  obtain ⟨n, a, ha, hT⟩ := hS k hk p hp hw
  refine ⟨n, a, ha, ?_⟩
  filter_upwards [hT, eventually_gt_atTop (0:ℝ), hWalk Lib.N11_3Rmu.n11_1W Lib.N11_3Rmu.n11_3W k hk p hp hw,
    hRedraw Lib.N11_3Rmu.n11_1W Lib.N11_3Rmu.n11_3W k hk p hp hw, hDens k hk p hp hw,
    protected_longer_left hdep harr hmid k hk p hp hw (hU k p hk hp hw),
    redraw_record_leftC hdep harr hmid k hk p hp hw (hU k p hk hp hw)]
    with L hT L0 hW hR hd hl hr T Tv
  obtain ⟨A, hA, hcov⟩ := hT T Tv
  have hA' := hAdm hA
  refine ⟨A, fun e => ⟨hA'.1 e, hcov e⟩, factorization_of L0 ?_⟩
  obtain ⟨Mw, Dw, Gw, mw, dw, fw, lw⟩ := hW A hA
  obtain ⟨Mr, Dr, Gr, mr, dr, fr, lr⟩ := hR A hA
  obtain ⟨M1, D1, m1, d1, f1⟩ := hl A hA'
  obtain ⟨M2, D2, m2, d2, f2⟩ := hd A ⟨hA'.1, hA'.2.1⟩
  obtain ⟨D3, d3, f3⟩ := hr A ⟨hA'.1, hA'.2.1⟩
  have m0 : 0 < M2 * M1 * M2 := mul_pos (mul_pos m2 m1) m2
  set M := 1 + Mw + Mr + M2 * M1 * M2 with hM
  have M1' : 1 ≤ M := by linarith
  have eM : M2 * M1 * M2 ≤ M * M := by nlinarith
  refine ⟨M, max (max Dw Dr) (max D1 (max D2 D3)), fun C D =>
    ⟨(Gw C D).B1, (Gr C D).B2, (Gw C D).L1, (Gr C D).L2, (Gw C D).T1, (Gr C D).T2, (Gw C D).finB1, (Gr C D).finB2,
      (Gw C D).finL1, (Gr C D).finL2⟩, by linarith,
    dw.trans_le ((le_max_left _ _).trans (le_max_left _ _)), fun C hC D hD hc => ?_, fun ε hε => ?_⟩
  · simp only [max_le_iff] at hD
    obtain ⟨⟨ew, er⟩, e1, e2, e3⟩ := hD
    refine ⟨card_M L0 hA'.1 C (dw.trans_le ew), walk_mono (fw C hC D ew hc) mw (by linarith),
      redraw_mono (fr C hC D er hc) mr (by linarith), fun out => ?_⟩
    obtain ⟨g, hg, g0, dens⟩ := f2 C hC D e2 hc out
    have hZ : p.weighted k univ ≠ ⊤ := (Lib.N13_4Fin.weight_fin hk hp hw).ne
    have main := one_out hA'.1 C out hZ m1 m2 (f1 C hC D e1 hc out) hg g0 dens eM (by nlinarith)
    exact ⟨main.1, fun w hwT => main.2 w hwT (f3 C hC D e3 hc out w hwT)⟩
  · obtain ⟨R, h1, h2, h3⟩ := ((lw ε hε).and ((lr ε hε).and (eventually_gt_atTop (40*L)))).exists
    refine ⟨R, h3, fun C hC D hD hc => ?_⟩
    simp only [max_le_iff] at hD
    exact ⟨fun x hx z t => h1 C hC D hD.1.1 hc x hx z t, fun z t b => h2 C hC D hD.1.2 hc z t b⟩

end IGBlueprint.R11w.Jnu
