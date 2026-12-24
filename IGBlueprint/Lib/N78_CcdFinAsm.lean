import IGBlueprint.Lib.N78_CcdFinCrs

/-!
# `CutCoding` of node 78.1: the assembly over any measurable family

`solves_ana`: for measurable families of cuts, paths and pairs, the clauses `marked`, `separated`, `stubMark` and `CrsP` together are a projection of
a Borel set along a standard Borel space. The only input is the same statement for `marked`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open IGBlueprint.Piece (PhiC)
open IGBlueprint.Lib.N77_1Fin (Ana)

namespace IGBlueprint.Lib.N78_CcdFin

attribute [-instance] IGBlueprint.curveTopology

/-- The codes: the log map and the disk lift, the two paths with the two edge limits, the two clocks of the stub. -/
abbrev Cod := (Lgp × PhiC) × ((Pth × Pth) × (ℂ × ℂ)) × (Clk × Clk)

theorem cod_std : StandardBorelSpace Cod := by
  have := lgp_std
  have : StandardBorelSpace PhiC := inferInstance
  have : StandardBorelSpace Pth := inferInstance
  have : StandardBorelSpace Clk := inferInstance
  infer_instance

/-- The Borel clauses on the codes. -/
def Bor (I : AnnularCut) (x B : DirectedPair) (w : Cod) : Prop :=
  I.separated ∧ Stb I w.1.1 w.2.2.1 w.2.2.2 ∧ Lk w.2.1.1.1 B.1 ∧ Lk w.2.1.1.2 B.2 ∧ Crs I x w.1.1 w.1.2 w.2.1.1.1 w.2.1.1.2 w.2.1.2.1 w.2.1.2.2

theorem bor_iff (I : AnnularCut) (x B : DirectedPair) : (I.marked ∧ I.separated ∧ I.stubMark ∧ CrsP I x B) ↔
    ∃ w : Cod, (I.marked ∧ Rd I w.1.1 ∧ Ze I w.1.2) ∧ Bor I x B w := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨L, hL⟩ := rd_ex h1
    obtain ⟨ζ, hζ⟩ := ze_ex h1
    obtain ⟨n, hn⟩ := (stb_iff h2 hL).1 h3
    obtain ⟨v, a1, a2, a3⟩ := (crs_iff h1 hL hζ x B).1 h4
    exact ⟨((L, ζ), v, n), ⟨h1, hL, hζ⟩, h2, hn, a1, a2, a3⟩
  · rintro ⟨⟨⟨L, ζ⟩, v, n⟩, ⟨h1, hL, hζ⟩, h2, hn, a1, a2, a3⟩
    exact ⟨h1, h2, (stb_iff h2 hL).2 ⟨n, hn⟩, (crs_iff h1 hL hζ x B).2 ⟨v, a1, a2, a3⟩⟩

variable {Ω : Type} [MeasurableSpace Ω]

theorem bor_meas {I : Ω → AnnularCut} (hI : Measurable I) {x B : Ω → DirectedPair} (hx : Measurable x) (hB : Measurable B) :
    MeasurableSet {z : Ω × Cod | Bor (I z.1) (x z.1) (B z.1) z.2} := by
  have i1 : Measurable fun z : Ω × Cod => I z.1 := hI.comp measurable_fst
  have x1 : Measurable fun z : Ω × Cod => x z.1 := hx.comp measurable_fst
  have b1 : Measurable fun z : Ω × Cod => B z.1 := hB.comp measurable_fst
  have c : Measurable fun z : Ω × Cod => z.2 := measurable_snd
  have hd := Piece.measurable_driver.comp i1
  have hf := Piece.measurable_force.comp i1
  have h1 : MeasurableSet {z : Ω × Cod | (I z.1).separated} :=
    (measurableSet_lt measurable_const (hf.sub hd)).inter (measurableSet_lt (hf.sub hd) measurable_const)
  exact h1.inter ((stb_meas i1 c.fst.fst c.snd.snd.fst c.snd.snd.snd).inter ((lk_meas c.snd.fst.fst.fst b1.fst).inter ((lk_meas c.snd.fst.fst.snd b1.snd).inter
    (crs_meas i1 x1 c.fst.fst c.fst.snd c.snd.fst.fst.fst c.snd.fst.fst.snd c.snd.fst.snd.fst c.snd.fst.snd.snd))))

/-- **The clauses of the cut and of the crossing pair are a projection of a Borel set.** -/
theorem solves_ana (hM : Ana fun I : AnnularCut => I.marked) {I : Ω → AnnularCut} (hI : Measurable I) {x B : Ω → DirectedPair} (hx : Measurable x)
    (hB : Measurable B) : Ana fun ω => (I ω).marked ∧ (I ω).separated ∧ (I ω).stubMark ∧ CrsP (I ω) (x ω) (B ω) := by
  have := cod_std
  have h1 : Ana fun z : Ω × Cod => (I z.1).marked ∧ Rd (I z.1) z.2.1.1 ∧ Ze (I z.1) z.2.1.2 :=
    (read_ana hM).comp (f := fun z : Ω × Cod => (I z.1, z.2.1.1, z.2.1.2)) ((hI.comp measurable_fst).prodMk (measurable_snd.fst.fst.prodMk measurable_snd.fst.snd))
  exact (Ana.ex (h1.and (.of_meas (measurableSet_setOfPred.1 (bor_meas hI hx hB))))).congr fun ω => (bor_iff (I ω) (x ω) (B ω)).symm

end IGBlueprint.Lib.N78_CcdFin
