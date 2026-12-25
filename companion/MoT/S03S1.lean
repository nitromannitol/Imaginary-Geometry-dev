import MoT.Item11Def
import MoT.S03S1B

/-!
# Piece 3.S1: item 1.1 of Duplantier, Miller, Sheffield, proved exactly as stated in `Item11.lean`

Text: §3, "Which data are retained" (`paper/parts/05-field.tex`, lines 5 to 67). Only the words `halfDisk`,
`slitDisk` of `Item11` are used here, not its open theorem.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint

namespace MoT.S03S1

/-- **DMS 1.1.** (1) Coordinate changes compose. (2) Equality of surfaces with admissible marks is an equivalence
relation, and a coordinate change keeps marks admissible. (3) The square map takes the half disk onto the slit disk, and
over the one boundary point `1/4` there are two different accesses, which it carries back to `1/2` and `-1/2`. -/
theorem item1_1 (γ : ℝ) (_hγ : γ ∈ Ioo 0 2) :
    (∀ (U V W : Window) (f g : ℂ → ℂ), Conf f V U → Conf g W V → ∀ h : Fld U,
      chg γ W g (chg γ V f h) = chg γ W (f ∘ g) h) ∧
    (∀ n : ℕ, Equivalence fun S T : {S : Srf n // S.Valid} => SameSrf γ S.1 T.1) ∧
    (∀ (n : ℕ) (S : Srf n) (V : Window) (ψ : ℂ → ℂ), S.Valid → ConfOnto ψ V S.dom →
      (S.pull γ V ψ).Valid) ∧
    ConfOnto (fun z => z ^ 2) halfDisk slitDisk ∧
    ∃ F G : Filter ℂ, F ≠ G ∧ IsMark slitDisk F ∧ IsMark slitDisk G ∧
      F ≤ 𝓝 (1 / 4) ∧ G ≤ 𝓝 (1 / 4) ∧
      F.comap (fun z => z ^ 2) ⊓ 𝓟 (points halfDisk) = bdryMark halfDisk (1 / 2) ∧
      G.comap (fun z => z ^ 2) ⊓ 𝓟 (points halfDisk) = bdryMark halfDisk (-1 / 2) :=
  core γ

end MoT.S03S1
