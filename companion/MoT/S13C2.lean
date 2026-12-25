import MoT.S13C1
import MoT.S13C2J

/-!
# 13.C2: the sectors of a fan are measurable (text §13, first paragraph)

`measurable_sector` (part J, deterministic): on every Borel set `G` of curves with good walls the sectors are Borel functions
of the labelled chain. Here `G` is chosen of full measure; that almost every fan has good walls is clause 1 of 13.C1
(`S13C1.walls_geometry`).

Proof: a piece is written as a point of a Polish space (its chart on the closed half-plane, normalized at a given point, and
the times on the two walls). "Is the code of a piece" is a Borel relation, by the Borel Riemann maps of 5.M2. Between good
walls the code is unique (13.C0), so by Lusin and Souslin it is a Borel function of the walls, and the field in the chart is
Borel by 5.M6. The components are numbered by a dense sequence, and the order of the pieces is realized by real labels.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set IGBlueprint

namespace MoT.S13C2

/-- **13.C, second half: the sectors are measurable** (`17-splits.tex` 4 to 15): `S13C2.sectors_measurable`. There is a Borel set `G` of fans
of full measure, all with good walls, such that on the chains with different labels and with fans in `G` every sector is a Borel
function. -/
theorem sectors_measurable {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {n : ℕ} (v : Fin (n + 1) → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ G : Set (Fin n → Curve), MeasurableSet G ∧ (∀ᵐ c ∂fanLaw γ v, c ∈ G) ∧ (∀ c ∈ G, ∀ i, S13C0.GoodWalls (walls i c)) ∧
      ∀ i, Measurable fun r : {r : RawChain (Dec hWin n) // S13C0.Labelled r ∧ ∀ j l h c, r j = some (l, h, c) → c ∈ G} =>
        sector γ i r.1 := by
  have h : ∀ᵐ c ∂fanLaw γ v, ∀ i, S13C0.GoodWalls (walls i c) := (S13C1.walls_geometry hγ v hv).mono fun _ hc => hc.1
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hG : ∀ c ∈ Nᶜ, ∀ i, S13C0.GoodWalls (walls i c) := fun c hc => by
    by_contra hn
    exact hc (hN hn)
  exact ⟨Nᶜ, hNm.compl, compl_mem_ae_iff.2 h0, hG, measurable_sector γ hNm.compl hG⟩

end MoT.S13C2
