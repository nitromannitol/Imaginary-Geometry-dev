import IGBlueprint.Lib.N11_4SriFin
import IGBlueprint.Lib.N11_4SqeTop

/-! # Node 11.4, the middle of a walk: `CodeStep`

`codeStep`: **the states which are about to draw a stroke are a Borel family over an analytic set, for all copies.** -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sri
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sda
open Strand (Based)
open IGBlueprint.Lib.N11_4Sdj (Place place_of Short shortStep)

theorem codeStep {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) : N11_4Sqf.CodeStep N11_4Gek.AdmUsedK i k p := by
  refine Eventually.of_forall fun L A hA J₀ J₁ B₀ B₁ s N₀ b₀ N B δ H hB hδ => ?_
  have hv : ∀ e, (A e).valid p e L := hA.1.1.redraw.1
  have sh : ∀ {e : End} {J : Junction}, Based p L A e J → ∃ M, e.wallValue (p.wall s) ≠ 0 → Short J s M := fun {e J} B => by
    by_cases h : e.wallValue (p.wall s) = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨M, hM⟩ := shortStep J B.ok s (by rw [B.at_, B.prof]; exact h)
      exact ⟨M, fun _ => hM⟩
  obtain ⟨M₀, m₀⟩ := sh B₀
  obtain ⟨M₁, m₁⟩ := sh B₁
  refine ⟨80 * L + |M₀| + |M₁|, fun C D D₀ D₁ => ?_⟩
  intro Φ ok
  have P : Place Φ := place_of (Φ := Φ) hv B₀ B₁ m₀ m₁ le_rfl ok
  have big : 40 * L < D := by
    have h0 : 0 < L := P.geo.pos
    have h2 : 80 * L + |M₀| + |M₁| ≤ D := ok.deep
    linarith [abs_nonneg M₀, abs_nonneg M₁]
  exact codeAt (Dm := 80 * L + |M₀| + |M₁|) ⟨hk, hp, h1, P.geo, big, B₀, B₁, ok⟩

end IGBlueprint.Lib.N11_4Sri
