import IGBlueprint.Lib.N11_4ShaLau
import IGBlueprint.Lib.N11_4ShaFre

/-! # Node 11.4, `ReadyStep`: a state of the walk is ready -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sha
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N11_4Sdm (Ready Pt)
open IGBlueprint.Lib.N11_4Sdj (Before)

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {w : Wall} {φ : SphereMap} {n : ℕ} {B : ℝ} {Dm : ℝ} {u : Curve × Curve} {m : Curve} {z : Pt}

theorem live_ready (H : N11_4Sch.Site Φ Dm) (hmid : x ∈ Φ.mids false) (hy : Before Φ y) (hdm : Φ.i = true → y = default) (b : Bd Φ w φ n B x y)
    (Z : Live Φ w φ x y u m z) : Ready Φ (4 * n + 2) (|avoid Φ.k| + B + 2) z := by
  obtain ⟨⟨e1, e2, e3, e4⟩, W, hl, hT, M⟩ := Z
  obtain ⟨zx, zy, μ, zu, zm, d⟩ := z
  subst e1 e2 e3 e4
  have hx : Middle zx := hmid.1
  have L := lane_of hx b.bed
  rcases M with ⟨rfl, hbx, hm, c, z', b', U⟩ | ⟨rfl, -, F, c, R, hr, e, rfl⟩
  · obtain ⟨h, S⟩ := N11_4Sdg.runs_st H.hk b.bed.valid U.runs
    have tr : (way zu zm).trace = φ '' c.past.trace ∪ z'.trace := by
      have V := wall_of H.geo H.hp hx b.bed
      have D : N11_4Sdo.DrawnV (frs Φ) zx zy (way zu zm) d w h φ (φ '' half) c z' b' :=
        ⟨⟨L.chart, L.inj, L.sub, L.comp, L.base, L.goal, L.banks⟩, ⟨V.on, V.off⟩, S, U.stroke⟩
      rw [(D.trace (Φ := frs Φ) H.hk.1).1, show (strokePath φ c).trace = _ from (map_facts S.trav.walk.sub L.chart.2).2.2]
    have K : Pas Φ Dm zx zy w φ n B h c :=
      ⟨H.hk, H.hp, H.geo, H.ok, hy, hx, b, S, W.off.mono_left (by rw [tr]; exact subset_union_left)⟩
    exact fre_ready K H.base₀ hmid hdm W hl hT hbx hm U (N11_4Sdv.tidy_bdd H.hk b.bed.valid b.bdd U.runs φ)
  · obtain ⟨h, S⟩ := N11_4Sdg.runs_st H.hk b.bed.valid R
    have K : Pas Φ Dm zx zy w φ n B h c :=
      ⟨H.hk, H.hp, H.geo, H.ok, hy, hx, b, S, W.off.mono_left (by rw [← e]; exact (map_facts S.trav.walk.sub L.chart.2).2.2.superset)⟩
    exact lau_ready K H.base₀ hmid hdm W hl hT F hr e (N11_4Sdv.tidy_bdd H.hk b.bed.valid b.bdd R φ)

/-- **A state is ready**, for both walks and both modes. -/
theorem readyStep (i : Bool) (k : ℝ) (p : Profile) : ReadyStep i k p := by
  intro n B _ _ _
  refine Eventually.of_forall fun L A _ J₀ J₁ _ _ s => ⟨(4 * n + 2, |avoid k| + B + 2), 0, fun C D D₀ D₁ => ?_⟩
  intro Φ H x y w φ u m z hmid hy hdm b Z
  exact live_ready H hmid hy hdm b Z

end IGBlueprint.Lib.N11_4Sha
