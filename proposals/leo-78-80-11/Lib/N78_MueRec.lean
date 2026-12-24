import IGBlueprint.Lib.N78_MytSec
import IGBlueprint.Lib.N78_MueFrm
import IGBlueprint.Lib.N78_MugEx
import IGBlueprint.Lib.N78_MuaPtx
import IGBlueprint.Lib.N78_MxsEnd

/-!
# Node 78.1, `pair_agree_boundary`: `RecStep`, `CleanStep`

`heldTurn'_exists`, `heldTurn'_unique`, `heldTurn'_fits`: every chamber has exactly one turn, and it fits the walls. `heldTurn'_iff`: without segments of the bank
it is the turn from the secants. `recStep`: every chamber has a word and a turn, every pocket a turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mue

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N79_1RulWal
open IGBlueprint.Lib.N78_Mua (Reg H_open' real_bot base_reg arc_const lift_I)

variable {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}

/-- **`CleanStep` holds** (the clause of `Pocket`). -/
theorem cleanStep : CleanStep := fun I _ X _ _ => N78_Mua.cleanBank I X.2

/-- **A turn which fits is `-π/2` on every arc of the bank.** -/
theorem fits_bank (hb : NoBank A) (hI : I.marked) (hA : HeldPath I A second) (hD : D ∈ I.disks A second) {τ : ℂ → ℝ} (hτ : Lift H (localCoord D.chart) τ)
    (hF : FitsWalls I A second D τ) {x : ℝ} (hx : x ≠ 0) (harc : ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ I.base) :
    Tendsto τ (𝓝[H] (x : ℂ)) (𝓝 (-(π / 2))) := by
  have hU : D.U ⊆ I.strip := by
    obtain ⟨w, -, e⟩ := hD.1
    exact fun y hy => (connectedComponentIn_subset _ _ (e ▸ hy)).1
  obtain ⟨T, -, -, -, -, -, -, E, hE⟩ := hF
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 (harc.eventually_nhds.and (isOpen_ne.mem_nhds hx : ∀ᶠ ξ in 𝓝 x, ξ ≠ 0))
  obtain ⟨k, hk⟩ := arc_const (T := Metric.ball x δ) (ψ := fun z => Complex.I * localCoord D.chart z) (θ := fun z => τ z + π / 2)
    (convex_ball x δ).isPreconnected (lift_I hτ) fun t ht => by
      obtain ⟨y, -, h2⟩ := base_reg hD.2.1 hU (h1 t ht).1; exact ⟨_, h2⟩
  obtain ⟨ξ, hξ, hξE⟩ : ∃ ξ ∈ Metric.ball x δ, ξ ∉ E :=
    (E.finite_toSet.countable.dense_compl ℝ).inter_open_nonempty _ Metric.isOpen_ball ⟨x, Metric.mem_ball_self hδ⟩
  obtain ⟨e, he⟩ : ∃ e : Side, ξ ∈ e.ray := by
    rcases lt_or_gt_of_ne (h1 ξ hξ).2 with h | h
    · exact ⟨.left, by simpa [Side.ray, Side.sign] using h⟩
    · exact ⟨.right, by simpa [Side.ray, Side.sign] using h⟩
  have key : Tendsto τ (𝓝[H] (ξ : ℂ)) (𝓝 (-(π / 2))) := by
    rcases hE e ξ he hξE with ⟨hr, -⟩ | ⟨y, -, -, ht, -⟩ | ⟨y, ⟨h5, -⟩, -⟩
    · exact (no_rail hb hI hA hD (h1 ξ hξ).1 hr).elim
    · exact ht
    · obtain ⟨z, hz, h6⟩ := (h1 ξ hξ).1.self_of_nhds
      rw [h5] at h6
      have h7 := congrArg Complex.re (N79_1RulHld.pt_emb.injective h6)
      have h8 : z.re = 0 := hz
      rw [h8] at h7
      have := hI.2.2.2.1
      simp at h7; linarith
  have b := real_bot ξ
  have h2 := tendsto_nhds_unique (hk ξ hξ) (key.add_const (π / 2))
  have h3 := (hk x (Metric.mem_ball_self hδ)).sub_const (π / 2)
  rw [h2] at h3
  refine (h3.congr fun z => ?_).trans_eq (congrArg 𝓝 ?_) <;> ring

/-- **Every chamber has a turn**, with the third alternative. -/
theorem heldTurn'_exists (hI : I.marked) (hA : HeldPath I A second) (hb : NoBank A) (hD : D ∈ I.disks A second) :
    ∃ τ, HeldTurn' I (I.pieces A second).1 (I.pieces A second).2 D τ := by
  obtain ⟨⟨τ, h1, h2, h3⟩, -⟩ := secant_core hI hA hD
  refine ⟨τ, ?_⟩
  by_cases hR : SideReached I (I.pieces A second).1 (I.pieces A second).2 D
  · exact .inl (h3 hR)
  by_cases hB : ∃ x : ℝ, x ≠ 0 ∧ ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ I.base
  · exact .inr (.inl ⟨hR, h1.1, hB, fun x hx harc => fits_bank hb hI hA hD h1.1 h2 hx harc⟩)
  · exact .inr (.inr ⟨hR, hB, h1⟩)

/-- **It is unique.** -/
theorem heldTurn'_unique (hI : I.marked) (hA : HeldPath I A second) (hD : D ∈ I.disks A second) {τ τ' : ℂ → ℝ}
    (h : HeldTurn' I (I.pieces A second).1 (I.pieces A second).2 D τ) (h' : HeldTurn' I (I.pieces A second).1 (I.pieces A second).2 D τ') :
    EqOn τ τ' QuantumZipper.H :=
  N78_Mua.turnStep_low N78_Mxs.sideLowerStep I hI A second hA D hD τ τ' h h'

/-- **It fits the walls.** -/
theorem heldTurn'_fits (hI : I.marked) (hA : HeldPath I A second) (hb : NoBank A) (hD : D ∈ I.disks A second) {τ : ℂ → ℝ}
    (h : HeldTurn' I (I.pieces A second).1 (I.pieces A second).2 D τ) : FitsWalls I A second D τ := by
  rcases h with h | ⟨-, h⟩ | ⟨-, -, h⟩
  · exact chart_fits hI hA hD h
  · exact fit_of_pocketTurn hI hA hb hD h
  · exact secant_fits hI hA hD h

theorem lift_congr {f : ℂ → ℂ} {τ τ' : ℂ → ℝ} (h : EqOn τ τ' H) (hL : Lift H f τ) : Lift H f τ' :=
  ⟨hL.1.congr fun z hz => (h hz).symm, fun z hz => h hz ▸ hL.2 z hz⟩

theorem secant_congr {B : Curve} {τ τ' : ℂ → ℝ} (h : EqOn τ τ' H) (hS : SecantTurn I B D τ) : SecantTurn I B D τ' := by
  obtain ⟨h1, T, h2, h3, h4⟩ := hS
  exact ⟨lift_congr h h1, T, h2, fun z hz => h hz ▸ h3 z hz, h4⟩

/-- **Without segments of the bank the corrected turn is the turn from the secants**, for every chamber. -/
theorem heldTurn'_iff (hI : I.marked) (hA : HeldPath I A second) (hb : NoBank A) (hD : D ∈ I.disks A second) {τ : ℂ → ℝ} :
    HeldTurn' I (I.pieces A second).1 (I.pieces A second).2 D τ ↔ SecantTurn I (I.pieces A second).1 D τ := by
  obtain ⟨⟨τ₀, h1, h2, h3⟩, -⟩ := secant_core hI hA hD
  have key : ∀ {σ : ℂ → ℝ}, EqOn τ₀ σ H → HeldTurn' I (I.pieces A second).1 (I.pieces A second).2 D σ := fun {σ} e => by
    have h1' := secant_congr e h1
    by_cases hR : SideReached I (I.pieces A second).1 (I.pieces A second).2 D
    · obtain ⟨c1, E, c2, c3, Φ, α, c4, c5⟩ := h3 hR
      refine .inl ⟨h1'.1, E, c2, c3, Φ, α, c4, fun x hx harc => (c5 x hx harc).congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)⟩
      show τ₀ z - _ = σ z - _; rw [e hz]
    by_cases hB : ∃ x : ℝ, x ≠ 0 ∧ ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ I.base
    · exact .inr (.inl ⟨hR, h1'.1, hB, fun x hx harc => fits_bank hb hI hA hD h1'.1 (fitsWalls_congr e h2) hx harc⟩)
    · exact .inr (.inr ⟨hR, hB, h1'⟩)
  exact ⟨fun h => secant_congr (heldTurn'_unique hI hA hD (key fun _ _ => rfl) h) h1, fun h => key (secant_unique hI hA hD h1 h)⟩

/-- `RecStep` with the text of the corrected turn written out (the same as `RecStep`). -/
def RecStep' : Prop := ∀ p : PairParameters, p.good → ∀ I : AnnularCut, I.marked → ∀ (A : Curve) (second : Bool), HeldPath I A second → NoBank A →
  (∀ D ∈ I.disks A second, ∃ v τ, ChamberWord p I A second D v ∧ HeldTurn' I (I.pieces A second).1 (I.pieces A second).2 D τ) ∧
    (second = false → ∀ r D, E3.Pocket I A r D → ∃ τ, PocketTurn I D τ)

/-- **`RecStep'` holds**: every chamber has a word and a turn, every pocket a turn. -/
theorem recStep' : RecStep' := by
  intro p hp I hI A second hA hb
  refine ⟨fun D hD => ?_, fun hs r D hP => ?_⟩
  · obtain ⟨τ, hτ⟩ := heldTurn'_exists hI hA hb hD
    by_cases hE : Disjoint (closure D.U) I.oneEdge
    · exact ⟨_, τ, .inl ⟨hE, rfl⟩, hτ⟩
    · have hE := Set.not_disjoint_iff_nonempty_inter.1 hE
      obtain ⟨v, h1, h2⟩ := E3.terminalWord_exists p hp I hI A second hA D hD hE
      exact ⟨v, τ, .inr ⟨hE, h1, h2⟩, hτ⟩
  · subst hs
    exact E3.pocketTurn_exists I hI A hA r D hP

/-- **`RecStep` holds**, in its name and words, without a hypothesis. -/
theorem recStep : RecStep := recStep'

end IGBlueprint.Lib.N78_Mue
