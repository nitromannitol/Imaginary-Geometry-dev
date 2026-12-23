import IGBlueprint.Lib.N48_6FinCov
import IGBlueprint.Lib.N48_4FinCat
import IGBlueprint.Lib.N40_4FinCts

/-!
# Node 48.6: the walls in almost every realization, and the concatenation in every section

`str_ae`: the two walls share no arc, also if the upper wall is the next sheet of the lower one; the ray of angle `π` runs between them.
`shf_ae`: a whole period moves both walls by one sheet. `realStep`, `secStep`, `pathStep`: three of the steps.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N48_6Fin

open IGBlueprint IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below below_of_up below_of_down)
open IGBlueprint.Lib.N36_2Fin (dl scaled_dl sheet_I sheet_arg)
open IGBlueprint.Lib.N34_5Fin (sheet_pos)
open IGBlueprint.Lib.N40_3Fin (wl base_part sigma_facts)
open IGBlueprint.Lib.N40_4Fin (walls ae_two ae_origin_line ae_nice_origin ray_turned wall_off sector_shift wl_eq)

variable {K : ℝ} {p : Seed} {l : Lens} {g : PlaneField} {a c : Passage}

/-- A common point of two ordered lines is on each line between them. -/
theorem on_mid {f m g : ℝ → ℂ} (hf : ProperLine f) (hm : ProperLine m) (hg : ProperLine g) (h1 : Below f m) (h2 : Below m g) {z : ℂ}
    (a1 : z ∈ range f) (a2 : z ∈ range g) : z ∈ range m := by
  obtain ⟨s, rfl⟩ := a1
  obtain ⟨t, ht⟩ := a2
  rcases tri hm (f s) with h | h | h
  · exact absurd h (ht ▸ h2.up hg t)
  · exact h
  · exact absurd h (h1.down hf s)

/-- **The two walls.** -/
theorem str_ae (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, Str (wallLines p (sectorWalls p x.rep)).1 (wallLines p (sectorWalls p x.rep)).2 := by
  have hk := N40_2Rep.sector_q_lt hp
  have hg := hp.2.2.1
  obtain ⟨hσ, hr⟩ := sigma_facts hp
  have hrσ : π ≤ p.r / p.σ := (le_div_iff₀ hσ).2 hr
  have hπ := Real.pi_pos
  filter_upwards [ae_two hp, ae_origin_line hp π, base_part hp (θ := π) ⟨by linarith, by linarith⟩,
    wall_off hg hk (α := π/2) (β := π) ⟨by linarith, by linarith⟩, wall_off hg hk (α := π) (β := 3*π/2) ⟨by linarith, by linarith⟩]
    with x a1 a2 a3 a4 a5
  have l2 : ProperLine (wl p π x.rep) := wl_eq a2.1 ▸ a2.1.line
  have b1 : Below (wl p (π/2) x.rep) (wl p π x.rep) := below_of_up a1.lo l2 (by rintro _ ⟨t, rfl⟩; exact (a3 t).1)
  have b2 : Below (wl p π x.rep) (wl p (3*π/2) x.rep) := below_of_down l2 a1.up (by rintro _ ⟨t, rfl⟩; exact (a3 t).2)
  refine ⟨a1.lo, a1.up, a1.le, a1.next, fun u v huv h => a4.1 u v huv ?_, fun u v huv h => a5.2 u v huv ?_⟩
  · intro z hz
    have hz' := h hz
    obtain ⟨t, -, ht⟩ := hz
    exact on_mid a1.lo l2 a1.up b1 b2 ⟨t, ht⟩ hz'
  · intro z hz
    have hz' := h hz
    obtain ⟨t, -, ht⟩ := hz
    exact on_mid a1.lo l2 a1.up b1 b2 hz' ⟨t, ht⟩

/-- One wall on the next sheets. -/
theorem shf_wall (hp : p.sector K) (θ : ℝ) : ∀ᵐ x ∂wpField p.r, ∀ m : ℤ,
    Shf m (sheets p θ (originRay p θ x.rep).sequence 0) (sheets p θ (originRay p θ (shift x.rep (m * p.r))).sequence 0) := by
  filter_upwards [ae_nice_origin hp θ, ray_turned hp θ] with x ⟨e, i, he, hi⟩ a m
  rw [a m, hi, PlaneTurn.addIndex_addIndex]
  refine ⟨?_, ?_, ?_⟩
  · rw [sheet_pos he, sheet_pos he]; exact N36_2Fin.deck_line e _ _ _ (by ring)
  · rw [sheet_I he, sheet_I he]
  · rw [sheet_arg he, sheet_arg he]

/-- **Both walls on the next sheets.** -/
theorem shf_ae (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, ∀ m : ℤ,
    Shf m (wallLines p (sectorWalls p x.rep)).1 (wallLines p (sectorWalls p (shift x.rep (m * p.r)))).1 ∧
    Shf m (wallLines p (sectorWalls p x.rep)).2 (wallLines p (sectorWalls p (shift x.rep (m * p.r)))).2 := by
  filter_upwards [shf_wall hp (π/2), shf_wall hp (3*π/2)] with x h1 h2 m using ⟨h1 m, h2 m⟩

/-- **Almost every realization.** -/
theorem realStep : RealStep := by
  intro K p hK hp
  filter_upwards [str_ae hp, shf_ae hp, N40_4Fin.shapeStep K p hp, chd_ae hK hp] with x a1 a2 a3 a4
  obtain ⟨m, hm⟩ := sector_shift p x
  have hs : sectorShape K p (sectorWalls p (shift x.rep (m * p.r))) := hm ▸ a3
  have h0 : sectorShape K p (sectorWalls p x.rep) := shape_shf hs (a2 m).1.symm (a2 m).2.symm
  refine ⟨h0, a1, a2, fun l hl hls => ?_⟩
  rw [← crd_shf h0 hl m x.rep]
  have h1 := occ_shf h0 (a2 m).1 (a2 m).2 hl
  have h2 := a4 (dl l m) (by show (dl l m).occupied p (sectorWalls p (sectorField p x)); rw [hm]; exact h1) (scaled_dl.2 hls)
  rwa [hm] at h2

/-- **A path through all lenses.** -/
theorem pathStep : PathStep := by
  intro a c T B H
  obtain ⟨s₀, s₁, t₀, t₁, hC, W, W'⟩ := exists_wal H.str H.inc H.all H.one
  exact ⟨_, _, H.run W hC W'⟩

/-- The lenses of a realization. -/
theorem Sct.fam (hK : narrow K) (H : Sct K p g) : ∃ T : Set Lens, (∀ l ∈ T, l.occupied p (sectorWalls p g) ∧ l.scaled) ∧
    Fam (wallLines p (sectorWalls p g)).1 (wallLines p (sectorWalls p g)).2 T (crd K p g) := by
  obtain ⟨T, hT, hall, hone⟩ := exists_pick H.shape
  exact ⟨T, hT, H.str, fun l hl => (hT l hl).1.1, hall, hone, fun l hl => (H.shape.2.2.2.2.2.2 hK.2).2 _ (hT l hl).1.1.2.1,
    fun l hl => H.chd l (hT l hl).1 (hT l hl).2⟩

/-- **The concatenation in every section**, for a path through the lenses. -/
theorem stg_of (H : Sct K p g) {T : Set Lens} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ}
    (hT : ∀ l ∈ T, l.occupied p (sectorWalls p g) ∧ l.scaled)
    (R : Run (wallLines p (sectorWalls p g)).1 (wallLines p (sectorWalls p g)).2 T (crd K p g) φ S) : Stg K p g S := by
  refine ⟨R.cS, R.top, R.bot, fun j => ?_⟩
  obtain ⟨h1, h2⟩ := H.shf j
  refine concat_of (shape_shf H.shape h1 h2) (R.deck h1 h2 fun l hl => ?_) fun l hl => ?_
  · exact crd_shf H.shape (hT l hl).1 j g
  · have h3 := occ_shf H.shape h1 h2 (hT _ hl).1
    have h4 := scaled_dl (j := j).2 (hT _ hl).2
    rw [dl_neg'] at h3 h4
    exact ⟨h3, h4⟩

/-- **The concatenation in every section.** -/
theorem secStep : SecStep := by
  intro K p g hK hp H
  obtain ⟨T, hT, hF⟩ := H.fam hK
  obtain ⟨φ, S, R⟩ := pathStep _ _ _ _ hF
  exact ⟨S, stg_of H hT R⟩

end IGBlueprint.Lib.N48_6Fin
