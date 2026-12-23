import IGBlueprint.Lib.N56_1FinDefs
import IGBlueprint.Lib.N55_1FinCnt
import IGBlueprint.Lib.N55_1FinCts
import IGBlueprint.Lib.N55_1FinMss

/-!
# Node 56.1: the counts of the projected strip path from eight on

`Tc b`: a chord has countably many triple points (38.1). It passes to the chords in the lenses as the counts of 55.1 (`tri_ae`), then to the
strip path (`tri_strip`) and to its projection: a point with several sheets in the band is on the walls, where the bound is two (`bandStep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N55_1Fin
open IGBlueprint.Lib.N48_4Fin (crd sgn meas_sgn occ_shf exch_closure)
open IGBlueprint.Lib.N40_4Fin (walls sector_shift)
open IGBlueprint.Lib.N36_2Fin (scaled_dl)

attribute [-instance] curveTopology

variable {K : ℝ} {p : Seed} {g : PlaneField}

/-- Countably many triple points. -/
def Tc (b : Curve) : Prop := {z ∈ closure half | 3 ≤ b.visits z}.Countable

theorem tc_crit (hK : 8 ≤ K) : ∀ᵐ b ∂critical K, Tc b := by
  have h := (N38_1Fin.n38_1 K (criticalPair K) hK (crit_fill (by linarith)) (crit_nonneg hK) half (pt 0) pole id N17_2Close.stripChart_id).2
  rw [chordIn, N19_3Fin.inChart_id] at h
  filter_upwards [h] with b ⟨⟨_, a2, _, a4, a5⟩, _⟩
  refine a5.mono ?_
  rintro z ⟨hz, h3⟩
  have h2 : z ∈ half := by
    by_contra h2
    have := a2 z ⟨N19_1Rep.hopen.frontier_eq ▸ ⟨hz, h2⟩, lt_of_lt_of_le (by norm_num) h3⟩
    rw [this] at h3
    exact absurd h3 (by norm_num)
  exact ⟨h2, le_antisymm (a4.1 z h2) h3⟩

theorem tc_gap (hK : 8 ≤ K) : ∀ᵐ f ∂(gapHeights (dual K)).law, Tc (graphPath K (criticalPair K) (sgn K f)) := by
  have hK4 : 4 < K := by linarith
  have hK0 : 0 < K := by linarith
  have hw : (criticalPair K).ordered := N3_2.ordered_adj _ _
  have h1 : ∀ᵐ g ∂(criticalPair K).field K, Tc (graphPath K (criticalPair K) g) := by
    have h2 : ∀ᵐ b ∂chordal K (criticalPair K), Tc b := tc_crit hK
    rw [show chordal K (criticalPair K) = (paired K (criticalPair K)).map Prod.fst from (N15_6.paired_fst hK0 hw).symm] at h2
    have hF := N15_6.fieldGraph_graphPath hK0 hw
    have h5 : (paired K (criticalPair K)).map Prod.fst = ((criticalPair K).field K).map (graphPath K (criticalPair K)) := by
      rw [← N4_1.paired_snd' hK0 hw, Measure.map_map hF.1 measurable_snd]
      exact Measure.map_congr (hF.2.mono fun x h => h.symm)
    rw [h5] at h2
    exact ae_of_ae_map hF.1.aemeasurable h2
  rw [← N53_5Fin.law_big hK4] at h1
  exact ae_of_ae_map (meas_sgn K).aemeasurable h1

theorem tri_ae (hK : 8 ≤ K) (hp : p.sector K) :
    ∀ᵐ x ∂wpField p.r, ∀ l : Lens, l.occupied p (sectorWalls p x.rep) → l.scaled → Tc (crd K p x.rep l) := by
  have hq : ∀ᵐ f ∂(gapHeights p.q).law, Tc (graphPath K (criticalPair K) (sgn K f)) := by
    rw [show p.q = dual K from hp.2.1]; exact tc_gap hK
  filter_upwards [N53_5Fin.two_ae hp, N48_6Fin.shf_ae hp, N42_4Fin.lawStep K p _ hp hq] with x ⟨a1, _⟩ a2 a5 l h1 h2
  obtain ⟨m, hm⟩ := sector_shift p x
  obtain ⟨b1, b2⟩ := a2 m
  have hw : walls p x = sectorWalls p (shift x.rep (m * p.r)) := by rw [← hm]; rfl
  rw [hw, hm] at a5
  rw [← N48_6Fin.crd_shf a1.shape h1 m x.rep]
  exact a5 _ (occ_shf a1.shape b1 b2 h1) ((scaled_dl (j := m)).2 h2)

/-- **The triple points of a path through lenses.** -/
theorem tri_lz {a c : Passage} {T : Set Lens} {B : Lens → Curve} {X : Curve} (L : Lz a c T B X) (h : ∀ l ∈ T, Tc (B l)) :
    {u : ℂ | 3 ≤ Vs X u}.Countable := by
  refine (L.countable.biUnion fun l hl => (h l hl).image fun x => unpack (l.chart (exchange x))).mono ?_
  intro u hu
  have hu : 3 ≤ Vs X u := hu
  by_cases hn : u ∈ range a.pos ∩ range c.pos
  · rw [L.con u hn] at hu; exact absurd hu (by norm_num)
  by_cases hr : ∃ l ∈ T, packed u ∈ closure l.room
  · obtain ⟨l, hl, hr⟩ := hr
    obtain ⟨y, hy, e⟩ := (L.inc l hl).1.2.2.2.1.surjOn hr
    have e' : l.chart (exchange (exchange y)) = packed u := by rw [N3_2.exchange_exchange, e]
    rw [L.visits_lens hl (exch_closure hy) e' hn] at hu
    exact mem_iUnion₂.2 ⟨l, hl, exchange y, ⟨exch_closure hy, hu⟩, (congrArg unpack e').trans (unpack_packed u)⟩
  · push Not at hr
    rw [L.oth u hn hr] at hu; exact absurd hu (by norm_num)

theorem J_le {ρ : ℝ} (hK : 8 ≤ K) (hr : crit K < ρ) : bankJ K ρ ≤ 2 := by
  have h2 := par_pos (show 4 < K by linarith) hr
  unfold crit at hr
  refine Nat.ceil_le.2 ?_
  rw [div_le_iff₀ (by linarith)]
  push_cast; linarith

/-- **Step 1.** -/
theorem bandStep : BandStep := by
  intro K p hK hp hlow hT ⟨ρ, hr, hpr⟩
  have hK4 : 4 < K := by linarith
  filter_upwards [viewStep K p hp, contactStep K p hp hlow, missStep K p hp hlow hT, sec_ae hp, tri_ae hK hp] with x a1 a2 a3 a4 a5
  obtain ⟨⟨-, -, b3⟩, b4⟩ := countStep K ρ p _ _ _ hK4 hr hp.2.1 hpr a1.1 a2 a3
  have hJ := J_le hK hr
  have hi : intrinsicMax K = 3 := by unfold intrinsicMax; exact ite_eq_right (not_lt.2 hK)
  have hwal : ∀ u ∈ Wl (wa p x.rep) (wc p x.rep), (Pj K p x.rep).visits (pt (Complex.exp u)) ≤ 2 := fun u hu => by
    have := b3 _ ⟨u, hu, rfl⟩
    rw [max_eq_right hJ] at this
    exact this
  refine ⟨?_, hwal, ?_⟩
  · have hm : counterMax K ρ = 3 := by unfold counterMax; rw [hi]; omega
    rw [hm] at b4; exact b4
  · obtain ⟨T, hT, L⟩ := sec_lz hK4 a4
    have V := a1.1
    refine ((tri_lz L fun l hl => a5 l (hT l hl).1 (hT l hl).2).image Complex.exp).mono ?_
    rintro z ⟨hz, h3⟩
    obtain ⟨u, rfl⟩ : ∃ u, Complex.exp u = z := ⟨_, Complex.exp_log hz⟩
    obtain ⟨F, hF⟩ := finset_of V.str u
    have key : ∀ n ∈ F, 2 ≤ F.card → False := fun n hn h2 => by
      have h4 := hwal _ (wall_of_two V.str u hF h2 hn)
      rw [N29_5Fin.exp_deck] at h4
      exact absurd (h3.trans h4) (by norm_num)
    have h5 : (3 : ℕ∞) ≤ ∑ n ∈ F, Vs (conicalPath K p x.rep) (deck n u) := by
      rw [← visits_sum V hF]; exact h3
    rcases F.eq_empty_or_nonempty with rfl | ⟨n, hn⟩
    · rw [Finset.sum_empty] at h5; exact absurd h5 (by norm_num)
    · have h6 : F = {n} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨hn, fun m hm => ?_⟩
        by_contra hne
        exact key n hn (Finset.one_lt_card.2 ⟨m, hm, n, hn, hne⟩)
      rw [h6, Finset.sum_singleton] at h5
      exact ⟨deck n u, h5, N29_5Fin.exp_deck n u⟩

end IGBlueprint.Lib.N56_1Fin
