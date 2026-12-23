import IGBlueprint.Lib.N12_2FinViwSel
import IGBlueprint.Lib.N12_2FinMid

/-!
# Node 12.2: small balls at the ends, and the cuts of a copy

* `ball_band`: small balls at the ends miss the band; `near_ball`: far neighbourhoods of the ends lie in small balls.
* `mCut_near`, `wCut_near`: all cuts of a copy are far out.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib

variable {k : ℝ} {p : Profile}

theorem band_closed (H : ℝ) : IsClosed (band 0 |H|) := by
  have h1 : band 0 |H| = {z | high (0 + |H|) z}ᶜ ∩ {z | low (0 - |H|) z}ᶜ := rfl
  rw [h1]
  exact (N14_1.isOpen_high _).isClosed_compl.inter (N14_1.isOpen_low _).isClosed_compl

theorem tip_band (e : End) (H : ℝ) : tip e ∉ band 0 |H| := fun h => by
  have h1 := band_pt h
  cases e
  · exact h1.1 (ite_eq_left rfl)
  · exact h1.2.1 (ite_eq_right (by simp))

theorem sdist_cont (x : Sph) : Continuous fun y : Sph => sdist x y := by
  have h : Continuous fun y : Sph => (x, y) := Continuous.prodMk_right x
  exact Continuous.comp (g := fun q : Sph × Sph => sdist q.1 q.2) (f := fun y : Sph => (x, y)) CurveRepMeasurable.continuous_sdist h

theorem band_dist (H : ℝ) (e : End) : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ band 0 |H|, r ≤ sdist (tip e) x := by
  have hc := sdist_cont (tip e)
  obtain ⟨y, hy, hmin⟩ := (band_closed H).isCompact.exists_isMinOn ⟨_, N12_1Fin.pt_one_band H⟩ hc.continuousOn
  refine ⟨sdist (tip e) y, lt_of_le_of_ne (N12_1Fin.sdn _ _) fun h0 => ?_, fun x hx => hmin hx⟩
  have h := N1_2.eq_of_sdist_eq_zero h0.symm
  exact tip_band e H (h ▸ hy)

theorem ball_miss {H r : ℝ} {e : End} (h : ∀ x ∈ band 0 |H|, r ≤ sdist (tip e) x) {r' : ℝ} (h' : r' ≤ r) :
    band 0 |H| ⊆ (sBall (tip e) r')ᶜ := fun x hx hb => absurd (h'.trans (h x hx)) (not_le.2 hb)

theorem ball_band (H : ℝ) : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ e, band 0 |H| ⊆ (sBall (tip e) (1 / (n + 1)))ᶜ := by
  obtain ⟨r, hr, h⟩ := band_dist H .bottom
  obtain ⟨r', hr', h'⟩ := band_dist H .top
  obtain ⟨n₀, hn⟩ := exists_nat_one_div_lt (lt_min hr hr')
  refine ⟨n₀, fun n hn' e => ?_⟩
  have h5 : (1 : ℝ) / (n + 1) ≤ min r r' :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn' 1)).trans hn.le
  cases e
  · exact ball_miss h (h5.trans (min_le_left _ _))
  · exact ball_miss h' (h5.trans (min_le_right _ _))

/-! ### The cuts of a copy -/

theorem mCut_near (S : Sys k p) (C : Copy S.A) (D : ℝ) (out : Bool) (e : End) : C.mCut S.L D out e ⊆ e.near (D - S.L) := by
  refine (gate_near ((S.av e).1 (if out then C.j e else C.i e)) (by linarith [S.hL])).trans (near_anti ?_)
  have : 0 ≤ ((if out then C.y e else C.x e : ℕ) : ℝ) * S.L := mul_nonneg (Nat.cast_nonneg _) (by linarith [S.hL])
  show D - S.L ≤ D + _ - S.L
  split_ifs at this ⊢ <;> linarith

theorem wCut_near (S : Sys k p) (C : Copy S.A) (D : ℝ) (s : Side) (i : Bool) (e : End) :
    C.wCut p S.L D s i e ⊆ e.near (D - S.L) := by
  have hd := shield_ge S C D e
  have hL := S.hL
  show (if e.activePart (p.wall s) i then (C.edges e s).gate e (C.shieldHeight S.L D e) else extendedLevel e (C.shieldHeight S.L D e)) ⊆ _
  split_ifs with h
  · refine (gate_near ((S.av e).2.1 _ s ?_) (by linarith)).trans (near_anti (by linarith))
    cases i
    · exact h
    · exact ne_of_gt h
  · exact level_near (by linarith)

theorem near_ball {r : ℝ} (hr : 0 < r) : ∃ D₁ : ℝ, ∀ D, D₁ ≤ D → ∀ e : End, e.near D ⊆ sBall (tip e) r := by
  obtain ⟨D₁, -, h⟩ := near_small (half_pos hr)
  exact ⟨D₁, fun D hD e z hz => lt_of_le_of_lt (h e z (near_anti hD hz)) (half_lt_self hr)⟩

end IGBlueprint.Lib.N12_2Fin
