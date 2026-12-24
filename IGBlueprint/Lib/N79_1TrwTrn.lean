import IGBlueprint.Lib.N79_1TrwRay
import IGBlueprint.Lib.N79_1TrwSml

/-!
# Second line of node 79.1: `TurnAt`

`turnAt_of : DiskFollowAt s → TurnAt s`: up to the time `t` the line `s` has its absolute heights with no whole turn, if all contacts before `t` are good.
The proof is the one of `N79_1Fed.turnStep_of`; the whole number of turns starts with 0 at the height `strt I s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Trw

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedSnd
open IGBlueprint.Lib.N79_1RulOrd (Graph full)
open IGBlueprint.Lib.N66_1Fin (Sided)
open IGBlueprint.Lib.N79_1RulCal (Hold Near Held Edged pnt exists_runs runs_turn runs_hold runs_zero runs_dense)

variable {p : PairParameters} {I : AnnularCut} {s : Bool} {h : Fld I.window} {A : Curve} {R : Radial} {x : ℝ}

/-- **The absolute turn, for one line.** `k1`: local rays; `k2`: lines of the edge; `k3`: the line runs along a local ray at each time in the strip. -/
theorem turn_lineS (hp : p.good) (hI : I.marked) (hx : x ∈ Ioo 0 I.modulus) (hA : RefLineAt I x R s A)
    (k1 : ∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ I.strip → ∃ m : ℤ, ∀ᶠ u in 𝓝 t, Hold p I s A h u m ∧ Sided univ (full p s 0 A) u)
    (k2 : ∀ (c ε : ℚ) (y : ℝ), 0 < ε → 2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x → |y - c| < ε → (y = strt I s ∨ ∃ x : ℚ, y = x) →
        ((I.edgeSteps p c ε).word p.q (-y) (pathAngle p s)).ready → Edged p I s c ε y (I.edgeField p h c ε))
    {T : ℝ} (hT : T ∈ Ioo (0:ℝ) 1) (hE : ∀ t' ∈ Ico (0:ℝ) T, A.run t' ∈ I.base → EdgeAtS s p I h A t' (mid I x)) :
    ∀ u ∈ Ioo (0:ℝ) T, A.run u ∈ I.strip → Hold p I s A h u 0 := by
  have gr := line_graphS hx.1 hA
  have hrun : ∀ t ∈ Ioo (0:ℝ) 1, A.run t = pt (N79_1Cross.ext A t) := fun t ht => (gr.pt_ext ⟨ht.1.le, ht.2.le⟩).symm
  have iff_ : ∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ I.strip ↔ N79_1Cross.ext A t ∈ I.openStrip := fun t ht => by
    rw [hrun t ht]
    exact ⟨fun ⟨z, hz, e⟩ => by rw [← OnePoint.coe_injective e]; exact hz, fun h => ⟨_, h, rfl⟩⟩
  have big : ∀ t ∈ Ioo (0:ℝ) T, t ∈ Ioo (0:ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans hT.2⟩
  -- the visits of the edge
  have base : ∀ t ∈ Ico (0:ℝ) T, A.run t ∈ I.base → ∃ (c ε y a b : ℝ) (g : HField) (Y : Stage) (κ : ℝ → ℝ) (m : ℤ),
      ((t = 0 ∧ a = 0 ∧ y = strt I s) ∨ (0 < a ∧ a < t)) ∧ t < b ∧ b < 1 ∧ Held p.q (-y) (pathAngle p s) g Y ∧ N79_1RulCal.Runs A Y c ε y a b κ ∧
      (∀ r w : ℝ, a ≤ r → r < w → w < b →
        (full p s 0 A).arg r w = (boundaryPassage p.q 0 Y.path).arg (κ r) (κ w) - π / 2 + fullTurn * m) ∧
      ∀ u ∈ Ioo a b, N79_1Cross.ext A u ∈ I.openStrip → Hold p I s A h u m := fun t ht htb => by
    obtain ⟨c, ε, y, a, b, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hE t ht htb
    have hEd := k2 c ε y e1 e2 e3 e4 (e5.imp (fun h => h.2.2) fun h => h.2.2) e6
    have ha : 0 ≤ a := by rcases e5 with ⟨-, h, -⟩ | ⟨h, -⟩ <;> [exact h.ge; exact h.le]
    have hab : a < b := by rcases e5 with ⟨h, h', -⟩ | ⟨-, h, -⟩ <;> [(rw [h']; rwa [h] at e7); exact h.trans e7]
    obtain ⟨g, Y, κ, l1, l2, l3⟩ := exists_runs hA.1 ha hab e8 hEd e9
    obtain ⟨m, hm⟩ := runs_turn (p := p) (s := s) gr l2 l3 hab
    refine ⟨c, ε, y, a, b, g, Y, κ, m, ?_, e7, e8, l2, l3, hm, fun u hu hst => runs_hold hp hI e2 (by exact_mod_cast e1) gr l1 l2 l3 hm hu hst⟩
    rcases e5 with h | ⟨h, h', -⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, h'⟩
  have cases : ∀ t ∈ Ioo (0:ℝ) T, A.run t ∈ I.strip ∨ A.run t ∈ I.base := fun t ht => IGBlueprint.Lib.N79_1FedSnd.line_mem hA ⟨ht.1.le, (big t ht).2.le⟩
  have key := spread_to (s := s) (A := A) (h := h) hp hI hT.2.le (fun t ht => ?_) ?_ (fun t ht => ?_) fun u hu hst => by
    obtain ⟨m, hm⟩ := k1 u (big u hu) ((iff_ u (big u hu)).2 hst)
    exact hm.self_of_nhds.2
  · exact fun u hu hst => key u hu ((iff_ u (big u hu)).1 hst)
  · rcases cases t ht with h5 | h5
    · obtain ⟨m, hm⟩ := k1 t (big t ht) h5
      exact ⟨m, hm.mono fun u hu _ _ => hu.1⟩
    · obtain ⟨c, ε, y, a, b, g, Y, κ, m, e1, e2, e3, -, -, -, e4⟩ := base t ⟨ht.1.le, ht.2⟩ h5
      have hat : a < t := by rcases e1 with ⟨h, -, -⟩ | ⟨-, h⟩ <;> [exact absurd h ht.1.ne'; exact h]
      exact ⟨m, by filter_upwards [Ioo_mem_nhds hat e2] with u hu _ using e4 u hu⟩
  · have hst : A.run 0 = pt ((strt I s : ℂ) * Complex.I) := hA.2.1
    obtain ⟨c, ε, y, a, b, g, Y, κ, m, e1, e2, e3, l2, l3, hm, e4⟩ := base 0 ⟨le_rfl, hT.1⟩ (by rw [hst]; exact ⟨_, by simp, rfl⟩)
    rcases e1 with ⟨-, rfl, rfl⟩ | ⟨h5, h6⟩
    · have hm0 : m = 0 := runs_zero gr l2 l3 e2 hm
      rw [hm0] at e4
      have hmin : 0 < min b T := lt_min e2 hT.1
      refine ⟨min b T / 2, ⟨by linarith, by linarith [min_le_right b T]⟩, ?_⟩
      filter_upwards [Ioo_mem_nhds (show 0 < min b T / 2 by linarith) (show min b T / 2 < b by linarith [min_le_left b T])] with u hu _ using e4 u hu
    · exact absurd (h5.trans h6) (lt_irrefl _)
  · rcases cases t ht with h5 | h5
    · exact (gr.proper.cont.continuousAt.eventually
        ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds ((iff_ t (big t ht)).1 h5))).frequently
    · obtain ⟨c, ε, y, a, b, g, Y, κ, m, e1, e2, e3, l2, l3, -, -⟩ := base t ⟨ht.1.le, ht.2⟩ h5
      have ha : 0 ≤ a := by rcases e1 with ⟨-, h, -⟩ | ⟨h, -⟩ <;> [exact h.ge; exact h.le]
      have hat : a ≤ t := by rcases e1 with ⟨h, h', -⟩ | ⟨-, h⟩ <;> [rw [h, h']; exact h.le]
      refine Metric.nhds_basis_ball.frequently_iff.2 fun δ hδ => ?_
      obtain ⟨u, hu, hu'⟩ := runs_dense gr l2 l3 hx.2.le ha e3 hat (show t < min (t + δ) ((t + b) / 2) from lt_min (by linarith) (by linarith))
        ((min_le_right _ _).trans_lt (by linarith))
      refine ⟨u, ?_, hu'⟩
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hu.1], hu.2.trans_le (min_le_left _ _)⟩

/-- **`TurnAt`**, from the followed line in a disk. -/
theorem turnAt_ref (s : Bool) (hDF : DiskRefAt s) : TurnAt s := by
  intro p I hp hI hs ht x hx L hL
  have hx' : mid I x ∈ Ioo 0 I.modulus := mid_mem hx
  have r1 : ∀ᵐ φ ∂refLaw p I, ∀ (c z : ℚ × ℚ) (δ η ε : ℚ), pnt z ∈ ball (pnt c) (δ:ℝ) → (δ:ℝ) < η → (η:ℝ) < ε → 2 * (ε:ℝ) < π →
      ball (pnt c) (ε:ℝ) ⊆ {u : ℂ | u.re ∈ Ioo 0 (mid I x)} → ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) φ →
      ∀ (M : ℝ) (W : ℂ) (A : Curve), Graph M A W → A.Simple → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
        (A.part a b).subarc (I.localRay p s (win (ball (pnt c) δ)) (win (ball (pnt c) η)) (win (ball (pnt c) ε)) (pnt z) h) →
          ∀ t ∈ Ioo a b, ∃ m : ℤ, ∀ᶠ u in 𝓝 t, Hold p I s A h u m ∧ Sided univ (full p s 0 A) u := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun z => ae_all_iff.2 fun δ => ae_all_iff.2 fun η => ae_all_iff.2 fun ε => ?_
    by_cases hc : pnt z ∈ ball (pnt c) (δ:ℝ) ∧ (δ:ℝ) < η ∧ (η:ℝ) < ε ∧ 2 * (ε:ℝ) < π ∧ ball (pnt c) (ε:ℝ) ⊆ {u : ℂ | u.re ∈ Ioo 0 (mid I x)}
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hc
      filter_upwards [ae_holdS (s := s) hp hI hs ht hx' h1 h2 h3 h4 h5] with φ hφ _ _ _ _ _ using hφ
    · exact .of_forall fun φ h1 h2 h3 h4 h5 => absurd ⟨h1, h2, h3, h4, h5⟩ hc
  filter_upwards [ae_disk hp hI hs ht hL s r1, edged_allS hp hI hs ht hx hL s, follows_smallR s hDF p I hp hI hs ht x hx L hL]
    with y k1 k2 k3 A hA h hh T hT hE
  have gr := line_graphS hx.1 hA
  refine turn_lineS hp hI hx hA (fun t ht' hst => ?_) (k2 h hh) hT hE
  obtain ⟨c, z, δ, η, ε, a, b, ⟨x1, x2, rfl⟩, ⟨y1, y2, rfl⟩, m1, m2, m3, m4, m5, -, m6, m7, m8, m9, m10⟩ := k3 A hA h hh t ht' hst univ isOpen_univ (by rw [← gr.pt_ext ⟨ht'.1.le, ht'.2.le⟩]; exact ⟨_, trivial, rfl⟩)
  exact k1 (x1, x2) (y1, y2) δ η ε m4 (by exact_mod_cast m1) (by exact_mod_cast m2) m3 (ball_subset_closedBall.trans m5) h hh x _ A gr hA.1 a b m6
    (m7.trans m8) m9 m10 t ⟨m7, m8⟩

theorem turnAt_of (s : Bool) (hDF : DiskFollowAt s) : TurnAt s := turnAt_ref s (disk_ref s hDF)

end IGBlueprint.Lib.N79_1Trw
