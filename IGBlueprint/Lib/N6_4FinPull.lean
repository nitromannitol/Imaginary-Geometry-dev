import IGBlueprint.Lib.N6_4FinNull
import IGBlueprint.Lib.N5_4Mirror

/-!
# Node 6.4: sides, and marks pulled back through an inclusion

* `sw σ`, `fl σ`: the reflection which carries the left side to the side `σ`, on words and on the
  sphere; `chordal_sw`.
* `exists_pull`: a word with constant right cumulative is, up to its cumulatives, `wb L l β` for a
  left list `l`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint InteractingSLE IGBlueprint.Lib.N1_1

/-! ### Sides -/

/-- The word read with left and right exchanged when `σ` is the right side. -/
def sw : Side → Word → Word
  | .left, w => w
  | .right, w => w.swap

/-- The reflection of the sphere when `σ` is the right side. -/
def fl : Side → SphereMap
  | .left => id
  | .right => mirror

theorem sw_cum (σ : Side) (w : Word) (r : ℝ) : (sw σ w).cum σ r = w.cum .left r := by
  cases σ
  · rfl
  · exact N5_4.cum_swap w .right r

theorem sw_cum_opp (σ : Side) (w : Word) (r : ℝ) : (sw σ w).cum σ.opp r = w.cum .right r := by
  cases σ
  · rfl
  · exact N5_4.cum_swap w .left r

theorem sw_ordered {w : Word} (hw : w.ordered) (σ : Side) : (sw σ w).ordered := by
  cases σ
  · exact hw
  · exact N15_3.ordered_swap hw

theorem fl_fl (σ : Side) (x : Sph) : fl σ (fl σ x) = x := by
  cases σ
  · rfl
  · exact mirror_mirror x

theorem fl_cont (σ : Side) : Continuous (fl σ) := by
  cases σ
  · exact continuous_id
  · exact N3_2.continuous_mirror

theorem fl_inj (σ : Side) : Function.Injective (fl σ) := fun x y h => by
  rw [← fl_fl σ x, h, fl_fl]

theorem fl_closed (σ : Side) : MapsTo (fl σ) (closure half) (closure half) := by
  cases σ
  · exact fun _ h => h
  · exact N3_2.mapsTo_mirror

theorem fl_half (σ : Side) : MapsTo (fl σ) half half := by
  cases σ
  · exact fun _ h => h
  · exact fun x h => (N5_4.mirror_mem_half_iff x).2 h

theorem fl_real (σ : Side) (x : ℝ) : fl σ (realPt x) = realPt (-σ.sign * x) := by
  cases σ
  · simp [fl, Side.sign]
  · rw [show -Side.right.sign * x = -x by simp [Side.sign]]
    exact N5_4.mirror_realPt x

theorem fl_zero (σ : Side) : fl σ (pt 0) = pt 0 := by
  cases σ
  · rfl
  · exact N5_4.mirror_pt_zero

theorem fl_pole (σ : Side) : fl σ pole = pole := by
  cases σ <;> rfl

/-- Conjugation of a sphere map by the reflection keeps holomorphy. -/
theorem fl_diff (σ : Side) {G : SphereMap} (hG : DifferentiableOn ℂ (localCoord G) H) :
    DifferentiableOn ℂ (localCoord (fl σ ∘ G ∘ fl σ)) H := by
  cases σ
  · exact hG
  have hv : ∀ x : Sph, value (mirror x) = -(star (value x)) := fun x => by
    induction x using OnePoint.rec with
    | infty =>
      show (0 : ℂ) = -(star (0 : ℂ))
      simp
    | coe z => rfl
  have e : localCoord (mirror ∘ G ∘ mirror) = fun z => -(star (localCoord G (-(star z)))) := by
    funext z
    exact hv _
  show DifferentiableOn ℂ (localCoord (mirror ∘ G ∘ mirror)) H
  rw [e]
  have hopen : IsOpen H := QuantumZipper.isOpen_H
  intro z hz
  have hz' : -(star z) ∈ H := by
    show 0 < (-(star z)).im
    simpa using (show 0 < z.im from hz)
  have h1 := hG.differentiableAt (hopen.mem_nhds hz')
  have h2 : DifferentiableAt ℂ (fun w => localCoord G (-w)) (star z) :=
    DifferentiableAt.comp (star z) (f := fun w : ℂ => -w) h1 differentiableAt_id.neg
  have h3 := h2.star_star.neg
  rw [star_star] at h3
  exact h3.differentiableWithinAt

theorem chordal_sw {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) (σ : Side) :
    chordal k (sw σ w) = (chordal k w).map fun c => c.map (fl σ) := by
  cases σ
  · have e : (fun c : Curve => c.map (fl .left)) = id := by
      funext c
      show c.map id = c
      rw [N17_2Chart.map_eq isCompact_univ (subset_univ _) continuousOn_id]
      exact N17_2Chart.ofRaw_rep c
    rw [e, Measure.map_id]
    rfl
  · show chordal k w.swap = _
    rw [N15_3.chordal_swap hk hw, ← map_eq_cmap' iso_mirror]
    rfl

/-! ### Pulling marks back -/

variable {k a b β : ℝ} {L : SphereMap}

theorem exists_pull (I : Incl L a b) {v : Word} (hv : v.legal)
    (hr : ∀ r, 0 ≤ r → v.cum .right r = β) :
    ∃ l : Marks, LeftList l ∧ (∀ r, 0 ≤ r → -2 < cl l r) ∧
      ∀ s r, 0 ≤ r → (wb L l β).cum s r = v.cum s r := by
  obtain ⟨v₁, h1, h2, -, h4⟩ := N5_3Fin.exists_strict v
  have hl₀ : LeftList v₁.left := ⟨h2, fun p hp => by
    obtain ⟨i, rfl⟩ := List.get_of_mem hp
    exact h1.2.1 i⟩
  have hinv : ∀ x : ℝ, ∃ z : ℝ, x ≤ 0 → z ≤ 0 ∧ rl L z = x := fun x => by
    rcases lt_trichotomy x 0 with h | h | h
    · obtain ⟨z, hz, he⟩ := Moved.rl_onto I le_rfl (by rw [rl_zero I]; exact h)
      exact ⟨z, fun _ => ⟨hz.le, he⟩⟩
    · exact ⟨0, fun _ => ⟨le_rfl, by rw [rl_zero I, h]⟩⟩
    · exact ⟨0, fun h' => absurd h' (not_le.2 h)⟩
  choose g hg using hinv
  have hg1 : ∀ p ∈ v₁.left, g p.1 ≤ 0 := fun p hp => (hg _ (hl₀.2 p hp)).1
  have hg2 : ∀ p ∈ v₁.left, rl L (g p.1) = p.1 := fun p hp => (hg _ (hl₀.2 p hp)).2
  have hg3 : ∀ p ∈ v₁.left, ∀ q ∈ v₁.left, p.1 < q.1 → g p.1 < g q.1 := fun p hp q hq h => by
    by_contra hle
    have := (rl_mono I).monotoneOn (show g q.1 < a from (hg1 q hq).trans_lt I.apos)
      (show g p.1 < a from (hg1 p hp).trans_lt I.apos) (not_lt.1 hle)
    rw [hg2 p hp, hg2 q hq] at this
    linarith
  have hcl : ∀ r, 0 ≤ r → -2 < cl v₁.left r := fun r hr => by
    have := hv.2 .left r hr
    rwa [← h4, cum_cl] at this
  refine ⟨v₁.left.map fun p => (g p.1, p.2), ordered_map hg1 hg3 hl₀,
    fun r _ => cl_legal hl₀ hg1 hg3 hcl r, fun s r h0 => ?_⟩
  cases s with
  | left =>
    rw [← h4, cum_cl, cum_cl]
    show cl ((v₁.left.map fun p => (g p.1, p.2)).map fun p => (rl L p.1, p.2)) r = cl v₁.left r
    congr 1
    rw [List.map_map]
    refine (List.map_congr_left fun p hp => ?_).trans (List.map_id _)
    exact Prod.ext (hg2 p hp) rfl
  | right =>
    rw [hr r h0]
    exact one_right _ r h0

end IGBlueprint.Lib.N6_4Fin
