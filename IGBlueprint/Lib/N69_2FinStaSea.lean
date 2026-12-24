import IGBlueprint.Lib.N69_2FinSta
import IGBlueprint.Lib.N69_4FinSid

/-!
# Node 69.2, `StartStep`: the left bank passes the seam

`seam_ends`: the seam is the seed or an interior point. **`seamPass`**: `SeamPass`. The left bank is between the stem and its translate, which meet at the seam (`N69_4Fin.side_det`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_4Fin (Qs qs_compact qs_convex qs_ctr qs_sub pair_ae side_det two_lgc)
open IGBlueprint.Lib.N69_1Fin (ctr ctr_mem)

variable {a : Arrival} {i : ℕ} {Ψ : SphereMap} {u : ℂ} {S : Curve} {l : ℝ}

theorem src_seam (hS : StemGood u a S l) : chtV a 0 Ψ pole = Ψ (realPt a.seam) := by
  rw [cht_pole fun _ => gap_ne hS.slit.mid, show shfV a 0 = 0 by unfold shfV; simp, shift_nil]
  unfold srcV; rw [ite_eq_left rfl]

/-- A point of the stem is the seed, an interior point, or the landing. -/
theorem stem_cases (hS : StemGood u a S l) {y : Sph} (hy : y ∈ S.trace) : y = pt 0 ∨ y ∈ half ∨ y = lapAt l := by
  obtain ⟨t, ht, rfl⟩ := hy
  rcases ht.1.eq_or_lt with h | h
  · exact Or.inl (by rw [← h]; exact hS.start)
  rcases ht.2.eq_or_lt with h' | h'
  · exact Or.inr (Or.inr (by rw [h']; exact hS.finish))
  · exact Or.inr (Or.inl (hS.inner ⟨t, ⟨h, h'⟩, rfl⟩))

/-- **The seam is the seed or an interior point.** -/
theorem seam_ends (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) : Ψ (realPt a.seam) = pt 0 ∨ Ψ (realPt a.seam) ∈ half := by
  obtain ⟨h1, h2⟩ := hU.common
  rcases stem_cases hS h1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  rw [N59_2Fin.map_shift_trace] at h2
  obtain ⟨p, hp, e⟩ := h2
  have h3 : p = lapAt (l - 1) := (mob_shift 1).bij.1 (by rw [e, h, shift_lap]; congr 1; push_cast; ring)
  have h4 : lapAt (l - 1) ∉ half := fun h4 => by
    have := N65_3Fin.lapAt_front (l - 1)
    rw [N17_2Far.isOpen_half.frontier_eq] at this; exact this.2 h4
  rcases stem_cases hS hp with h5 | h5 | h5
  · left; rw [← e, h5]; exact N59_2Fin.coverShift_zero 1
  · exact absurd (h3 ▸ h5) h4
  · rw [h3] at h5
    have := congrArg lapOf h5
    rw [lapOf_lap, lapOf_lap] at this; linarith

/-- **`SeamPass`.** -/
theorem seamPass (I : N68_1Fin.Inps) : SeamPass := by
  intro K w u hK hw hu
  obtain ⟨z, hz⟩ := N60_1Fin.exists_dense
  have hA := pair_ae hK (N47_2Fin.outerSteps_valid K w) (ctr_mem hu) (ι := ℕ) (Q := Qs u) qs_compact
    (fun n => ((qs_convex n).isPathConnected ⟨_, qs_ctr hu n⟩).isConnected) (qs_ctr hu) (qs_sub hu)
  filter_upwards [N65_4Fin.out_ae w hA, (I.h66 K w u hK hw hu).1.2.2, (I.h66 K w u hK hw hu).2, bank_ctx I hK hw hu hz] with g hg h1 h2 g5 hgen l Ψ hS hU i hi s hi0 hs0
  subst hi0; subst hs0
  obtain ⟨-, φ, B⟩ := g5 hgen .left
  obtain ⟨-, hX, -, -, hO⟩ := h1.1
  have hne := src_ne_pole hS hU hi
  rw [src_seam hS] at hne ⊢
  rcases seam_ends hS hU with h | h
  · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by rw [h]; exact B.start⟩
  have h3 := side_det hu hO hX (fun n => by
    obtain ⟨a, c, S, hS⟩ := hg n
    refine two_lgc hu hO hX S hS fun s => ?_
    have e := h2 s
    unfold outwardArrival Arrival.stem at e
    simp only [add_sub_cancel_right] at e
    exact ⟨_, N4_1.firstTime_mem _ _, e⟩) h hU.common.1 hU.common.2
  obtain ⟨T, hT, e⟩ := h3.1
  exact ⟨T, ⟨hT.1, hT.2.lt_of_ne fun h' => hne (by rw [← e, h']; exact B.finish)⟩, e⟩

end IGBlueprint.Lib.N69_2Fin
