import IGBlueprint.Lib.N78_MxhRdg
import IGBlueprint.Lib.N78_MhdLoc

/-!
# Node 78.1, `FitStep`: the times of a complete chamber on the moving crossing

`visit`: the moving crossing comes to the entrance of a complete chamber, then to its exit, then to the entrance of the last chamber. `Vis`, `exists_vis`: the
same in the clock of the readings, and the crossing is in the closed chamber in between.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mym
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mok (full)
open IGBlueprint.Lib.N78_Mxh (Rd)

attribute [-instance] IGBlueprint.curveTopology

variable {I : AnnularCut} {A B : Curve} {second : Bool} {D D₀ : Chamber}

theorem visit (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ full I A second) (hD₀ : D₀ ∈ I.disks A second)
    (hl : (closure D₀.U ∩ I.oneEdge).Nonempty) :
    D₀.enter ∈ B.trace ∧ D.enter ∈ B.trace ∧ D.leave ∈ B.trace ∧ B.firstTime {D.enter} < B.firstTime {D.leave} ∧
      B.firstTime {D.leave} ≤ B.firstTime {D₀.enter} := by
  obtain ⟨-, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := N78_Mhd.exists_seat hI o
  have hL := N78_Mhd.last_of S.stage hD₀ hl
  obtain ⟨y, P⟩ := S.arm
  have T := S.stage.two
  obtain ⟨u, ⟨hu0, hu2⟩, hu3⟩ : ∃ u ∈ Ioo (0:ℝ) 1, ρ < (value (B.run u)).re := by
    have h1 : ContinuousAt (fun u => (N79_1Cross.ext B u).re) 1 := (Complex.continuous_re.comp P.proper.cont).continuousAt
    have h2 : ∀ᶠ u in 𝓝 (1 : ℝ), ρ < (N79_1Cross.ext B u).re := h1.eventually (lt_mem_nhds (by
      show ρ < (N79_1Cross.ext B 1).re; rw [P.ext_right le_rfl]; simpa using T.ρM))
    obtain ⟨a, ha, h3⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (nhdsWithin_le_nhds h2 : ∀ᶠ u in 𝓝[≤] (1 : ℝ), ρ < (N79_1Cross.ext B u).re)
    obtain ⟨u, hu, hu'⟩ := exists_between (max_lt zero_lt_one (show a < 1 from ha))
    refine ⟨u, ⟨(le_max_left _ _).trans_lt hu, hu'⟩, ?_⟩
    have h4 := h3 ⟨(le_max_right _ _).trans_lt hu, hu'.le⟩
    have h5 : u ∈ Icc (0 : ℝ) 1 := ⟨(le_max_left _ _).trans hu.le, hu'.le⟩
    rwa [mem_ofPred_eq, N79_1RulHld.Arm.ext_mid h5] at h4
  have W := S.walk hu0 hu2
  have hfar : ρ < (value ((B.part 0 u).run 1)).re := by rw [show (B.part 0 u).run 1 = B.run u from N1_1J.part_finish B 0 u]; exact hu3
  obtain ⟨k1, k2, -⟩ := S.stage.passes W (Or.inl hfar) hL
  obtain ⟨m1, m2, m3, m4⟩ := k2 D hD
  have hu' : u ∈ Ioc (0 : ℝ) 1 := ⟨hu0, hu2.le⟩
  have sub : (B.part 0 u).trace ⊆ B.trace := by
    rw [N60_4Fin.part_tr B le_rfl hu0.le hu2.le]; exact image_mono (Icc_subset_Icc_right hu2.le)
  refine ⟨sub k1, sub m1, sub m2, ?_, ?_⟩
  · rw [N79_1RulMov.first_part P.simple hu' rfl m1, N79_1RulMov.first_part P.simple hu' rfl m2]
    exact mul_lt_mul_of_pos_left m3 hu0
  · rw [N79_1RulMov.first_part P.simple hu' rfl m2, N79_1RulMov.first_part P.simple hu' rfl k1]
    exact mul_le_mul_of_nonneg_left m4 hu0.le

/-- The visit of a complete chamber, in the clock of the readings. -/
structure Vis (β : ℝ → ℂ) (D D₀ : Chamber) (ue ul u₀ : ℝ) : Prop where
  zero : 0 ≤ ue
  lt : ue < ul
  le : ul ≤ u₀
  one : u₀ < 1
  enter : pt (β ue) = D.enter
  leave : pt (β ul) = D.leave
  last : pt (β u₀) = D₀.enter
  stay : ∀ u ∈ Icc ue ul, pt (β u) ∈ closure D.U

variable {a b : ℝ → ℂ} {Φ : ℂ → ℂ} {β : ℝ → ℂ} {θ : ℝ → ℝ} {dm : Set ℝ} {y : ℝ → ℝ} {τ : ℝ}

theorem beta_inj (R : Rd I A B second a b Φ β θ dm y τ) : InjOn β (Icc 0 1) := fun u hu v hv e => by
  have hB : B.Simple := by have o := R.ord; cases second; exacts [(o.1 false).1, (o.1 true).1]
  exact R.ride.mono.injOn hu hv (hB (R.ride.maps hu) (R.ride.maps hv) (by rw [R.ride.run u hu, R.ride.run v hv, e]))

theorem exists_vis (R : Rd I A B second a b Φ β θ dm y τ) (hD : D ∈ full I A second) (hD₀ : D₀ ∈ I.disks A second)
    (hl : (closure D₀.U ∩ I.oneEdge).Nonempty) : ∃ ue ul u₀, Vis β D D₀ ue ul u₀ := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := visit R.marked R.ord hD hD₀ hl
  have hB : B.Simple := by have o := R.ord; cases second; exacts [(o.1 false).1, (o.1 true).1]
  have hfin : B.finish ∈ I.oneEdge := by have o := R.ord; cases second; exacts [(o.1 false).2.2.1, (o.1 true).2.2.1]
  obtain ⟨a0, b0⟩ := N17_2Step.firstTime_spec h0
  obtain ⟨a1, b1⟩ := N17_2Step.firstTime_spec h1
  obtain ⟨a2, b2⟩ := N17_2Step.firstTime_spec h2
  obtain ⟨u₀, hu0, e0⟩ := R.ride.onto a0
  obtain ⟨ue, hu1, e1⟩ := R.ride.onto a1
  obtain ⟨ul, hu2, e2⟩ := R.ride.onto a2
  have run : ∀ {u : ℝ} {q : Sph}, u ∈ Icc (0:ℝ) 1 → θ u = B.firstTime {q} → B.run (B.firstTime {q}) = q → pt (β u) = q := fun {u q} hu e h => by
    rw [← R.ride.run u hu, e, h]
  have off := (IGBlueprint.PassesProof.passes_at I R.marked R.sep A B second R.ord D₀.enter hD₀.2.2.2.1).2
  have h5 : u₀ < 1 := lt_of_le_of_ne hu0.2 fun h => off (by
    rw [← b0, ← e0, h, R.ride.one]; exact hfin)
  refine ⟨ue, ul, u₀, hu1.1, (R.ride.mono.lt_iff_lt hu1 hu2).1 (by rw [e1, e2]; exact h3), (R.ride.mono.le_iff_le hu2 hu0).1 (by rw [e2, e0]; exact h4), h5,
    run hu1 e1 b1, run hu2 e2 b2, run hu0 e0 b0, fun u hu => ?_⟩
  have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu1.1.trans hu.1, hu.2.trans hu2.2⟩
  refine IGBlueprint.Piece.pocket_inside I R.marked R.sep A B second R.ord D hD.1 hD.2 ?_
  show _ ∈ (B.part (B.firstTime {D.enter}) (B.firstTime {D.leave})).trace
  rw [N60_4Fin.part_tr B a1.1 h3.le a2.2, ← R.ride.run u hu', ← e1, ← e2]
  exact ⟨_, ⟨R.ride.mono.monotoneOn hu1 hu' hu.1, R.ride.mono.monotoneOn hu' hu2 hu.2⟩, rfl⟩

end IGBlueprint.Lib.N78_Mym
