import IGBlueprint.Lib.N11_4WlkRbaFlk
import IGBlueprint.Lib.N77_4Narrow
import IGBlueprint.Lib.S2_N11_4FrCArc
import IGBlueprint.Lib.N11_4WlkChd
import IGBlueprint.Lib.N11_4WlkFrC

/-!
# Node 11.4, `BaseStep`: the domain of one key

`rcut_eq`: a side without a shield adds nothing to the cut, a side with a shield an arc from the end to the far side.
So the cut of a key is connected, locally connected, and stays connected without one point off the fixed cut.

Copy of `N11_4RbaKey` for a walk, written by `scratch/F114K/go2.py`: `Fit J` for `Fit J`, `Chd` for `x.OK J .redraw`, the level `6L`
for `5L`; the proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Wlk.Rba

open IGBlueprint.Lib.N11_4Rba

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre
open IGBlueprint.Lib.N11_4Rdg

variable {J : Junction} {P : Set Sph} {r₀ : ℝ} {K₁ U₀ S O R : Set Sph} {x : DepChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- The sides with a shield. -/
def Sh (J : Junction) : Type := {t : Side // J.e.wallValue (J.p.wall t) ≠ 0}

theorem finite_side : Finite Side := Finite.of_injective (fun s : Side => match s with | .left => true | .right => false)
  (by intro a b; cases a <;> cases b <;> simp)

theorem finite_sh (J : Junction) : Finite (Sh J) := by
  have := finite_side
  exact Subtype.finite

/-- A side without a shield. -/
theorem wall_bar (F : FlankFacts J P x) {t : Side} (h : J.e.wallValue (J.p.wall t) = 0) {d : ℝ}
    (hd : d ≤ 19 * J.L) : bar J (x.key J) t ⊆ halfᶜ ∪ (J.e.near (-d))ᶜ := fun _ hp =>
  ((F.wall t h).2 hp).imp (fun k => physicalRay_compl_half t k) fun k hn => k (near_sub _ (by linarith) hn)

theorem rcut_eq (hJ : Fit J) (D : FreeDomain J r₀ K₁ U₀ S) (F : FlankFacts J P x) :
    rcut J K₁ (x.key J) = (halfᶜ ∪ K₁) ∪ ⋃ i : Sh J, bar J (x.key J) i.1 := by
  refine Subset.antisymm (union_subset subset_union_left (iUnion_subset fun t => ?_))
    (union_subset subset_union_left (iUnion_subset fun i => (subset_iUnion (fun t => bar J (x.key J) t) i.1).trans subset_union_right))
  by_cases h : J.e.wallValue (J.p.wall t) = 0
  · exact ((wall_bar F h (d := 12 * J.L) (by linarith [hJ.pos])).trans (union_subset_union_right _ D.far)).trans subset_union_left
  · exact (subset_iUnion (fun i : Sh J => bar J (x.key J) i.1) ⟨t, h⟩).trans subset_union_right

theorem rcut_closed (D : FreeDomain J r₀ K₁ U₀ S) (k : Key) : IsClosed (rcut J K₁ k) :=
  isClosed_keyCut (N15_3Acc.isClosed_compl_half.union D.closed) _ _

/-- The arcs of the shields. -/
theorem bar_arcs (F : FlankFacts J P x) (D : FreeDomain J r₀ K₁ U₀ S) (hJ : Fit J) : ∃ g : Sh J → ℝ → Sph, (∀ i, ContinuousOn (g i) (Icc 0 1)) ∧
    (∀ i, InjOn (g i) (Icc 0 1)) ∧ (∀ i, g i '' Icc 0 1 = bar J (x.key J) i.1) ∧ (∀ i, g i 0 ∈ halfᶜ ∪ K₁) ∧
      ∀ i, g i 1 ∈ halfᶜ ∪ K₁ := by
  have h : ∀ i : Sh J, ∃ g : ℝ → Sph, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g '' Icc 0 1 = bar J (x.key J) i.1 ∧
      g 0 ∈ halfᶜ ∪ K₁ ∧ g 1 ∈ halfᶜ ∪ K₁ := fun i => by
    obtain ⟨-, -, g, g1, g2, g3, g4, g5, -⟩ := F.arc i.1 i.2
    exact ⟨g, g1, g2, g3, Or.inl (g4 ▸ N11_4FrC.turn_ne J.e),
      Or.inr (D.far fun h => g5 (near_sub _ (by linarith [hJ.pos]) h))⟩
  choose g h1 h2 h3 h4 h5 using h
  exact ⟨g, h1, h2, h3, h4, h5⟩

theorem base_conn (D : FreeDomain J r₀ K₁ U₀ S) : IsPreconnected (halfᶜ ∪ K₁) :=
  IsPreconnected.union (J.e.turn pole) (turn_pole_notMem _) (D.far (goal_out _ _))
    N15_3Acc.isConnected_compl_half.isPreconnected D.conn.isPreconnected

/-- The cut of a key away from a point which is not on the fixed cut. -/
theorem rcut_punct (hJ : Fit J) (D : FreeDomain J r₀ K₁ U₀ S) (F : FlankFacts J P x) {p : Sph} (hp : p ∈ closure half)
    (hpK : p ∉ K₁) : IsPreconnected (rcut J K₁ (x.key J) \ {p}) := by
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := bar_arcs F D hJ
  have h := hang (cut_punctured D hp hpK) g g1 g2 g4 g5
  rwa [iUnion_congr g3, ← rcut_eq hJ D F] at h

theorem rcut_conn (hJ : Fit J) (D : FreeDomain J r₀ K₁ U₀ S) (F : FlankFacts J P x) : IsConnected (rcut J K₁ (x.key J)) := by
  refine ⟨⟨J.e.turn pole, Or.inl (Or.inl (turn_pole_notMem _))⟩, ?_⟩
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := bar_arcs F D hJ
  rw [rcut_eq hJ D F, ← iUnion_congr g3]
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine isPreconnected_of_forall (J.e.turn pole) fun q hq => ?_
  have h0 : J.e.turn pole ∈ halfᶜ ∪ K₁ := Or.inl (turn_pole_notMem _)
  rcases hq with hq | hq
  · exact ⟨_, subset_union_left, h0, hq, base_conn D⟩
  · obtain ⟨i, hq⟩ := mem_iUnion.1 hq
    exact ⟨_, union_subset_union_right _ (subset_iUnion (fun i => g i '' Icc 0 1) i), Or.inl h0, Or.inr hq,
      IsPreconnected.union (g i 0) (g4 i) (mem_image_of_mem _ I0) (base_conn D) (isPreconnected_Icc.image _ (g1 i))⟩

theorem rcut_loc (hJ : Fit J) (D : FreeDomain J r₀ K₁ U₀ S) (F : FlankFacts J P x) :
    SphereRiemann.LocConn (rcut J K₁ (x.key J)) := by
  obtain ⟨g, g1, -, g3, -, -⟩ := bar_arcs F D hJ
  rw [rcut_eq hJ D F, ← iUnion_congr g3]
  have := finite_sh J
  have hc : ∀ i, IsClosed (g i '' Icc 0 1) := fun i => (isCompact_Icc.image_of_continuousOn (g1 i)).isClosed
  have key : ∀ s : Set (Sh J), s.Finite → SphereRiemann.LocConn ((halfᶜ ∪ K₁) ∪ ⋃ i ∈ s, g i '' Icc 0 1) := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty => simpa using D.loc
    | @insert a s _ hs ih =>
      rw [biUnion_insert, union_comm (g a '' _), ← union_assoc]
      exact HydroTrack.locConn_union ((N15_3Acc.isClosed_compl_half.union D.closed).union
        (hs.isClosed_biUnion fun i _ => hc i)) (hc a) ih (N77_4Narrow.locConn_image (g1 a))
  have h := key univ finite_univ
  simpa using h

end IGBlueprint.Lib.N11_4Wlk.Rba
