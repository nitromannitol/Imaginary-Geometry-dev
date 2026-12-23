import IGBlueprint.Lib.N63_7FinDefs
import IGBlueprint.Lib.N57_2FinAer

/-!
# Node 63.7: the banks of the rooted path from the bare lifted geometry

`plain_lift`, `stp_lift`, `geo_lift` are `plain_ae`, `stp_ae`, `geo_ae` of `N57_2FinAer.lean` with the weaker hypothesis `BareLift` in place of the
first clause of 50.2. `BareLift` is the first clause of 63.3 (`bareLift_of`), so 50.2 is not an input of 63.7.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N49_2Fin (FineR fineRStep word_ok cr tl ix lvl ul gq markovR timeStep ResR)
open IGBlueprint.Lib.N49_1Fin (RT fineStep)
open IGBlueprint.Lib.N36_2Fin (J)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- The lifted geometry of the bare word. -/
def BareLift : Prop := ∀ (K : ℝ) (u : ℂ), narrow K → u ∈ H → liftedGeometry K .bare u

theorem bareLift_of (h : Open63_3) : BareLift := fun K u hK hu => (h K u hK hu).1

variable {K : ℝ} {v : ℂ}

theorem plain_lift (h35 : Open35_3) (h50 : BareLift) (hK : narrow K) (hv : v ∈ H) : ∀ᵐ g ∂J K, Plain K v g := by
  filter_upwards [fineStep h35 K hK v hv, N49_3Fin.runStep (N51_1Fin.diskLaw h35) K .bare hK (N36_2Fin.bare_branching hK.1) v hv,
    (h50 K v hK hv).2.2] with g h1 h2 h3
  have e : fullLift K .bare v g = liftC (RT K v g) := trace_eq h2.whole h2.gen _ h1.start
  exact ⟨h1, h2.whole, h2.gen, e, e ▸ h3.1.2.2.2.2⟩

/-- **After each time `tl n` with a late index the rooted path is the plain path of the field `gN n`.** -/
theorem stp_lift (h35 : Open35_3) (h50 : BareLift) (hK : narrow K) (s : Side) (hv : v ∈ H) : ∀ᵐ g ∂JR K s, ∀ᶠ n in atTop,
    Stp (RR K s v g) (tl K s v n g) (RT K (ul s n) (gN K s v n g)) (ul s n) (geometricBanks K .bare (ul s n) (gN K s v n g)) := by
  obtain ⟨ht1, ht2⟩ := timeStep (fineRStep h35) K s hK v hv
  have h1 : ∀ n, ∀ᵐ g ∂(JR K s).restrict {g | (cr K s v g (tl K s v n g)).separated}, Plain K (ul s n) (gN K s v n g) ∧
      ResR (ix s) (RR K s v g) (RT K (cr K s v g (tl K s v n g)).v (gN K s v n g)) (tl K s v n g) := fun n => by
    have hM := markovR h35 K s hK v hv _ (ht1 n)
    filter_upwards [const_ae hM.1 (plain_lift h35 h50 hK (N49_2Fin.ul_mem s n)), hM.2] with g h2 h3
    exact ⟨h2, h3.2⟩
  have h2 : ∀ᵐ g ∂JR K s, ∀ n, (cr K s v g (tl K s v n g)).separated → Plain K (ul s n) (gN K s v n g) ∧
      ResR (ix s) (RR K s v g) (RT K (cr K s v g (tl K s v n g)).v (gN K s v n g)) (tl K s v n g) :=
    ae_all_iff.2 fun n => (ae_restrict_iff'₀ (N49_2Fin.mapMeasR h35 K s hK v hv _ (ht1 n).1).1).1 (h1 n)
  filter_upwards [h2, ht2] with g h3 h4'
  obtain ⟨h4, -, -⟩ := h4'
  filter_upwards [h4] with n hn
  have e : (cr K s v g (tl K s v n g)).gap = lvl s n := hn
  have ev : (cr K s v g (tl K s v n g)).v = ul s n := by unfold OneCut.v ul; rw [e]
  obtain ⟨hP, hR⟩ := h3 n (by unfold OneCut.separated; rw [e]; exact N49_2Fin.lvl_mem s n)
  rw [ev] at hR
  exact ⟨⟨_, fun t => (hR t).1⟩, hP.whole, hP.gen, hP.fine.start, N49_2Fin.ul_mem s n, hP.occ⟩

/-- **The banks of the rooted path exist**: all clauses of `properShape`. -/
theorem geo_lift (h35 : Open35_3) (h50 : BareLift) (hK : narrow K) (s : Side) (hv : v ∈ H) : ∀ᵐ g ∂JR K s,
    fullLift K (s.rootWord K) v g = liftC (RR K s v g) ∧ ∃ Z, Is Z (liftC (RR K s v g)) ∧ N56_9Fin.properShape K (s.rootWord K) v g Z ∧
      geometricBanks K (s.rootWord K) v g = Z ∧ ∀ Z', N56_9Fin.properShape K (s.rootWord K) v g Z' → Z' = Z := by
  have hT := (timeStep (fineRStep h35) K s hK v hv).2
  filter_upwards [good_ae h35 hK s hv, cuts_ae h35 hK s hv, stp_lift h35 h50 hK s hv, hT] with g h1' hc hS h2'
  obtain ⟨F, hA⟩ := h1'
  obtain ⟨-, -, hT⟩ := h2'
  have hw := F.whole'
  have hS' : ∀ ε > 0, ∃ T < ε, ∃ r' v' Z', Stp (RR K s v g) T r' v' Z' := fun ε hε => by
    obtain ⟨n, h1, h2⟩ := (hS.and (hT.eventually_lt_const hε)).exists
    exact ⟨_, h2, _, _, _, h1⟩
  obtain ⟨Z, hZ⟩ := N57_2Fin.band hw hA hc hS'
  have e : fullLift K (s.rootWord K) v g = liftC (RR K s v g) := trace_eq hw hA _ F.start
  have L := lift_ok hw hA _ F.start
  have hO := occ_of hw hA F.start hZ hc hS'
  have hp : N56_9Fin.properShape K (s.rootWord K) v g Z := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [e]; exact L.1
    · rw [e]; exact L.2.1
    · rw [e]; exact L.2.2.1
    · intro Y hY; rw [e]; exact (lift_unique hw hA _ F.start hY).symm
    · rw [e]; exact hO
  have hu : ∀ Z', N56_9Fin.properShape K (s.rootWord K) v g Z' → Z' = Z := fun Z' h => by
    have h1 := h.2.2.2.2.1
    rw [e] at h1
    exact Is.uniq ⟨h1.1, h1.2.2.1, h1.2.2.2⟩ hZ
  exact ⟨e, Z, hZ, hp, hu _ (Classical.epsilon_spec ⟨Z, hp⟩), hu⟩

end IGBlueprint.Lib.N63_7Fin
