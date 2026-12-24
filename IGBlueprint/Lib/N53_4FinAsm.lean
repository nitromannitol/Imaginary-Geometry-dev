import IGBlueprint.Lib.N53_4FinDefs
import IGBlueprint.Lib.N46_3FinAsm
import IGBlueprint.Lib.N48_6Fin

/-!
# Node 53.4: the statement from the steps

`low`: the first clause has no inputs (the four steps of node 48.6). `n53_4_of_steps`: the statement from 34.2, 53.1, 53.3 and the steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_4Fin

open scoped IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (Open34_2)

/-- **The first clause**, without inputs. -/
theorem low (K : ℝ) (p : Seed) (hK : narrow K) (hp : p.sector K) : occupiedLow K p :=
  N48_6Fin.kerStep K p hK hp ((N48_6Fin.realStep K p hK hp).mono fun x hx => N48_6Fin.secStep K p x.rep hK hp hx) (N48_6Fin.measStep K p hK hp)

/-- The event of a visit is measurable up to a null set. -/
theorem visited_null {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} (h : (lowVisits K G p z).tested (wpField p.r)) (i : ℕ) :
    NullMeasurableSet ((lowVisits K G p z).visited i) (wpField p.r) := by
  obtain ⟨hit, _, _, h1, _, _, h2, h3⟩ := h
  have h4 : NullMeasurableSet (⋃ j : ℤ, {x | hit i j ((lowVisits K G p z).test x i 0 j) = true}) (wpField p.r) :=
    NullMeasurableSet.iUnion fun j =>
      ((h1 i j).comp_aemeasurable (h2 i 0 j)).nullMeasurableSet_preimage (measurableSet_singleton true)
  refine h4.congr (h3.mono fun x hx => propext ?_)
  show x ∈ ⋃ j : ℤ, {x | hit i j ((lowVisits K G p z).test x i 0 j) = true} ↔ _
  rw [mem_iUnion]
  exact ⟨fun ⟨j, hj⟩ => (((hx i 0).1 j).1 hj).1, fun h => ⟨_, ((hx i 0).1 _).2 ⟨h, rfl⟩⟩⟩

/-- The inputs at almost every field. -/
theorem env_of (h1 : N53_1Fin.Corrected) (h3 : N53_3Fin.Corrected) (s1 : ChordStep) {K : ℝ} {p : Seed} {z : SeedList} (hK : narrow K)
    (hp : p.sector K) (hz : N53_1Fin.Labels z) : Env K (N36_2Fin.plainFill K) p z := by
  obtain ⟨a1, a2, a3, a4⟩ := h1 K p z hK hp hz.1 hz.2
  have b := h3 K p z hK hp hz.1 hz.2
  refine ⟨hK, hp, hz, a1, visited_null a2, a3, b, ?_⟩
  have hv : ∀ᵐ h ∂wpField p.r, ∀ i, h ∈ (lowVisits K (N36_2Fin.plainFill K) p z).visited i →
      ∃ o, N53_3Fin.valid (N36_2Fin.plainFill K) o (N53_3Fin.cutAt K (N36_2Fin.plainFill K) p z i h) ∧
        o.locates (N53_3Fin.cutAt K (N36_2Fin.plainFill K) p z i h) := by
    refine ae_all_iff.2 fun i => ?_
    obtain ⟨o, M, -, -, h4, -⟩ := b i
    exact (ae_restrict_iff'₀ (visited_null a2 i)).1 (h4.mono fun h h5 => ⟨o h, h5.1, h5.2.1⟩)
  filter_upwards [N48_6Fin.realStep K p hK hp, s1 K p hK hp, a4, a1.2.2.2.2.2.2, hv] with h c1 c2 c3 c4 c5
  exact ⟨c1, c2, c3, c4, c5⟩

/-- **Node 53.4 from the steps.** -/
theorem n53_4_of_steps (h34 : Open34_2) (h1 : N53_1Fin.Corrected) (h3 : N53_3Fin.Corrected) (s1 : ChordStep) (s2 : NearStep) (s3 : ViewStep)
    (s4 : MarkStep) (s5 : MeasStep) (s6 : SrvStep) (s7 : EndStep) : Shared53_4 := by
  intro K p hK hp
  refine ⟨low K p hK hp, ?_⟩
  obtain ⟨z, hz⟩ := N46_3Fin.exists_labels
  have E := env_of h1 h3 s1 hK hp hz
  have hG : ∀ᵐ h ∂wpField p.r, Geo K p h := E.fld.mono fun h H => by
    obtain ⟨a1, a2⟩ := s2 K _ p z h hK hp hz H
    exact ⟨a2, a1, s4 K _ p z h hK hp hz H a1⟩
  have hM := s5 K p hK hp hG
  obtain ⟨hv, ht⟩ := s6 K _ p z E hG hM s3
  obtain ⟨-, X, hX, hXi⟩ := h34 (wpField p.r) (N46_3Fin.ext_good hp) (by show 4 < K; exact hp.1) (N46_3Fin.ext_P hp) (srv K _ p z) hv ht
  exact s7 K _ p z hK hp hM hG X hX hXi

end IGBlueprint.Lib.N53_4Fin
