import IGBlueprint.S34InwardData
import IGBlueprint.DiskMean
import IGBlueprint.Lib.N21_2Inward

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2
variable {p : Seed}

theorem sum_reciprocal {ρ : ℝ} (h : -2 < ρ) (w v : ℝ)
    (c : (CircleWord.reciprocal w v ρ).Idx → Prop) {inst : DecidablePred c} :
    -2 < ∑ i, if c i then (CircleWord.reciprocal w v ρ).ρ i else 0 := by
  have hu : ∀ i : (CircleWord.reciprocal w v ρ).Idx, i = ⟨0, Nat.zero_lt_one⟩ :=
    fun i => Fin.ext (Nat.lt_one_iff.1 i.2)
  rw [Fintype.sum_eq_single (⟨0, Nat.zero_lt_one⟩ : (CircleWord.reciprocal w v ρ).Idx)
    fun i hi => absurd (hu i) hi]
  split_ifs
  · exact h
  · norm_num

theorem legal_reciprocal {ρ : ℝ} (h : -2 < ρ) (w v : ℝ)
    (ho : (CircleWord.reciprocal w v ρ).ordered) : (CircleWord.reciprocal w v ρ).legal :=
  ⟨ho, fun x _ => ⟨sum_reciprocal h w v (fun i => (CircleWord.reciprocal w v ρ).gap i ≤ x),
    sum_reciprocal h w v (fun i => x ≤ (CircleWord.reciprocal w v ρ).gap i)⟩⟩

theorem not_killed_reciprocal {ρ : ℝ} (h : -2 < ρ) (w v : ℝ) :
    ¬ (CircleWord.reciprocal w v ρ).killed := by
  rintro (h0 | h0)
  · exact absurd h0 (not_le.2
      (sum_reciprocal h w v (fun i => (CircleWord.reciprocal w v ρ).gap i = 0)))
  · exact absurd h0 (not_le.2
      (sum_reciprocal h w v (fun i => (CircleWord.reciprocal w v ρ).gap i = 2*π)))

/-- 34.2/01. -/
theorem Reciprocal (hp : p.good) (e : Inward) (he : e.chain) (s : ℝ) (i : ℤ) :
    let w := e.word p s i
    w.legal ∧ w.total = p.ρ ∧ w.strength p.q = p.a ∧ ¬ w.killed := by
  intro w
  have hgap : (e.w s + i*fullTurn) - (e.v s + i*fullTurn) ∈ Icc 0 fullTurn := by
    have h := (he.2.1.2.2 s (mem_univ s)).1
    rwa [add_sub_add_right_eq_sub]
  have ho : w.ordered := N21_2.reciprocal_ordered (by simpa [fullTurn] using hgap)
  have htot : w.total = p.ρ :=
    Fin.sum_univ_one (fun k : Fin 1 => (CircleWord.reciprocal (e.w s + i*fullTurn)
      (e.v s + i*fullTurn) p.ρ).ρ k)
  refine ⟨legal_reciprocal hp.2 _ _ ho, htot, ?_, not_killed_reciprocal hp.2 _ _⟩
  unfold CircleWord.strength
  rw [htot]
  have h0 : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hp.1).ne'
  have hπ := Real.pi_ne_zero
  unfold Seed.a Seed.A Seed.σ Seed.r fullTurn IGBlueprint.lam InteractingSLE.sleLambda
  field_simp
  ring

end IGBlueprint.Lib.N34_2
