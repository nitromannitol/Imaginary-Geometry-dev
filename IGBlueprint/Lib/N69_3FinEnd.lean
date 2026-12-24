import IGBlueprint.Lib.N69_3FinPth
import IGBlueprint.Lib.N64_4FinNul

/-!
# Node 69.3: no test at the end of a copy

**`end_off`**: almost surely, at a genuine landing, the end of each copy (the landing point, or the root for the last copy) is in no test.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_2Fin (Reg gapV clsV Rm_pole Rm_last)

variable {K : ℝ} {w : Word} {u : ℂ} {D : HitBook}

/-- A boundary point is in no closed ball of the tests. -/
theorem ball_off (hu : u ∈ H) {x : Sph} (hx : x ∈ closure half) (hn : x ∉ half) (q : ℚ × ℚ × ℚ) : roundOut u x ∉ pt '' D.tests (.inl q) := by
  rintro ⟨y, hy, e⟩
  refine hn (N47_3Fin.roundOut_half hu hx (e ▸ ⟨y, ?_, rfl⟩))
  unfold HitBook.tests at hy
  dsimp only at hy
  split_ifs at hy with h
  · show y ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff]
    have h1 := norm_le_norm_add_norm_sub' y ((q.1 : ℂ) + (q.2.1 : ℂ)*Complex.I)
    have h2 := mem_closedBall_iff_norm.1 hy
    linarith [h.2]
  · exact absurd hy (notMem_empty _)

/-- The real points in a test. -/
def Bad (D : HitBook) (u : ℂ) : Set ℝ := {x | ∃ t, roundOut u (realPt x) ∈ pt '' D.tests t}

theorem real_not_half (x : ℝ) : realPt x ∉ half := by
  rintro ⟨z, hz, e⟩
  have h1 : z = x := OnePoint.coe_injective e
  have h2 : 0 < z.im := hz
  rw [h1] at h2; simp at h2

theorem bad_null (hu : u ∈ H) (D : HitBook) : volume (Bad D u) = 0 := by
  refine Set.Countable.measure_zero ?_ _
  have h1 : Bad D u ⊆ ⋃ j : ℕ, {x : ℝ | roundOut u (realPt x) = pt (D.boundary j)} := by
    rintro x ⟨t, ht⟩
    cases t with
    | inl q => exact absurd ht (ball_off hu (N7_3Fin.realPt_mem x) (real_not_half x) q)
    | inr j =>
      obtain ⟨y, hy, e⟩ := ht
      exact mem_iUnion.2 ⟨j, by rw [mem_ofPred_eq, ← e, show y = D.boundary j from hy]⟩
  refine (countable_iUnion fun j => Set.Subsingleton.countable fun x hx y hy => ?_).mono h1
  exact N7_3Fin.realPt_inj (N47_3Fin.roundOut_inj hu (N7_3Fin.realPt_mem x) (N7_3Fin.realPt_mem y) (hx.trans hy.symm))

/-- **The landing point is in no test.** -/
theorem land_off (hK : narrow K) (hu : u ∈ H) (D : HitBook) : ∀ᵐ g ∂w.field K, (low K w u g).regularHit → (low K w u g).x ∉ Bad D u := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hb : (w.outerSteps K).valid := N47_2Fin.outerSteps_valid K w
  have hz := N62_7Fin.seed_mem hu
  have h1 := N64_3Fin.ae_good (θ := Side.right.θ+π-π) hk hb hz
  have h2 := N43_2Fin.nullStep N31_2Fin.n31_2 (dual K) (Side.right.θ+π-π) _ _ hk hb hz (Bad D u \ ((w.outerSteps K).changes : Set ℝ)) disjoint_sdiff_left
    (measure_mono_null sdiff_subset (bad_null hu D))
  rw [← N56_9Fin.out_law K w] at h1 h2
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out _).aemeasurable h1, ae_of_ae_map (N56_9Fin.meas_out _).aemeasurable h2] with g a1 a2 a3 hx
  obtain ⟨hP, q, hq, hl⟩ := a1
  obtain ⟨-, c2, -⟩ := N43_2Fin.closeStep _ _ q hz hP.1 hq hl
  have e1 : realPt (low K w u g).x = q := a3.1.2.2.symm.trans c2
  exact a2 _ ⟨hx, a3.2⟩ (e1 ▸ hl)

/-- **No test at the end of a copy.** -/
theorem end_off (hK : narrow K) (hu : u ∈ H) (hD : D.forProfile w u) : ∀ᵐ g ∂w.field K, (low K w u g).regularHit →
    N62_7Fin.Slit (low K w u g).stem (low K w u g).z (low K w u g).x (low K w u g).port (low K w u g).seam →
      ∀ i, ∀ t, toD u (low K w u g) i pole ∉ pt '' D.tests t := by
  filter_upwards [land_off (w := w) hK hu D] with g h h1 hz i t ht
  have e : toD u (low K w u g) i pole = roundOut u ((low K w u g).stem.hydroChart (Rm (low K w u g) i pole)) := rfl
  by_cases hi : i = (low K w u g).index.natAbs
  · subst hi
    rw [e, Rm_last, (N62_7Fin.geomStep _ _ _ _ _ hz).1] at ht
    have hp : roundOut u pole = roundIn u (realPt 0) := by
      show roundIn u (exchange pole) = _
      rw [N17_2Ends.exchange_pole]; rfl
    cases t with
    | inl q => exact ball_off hu N1_1.pole_mem_closure_half (by rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty _ h) q ht
    | inr j =>
      obtain ⟨y, hy, e1⟩ := ht
      refine hD.2.2 0 (Finset.mem_insert_self _ _) j ?_
      rw [← hp, ← e1, show y = D.boundary j from hy]
  · rw [e, Rm_pole hi] at ht
    have e1 : (low K w u g).stem.hydroChart (realPt (clsV (low K w u g))) = realPt (low K w u g).x := by
      have h2 : clsV (low K w u g) ∈ ({(low K w u g).port .left, (low K w u g).port .right} : Set ℝ) := by
        unfold clsV; split_ifs
        exacts [mem_insert _ _, mem_insert_of_mem _ rfl]
      rw [← hz.tip] at h2; exact h2
    rw [e1] at ht
    exact h h1 ⟨t, ht⟩

end IGBlueprint.Lib.N69_3Fin
