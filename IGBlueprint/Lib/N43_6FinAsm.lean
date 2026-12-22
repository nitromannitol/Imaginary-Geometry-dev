import IGBlueprint.Lib.Stm43_6
import IGBlueprint.Lib.N43_6FinDefs
import IGBlueprint.Lib.N43_2FinAsm
import IGBlueprint.Lib.N43_2FinDsc
import IGBlueprint.Lib.N43_3FinLaw

/-!
# Node 43.6: the node from the landings of a dense list

`statement_of_dense`: node 43.6 from `DenseStep`, for every definition `F` of the mirrored field, which is never read. `F = flipField`
gives the frozen text (`n43_6_of_dense`), `F = N43_3Fin.flip` the text of the other group. The ray of angle `s.θ` sees the shore `s`, at a point of cumulative `c`,
as a wall of the height `wallH k s.opp ρ` with `ρ = k c / 4 + k - 4`, and `-2 < c < K / 2 - 2` is the landing window for `ρ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_6Fin

open IGBlueprint IGBlueprint.Lib

/-- Node 43.6 with a free mirrored field, for the arms of `N43_3FinDefs.lean`. -/
def Statement (F : HField → HField) : Prop :=
  ∀ (K : ℝ) (w : Word) (z : ℕ → ℂ) (_hK : 8 ≤ K) (_hw : w.twoEnded K) (_hz : denseList hWin z),
    ∀ᵐ h ∂w.field K, ∀ s : Side,
      s.physicalRay ⊆ closure (range fun i => (N43_3Fin.arm F (atLabel K w (z i) h) s).path.finish)

/-- With the frozen `flipField` this is the frozen text. -/
theorem statement_frozen : Statement flipField ↔ IGBlueprint.Lib.Stm.n43_6 := Iff.rfl

variable {K : ℝ} {w : Word} {s : Side}

/-- The height of the shore, seen by the ray of its colour. -/
theorem shore_height (hK : 8 ≤ K) (hw : w.twoEnded K) {x : ℝ} (hx : x ∈ s.ray) (hb : x ∉ w.breaks) :
    ∃ ρ ∈ Ioo (crit (dual K)) (avoid (dual K)),
      (w.unsigned K).value x + s.θ * chi (dual K) = wallH (dual K) s.opp ρ := by
  have hK0 : 0 < K := by linarith
  obtain ⟨hk, -⟩ := N43_3Fin.dual_flowing hK
  have h1 := hw.1.2 s |x| (abs_nonneg x)
  have h2 := hw.2 s |x| (abs_nonneg x)
  refine ⟨dual K * w.cum s |x| / 4 + dual K - 4, ⟨?_, ?_⟩, ?_⟩
  · unfold crit; nlinarith [hk.1]
  · have h3 : dual K * avoid K = 8 - 2 * dual K := by unfold dual avoid; field_simp; ring
    have h4 := mul_lt_mul_of_pos_left h2 hk.1
    rw [h3] at h4
    show _ < dual K / 2 - 2
    linarith
  · rw [N43_3Fin.value_unsigned hw.1.1 hx hb, N43_3Fin.lam_K hK0]
    have h3 : s.θ * chi (dual K) = -s.sign * (period (dual K) / 4) := by
      unfold Side.θ period; ring
    rw [h3, N43_3Fin.period_dual _ hk.1]
    unfold wallH
    cases s <;> simp only [Side.sign, Side.opp] <;> ring

/-- The first arc of a ray which lands on its shore is the whole arm. -/
theorem arm_finish (F : HField → HField) {z : ℂ} {h : HField} (hz : z ∈ H) {x : ℝ} (hx : x ∈ s.ray)
    (hf : N28_2Fin.Fine (around hWin z) (halfRay (dual K) s.θ (w.unsigned K) z h))
    (hl : Ray.lands hWin z (halfRay (dual K) s.θ (w.unsigned K) z h) (realPt x)) :
    (N43_3Fin.arm F (⟨K, w, z, h⟩ : ArmInput) s).path.finish = realPt x := by
  have h1 : ((⟨K, w, z, h⟩ : ArmInput).initial s).finish = realPt x :=
    (N43_2Fin.closeStep z _ _ hz hf (N17_2Far.pt_real_mem x) hl).2.1
  have h2 : (⟨K, w, z, h⟩ : ArmInput).land s = x := by unfold ArmInput.land; rw [h1]; rfl
  have h3 : (⟨K, w, z, h⟩ : ArmInput).land s ∈ s.ray := by rw [h2]; exact hx
  have h4 : (N43_3Fin.arm F (⟨K, w, z, h⟩ : ArmInput) s).path = (⟨K, w, z, h⟩ : ArmInput).initial s := by
    unfold N43_3Fin.arm
    simp only
    split_ifs
    rfl
  rw [h4]; exact h1

/-- A point of a shore has rational intervals of the shore near it, off a finite set. -/
theorem exists_near (S : Finset ℝ) {x : ℝ} (hx : x ∈ s.ray) {O : Set Sph} (hO : O ∈ 𝓝 (realPt x)) :
    ∃ p q : ℚ, (p : ℝ) < q ∧ Ioo (p : ℝ) q ⊆ s.ray ∧ Disjoint (Ioo (p : ℝ) q) (S : Set ℝ) ∧
      ∀ y ∈ Ioo (p : ℝ) q, realPt y ∈ O := by
  have h1 : ∀ᶠ r in 𝓝 x, r ∉ ((S : Set ℝ) \ {x}) :=
    ((S.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
  have hc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have h2 : ∀ᶠ r in 𝓝 x, realPt r ∈ O := hc.continuousAt.eventually hO
  have h3 : ∀ᶠ r in 𝓝 x, r ∈ s.ray := by
    have : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
    exact this.mem_nhds hx
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and h3))
  obtain ⟨q, b1, b2⟩ := exists_rat_btwn (show x < x + ε by linarith)
  obtain ⟨p, b3, b4⟩ := exists_rat_btwn b1
  have h5 : ∀ y ∈ Ioo (p : ℝ) q, dist y x < ε := fun y hy => by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  exact ⟨p, q, b4, fun y hy => (h4 (h5 y hy)).2.2, disjoint_left.2 fun y hy hS =>
    (h4 (h5 y hy)).1 ⟨hS, ne_of_gt (b3.trans hy.1)⟩, fun y hy => (h4 (h5 y hy)).2.1⟩

/-- **The node from `DenseStep`**, for every mirrored field. -/
theorem statement_of_dense (hD : DenseStep) (F : HField → HField) : Statement F := by
  intro K w z hK hw hz
  obtain ⟨hk, -⟩ := N43_3Fin.dual_flowing hK
  have hb := N43_3Fin.steps_valid K w
  have hzH : ∀ i, z i ∈ H := fun i => hz.1 ⟨i, rfl⟩
  have key : ∀ᵐ h ∂(w.unsigned K).law, ∀ s : Side,
      s.physicalRay ⊆ closure (range fun i => (N43_3Fin.arm F (⟨K, w, z i, h⟩ : ArmInput) s).path.finish) := by
    have h1 : ∀ᵐ h ∂(w.unsigned K).law, ∀ s : Side, ∀ p q : ℚ, (p : ℝ) < q → Ioo (p : ℝ) q ⊆ s.ray →
        Disjoint (Ioo (p : ℝ) q) (w.breaks : Set ℝ) → ∃ i, ∃ x ∈ Ioo (p : ℝ) q,
          Ray.lands hWin (z i) (halfRay (dual K) s.θ (w.unsigned K) (z i) h) (realPt x) := by
      have key : ∀ s : Side, ∀ᵐ h ∂(w.unsigned K).law, ∀ p q : ℚ, (p : ℝ) < q → Ioo (p : ℝ) q ⊆ s.ray →
          Disjoint (Ioo (p : ℝ) q) (w.breaks : Set ℝ) → ∃ i, ∃ x ∈ Ioo (p : ℝ) q,
            Ray.lands hWin (z i) (halfRay (dual K) s.θ (w.unsigned K) (z i) h) (realPt x) := by
        refine fun s => ae_all_iff.2 fun p => ae_all_iff.2 fun q => ?_
        by_cases hpq : (p : ℝ) < q ∧ Ioo (p : ℝ) q ⊆ s.ray ∧ Disjoint (Ioo (p : ℝ) q) (w.breaks : Set ℝ)
        swap
        · exact ae_of_all _ fun h a b c => absurd ⟨a, b, c⟩ hpq
        obtain ⟨h1, h2, h3⟩ := hpq
        have hm : ((p : ℝ) + q) / 2 ∈ Ioo (p : ℝ) q := ⟨by linarith, by linarith⟩
        obtain ⟨ρ, hρ, h4⟩ := shore_height hK hw (h2 hm) (disjoint_left.1 h3 hm)
        have hball : Metric.ball (((p : ℝ) + q) / 2) (((q : ℝ) - p) / 2) = Ioo (p : ℝ) q := by
          rw [Real.ball_eq_Ioo]; congr 1 <;> ring
        have h5 : ∀ x ∈ Ioo (p : ℝ) q, (w.unsigned K).value x + s.θ * chi (dual K) = wallH (dual K) s.opp ρ := by
          intro x hx
          rw [← h4]
          congr 1
          exact N43_2Fin.value_const hb (by rw [hball]; exact h3) (by rw [hball]; exact hx)
        filter_upwards [hD (dual K) s.θ (w.unsigned K) s.opp ρ p q z hk hb hρ h1 h3 h5 hz] with h h6 _ _ _
        exact h6
      filter_upwards [key .left, key .right] with h a b s
      cases s
      · exact a
      · exact b
    have h2 : ∀ᵐ h ∂(w.unsigned K).law, ∀ (s : Side) (i : ℕ),
        N28_2Fin.Fine (around hWin (z i)) (halfRay (dual K) s.θ (w.unsigned K) (z i) h) := by
      have key : ∀ s : Side, ∀ᵐ h ∂(w.unsigned K).law, ∀ i : ℕ,
          N28_2Fin.Fine (around hWin (z i)) (halfRay (dual K) s.θ (w.unsigned K) (z i) h) := fun s =>
        ae_all_iff.2 fun i => N43_2Fin.ae_fine_half (θ := s.θ) hk hb (hzH i)
      filter_upwards [key .left, key .right] with h a b s
      cases s
      · exact a
      · exact b
    filter_upwards [h1, h2] with h h3 h4 s
    rintro _ ⟨x, hx, rfl⟩
    refine mem_closure_iff_nhds.2 fun O hO => ?_
    obtain ⟨p, q, a1, a2, a3, a4⟩ := exists_near (s := s) w.breaks hx hO
    obtain ⟨i, y, hy, hl⟩ := h3 s p q a1 a2 a3
    exact ⟨_, a4 y hy, i, arm_finish F (hzH i) (a2 hy) (h4 s i) hl⟩
  rw [← N43_3Fin.field_unsigned K w] at key
  exact ae_of_ae_map N7_1F.measurable_neg_fld.aemeasurable key

/-- **The frozen statement from `DenseStep`.** -/
theorem n43_6_of_dense (hD : DenseStep) : IGBlueprint.Lib.Stm.n43_6 := statement_of_dense hD flipField

end IGBlueprint.Lib.N43_6Fin
