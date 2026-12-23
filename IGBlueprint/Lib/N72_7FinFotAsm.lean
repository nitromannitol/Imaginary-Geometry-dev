import IGBlueprint.Lib.N72_7FinFotDefs
import IGBlueprint.Lib.N72_7FinFotTgt
import IGBlueprint.Lib.N72_7FinAsm

/-!
# Node 72.7, the foot: `FootStep` from the four parts

`bare_reading`: the reading of the bare word on the right line is `k - 4`. `walked_ae`: almost surely for the bare law each `Outer` curve has its tested walk.
`footStep_of_parts`: the passage through the foot.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full bs bs_valid lp_valid lp_permits lc fr)
open IGBlueprint.Lib.N47_2Fin (slitField)

theorem bs_bare {d : Candidate} {K : ℝ} (hd : d.e = pole) : bs d K .bare = ((Word.bare).outerSteps K).moved d.x := by
  unfold bs Candidate.profile; rw [ite_eq_left hd]

theorem slit_bare {d : Candidate} {K : ℝ} (hd : d.e = pole) (g : HField) :
    slitField d K g = moveField hWin d.x 0 (centeredOut (dual K) g) := by
  unfold slitField; rw [ite_eq_left hd]

/-- **The reading of the bare word on the right line.** -/
theorem bare_reading {d : Candidate} {K : ℝ} (hK : 4 < K) (hd : d.e = pole) {y : ℝ} (hy : 0 < y + d.x) :
    y ∉ (bs d K .bare).changes ∧ (bs d K .bare).reading (dual K) (Side.right).θ .right y = dual K - 4 := by
  have hK0 : 0 < K := by linarith
  rw [bs_bare hd]
  constructor
  · intro h
    simp only [Steps.moved, Word.outerSteps, Steps.exchangeBanks, Word.wallData, Word.breaks, Word.bare, Finset.mem_image, Finset.mem_insert] at h
    obtain ⟨t, ht, e⟩ := h
    have : t = 0 := by
      have h' : t = 0 ∨ 0 = t := by simpa using ht
      exact h'.elim id Eq.symm
    subst this; linarith
  · have hn : -(y + d.x)⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 hy)
    have h1 : (Word.bare).heights K (-(y + d.x)⁻¹) = -(π / √K) := by
      unfold Word.heights InteractingSLE.forceBoundaryData
      rw [ite_eq_left hn]
      have : (Finset.univ : Finset (Fin (Word.bare).left.length)) = ∅ := Finset.univ_eq_empty_iff.2 ⟨fun i => i.elim0⟩
      simp [this]
    have hs : 0 < √K := Real.sqrt_pos.2 hK0
    have hq : √K * √K = K := Real.mul_self_sqrt hK0.le
    have hk : √(16 / K) = 4 / √K := by
      rw [Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    unfold Steps.reading Steps.moved Word.outerSteps Steps.exchangeBanks Word.wallData
    simp only []
    rw [h1, ite_eq_right (not_lt.2 hy.le)]
    have hlam : lam (16 / K) = π / √(16 / K) := rfl
    have hchi : chi (16 / K) = 2 / √(16 / K) - √(16 / K) / 2 := rfl
    unfold dual Side.θ
    rw [hlam, hchi, hk]
    simp only [Side.sign]
    have hpi := Real.pi_pos.ne'
    field_simp
    nlinarith [hq]

theorem bare_ok : Word.bare.legal := ⟨N1_3.ordered_bare, fun s r _ => by
  have : (Word.bare).cum s r = 0 := by cases s <;> rfl
  rw [this]; norm_num⟩

/-- **Each outer curve has its tested walk**, almost surely for the bare law. -/
theorem walked_ae (h1 : TurnStep) (h2 : SideStep) {K : ℝ} (hK : 4 < K) {S : WalkTests} (hS : Full (dual K) S) :
    ∀ᵐ g ∂(Word.bare).field K, ∀ q v₀ v₁ : ℝ, Extreme (bp K g) q v₀ v₁ → ∀ A, Outer (bp K g) q v₁ A → Walked K S g q A := by
  obtain ⟨B, hBc, hB, hBg⟩ := h2 K hK
  have key : ∀ᵐ g ∂(Word.bare).field K, ∀ d ∈ B, ∀ m : ℚ, 0 < (m : ℝ) → 0 < (m : ℝ) + d.x → ∀ c q' : ℝ,
      Arrives (dual K) (bs d K .bare) d.plan (Side.right).θ .right (slitField d K g) m c q' →
      ∃ (b' : Steps) (u' : BoundaryPlan), b'.valid ∧ (up u' (Side.right).θ .right).valid ∧ b'.permits (dual K) (up u' (Side.right).θ .right) ∧
        targetField (dual K) m (slitField d K g) ∈ S b' (up u' (Side.right).θ .right) ∧
        Turned (dual K) (Side.right).θ .right m b' u' (targetField (dual K) m (slitField d K g))
          ((cu (dual K) (bs d K .bare) (up d.plan (Side.right).θ .right) (slitField d K g)).part 0 c) q' := by
    refine (ae_ball_iff hBc).2 fun d hd => ae_all_iff.2 fun m => ?_
    obtain ⟨he, hv⟩ := hB d hd
    have hleg : N72_2Fin.Ch.Leg d .bare := ⟨bare_ok, he⟩
    by_cases hm : 0 < (m : ℝ) ∧ 0 < (m : ℝ) + d.x
    · have hang : ∀ i ∈ d.plan, i.θ < (Side.right).θ + π := fun i hi => by
        have h4 := (hv.2.2.1.2 i hi).2
        have h5 : (Side.right).θ = -(1 : ℝ) * π / 2 := rfl
        rw [h5]; linarith
      obtain ⟨b', U, hb', -, hU, h3⟩ := h1 (dual K) (bs d K .bare) d.plan (Side.right).θ .right m (N47_2Fin.dual_flowing hK) (bs_valid d K .bare)
        (lp_valid hv .right) (lp_permits hK hleg hv .right) hang hm.1 fun y hy => bare_reading hK he (by linarith [hm.2])
      filter_upwards [N72_2Fin.Ch.slit_ae hK hleg hv (h3 S hS)] with g hg _ _ c q' ha
      obtain ⟨u', hu', a1, a2⟩ := hg c q' ha
      exact ⟨b', u', hb', (hU u' hu').1, (hU u' hu').2, a1, a2⟩
    · exact ae_of_all _ fun g h5 h6 => absurd ⟨h5, h6⟩ hm
  filter_upwards [hBg, key] with g hg hk q v₀ v₁ hq A hA
  obtain ⟨d, hd, c, m₀, q', b1, b2, hlt, b3, b4, r, hr, r', hr', b5⟩ := hg q v₀ v₁ hq A hA
  obtain ⟨m, hm1, hm2⟩ := exists_rat_btwn hlt
  obtain ⟨b', u', c1, c2, c3, c4, c5⟩ := hk d hd m (b1.trans hm1) (by linarith) c q' (b4 m hm1.le hm2)
  have e := slit_bare (K := K) (hB d hd).1 g
  exact ⟨d.x, m, q', b', u', _, b1.trans hm1, by linarith, hm2, b3, c1, c2, c3, e ▸ c4, e ▸ c5, r, hr, r', hr', b5⟩

/-- **The passage through the foot, from the four parts.** -/
theorem footStep_of_parts (h1 : TurnStep) (h2 : SideStep) (h3 : NearStep) (h4 : CarryStep) : FootStep := fun p hp S hS => by
  have hK : 4 < p.K := hp.1.1
  filter_upwards [h3 p hp _ (walked_ae h1 h2 hK hS) S hS, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)] with x hx hg hf hs d hd t ht e
  obtain ⟨g, hG, φ, a, V, O, q, v₀, v₁, σ₀, σ₁, hN⟩ := hx hf hs d hd
  exact h4 p S x d hp (hg hf) hs hd g φ a V O q v₀ v₁ σ₀ σ₁ hN (hG q v₀ v₁ hN.extr) t ht e

end IGBlueprint.Lib.N72_7Fin.Fot
