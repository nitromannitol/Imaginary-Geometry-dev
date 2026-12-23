import IGBlueprint.Lib.N62_6FinFow
import IGBlueprint.Lib.N43_2FinAsm

/-!
# Node 62.6: what is known about the field of the half-plane

`Env`: the host for all rational balls near the landing point, and the contact rule for the stem. `ae_env`: it holds almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib

variable {k θ φ : ℝ} {d : Steps} {z : ℂ} {i : Idx} {U : Set (Word × (Curve × HField))} {E : Set (Word × (Stage × HField))} {d₀ : ℕ → ℂ}

/-- What is known about the field of the half-plane. -/
structure Env (k θ φ : ℝ) (d : Steps) (z : ℂ) (E : Set (Word × (Stage × HField))) (U : Set (Word × (Curve × HField))) (d₀ : ℕ → ℂ) (i : Idx) (h : HField) : Prop where
  host : ∀ q ε : ℚ, 0 < (ε:ℝ) → closedBall (q:ℝ) ε ⊆ ball (i.2.1 : ℝ) i.2.2.1 →
    ∃ T, Host k φ (d.value i.2.1) d (ball ((q:ℝ):ℂ) ε) T U d₀ (ball (i.2.1 : ℝ) i.2.2.1) h
  held : Held E k φ d d₀ h (Passage.ray hWin z (halfRay k θ d z h) k θ)

/-- The rays from `z` at the angle `θ` and from the dense list at the angle `φ` are sampled in one field. -/
theorem same_field2 (hk : flowing k) (hd : d.valid) (hz : z ∈ H) (hd₀ : denseList hWin d₀) :
    SameField (.proper hWin d.mean) k d.law (fun o : Option ℕ => o.elim z d₀) (fun o => o.elim θ fun _ => φ) id
      fun h o => o.elim (halfRay k θ d z h) fun j => halfRay k φ d (d₀ j) h := by
  have hlaw : (Background.proper hWin d.mean).law = d.law := ite_eq_right N43_1Fin.half_greenian.2.1
  refine ⟨hk, N43_1Fin.half_fits hd, N42_1Fin.prob_law hk hd, ⟨aemeasurable_id, by rw [hlaw]; exact Measure.map_id⟩, fun o => ?_⟩
  cases o with
  | none => exact (N43_2Fin.version hk hd hz).2
  | some j => exact (N43_2Fin.version hk hd (hd₀.1 ⟨j, rfl⟩)).2

theorem ae_env (hk : flowing k) (hd : d.valid) (hz : z ∈ H) (hU : Marked k U) (hd₀ : denseList hWin d₀) (hφ : |d.value i.2.1 + φ * chi k| < lam k)
    (hE : ∀ {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (B : Background) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ) (h : Ω → Fld B.U) (γ : Ω → ι → Ray),
      SameField B k P z θ h γ → ∀ᵐ x ∂P, ∀ i j, ∀ p ∈ E,
        let a := Passage.ray B.U (z i) (γ x i) k (θ i)
        let b := Passage.ray B.U (z j) (γ x j) k (θ j)
        ∀ d : Receiver, ∀ q, -2 < q → d.meets a p.1 q → d.transports k (θ j) (h x) (heldOf p.1 p.2.1 p.2.2) →
          ∀ t ∈ Ioo (0 : ℝ) 1, p.2.1.path.run t ∈ realPt '' d.base → ∀ u ∈ b.I, b.localArc u →
            d.F (p.2.1.path.run t) = pt (b.pos u) → d.continues p.2.1.path b t u)
    (hf : Disjoint (ball (i.2.1 : ℝ) i.2.2.1) (d.changes : Set ℝ)) : ∀ᵐ h ∂d.law, Env k θ φ d z E U d₀ i h := by
  have a1 : ∀ q ε : ℚ, ∀ᵐ h ∂d.law, 0 < (ε:ℝ) → closedBall (q:ℝ) ε ⊆ ball (i.2.1 : ℝ) i.2.2.1 →
      ∃ T, Host k φ (d.value i.2.1) d (ball ((q:ℝ):ℂ) ε) T U d₀ (ball (i.2.1 : ℝ) i.2.2.1) h := fun q ε => by
    by_cases h : 0 < (ε:ℝ) ∧ closedBall (q:ℝ) ε ⊆ ball (i.2.1 : ℝ) i.2.2.1
    · have hq : (q:ℝ) ∈ ball (i.2.1 : ℝ) i.2.2.1 := h.2 (mem_closedBall_self h.1.le)
      obtain ⟨T, -, -, -, h1⟩ := ae_host hk hd hU hd₀ (J := ball (i.2.1 : ℝ) i.2.2.1) (B := ball ((q:ℝ):ℂ) ε) isOpen_ball hq
        (fun y hy => ⟨N43_2Fin.value_const hd hf hy, disjoint_left.1 hf hy⟩) hφ isOpen_ball isBounded_ball (fun w hw hw0 => h.2 (by
          have h2 := closure_ball_subset_closedBall hw
          rw [mem_closedBall_iff_norm] at h2
          rw [mem_closedBall, Real.dist_eq]
          have h3 : w - ((q:ℝ):ℂ) = ((w.re - q : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hw0])
          rwa [h3, Complex.norm_real, Real.norm_eq_abs] at h2))
      exact h1.mono fun h' hh _ _ => ⟨T, hh⟩
    · exact Eventually.of_forall fun h' h1 h2 => absurd ⟨h1, h2⟩ h
  filter_upwards [ae_all_iff.2 fun q => ae_all_iff.2 (a1 q), hE _ _ _ _ _ _ (same_field2 (θ := θ) (φ := φ) hk hd hz hd₀)] with h h1 h2
  exact ⟨h1, fun j => h2 none (some j)⟩

end IGBlueprint.Lib.N62_6Fin
