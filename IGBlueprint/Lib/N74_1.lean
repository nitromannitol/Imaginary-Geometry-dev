import IGBlueprint.S73ChangesData
import IGBlueprint.Lib.ArcNonconstancy

/-!
# Node 74.1, the accesses and the reduction

* `exists_access`: a point of `closure U \ U` is the value of an access on the circle, for a
  disc uniformization `f` of `U`.
* `seedAccess_spec`, `tip_spec`, `gap_pos`: the seed and the tip accesses of a generated ray.
* `n74_1_of`: the statement of 74.1 from (G), a uniform gap at one cut in one rescaling, and
  (Dv), the cross ratio comparison for large `n`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N74_1

open IGBlueprint

/-- Restated with the body of `IGBlueprint.PlaneRay.seedAccess` (`S74Reversal.lean`). -/
def seedAccess (e : PlaneRay) (t : ℝ) :=
  Classical.epsilon fun z : ℂ => z ∈ frontier D ∧ e.inv t (pt z) = pt 0

/-- Restated with the body of `IGBlueprint.slitCrossRatio` (`S74Reversal.lean`). -/
def slitCrossRatio (e : PlaneRay) (n : ℕ) (R : ℝ) :=
  let A := e.path
  let p := A.run (A.firstRadius (Real.exp (-(n : ℝ))/8))
  let b := A.run (A.lastRadius (8*Real.exp n))
  ∃ (f : SphereMap) (p₁ p₂ b₁ b₂ : ℂ),
    Extended f disc A.traceᶜ ∧
    (∀ z ∈ ({p₁,p₂,b₁,b₂} : Set ℂ), z ∈ frontier D) ∧
    (∃ θ₁ θ₂ θ₃ θ₄ : ℝ, p₁ = cis θ₁ ∧ p₂ = cis θ₂ ∧ b₁ = cis θ₃ ∧ b₂ = cis θ₄ ∧
      θ₁ < θ₂ ∧ θ₂ < θ₃ ∧ θ₃ < θ₄ ∧ θ₄ < θ₁ + 2 * Real.pi) ∧
    f (pt p₁) = p ∧ f (pt p₂) = p ∧ p₁ ≠ p₂ ∧
    f (pt b₁) = b ∧ f (pt b₂) = b ∧ b₁ ≠ b₂ ∧
    R = ‖p₁-p₂‖*‖b₁-b₂‖/(‖p₁-b₁‖*‖p₂-b₂‖)

/-! ### Accesses -/

theorem mem_frontier_D {z : ℂ} (hz : ‖z‖ = 1) : z ∈ frontier D := by
  show z ∈ frontier (ball (0 : ℂ) 1)
  rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm]
  exact hz

/-- A point of `closure U \ U` is the value of an access on the circle. -/
theorem exists_access {f : SphereMap} {U : Region} (hf : Extended f disc U) {p : Sph}
    (hp : p ∈ closure U) (hpU : p ∉ U) : ∃ z : ℂ, z ∈ frontier D ∧ f (pt z) = p := by
  have hK : IsCompact (closure disc) := isClosed_closure.isCompact
  have hcl : IsClosed (f '' closure disc) := (hK.image_of_continuousOn hf.2).isClosed
  have hsub : U ⊆ f '' closure disc := by
    rw [← hf.1.2.2.1.image_eq]
    exact image_mono subset_closure
  obtain ⟨x, hx, hfx⟩ := closure_minimal hsub hcl hp
  obtain ⟨z, hz, rfl⟩ := IGBlueprint.Lib.SphereRiemann.closure_disc_subset hx
  refine ⟨z, mem_frontier_D ?_, hfx⟩
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
  · have hin : pt z ∈ disc := mem_image_of_mem pt (mem_ball_zero_iff.2 h)
    have := hf.1.2.2.1.mapsTo hin
    rw [hfx] at this
    exact absurd this hpU
  · exact h

theorem atTip_of_generated {e : PlaneRay} (hg : e.generated) (u : ℝ) : e.atTip u :=
  ((hg u).2.2.2 u le_rfl).2.1

theorem extended_inv {e : PlaneRay} (hg : e.generated) (u : ℝ) :
    Extended (e.inv u) disc (e.domain u) :=
  (atTip_of_generated hg u).1.1

theorem zero_notMem_domain (e : PlaneRay) (u : ℝ) : pt 0 ∉ e.domain u := fun h =>
  (connectedComponentIn_subset _ _ h) (mem_image_of_mem pt (mem_insert 0 _))

/-- The seed access: once `0` is on the boundary of the complement, `seedAccess` is an access
of the circle sent to `0`. -/
theorem seedAccess_spec {e : PlaneRay} (hg : e.generated) {u : ℝ}
    (h0 : pt 0 ∈ closure (e.domain u)) :
    seedAccess e u ∈ frontier D ∧ e.inv u (pt (seedAccess e u)) = pt 0 :=
  Classical.epsilon_spec (exists_access (extended_inv hg u) h0 (zero_notMem_domain e u))

theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := by
  rw [cis, Complex.norm_exp_ofReal_mul_I]

/-- The tip access. -/
theorem tip_spec {e : PlaneRay} (hg : e.generated) (u : ℝ) :
    cis (e.w u) ∈ frontier D ∧ e.inv u (pt (cis (e.w u))) = pt (e.η u) :=
  ⟨mem_frontier_D (norm_cis _), (atTip_of_generated hg u).2⟩

/-- The gap between tip and seed is positive for each ray. -/
theorem gap_pos {e : PlaneRay} (hg : e.generated) {u : ℝ} (h0 : pt 0 ∈ closure (e.domain u))
    (hη : e.η u ≠ 0) : 0 < ‖cis (e.w u) - seedAccess e u‖ := by
  refine norm_pos_iff.2 (sub_ne_zero.2 fun h => hη ?_)
  have h1 := (tip_spec hg u).2
  rw [h, (seedAccess_spec hg h0).2] at h1
  exact (Option.some_injective _ h1).symm

/-! ### The reduction -/

/-- **74.1 from (G) and (Dv).** -/
theorem n74_1_of (B : Set Curve)
    (hG : ∃ c > (0 : ℝ), ∀ u : ℝ, ∀ e : PlaneRay,
      e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) → e.path.Simple →
      e.path.map (dilation (Real.exp (-u))) ∈ B → c ≤ ‖cis (e.w u) - seedAccess e u‖)
    (hD : ∃ C > (1 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ e : PlaneRay,
      e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) → e.path.Simple →
      e.path.map (dilation (Real.exp n)) ∈ B →
      e.path.map (dilation (Real.exp (-(n : ℝ)))) ∈ B →
      ∃ R : ℝ, slitCrossRatio e n R ∧
        ∃ φ : ℂ → ℂ, EqOn φ (localCoord (e.j n ∘ e.inv (-(n : ℝ))))
            (pt ⁻¹' (e.inv (-(n : ℝ)) ⁻¹' e.domain n) ∩ D) ∧
          AnalyticAt ℂ φ (seedAccess e (-(n : ℝ))) ∧
          C⁻¹*‖deriv φ (seedAccess e (-(n : ℝ)))‖ ≤ R ∧
          R ≤ C*‖deriv φ (seedAccess e (-(n : ℝ)))‖) :
    ∃ C > (1 : ℝ), ∃ N : ℕ, ∀ n : ℕ, ∀ e : PlaneRay,
      e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) → e.path.Simple →
      e.path.map (dilation (Real.exp n)) ∈ B →
      e.path.map (dilation (Real.exp (-(n : ℝ)))) ∈ B →
      let s : ℝ := -(n : ℝ)
      let t : ℝ := n
      (∀ u ∈ ({s,t} : Set ℝ), C⁻¹ ≤ ‖cis (e.w u)-seedAccess e u‖) ∧
      (N ≤ n → ∃ R : ℝ, slitCrossRatio e n R ∧
        ∃ φ : ℂ → ℂ, EqOn φ (localCoord (e.j t ∘ e.inv s)) (pt ⁻¹' (e.inv s ⁻¹' e.domain t) ∩ D) ∧
          AnalyticAt ℂ φ (seedAccess e s) ∧
          C⁻¹*‖deriv φ (seedAccess e s)‖ ≤ R ∧ R ≤ C*‖deriv φ (seedAccess e s)‖) := by
  obtain ⟨c, hc, hgap⟩ := hG
  obtain ⟨C₁, hC₁, N, hder⟩ := hD
  have hC0 : 0 < max C₁ c⁻¹ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hCc : (max C₁ c⁻¹)⁻¹ ≤ c := inv_le_of_inv_le₀ hc (le_max_right _ _)
  have hCC : (max C₁ c⁻¹)⁻¹ ≤ C₁⁻¹ := inv_anti₀ (by linarith) (le_max_left _ _)
  refine ⟨max C₁ c⁻¹, lt_of_lt_of_le hC₁ (le_max_left _ _), N,
    fun n e hg ht hsimp h1 h2 => ⟨fun u hu => ?_, fun hN => ?_⟩⟩
  · rcases hu with h | h
    · rw [h]
      refine hCc.trans (hgap _ e hg ht hsimp ?_)
      show e.path.map (dilation (Real.exp (-(-(n : ℝ))))) ∈ B
      rw [neg_neg]
      exact h1
    · rw [show u = n from h]
      exact hCc.trans (hgap _ e hg ht hsimp h2)
  · obtain ⟨R, hR, φ, hEq, hA, hlo, hhi⟩ := hder n hN e hg ht hsimp h1 h2
    refine ⟨R, hR, φ, hEq, hA, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right hCC (norm_nonneg _)).trans hlo
    · exact hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

end IGBlueprint.Lib.N74_1
