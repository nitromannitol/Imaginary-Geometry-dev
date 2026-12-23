import IGBlueprint.Lib.N38_3FinLowRun

/-!
# Node 38.3: the points hit on the side without force, from above

Every such point, up to countably many, is hit soon after a restart at a zero of the gap with the other mark at distance at
least `δ` in between. The flow at the restart time carries these points to hits of a copy of the chord of weight zero, and it
contracts by at most a constant factor there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.ExtMillerWu

/-- A map that contracts by at most a constant factor does not lower the dimension. -/
theorem dimH_le_of_expand {φ : ℝ → ℝ} {A : Set ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → c * (y - x) ≤ φ y - φ x) : dimH A ≤ dimH (φ '' A) := by
  have hd : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ c⁻¹ * dist (φ x) (φ y) := by
    have key : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → dist x y ≤ c⁻¹ * dist (φ x) (φ y) := fun x hx y hy hxy => by
      have h1 := h x hx y hy hxy
      have h2 : 0 ≤ φ y - φ x := (mul_nonneg hc.le (sub_nonneg.2 hxy)).trans h1
      rw [dist_comm, dist_comm (φ x), Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy), abs_of_nonneg h2,
        inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
      exact h1
    intro x hx y hy
    rcases le_total x y with hxy | hxy
    · exact key x hx y hy hxy
    · rw [dist_comm, dist_comm (φ x)]; exact key y hy x hx hxy
  have hinj : InjOn φ A := fun x hx y hy hxy => by
    have := hd x hx y hy
    rw [hxy, dist_self, mul_zero] at this
    exact dist_le_zero.1 this
  have hl : LipschitzOnWith ⟨c⁻¹, (inv_pos.2 hc).le⟩ (Function.invFunOn φ A) (φ '' A) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hinj.leftInvOn_invFunOn hx, hinj.leftInvOn_invFunOn hy]
    exact hd x hx y hy
  have := hl.dimH_image_le
  rwa [hinj.leftInvOn_invFunOn.image_image] at this

/-- **The points hit soon after a restart** are carried to hits of the copy. -/
theorem dimH_aj_le {K : ℝ} {nL : ℕ} {xL ρL : Fin nL → ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓖 : Filtration ℝ≥0 mΩ} {W V : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
    (h : Lf K 0 xL ρL P 𝓖 W V VL B) {ω : Ω} (hw0 : W 0 ω = 0) {ε : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) {f : CPath}
    (hdc : Continuous (cDr K 0 f))
    (hF : V (zt W V ε 1 ω) ω = W (zt W V ε 1 ω) ω → Fol K 0 W VL (zt W V ε 1 ω) 1 δ f ω) :
    dimH (Aj W V VL ε δ ω) ≤ dimH (Hs (cDr K 0 f)) := by
  set σ := zt W V ε 1 ω with hσ
  have hwc := h.wrc ω
  have hσm : (σ : ℝ) ∈ Icc (0 : ℝ) σ := ⟨σ.coe_nonneg, le_rfl⟩
  refine (dimH_le_of_expand (φ := fun x => regFlow (wr W ω) δ x σ) (Real.exp_pos (-(2 / (δ * δ) * σ)))
    fun x hx y hy hxy => ?_).trans (dimH_mono ?_)
  · have hrx := h.reg_of_mem hδ hw0 hx.2.1
    exact (hrx.ctr hwc hδ (x₁ := y) σ.coe_nonneg le_rfl le_rfl).lo x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩ hxy
  · rintro _ ⟨x, hx, rfl⟩
    have hrx := h.reg_of_mem hδ hw0 hx.2.1
    refine ⟨hδ.trans_le (hrx σ hσm), fun y hy => ?_⟩
    exact h.transport' hw0 hδ hdc (hF hx.1) hx (r := x) (η := 0) le_rfl (by simp) (by simp [hσ]) hy

/-- **The other side, from above.** -/
theorem upCopy : UpCopy := by
  intro K ρ hK hρ p hp ν hν
  obtain ⟨e, 𝓖, W, V, VL, B, β, hstd, hP, h, hβ, hβB, hW⟩ := exists_run (by linarith : 0 < K) hρ
  rw [← wiener_unique hβB hν]
  have := borel_cpath
  refine ae_transfer hβ ?_
  filter_upwards [hW, h.w0, h.ev.2.2.2.2, ae_copies h hK hp hν] with ω h1 h2 h3 h4
  have e1 : (fun s => -cDr K ρ (β ω) s) = wr W ω := funext fun s => (h1 s.toNNReal).symm
  simp only [e1]
  refine ⟨_, fun n => Aj W V VL (denseSeq ℝ≥0 n.unpair.1) (1 / ((n.unpair.2 : ℝ) + 1)) ω, countable_eat (W := W) (V := V) (ω := ω),
    (h.cover h3 h2).trans (union_subset_union_right _ (iUnion_subset fun j => ?_)), fun n => ?_⟩
  · refine subset_iUnion_of_subset (Nat.pair j.1 j.2) ?_
    simp only [Nat.unpair_pair, subset_refl]
  · obtain ⟨f, hf, hF⟩ := h4 n.unpair
    exact ⟨cDr K 0 f, hf.1, dimH_aj_le h h2 (by positivity) hf.2.1 hF⟩

end IGBlueprint.Lib.N38_3Fin
