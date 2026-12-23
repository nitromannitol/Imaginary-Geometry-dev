import IGBlueprint.Lib.N79_1FedFib
import IGBlueprint.Lib.N40_4FinQLoc

/-!
# `follows_edge` of node 79.1: fresh contacts

`fresh_off`: at a fresh contact the tip on the cover is no earlier tip, up to whole turns. `edge_at_of`: from the edge clause for the disk field to
the clause of `follows_edge`. `fresh_of`: `FreshStep` from `ContactStep` and `ChartStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1Edge (rot)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)

variable {p : PairParameters} {I : AnnularCut} {x r₁ κ₀ : ℝ} {r : Radial} {A : Curve} {τ u₀ : ℝ≥0} {Pt : ℝ≥0 → ℂ} {α : ℝ → ℝ}

theorem alpha_turn (hper : ∀ y, α (y + 2 * π) = α y - 2 * π) (y : ℝ) (k : ℤ) : α (y + k * (2 * π)) = α y - k * (2 * π) := by
  have h : Function.Periodic (fun y => α y + y) (2 * π) := fun y => by show α (y + 2 * π) + (y + 2 * π) = α y + y; rw [hper]; ring
  have h1 : α (y + k * (2 * π)) + (y + k * (2 * π)) = α y + y := h.int_mul k y
  linarith

/-- **At a fresh contact** the tip is no earlier tip. -/
theorem fresh_off (hI : I.marked) (ht : TipRead I) (hr : Rn p I r) (hAs : A.Simple) (hP : Rp I x r A τ Pt) (hanti : StrictAnti α)
    (hper : ∀ y, α (y + 2 * π) = α y - 2 * π)
    (hα : ∀ y : ℝ, Tendsto (refArg I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (α y))) {t : ℝ} (htt : t ∈ Icc (0:ℝ) 1)
    (hf : Fresh A t) (h3 : u₀ ≤ τ) (hrun : A.run t = pt (Pt u₀)) (hre : (Pt u₀).re = 0) {u : ℝ≥0} (hu : u < u₀) :
    Complex.exp (Complex.I * radialCoverTip r.W u) ≠ Complex.exp (Complex.I * radialCoverTip r.W u₀) := by
  intro e
  have hA := hr.run.gen
  have huτ := hu.le.trans h3
  have hT0 := edge_val hA hr.cont hr.exp hα hP h3 hre
  have hn : ‖radialTip r.W u‖ = 1 := by
    rw [← hr.exp, e, hr.exp, tip_norm hr.exp, hT0, Complex.ofReal_im, neg_zero, Real.exp_zero]
  have hre' : (Pt u).re = 0 := by
    by_contra h
    have h1 := hP.ins u huτ (lt_of_le_of_ne (hP.re u huτ).1 (Ne.symm h))
    have h2 := (ref_read I hI ht).2.1 _ h1.1
    rw [h1.2.1, hn] at h2
    exact lt_irrefl _ h2
  have hT := edge_val hA hr.cont hr.exp hα hP huτ hre'
  rw [hT, hT0, Complex.exp_eq_exp_iff_exists_int] at e
  obtain ⟨k, hk⟩ := e
  have h4 : α (Pt u).im = α (Pt u₀).im + k * (2 * π) := by
    have h5 : ((α (Pt u).im : ℝ) : ℂ) = ((α (Pt u₀).im + k * (2 * π) : ℝ) : ℂ) := by
      refine mul_left_cancel₀ Complex.I_ne_zero (hk.trans ?_)
      push_cast; ring
    exact_mod_cast h5
  have h6 : (Pt u).im = (Pt u₀).im + (-k : ℤ) * (2 * π) := hanti.injective (by
    rw [alpha_turn hper, h4]; push_cast; ring)
  -- the time of `u` on the line
  obtain ⟨φ, hφ⟩ := hP.clock
  have hτ : (0:ℝ) < τ := by exact_mod_cast hP.pos
  have hm : ∀ w : ℝ≥0, w ≤ τ → (w : ℝ) / τ ∈ unitInterval := fun w hw => ⟨by positivity, (div_le_one hτ).2 (by exact_mod_cast hw)⟩
  have hrunw : ∀ w : ℝ≥0, ∀ hw : w ≤ τ, A.run (φ.symm ⟨w / τ, hm w hw⟩) = pt (Pt w) := fun w hw => by
    rw [hφ, φ.apply_symm_apply]
    show pt (Pt (((w : ℝ) / τ).toNNReal * τ)) = _
    rw [Real.toNNReal_div (by positivity), Real.toNNReal_coe, Real.toNNReal_coe, div_mul_cancel₀ _ hP.pos.ne']
  have ht0 : ((φ.symm ⟨u₀ / τ, hm u₀ h3⟩ : unitInterval) : ℝ) = t := hAs (φ.symm _).2 htt ((hrunw u₀ h3).trans hrun.symm)
  have hlt : ((φ.symm ⟨u / τ, hm u huτ⟩ : unitInterval) : ℝ) < t := by
    rw [← ht0]
    exact φ.symm.strictMono (show (⟨u / τ, hm u huτ⟩ : unitInterval) < ⟨u₀ / τ, hm u₀ h3⟩ from by
      show (u : ℝ) / τ < u₀ / τ
      gcongr)
  refine hf _ ⟨(φ.symm _).2.1, hlt⟩ (-k) ?_
  rw [hrunw u huτ, hrun]
  refine congrArg pt (Complex.ext ?_ ?_)
  · show (Pt u).re = (value (pt (Pt u₀)) + _).re
    simp [hre', value, hre]
  · show (Pt u).im = (value (pt (Pt u₀)) + _).im
    rw [h6]; simp [value]

/-- **From the disk field to the field of the window.** -/
theorem edge_at_of (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {x' ρ : ℝ} (hx' : x' ∈ Ioo 0 I.modulus) (hr1 : r₁ ≤ x') (hr2 : r₁ ≤ ρ)
    (hAs : A.Simple) {h : Fld I.window} {φ : DiskField} (hh : restrictField (collar I x') h = toCollar p I x' φ) {t : ℝ} {c ε z a b : ℚ}
    (hz : OkT p I r₁ c ε z) (h1 : 0 < a) (h2 : (a : ℝ) < t) (h3 : t < b) (h4 : (b : ℝ) < 1)
    (hsub : (A.part a b).subarc ((rdr p I c ε z (readHalf p I c ε φ)).map rot)) : EdgeAt p I h A t ρ := by
  have he := edge_is_read hp hI hs ht hx' hz.small (hz.lt.trans_le hr1) (c := (c : ℝ)) hh
  rw [← he] at hsub
  have hin : (Classical.epsilon (I.EdgeVersion p false c ε z) (I.edgeField p h c ε)).trace ⊆ pt '' closedBall (-((c : ℝ) : ℂ)) ε := by
    by_contra hn
    have e1 : rdr p I c ε z (I.edgeField p h c ε) = Curve.const (pt 0) := by unfold rdr; rw [ite_eq_right hn]
    rw [e1] at hsub
    have h5 := sub_trace hsub
    have h0 : (0:ℝ) < a := by exact_mod_cast h1
    rw [N15_1.trace_part A h0.le (h2.trans h3).le h4.le, N54_1Fin.trace_map_on N79_1Edge.continuous_rot.continuousOn] at h5
    have h6 : ∀ s ∈ Icc (a : ℝ) b, A.run s = rot (pt 0) := fun s hs => by
      obtain ⟨q, hq, e⟩ := h5 ⟨s, hs, rfl⟩
      rw [N40_4Fin.const_trace] at hq
      rw [← e, mem_singleton_iff.1 hq]
    have h7 := hAs ⟨h0.le, ((h2.trans h3).trans h4).le⟩ ⟨(h0.trans (h2.trans h3)).le, h4.le⟩
      ((h6 a ⟨le_rfl, (h2.trans h3).le⟩).trans (h6 b ⟨(h2.trans h3).le, le_rfl⟩).symm)
    exact (h2.trans h3).ne h7
  refine ⟨c, ε, z, a, b, hz.pos, hz.small, hz.lt.trans_le hr2, hz.near, Or.inr ⟨by exact_mod_cast h1, h2, z, rfl⟩, hz.ready, h3, h4, ?_⟩
  rw [edgeLine_rdr hin]; exact hsub

end IGBlueprint.Lib.N79_1Fed
