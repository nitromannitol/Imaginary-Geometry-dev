import IGBlueprint.Arrivals
import IGBlueprint.Traversals
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N5_3LiftEdge

/-! 27.1: carry the secant angles through the two charts. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open N4_2

theorem ChartCarry {x' : ℝ} (hx : x' ≠ 0) {q ψ : ℂ → ℂ}
    (hq : ContinuousOn q (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H))) (hq0 : q 0 = 0)
    (hqi : InjOn q (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)))
    (hqm : MapsTo q (insert (x' : ℂ) IGBlueprint.H) {w : ℂ | 0 < w.re})
    (hp : ContinuousOn ψ (insert (0 : ℂ) {w : ℂ | 0 < w.re}))
    {A B : ℂ × ℂ → ℝ} (ha : ContinuousOn A ((insert (0 : ℂ) {w : ℂ | 0 < w.re}) ×ˢ {w : ℂ | 0 < w.re}) ∧
      ∀ z ∈ (insert (0 : ℂ) {w : ℂ | 0 < w.re}), ∀ w ∈ {w : ℂ | 0 < w.re}, ArgOf (A (z,w)) (dd ψ z w))
    (hb : ContinuousOn B ((insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) ×ˢ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H))) ∧
      ∀ z ∈ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)), ∀ w ∈ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)), ArgOf (B (z,w)) (dd q z w))
    {V : ℂ → ℂ} (hv : ∀ z ∈ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)), V z = ψ (q z))
    {T : ℂ × ℂ → ℝ} (ht : ∀ z w, T (z,w) = B (z,w) + A (q z,q w)) :
    ContinuousOn V (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) ∧ (ContinuousOn T ((insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) ×ˢ (insert (x' : ℂ) IGBlueprint.H)) ∧
      ∀ z ∈ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)), ∀ w ∈ (insert (x' : ℂ) IGBlueprint.H), z ≠ w →
        ArgOf (T (z,w)) ((V w - V z) / (w-z))) := by
  have hKJ : insert (x' : ℂ) IGBlueprint.H ⊆ insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H) :=
    subset_insert _ _
  have hqJ : MapsTo q (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H))
      (insert (0 : ℂ) {w : ℂ | 0 < w.re}) := by
    rintro z (rfl | hz)
    · exact Or.inl hq0
    · exact Or.inr (hqm hz)
  refine ⟨(hp.comp hq hqJ).congr fun z hz => hv z hz, ?_, ?_⟩
  · have h1 := hb.1.mono (prod_mono (Subset.rfl :
      insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H) ⊆ _) hKJ)
    have h2 : ContinuousOn (fun p : ℂ × ℂ => (q p.1, q p.2))
        (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H) ×ˢ insert (x' : ℂ) IGBlueprint.H) :=
      (hq.comp continuousOn_fst fun p hp => hp.1).prodMk
        (hq.comp continuousOn_snd fun p hp => hKJ hp.2)
    have h3 : MapsTo (fun p : ℂ × ℂ => (q p.1, q p.2))
        (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H) ×ˢ insert (x' : ℂ) IGBlueprint.H)
        (insert (0 : ℂ) {w : ℂ | 0 < w.re} ×ˢ {w : ℂ | 0 < w.re}) :=
      fun p hp => ⟨hqJ hp.1, hqm hp.2⟩
    exact (h1.add (ha.1.comp h2 h3)).congr fun p _ => ht p.1 p.2
  · intro z hz w hw hzw
    have h := N4_5X.argOf_mul (hb.2 z hz w (hKJ hw)) (ha.2 (q z) (hqJ hz) (q w) (hqm hw))
    rw [ht]
    have hqn : q z ≠ q w := fun e => hzw (hqi hz (hKJ hw) e)
    have e : dd q z w * dd ψ (q z) (q w) = (V w - V z) / (w - z) := by
      rw [show dd q z w = (q z - q w) / (z - w) from if_neg hzw,
        show dd ψ (q z) (q w) = (ψ (q z) - ψ (q w)) / (q z - q w) from if_neg hqn,
        hv z hz, hv w (hKJ hw), div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero (sub_ne_zero.2 hzw) (sub_ne_zero.2 hqn))
          (sub_ne_zero.2 (Ne.symm hzw))]
      ring
    rwa [e] at h

end IGBlueprint.Lib.N27_1
