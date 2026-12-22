import IGBlueprint.Arrivals
import IGBlueprint.Traversals
import IGBlueprint.Lib.N27_1_ExteriorCarry

/-! 27.1: the long secant from the base is read through the charts. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open N4_2

theorem LaunchReading {b : Passage} {s : ℝ} (hs : s ∈ b.I) (hdown : ∀ t ∈ b.I, Iic t ⊆ b.I)
    (hl : liftedSecants b.I b.pos b.arg)
    (hn : ∀ t ∈ b.I, ∀ᶠ r in atBot, b.arg r t = (b.pos t - b.pos r).arg)
    (hpast : ContinuousOn b.pos (Iic s))
    (hlo : Tendsto (Complex.re ∘ b.pos) atBot atBot)
    {x' : ℝ} (hx : x' ≠ 0) {q ψ : ℂ → ℂ}
    (hq : ContinuousOn q (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H))) (hq0 : q 0 = 0)
    (hqi : InjOn q (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)))
    (hqm : MapsTo q (insert (x' : ℂ) IGBlueprint.H) {w : ℂ | 0 < w.re})
    (hp : ContinuousOn ψ (insert (0 : ℂ) {w : ℂ | 0 < w.re}))
    {A B : ℂ × ℂ → ℝ} (ha : ContinuousOn A ((insert (0 : ℂ) {w : ℂ | 0 < w.re}) ×ˢ {w : ℂ | 0 < w.re}) ∧
      ∀ z ∈ (insert (0 : ℂ) {w : ℂ | 0 < w.re}), ∀ w ∈ {w : ℂ | 0 < w.re}, ArgOf (A (z,w)) (dd ψ z w))
    (hb : ContinuousOn B ((insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) ×ˢ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H))) ∧
      ∀ z ∈ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)), ∀ w ∈ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)), ArgOf (B (z,w)) (dd q z w))
    (ha0 : ∀ z ∈ IGBlueprint.H, (q z).arg = z.arg + B (0,z))
    (hbase : ψ 0 = b.pos s)
    (havoid : ∀ r ≤ s, ∀ w : ℂ, 0 < w.re → ψ w ≠ b.pos r)
    {R : ℝ} (hR : 0 < R) (hfar : ∀ r ≤ s, (b.pos r).re < (ψ R).re)
    (haR : A (0,R) = (ψ R - ψ 0).arg)
    {t : ℝ} (ht : t ∈ b.I) (hst : s < t) {z : ℂ} (hz : z ∈ IGBlueprint.H)
    (hzt : b.pos t = ψ (q z)) :
    b.arg s t = z.arg + (B (0,z) + A (q 0,q z)) := by
  have hmem : ∀ r ∈ Iic s, (r, t) ∈ secantDomain b.I := fun r hr =>
    ⟨hdown s hs hr, ht, lt_of_le_of_lt hr hst⟩
  have hca : ContinuousOn (fun r => b.arg r t) (Iic s) :=
    hl.1.comp (continuousOn_id.prodMk continuousOn_const) hmem
  have hra : ∀ r ≤ s, ArgOf (b.arg r t) (ψ (q z) - b.pos r) := by
    intro r hr
    have h := hl.2 (r, t) (hmem r hr)
    rwa [hzt] at h
  have hna : ∀ᶠ r in atBot, b.arg r t = (ψ (q z) - b.pos r).arg := by
    have h := hn t ht
    rwa [hzt] at h
  have h := ExteriorCarry hpast hlo hp havoid hbase hR hfar ha haR
    (hqm (Or.inr hz)) hca hra hna
  rw [h, ha0 z hz, hq0, add_assoc]

end IGBlueprint.Lib.N27_1
