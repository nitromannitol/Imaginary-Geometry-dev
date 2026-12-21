import IGBlueprint.Lib.N28_2SecantPersistence

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The full interval agreement follows from local weighted bank
agreement at every matching point of the actual directed closed
clock. Its neighborhood quantifier then holds for all pairs of
matching short secants, including at the two endpoint cuts. -/
theorem agreesOn_of_local_banks {a b : Passage} {k r t u v : ℝ} {R : ℝ → ℝ}
    (hR : MapsTo R (Icc r t) (Icc u v)) (hRi : InjOn b.pos (Icc u v))
    (hpos : ∀ x∈Icc r t,b.pos (R x) = a.pos x)
    (hpiece : a.piece r t = b.piece u v)
    (hbank : ∀ x∈Icc r t, ∃ δ>0, ∀ z∈Icc r t, ∀ w∈Icc r t,
      z∈ball x δ → w∈ball x δ → z<w →
        a.offset+chi k*a.arg z w=b.offset+chi k*b.arg (R z) (R w)) :
    a.agreesOn b k r t u v := by
  refine ⟨hpiece,?_⟩
  intro x hx y hy he
  obtain ⟨δ,hδ,hlocal⟩ := hbank x hx
  have hNear : ∀ᶠ Q : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((x,y),(x,y)),
      Q.1.1∈ball x δ ∧ Q.2.1∈ball x δ :=
    (((continuous_fst.comp continuous_fst).continuousAt.eventually (ball_mem_nhds x hδ)).and
      ((continuous_fst.comp continuous_snd).continuousAt.eventually (ball_mem_nhds x hδ)))
  filter_upwards [hNear] with Q hQ
  intro h1 h2 h3 h4 hlt1 hlt2 hpos1 hpos2
  have he₁ : R Q.1.1 = Q.1.2 := hRi (hR h1) h2 ((hpos _ h1).trans hpos1)
  have he₂ : R Q.2.1 = Q.2.2 := hRi (hR h3) h4 ((hpos _ h3).trans hpos2)
  have hh := hlocal Q.1.1 h1 Q.2.1 h3 hQ.1 hQ.2 hlt1
  rwa [he₁,he₂] at hh

end IGBlueprint.Lib.N28_2
