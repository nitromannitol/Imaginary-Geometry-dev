import IGBlueprint.Lib.N24_5ScaleCore
import IGBlueprint.Marks

/-! Transport old boundary points under time translation. Compensate
for the change in lift by a constant in the transported angle. -/

set_option autoImplicit false
noncomputable section
open Set
namespace IGBlueprint.Lib.N24_4

theorem transport_old {e f : PlaneRay} {c d : ℝ} (hu : ∀ t, f.U t = e.U (t+d) + c)
    {s t x y : ℝ} (ho : e.oldPoint (s+d) (t+d) x y) : f.oldPoint s t x y := by
  obtain ⟨g,hx,hy,hg⟩ := ho
  let G := fun u => g (u+d) - c
  have he (u : ℝ) : G u + f.U u = g (u+d) + e.U (u+d) := by
    rw [hu]
    unfold G
    ring
  refine ⟨G,(he s).trans hx,(he t).trans hy,?_⟩
  have hm : MapsTo (fun u => u+d) (Icc s t) (Icc (s+d) (t+d)) :=
    fun _ h => ⟨add_le_add h.1 le_rfl,add_le_add h.2 le_rfl⟩
  intro u hu'
  obtain ⟨ha,hd⟩ := hg _ (hm hu')
  rw [he]
  have ht : HasDerivWithinAt (fun r => r+d) 1 (Icc s t) u :=
    ((hasDerivAt_id' u).add_const d).hasDerivWithinAt
  refine ⟨ha,?_⟩
  simpa only [mul_one,Function.comp_def,G] using (hd.comp u ht hm).sub_const c

theorem old_viewed (e : PlaneRay) (d s t x y : ℝ) :
    (e.viewedAt d).oldPoint s t x y ↔ e.oldPoint (s+d) (t+d) x y := by
  let c := fracTurn (e.U d) - e.U d
  have he (u : ℝ) : (e.viewedAt d).U u = e.U (u+d) + c := by
    dsimp [PlaneRay.viewedAt,c]
    ring
  refine ⟨fun h => ?_,transport_old he⟩
  have hf (u : ℝ) : e.U u = (e.viewedAt d).U (u+ -d) + -c := by
    rw [he,neg_add_cancel_right]
    ring
  exact transport_old hf (by simpa only [add_neg_cancel_right] using h)

theorem normalized_viewed (e : PlaneRay) (d : ℝ) : (e.viewedAt d).normalized := by
  simp only [PlaneRay.normalized,PlaneRay.viewedAt,zero_add,sub_self,add_zero]
  exact (N24_5Scale.fracTurn_congr (N24_5Scale.cis_fracTurn _)).symm

theorem canonical_viewed {e : PlaneRay} (hc : e.canonical) (d : ℝ) :
    (e.viewedAt d).canonical := by
  have hg : e.generated := fun T => (hc.2 T).1
  refine ⟨normalized_viewed e d,fun T => ⟨N24_5Scale.viewedAt_generated d hg T,?_,?_⟩⟩
  · intro s t hst ht x y hy
    exact (hc.2 (T+d)).2.1 _ _ (by linarith : s+d < t+d) (by linarith : t+d ≤ T+d) x y
      ((old_viewed e d s t x y).mp hy)
  · intro s t hst ht
    simp only [old_viewed]
    exact (hc.2 (T+d)).2.2 _ _ (by linarith : s+d < t+d) (by linarith : t+d ≤ T+d)

end IGBlueprint.Lib.N24_4
