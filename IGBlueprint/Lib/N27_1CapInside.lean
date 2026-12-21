import IGBlueprint.Lib.N27_1CapExit
import IGBlueprint.Lib.N27_1MapBack
import IGBlueprint.Lib.N22_1PlaneExit
import IGBlueprint.Lib.N24_5J

/-! Node 27.1 (board draft, igc-c2): **the cap exit comes before the window exit.**

At a stop `s` of a generated ray, with the lifted opening (`(e.inward s).tip 0 = cis o.a.w`), if the
cap chart `localCoord (e.inv s) ∘ o.f` maps the closed inner cap into the window `V`, then the ray stays
in `V` up to the cap exit:

* `eta_mem_of_cap`: `e.η (s + t) ∈ V` for `t ≤ exitClock`. The opening-coordinate curve stays in the
  closed inner cap (`CapTrap.before_exit`), and `MapBack.mapBack_tip` maps it back to `η (s + t)`.
* `cap_exit_le_exitTime`: `s + exitClock ≤ e.exitTime V`, for bounded `V ∋ 0`, if the ray was in `V`
  up to `s`.

This is the input `s + exitClock ≤ T` of `StopAgree.exitClock_absolute`/`chainState_succ_absolute` with
`T` the window exit time, so the cap step of the exit ray `e.exitRay V` agrees with that of `e`. The
MapsTo hypothesis is the admissibility condition of `RayStep.ray_cap_step`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CapInside

/-- **The ray is in the window up to the cap exit.** -/
theorem eta_mem_of_cap {e : PlaneRay} (hg : e.generated) (o : Opening) (hz : 0 < o.z.im)
    (N : Nest) (hN : N.inner.valid) {V : Window} {s : ℝ} (h0 : (e.inward s).tip 0 = cis o.a.w)
    (hmaps : MapsTo (localCoord (e.inv s) ∘ o.f) (closure (points N.inner.inside)) (points V))
    {t : ℝ≥0} (ht : t ≤ o.exitClock N (e.inward s)) : e.η (s + t) ∈ points V := by
  obtain ⟨-, hv, hl⟩ := MapBack.inward_good_at hg s
  have h0P : (e.inward s).tip 0 ≠ o.poleImage := h0 ▸ CapTrap.cis_w_ne_poleImage o hz
  have h00 : o.inv ((e.inward s).tip 0) ∈ closure (points N.inner.inside) := by
    rw [h0, CapTrap.inv_cis_w o hz]
    exact zero_mem_closure_points hN
  obtain ⟨hne, hin⟩ := CapTrap.before_exit o hz N hN hv hl h0P h00 t ht
  have hb := MapBack.mapBack_tip o hz e s (N24_5.step_of_generated hg s t) hne
  have hm := hmaps hin
  have hval : (localCoord (e.inv s) ∘ o.f) (o.inv ((e.inward s).tip t)) = e.η (s + t) := by
    show value (e.inv s (pt (o.f (o.inv ((e.inward s).tip t))))) = e.η (s + t)
    rw [hb]
    rfl
  rw [hval] at hm
  exact hm

/-- **The cap exit comes before the window exit.** -/
theorem cap_exit_le_exitTime {e : PlaneRay} (hg : e.generated) (o : Opening) (hz : 0 < o.z.im)
    (N : Nest) (hN : N.inner.valid) {V : Window} (hV : 0 ∈ points V)
    (hb : Bornology.IsBounded (points V)) {s : ℝ} (h0 : (e.inward s).tip 0 = cis o.a.w)
    (hmaps : MapsTo (localCoord (e.inv s) ∘ o.f) (closure (points N.inner.inside)) (points V))
    (hbefore : ∀ u ≤ s, e.η u ∈ points V) :
    s + (o.exitClock N (e.inward s) : ℝ) ≤ e.exitTime V := by
  have hall : ∀ u ≤ s + (o.exitClock N (e.inward s) : ℝ), e.η u ∈ points V := by
    intro u hu
    rcases le_or_gt u s with hus | hus
    · exact hbefore u hus
    · have hle : (u - s).toNNReal ≤ o.exitClock N (e.inward s) := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
        linarith
      have h1 := eta_mem_of_cap hg o hz N hN h0 hmaps hle
      rwa [Real.coe_toNNReal _ (by linarith), show s + (u - s) = u by ring] at h1
  obtain ⟨t0, ht0⟩ := N22_1.generated_has_exit hg hV hb
  unfold PlaneRay.exitTime
  refine le_csInf ⟨t0, ht0⟩ fun t ht => ?_
  by_contra hlt
  push_neg at hlt
  exact ht (hall t hlt.le)

end CapInside

end IGBlueprint.Lib.N27_1
