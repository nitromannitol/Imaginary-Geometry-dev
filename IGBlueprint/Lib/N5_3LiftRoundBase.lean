import IGBlueprint.Lib.N5_3LiftCayley

/-! The half-plane genuine-base calibration is transported to the round disk. At any
finite ordered pair of the directed base, the transported lift equals the difference of
principal secants, and extends to the end pair by continuity of the divided difference. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex Metric
open scoped Real

namespace IGBlueprint.Lib.N5_3LiftRoundBase

open IGBlueprint IGBlueprint.Lib.N5_3LiftCayley
open QuantumZipper.CA (cayley cayleyInv)

/-- The coordinate correction to the divided-difference argument after passing to a round disk. -/
def cayleyCorrection (z w : ℂ) : ℝ := π/2 - arg (z+I) - arg (w+I)

/-- At finite genuine-base pairs the real argument of an inclusion in round coordinates
has limit the target Cayley correction minus the source correction. -/
theorem round_dd_boundary_limit {f : ℂ → ℂ} {b B : ℂ × ℂ → ℝ} {x y : ℝ}
    (hcx : ContinuousWithinAt f H (x : ℂ)) (hcy : ContinuousWithinAt f H (y : ℂ))
    (hrealx : (f x).im = 0) (hrealy : (f y).im = 0)
    (hb : Tendsto b (𝓝[H ×ˢ H] ((x : ℂ),(y : ℂ))) (𝓝 0))
    (hB : ∀ p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1,
      B p = cayleyCorrection (f (cayleyInv p.1)) (f (cayleyInv p.2)) +
        b (cayleyInv p.1,cayleyInv p.2) - cayleyCorrection (cayleyInv p.1) (cayleyInv p.2)) :
    Tendsto B (𝓝[ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1] (cayley x,cayley y))
      (𝓝 (cayleyCorrection (f x) (f y) - cayleyCorrection x y)) := by
  let U := ball (0 : ℂ) 1
  let p : ℂ × ℂ := (cayley x,cayley y)
  have hn (v : ℝ) : (v : ℂ)+I ≠ 0 :=
    QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp)
  have hci (v : ℝ) : ContinuousAt cayleyInv (cayley (v : ℂ)) :=
    (QuantumZipper.CA.differentiableAt_cayleyInv (QuantumZipper.CA.cayley_ne_one (hn v))).continuousAt
  have hx : Tendsto (fun q : ℂ × ℂ => cayleyInv q.1) (𝓝[U ×ˢ U] p) (𝓝 (x : ℂ)) := by
    have hc : ContinuousAt (fun q : ℂ × ℂ => cayleyInv q.1) p :=
      (hci x).comp_of_eq (show ContinuousAt (Prod.fst : ℂ × ℂ → ℂ) p from continuousAt_fst) rfl
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := U ×ˢ U))
    simpa only [p, QuantumZipper.CA.cayleyInv_cayley (hn x)] using h
  have hy : Tendsto (fun q : ℂ × ℂ => cayleyInv q.2) (𝓝[U ×ˢ U] p) (𝓝 (y : ℂ)) := by
    have hc : ContinuousAt (fun q : ℂ × ℂ => cayleyInv q.2) p :=
      (hci y).comp_of_eq (show ContinuousAt (Prod.snd : ℂ × ℂ → ℂ) p from continuousAt_snd) rfl
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := U ×ˢ U))
    simpa only [p, QuantumZipper.CA.cayleyInv_cayley (hn y)] using h
  have hxm : ∀ᶠ q in 𝓝[U ×ˢ U] p, cayleyInv q.1 ∈ H := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact QuantumZipper.CA.cayleyInv_mem_H hq.1
  have hym : ∀ᶠ q in 𝓝[U ×ˢ U] p, cayleyInv q.2 ∈ H := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact QuantumZipper.CA.cayleyInv_mem_H hq.2
  have htx : Tendsto (fun q : ℂ × ℂ => cayleyInv q.1) (𝓝[U ×ˢ U] p) (𝓝[H] (x : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hx,hxm⟩
  have hty : Tendsto (fun q : ℂ × ℂ => cayleyInv q.2) (𝓝[U ×ˢ U] p) (𝓝[H] (y : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hy,hym⟩
  have hpair : Tendsto (fun q : ℂ × ℂ => (cayleyInv q.1,cayleyInv q.2)) (𝓝[U ×ˢ U] p)
      (𝓝[H ×ˢ H] ((x : ℂ),(y : ℂ))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hx.prodMk_nhds hy, ?_⟩
    filter_upwards [hxm,hym] with q hx hy using ⟨hx,hy⟩
  have harg {g : ℂ × ℂ → ℂ} {z : ℂ} (hg : Tendsto g (𝓝[U ×ˢ U] p) (𝓝 z))
      (hz : z.im = 0) :
      Tendsto (fun q => arg (g q+I)) (𝓝[U ×ˢ U] p) (𝓝 (arg (z+I))) := by
    have ht : z+I ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr (by simp [hz]))
    exact (continuousAt_arg ht).tendsto.comp (hg.add_const I)
  have htarget : Tendsto (fun q : ℂ × ℂ => cayleyCorrection (f (cayleyInv q.1)) (f (cayleyInv q.2)))
      (𝓝[U ×ˢ U] p) (𝓝 (cayleyCorrection (f x) (f y))) :=
    (tendsto_const_nhds.sub (harg (hcx.tendsto.comp htx) hrealx)).sub (harg (hcy.tendsto.comp hty) hrealy)
  have hsource : Tendsto (fun q : ℂ × ℂ => cayleyCorrection (cayleyInv q.1) (cayleyInv q.2))
      (𝓝[U ×ˢ U] p) (𝓝 (cayleyCorrection x y)) :=
    (tendsto_const_nhds.sub (harg hx (by simp))).sub (harg hy (by simp))
  have h := (htarget.add (hb.comp hpair)).sub hsource
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (hB q hq).symm

/-- The corrections on the two genuine bases give exactly the difference of their principal
secant arguments, for either of the two rays directed away from zero. -/
theorem principal_difference_of_corrections {x y X Y : ℝ}
    (h : (0 ≤ x ∧ x < y ∧ 0 ≤ X ∧ X < Y) ∨ (x ≤ 0 ∧ y < x ∧ X ≤ 0 ∧ Y < X)) :
    cayleyCorrection X Y - cayleyCorrection x y =
      arg (cayley Y - cayley X) - arg (cayley y - cayley x) := by
  rcases h with ⟨hx,hxy,hX,hXY⟩ | ⟨hx,hxy,hX,hXY⟩
  · rw [principal_cayley_positive_ray hx hxy, principal_cayley_positive_ray hX hXY]
    rfl
  · rw [principal_cayley_negative_ray hx hxy, principal_cayley_negative_ray hX hXY]
    unfold cayleyCorrection
    ring

end IGBlueprint.Lib.N5_3LiftRoundBase
