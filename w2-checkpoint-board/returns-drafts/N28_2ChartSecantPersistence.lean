import IGBlueprint.Lib.N28_2SecantPersistence
import IGBlueprint.Lib.N27_2Turn

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- A single real calibrated pair fixes all real secants on an
entire simple interval after an actual conformal chart change.
The chart lift may lack a diagonal limit at the landing itself;
only distinct pairs in the live interval are compared. -/
theorem weighted_chart_secants_persist {a b : Passage} {k r t u v : ℝ} {R : ℝ→ℝ}
    (hR : ContinuousOn R (Icc r t)) (hRm : StrictMonoOn R (Icc r t))
    (hRI : MapsTo R (Icc r t) (Icc u v))
    {O : Set ℂ} {f : ℂ→ℂ} {L : ℂ→ℂ→ℝ}
    (hL : PairLift O f L)
    (hpos : ∀ x∈Icc r t,b.pos (R x)=f (a.pos x))
    (hAO : MapsTo a.pos (Icc r t) O)
    (hAc : ContinuousOn a.pos (Icc r t))
    (ha : liftedSecants (Icc r t) a.pos a.arg)
    (hb : liftedSecants (Icc u v) b.pos b.arg)
    {x y : ℝ} (hx : x∈Icc r t) (hy : y∈Icc r t) (hxy : x<y)
    (hbank : a.offset+chi k*(a.arg x y+L (a.pos x) (a.pos y))=
      b.offset+chi k*b.arg (R x) (R y)) :
    ∀ s∈Icc r t,∀ q∈Icc r t,s<q →
      a.offset+chi k*(a.arg s q+L (a.pos s) (a.pos q))=
        b.offset+chi k*b.arg (R s) (R q) := by
  let D := secantDomain (Icc r t)
  let P := fun z : ℝ×ℝ=>(R z.1,R z.2)
  have hPD : MapsTo P D (secantDomain (Icc u v)) := fun z hz=>
    ⟨hRI hz.1,hRI hz.2.1,hRm hz.1 hz.2.1 hz.2.2⟩
  have hPc : ContinuousOn P D := (hR.comp continuous_fst.continuousOn (fun z hz=>hz.1)).prodMk
    (hR.comp continuous_snd.continuousOn (fun z hz=>hz.2.1))
  let Q := fun z : ℝ×ℝ=>(a.pos z.1,a.pos z.2)
  have hQD : MapsTo Q D {z|z.1∈O ∧ z.2∈O ∧ z.1≠z.2} :=
    fun z hz=>⟨hAO hz.1,hAO hz.2.1,fun he=>(ha.2 z hz).1 (sub_eq_zero.2 he.symm)⟩
  have hQc : ContinuousOn Q D := (hAc.comp continuous_fst.continuousOn (fun z hz=>hz.1)).prodMk
    (hAc.comp continuous_snd.continuousOn (fun z hz=>hz.2.1))
  let δ := fun z : ℝ×ℝ=>a.arg z.1 z.2+L (a.pos z.1) (a.pos z.2)-b.arg (R z.1) (R z.2)
  have hδc : ContinuousOn δ D := (ha.1.add (hL.1.comp hQc hQD)).sub (hb.1.comp hPc hPD)
  have hδint (z : ℝ×ℝ) (hz : z∈D) : ∃ n : ℤ,δ z=n*fullTurn := by
    have hArg := N27_2.arg_mul (ha.2 z hz)
      (hL.2 _ (hAO hz.1) _ (hAO hz.2.1) (hQD hz).2.2).1
    rw [mul_div_cancel_left₀ _ (ha.2 z hz).1] at hArg
    have hArg' := hb.2 (P z) (hPD hz)
    change ArgOf (b.arg (R z.1) (R z.2)) (b.pos (R z.2)-b.pos (R z.1)) at hArg'
    rw [hpos z.2 hz.2.1,hpos z.1 hz.1] at hArg'
    exact ArcTurn.argOf_sub hArg hArg'
  have hD : IsPreconnected D := by
    apply Convex.isPreconnected
    intro z hz w hw α β hα hβ hsum
    refine ⟨(convex_Icc r t) hz.1 hw.1 hα hβ hsum,
      (convex_Icc r t) hz.2.1 hw.2.1 hα hβ hsum,?_⟩
    change α*z.1+β*w.1<α*z.2+β*w.2
    rcases eq_or_lt_of_le hα with h|h
    · have hβ' : 0<β := by linarith
      simpa [←h] using mul_lt_mul_of_pos_left hw.2.2 hβ'
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz.2.2 h)
        (mul_le_mul_of_nonneg_left hw.2.2.le hβ)
  intro s hs q hq hsq
  have h := connected_turn_constant hD hδc hδint
    (show (s,q)∈D from ⟨hs,hq,hsq⟩) (show (x,y)∈D from ⟨hx,hy,hxy⟩)
  change a.arg s q+L (a.pos s) (a.pos q)-b.arg (R s) (R q)=
    a.arg x y+L (a.pos x) (a.pos y)-b.arg (R x) (R y) at h
  linear_combination hbank+chi k*h

end IGBlueprint.Lib.N28_2
