import IGBlueprint.Lib.N21_1
import IGBlueprint.Lib.PlaneAlignment
import IGBlueprint.Marks

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- The real reciprocal harmonic boundary reading in the current driver's cut order.
The force separator determines the single additional bank term. -/
theorem reciprocal_boundary_mean {p : Seed} (hp : p.good) (U X : ℝ) (hX : X ∈ Icc 0 fullTurn)
    {x : ℝ} (hx : x ∈ Ioo 0 fullTurn) (hne : x ≠ fullTurn-X) :
    (CircleWord.reciprocal (-U) (-(U+X)) p.ρ).harmonic p.q p.C (cis (x-U)) =
      p.C - p.r/fullTurn*(x-U) + p.r/2 + (if x < fullTurn-X then 0 else p.ρ*π/Real.sqrt p.q) := by
  have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1
  have hπ : 0 < π := Real.pi_pos
  have hword := congrFun (N21_1.harmonic_cis (CircleWord.reciprocal (-U) (-(U+X)) p.ρ) p.q p.C) (x-U)
  have hdriver : N21_1.A x = x/2-π/2 := by
    have h := N21_1.A_eq_of (θ := x) (k := 0) (by simpa [fullTurn] using hx)
    simpa using h
  have hforce : N21_1.A (x+X) = (x+X)/2-π/2-(if x < fullTurn-X then 0 else π) := by
    by_cases hh : x < fullTurn-X
    · have h := N21_1.A_eq_of (θ := x+X) (k := 0) (by
        simp only [Int.cast_zero,mul_zero,sub_zero,mem_Ioo]
        unfold fullTurn at hx hh hX
        constructor <;> linarith [hx.1,hX.1])
      simpa [hh] using h
    · have hh' : fullTurn-X < x := lt_of_le_of_ne (le_of_not_gt hh) hne.symm
      have h := N21_1.A_eq_of (θ := x+X) (k := 1) (by
        simp only [Int.cast_one,mul_one,mem_Ioo]
        unfold fullTurn at hx hh' hX
        constructor <;> linarith [hx.2,hX.2])
      rw [if_neg hh]
      linarith
  have hs1 : (∑ i, (CircleWord.reciprocal (-U) (-(U+X)) p.ρ).ρ i *
      (CircleWord.reciprocal (-U) (-(U+X)) p.ρ).v i) = p.ρ * (-(U+X)) := by
    change (∑ i : Fin 1, p.ρ * (-(U+X))) = _
    simp
  have hs2 : (∑ i, (CircleWord.reciprocal (-U) (-(U+X)) p.ρ).ρ i/Real.sqrt p.q *
      N21_1.A (x-U-(CircleWord.reciprocal (-U) (-(U+X)) p.ρ).v i)) = p.ρ/Real.sqrt p.q*N21_1.A (x+X) := by
    change (∑ i : Fin 1, p.ρ/Real.sqrt p.q*N21_1.A (x-U-(-(U+X)))) = _
    rw [Fin.sum_univ_one,show x-U-(-(U+X)) = x+X by ring]
  rw [show (CircleWord.reciprocal (-U) (-(U+X)) p.ρ).harmonic p.q p.C (cis (x-U)) = _ from hword,
    hs1,hs2]
  simp only [CircleWord.reciprocal,show x-U-(-U) = x by ring,hdriver,hforce]
  rw [PlaneTurn.r_eq p]
  unfold fullTurn
  by_cases hh : x < 2*π-X <;> simp only [hh,if_true,if_false] <;>
    field_simp [hs.ne',hπ.ne'] <;> ring

/-- The contribution of an intact old bank is unchanged when the two normalized chart
logarithms have the transported boundary arguments. This calculation uses the real
old-point gap order, including both possible positions relative to the passive mark. -/
theorem old_bank_mean_eq {p : Seed} (hp : p.good) {e : PlaneRay} {s t x y : ℝ}
    (hst : s < t) (hcoh : e.coherentTo t) (hold : e.oldPoint s t x y)
    (hs : e.X s ∈ Icc 0 fullTurn) (ht : e.X t ∈ Icc 0 fullTurn)
    (hx : x ∈ Ioo 0 fullTurn) (hy : y ∈ Ioo 0 fullTurn)
    (hxs : x ≠ e.cut s) (hyt : y ≠ e.cut t)
    {Qs Qt Ls Lt : ℂ}
    (hQim : Qt.im-Qs.im = (y-e.U t)-(x-e.U s))
    (hLim : Lt.im-Ls.im = (y-e.U t)-(x-e.U s))
    (hQre : Qt.re-Qs.re = s-t) :
    (e.lifted p.ρ s).harmonic p.q p.C (cis (x-e.U s)) +
        (p.a*Qs.im-p.σ*Ls.im+p.b*Qs.re+p.b*s-π*p.σ) =
      (e.lifted p.ρ t).harmonic p.q p.C (cis (y-e.U t)) +
        (p.a*Qt.im-p.σ*Lt.im+p.b*Qt.re+p.b*t-π*p.σ) := by
  have hcut := hcoh s t hst le_rfl x y hold
  have he : x < e.cut s ↔ y < e.cut t := by
    refine ⟨hcut.1,?_⟩
    intro h
    by_contra hn
    exact (not_lt_of_gt (hcut.2 (lt_of_le_of_ne (le_of_not_gt hn) hxs.symm))) h
  have hcoeff : p.a-p.σ = p.r/fullTurn := by unfold Seed.a Seed.A; ring
  have hs' := reciprocal_boundary_mean hp (e.U s) (e.X s) hs hx hxs
  have ht' := reciprocal_boundary_mean hp (e.U t) (e.X t) ht hy hyt
  rw [PlaneRay.lifted,PlaneRay.V,hs',PlaneRay.lifted,PlaneRay.V,ht']
  change p.C-p.r/fullTurn*(x-e.U s)+p.r/2+(if x < e.cut s then 0 else p.ρ*π/Real.sqrt p.q) + _ =
    p.C-p.r/fullTurn*(y-e.U t)+p.r/2+(if y < e.cut t then 0 else p.ρ*π/Real.sqrt p.q) + _
  by_cases hh : x < e.cut s
  · simp only [if_pos hh,if_pos (he.mp hh)]
    linear_combination -p.a*hQim + p.σ*hLim - p.b*hQre -
      (((y-e.U t)-(x-e.U s)))*hcoeff
  · simp only [if_neg hh,if_neg (fun h => hh (he.mpr h))]
    linear_combination -p.a*hQim + p.σ*hLim - p.b*hQre -
      (((y-e.U t)-(x-e.U s)))*hcoeff

end IGBlueprint.Lib.N29_1
