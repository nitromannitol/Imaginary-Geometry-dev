import IGBlueprint.Lib.N4_1ItoLive
import IGBlueprint.Lib.N4_1ItoChart

/-! Construct the pathwise Itô estimates using only the live integral
equations. The drift density can be unbounded where a force collides. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem path_data_live {X M B J D H G : ℝ≥0 → ℝ} {R : ℝ≥0 × ℝ≥0 → ℝ}
    {f d h j : ℝ≥0 → ℝ → ℝ} {b : ℝ → ℝ} {r : ℝ≥0} {K C l y : ℝ}
    (hm : ∀ t, X t = M t + B t)
    (hg : ∀ t, G t = f t (X t) - J t)
    (hD : ∀ t, D t = d t (X t)) (hH : ∀ t, H t = h t (X t))
    (hb : IntervalIntegrable b volume 0 r)
    (hm' : Continuous M) (hx : Continuous X) (hd : Continuous D) (hh : Continuous H)
    (hr : Continuous R)
    (hM : ∀ t, M (min t r) = M t) (hB : ∀ t, B (min t r) = B t)
    (hJ : ∀ t, J (min t r) = J t)
    (hf : ∀ t, f (min t r) = f t) (hd' : ∀ t, d (min t r) = d t)
    (hh' : ∀ t, h (min t r) = h t)
    (hR : ∀ t v, R (min t r,min v r) = R (t,v))
    (eB : ∀ t ≤ r, B t - B 0 = ∫ u in (0 : ℝ)..t, b u)
    (eZ : ∀ v, ∀ t ≤ r, f t (X v) - f 0 (X v) = ∫ u in (0 : ℝ)..t, R (u.toNNReal,v))
    (eJ : ∀ t ≤ r, J t - J 0 = ∫ u in (0 : ℝ)..t,
      R (u.toNNReal,u.toNNReal) + D u.toNNReal * b u + H u.toNNReal)
    (hder : ∀ u, ∀ z ∈ Icc l y, HasDerivAt (f u) (d u z) z ∧
      HasDerivAt (d u) (2*h u z) z ∧ HasDerivAt (h u) (j u z) z ∧ |j u z| ≤ C)
    (hXY : ∀ t, X t ∈ Icc l y)
    (hXK : ∀ t, |X t| ≤ K) (hBK : ∀ t, |B t| ≤ K)
    (hRK : ∀ p, |R p| ≤ K)
    (hL : (∫ u in (0 : ℝ)..r, 2 + |b u|) ≤ K) :
    Nonempty (ChartPathData M (fun t => M t ^ 2 - ↑(min t r)) G D H K C) := by
  have hX (t) : X (min t r) = X t := by rw [hm,hm t,hM,hB]
  have hbc : Continuous B := by
    have he : B = fun t => X t - M t := by
      funext t
      rw [hm]
      ring
    rw [he]
    exact hx.sub hm'
  have hseg (u v) : uIcc (X u) (X v) ⊆ Icc l y :=
    uIcc_subset_Icc (hXY u) (hXY v)
  let U := Ioc (0 : ℝ) r
  let k := U.indicator (fun _ => (1 : ℝ))
  let L := fun t : ℝ≥0 => ∫ u in (0 : ℝ)..t, U.indicator (fun x => 2 + |b x|) u
  refine ⟨⟨X,B,(fun t => ↑(min t r)),J,L,R,k,U.indicator b,k,f,d,h,j,hm,
    (fun _ => rfl),hg,hD,hH,
    live_chart_densities (Z := fun u v => f u (X v)) hb hd hh hr hB hJ
      (fun t v => by rw [hf]) eB eZ eJ,
    fun u v _ z hz => (hder u z (hseg u v hz)).1,
    fun u v _ z hz => (hder u z (hseg u v hz)).2.1,
    fun u v _ z hz => (hder u z (hseg u v hz)).2.2.1,
    fun u v _ z hz => (hder u z (hseg u v hz)).2.2.2,
    ?_,hXK,hBK,hRK,uniform_of_frozen hx hX,uniform_of_frozen hbc hB,
    uniform_of_frozen_pair hr hR,uniform_of_frozen hm' hM,uniform_of_frozen (r := r) hd ?_,
    uniform_of_frozen (r := r) hh ?_⟩⟩
  · intro u v huv
    have hi := integrable_live (r := r) (b := fun x => 2 + |b x|)
      (intervalIntegrable_const.add hb.abs)
    unfold L U
    rw [intervalIntegral.integral_interval_sub_left hi.intervalIntegrable hi.intervalIntegrable]
    exact frozen_variation hb hL u v huv
  · intro t
    rw [hD,hD t,hd',hX]
  · intro t
    rw [hH,hH t,hh',hX]

end IGBlueprint.Lib.N4_1
