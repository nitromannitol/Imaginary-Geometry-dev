import IGBlueprint.Lib.N24_3RelativeLogLimit
import IGBlueprint.Lib.N21_3ExtLog

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3

/-- The exact exponential identities for the differences of the
two actual normalized exterior logarithms under a conformal
coordinate change. These identities have finite continuous limits
on the reflected collar even when the individual physical map
derivatives lack boundary limits. -/
theorem relative_exterior_log_chain {e e' : PlaneRay} {s t : ℝ}
    (he : reciprocalDisk (e.trace s) s (e.inv s))
    (he' : reciprocalDisk (e'.trace t) t (e'.inv t))
    {F T : ℂ→ℂ} {z : ℂ}
    (hz : z∈e.exterior s) (hFz : F z∈e'.exterior t)
    (hzn : z≠0) (hjn : e.jCoord s z≠0)
    (hjdn : deriv (e.jCoord s) z≠0)
    (hFn : deriv F z≠0)
    (hT : e'.jCoord t (F z)=T (e.jCoord s z))
    (hChain : deriv (e'.jCoord t) (F z)*deriv F z=
      deriv T (e.jCoord s z)*deriv (e.jCoord s) z) :
    let Q := e'.extLog t (fun x=>x*e'.jCoord t x/Real.exp t) (F z)-
      e.extLog s (fun x=>x*e.jCoord s x/Real.exp s) z
    let L := e'.extLog t (fun x=> -x^2*deriv (e'.jCoord t) x/Real.exp t) (F z)-
      e.extLog s (fun x=> -x^2*deriv (e.jCoord s) x/Real.exp s) z
    let C := Real.exp (s-t)
    let v := F z/z
    Complex.exp Q=(C:ℂ)*v*(T (e.jCoord s z)/e.jCoord s z) ∧
      Complex.exp L=(C:ℂ)*v^2*deriv T (e.jCoord s z)/deriv F z := by
  intro Q L C v
  have hs0 : (Real.exp s:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have ht0 : (Real.exp t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hC : (C:ℂ)=(Real.exp s:ℂ)/(Real.exp t:ℂ) := by
    dsimp [C]
    rw [Real.exp_sub,Complex.ofReal_div]
  constructor
  · dsimp [Q,v]
    rw [Complex.exp_sub,(extLog_Q_spec he').2.2 _ hFz,(extLog_Q_spec he).2.2 _ hz,
      hT,hC]
    field_simp [hzn,hjn,hs0,ht0]
    <;> ring
  · dsimp [L,v]
    rw [Complex.exp_sub,(extLog_L_spec he').2.2 _ hFz,(extLog_L_spec he).2.2 _ hz,hC]
    rw [(eq_div_iff hFn).2 hChain]
    field_simp [hzn,hjdn,hFn,hs0,ht0] <;> ring

end IGBlueprint.Lib.N24_3
