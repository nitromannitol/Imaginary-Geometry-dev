import IGBlueprint.Lib.N3_2ZhanDriftGenerator
import IGBlueprint.Lib.N3_2ZhanNFSpace
import IGBlueprint.Lib.N3_2ZhanDeterminant

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N3_2

/-- The positive-time intermediate log-density in the free own
driver coordinate. The determinant and the frozen remote factor
are time coordinates; the cross ratio and N/F contain the
holomorphic own-chart coordinate. -/
def intermediateLogField (k ρ : ℝ) (P Q Z J D O O1 C B L : ℝ)
    (A A1 x : ℝ) : ℝ :=
  intermediateOneLog k ρ (x-P) (x-Q) Z J
  -ρ*(k-4-ρ)/(4*k)*Real.log D
  +Real.log (intermediateV k ρ (intermediateCross A B C O))
  +intermediateNFLog k A A1 O O1 L

/-- Exact own-driver drift cancellation for the actual four product
factors. The one-time factor is evaluated at signed physical gaps,
and its time derivative holds the driver coordinate fixed. -/
theorem one_factor_drift_generator {k ρ X Y : ℝ} (hk : k≠0)
    (hX : X≠0) (hY : Y≠0) :
    let a := -ρ/k
    let b := -(k-6-ρ)/k
    let c := -ρ*(k-6-ρ)/(2*k)
    let d := (ρ+2)*(k-6-ρ)/(4*k)
    let l := ρ/X+(k-6-ρ)/Y
    (a*2/X^2+b*2/Y^2+c*(-2/(X*Y))+d*(-2/Y^2))+
      l*(a/X+b/Y)+k/2*(-a/X^2-b/Y^2+(a/X+b/Y)^2)=
      ρ*(k-4-ρ)/(2*k*X^2) := by
  have h := intermediateOneFactor_ito_algebra hk hX hY
  dsimp only at h ⊢
  linear_combination h

/-- The first and second derivatives of a sum of the four actual
logarithmic factors retain their chosen derivative values. -/
theorem intermediate_log_sum_jets {r d v n : ℝ→ℝ} {x rx dx vx nx rxx dxx vxx nxx : ℝ}
    (hr : HasDerivAt r rx x) (hd : HasDerivAt d dx x)
    (hv : HasDerivAt v vx x) (hn : HasDerivAt n nx x)
    (hrd : HasDerivAt (deriv r) rxx x) (hdd : HasDerivAt (deriv d) dxx x)
    (hvd : HasDerivAt (deriv v) vxx x) (hnd : HasDerivAt (deriv n) nxx x)
    (hLocal : ∀ᶠ z in 𝓝 x,DifferentiableAt ℝ r z ∧ DifferentiableAt ℝ d z ∧
      DifferentiableAt ℝ v z ∧ DifferentiableAt ℝ n z) :
    HasDerivAt (fun z=>r z+d z+v z+n z) (rx+dx+vx+nx) x ∧
      HasDerivAt (deriv (fun z=>r z+d z+v z+n z)) (rxx+dxx+vxx+nxx) x := by
  refine ⟨((hr.add hd).add hv).add hn,?_⟩
  have he : (fun z=>deriv r z+deriv d z+deriv v z+deriv n z)=ᶠ[𝓝 x]
      deriv (fun z=>r z+d z+v z+n z) := by
    filter_upwards [hLocal] with z hz
    exact (((hz.1.hasDerivAt.add hz.2.1.hasDerivAt).add hz.2.2.1.hasDerivAt).add
      hz.2.2.2.hasDerivAt).deriv.symm
  exact (((hrd.add hdd).add hvd).add hnd).congr_of_eventuallyEq he

/-- Actual function derivatives can be passed directly to the
drifted logarithmic generator, including the time derivative
at the fixed driver coordinate. -/
theorem intermediate_log_field_at_driver {R D V N : ℝ→ℝ→ℝ} {t x l k ρ g u z p q s : ℝ}
    {I : Set ℝ} (hk : k≠0) (hs : s≠0)
    {rx dx vx nx rxx dxx vxx nxx rt dt vt nt : ℝ}
    (hRx : HasDerivAt (R t) rx x) (hDx : HasDerivAt (D t) dx x)
    (hVx : HasDerivAt (V t) vx x) (hNx : HasDerivAt (N t) nx x)
    (hRxx : HasDerivAt (deriv (R t)) rxx x) (hDxx : HasDerivAt (deriv (D t)) dxx x)
    (hVxx : HasDerivAt (deriv (V t)) vxx x) (hNxx : HasDerivAt (deriv (N t)) nxx x)
    (hRt : HasDerivWithinAt (fun w=>R w x) rt I t)
    (hDt : HasDerivWithinAt (fun w=>D w x) dt I t)
    (hVt : HasDerivWithinAt (fun w=>V w x) vt I t)
    (hNt : HasDerivWithinAt (fun w=>N w x) nt I t)
    (hLocal : ∀ᶠ w in 𝓝 x,DifferentiableAt ℝ (R t) w ∧ DifferentiableAt ℝ (D t) w ∧
      DifferentiableAt ℝ (V t) w ∧ DifferentiableAt ℝ (N t) w)
    (hrx : rx= -l/k) (hdx : dx=0) (hdxx : dxx=0)
    (hvx : vx=g*(p-q)/k) (hnx : nx=(3-k/2)*(u-2*z)/k)
    (hr : rt+l*rx+k/2*(rxx+rx^2)=ρ*(k-4-ρ)/(2*k*s^2))
    (hd : dt= -ρ*(k-4-ρ)/(4*k)*(-2*(p-q)^2+2/s^2))
    (hv : vt+k/2*(vxx+vx^2)= -g*(p-q)/k*((3-k/2)*(u-2*z))-
      ρ*(k-4-ρ)/(2*k)*(p-q)^2)
    (hn : nt+k/2*(nxx+nx^2)=0) :
    let ℓ := fun t x=>R t x+D t x+V t x+N t x
    ∃ lx lxx lt : ℝ,HasDerivAt (ℓ t) lx x ∧
      HasDerivAt (deriv (ℓ t)) lxx x ∧
      HasDerivWithinAt (fun w=>ℓ w x) lt I t ∧
      lt+l*lx+k/2*(lxx+lx^2)=0 := by
  intro ℓ
  obtain ⟨h₁,h₂⟩ := intermediate_log_sum_jets hRx hDx hVx hNx hRxx hDxx hVxx hNxx hLocal
  exact ⟨_,_,_,h₁,h₂,((hRt.add hDt).add hVt).add hNt,
    intermediate_drifted_log_generator hk hs hrx hdx hdxx hvx hnx hr hd hv hn⟩

end IGBlueprint.Lib.N3_2
