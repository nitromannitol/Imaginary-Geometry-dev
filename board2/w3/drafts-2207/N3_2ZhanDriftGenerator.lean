import IGBlueprint.Lib.N3_2ZhanLogAssembly
import IGBlueprint.Lib.N3_2ZhanVLog

set_option autoImplicit false
noncomputable section
namespace IGBlueprint.Lib.N3_2

/-- Cancellation in the exact drifted-driver convention used by
IsDriftLogField: time derivatives hold the actual driver fixed,
and the entrance drift is included once in the generator.
The four terms are logarithms of r, D, V, and N/F. -/
theorem intermediate_drifted_log_generator {k ρ l g u t p q s : ℝ}
    (hk : k≠0) (hs : s≠0)
    {rx rxx rt dx dxx dt vx vxx vt nx nxx nt : ℝ}
    (hrx : rx= -l/k) (hdx : dx=0) (hdxx : dxx=0)
    (hvx : vx=g*(p-q)/k) (hnx : nx=(3-k/2)*(u-2*t)/k)
    (hr : rt+l*rx+k/2*(rxx+rx^2)=ρ*(k-4-ρ)/(2*k*s^2))
    (hd : dt= -ρ*(k-4-ρ)/(4*k)*(-2*(p-q)^2+2/s^2))
    (hv : vt+k/2*(vxx+vx^2)= -g*(p-q)/k*((3-k/2)*(u-2*t))-
      ρ*(k-4-ρ)/(2*k)*(p-q)^2)
    (hn : nt+k/2*(nxx+nx^2)=0) :
    rt+dt+vt+nt+l*(rx+dx+vx+nx)+
      k/2*(rxx+dxx+vxx+nxx+(rx+dx+vx+nx)^2)=0 := by
  have hv' : (vt+l*vx)+k/2*(vxx+vx^2)=g*(p-q)/k*(l-(3-k/2)*(u-2*t))-
      ρ*(k-4-ρ)/(2*k)*(p-q)^2 := by rw [hvx] at *;linarith [hv]
  have hn' : (nt+l*nx)+k/2*(nxx+nx^2)=(3-k/2)*(u-2*t)*l/k := by
    rw [hnx] at *
    linear_combination hn
  have he := intermediate_log_generator hk hs hrx hdx hdxx hvx hnx hr hd hv' hn'
  rw [hdx] at he ⊢
  linear_combination he

end IGBlueprint.Lib.N3_2
