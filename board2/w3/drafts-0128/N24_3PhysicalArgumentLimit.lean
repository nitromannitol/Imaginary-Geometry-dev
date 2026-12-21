import IGBlueprint.Lib.N24_3PhysicalArgumentSpec
import IGBlueprint.Lib.N24_3MovingClosedArgument

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3 SphereTopology

/-- Joint convergence of the actual absolute argument at physical
circle accesses. The common reflected annulus is obtained from
the two actual converging hulls, and the real branch from their
actual normalized exterior logarithms. -/
theorem physical_argument_moving_circle {e e' : PlaneRay}
    {s t : ℕ→ℝ} {s₀ t₀ : ℝ}
    (hs : Tendsto s atTop (𝓝 s₀)) (ht : Tendsto t atTop (𝓝 t₀))
    (hf : ∀ n,reciprocalDisk (e.trace (s n)) (s n) (e.inv (s n)))
    (hg : ∀ n,reciprocalDisk (e'.trace (t n)) (t n) (e'.inv (t n)))
    (hf₀ : reciprocalDisk (e.trace s₀) s₀ (e.inv s₀))
    (hg₀ : reciprocalDisk (e'.trace t₀) t₀ (e'.inv t₀))
    (hK : IsCompact (e.trace s₀)) (hL : IsCompact (e'.trace t₀))
    (hKH : HConv (fun n=>e.trace (s n)) (e.trace s₀))
    (hLH : HConv (fun n=>e'.trace (t n)) (e'.trace t₀))
    (W : ℂ≃ₜℂ) (hW : ∀ n,W '' e.trace (s n)=e'.trace (t n))
    (hW₀ : W '' e.trace s₀=e'.trace t₀)
    {O : Set ℂ} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOconn : IsPreconnected (pt '' O)ᶜ)
    (hKO : ∀ n,e.trace (s n)⊆O) (hK₀O : e.trace s₀⊆O)
    {F : ℂ→ℂ} (hFO : DifferentiableOn ℂ F O) (hWF : EqOn W F O)
    {a : ℂ→ℝ} (ha : ContinuousOn a (W '' O))
    (harg : ∀ x∈O,ArgOf (a (F x)) (deriv F x)⁻¹)
    {A : ℕ→ℂ→ℂ} {A₀ : ℂ→ℂ}
    (hA : ∀ n,MapsTo (A n) D D) (hA₀ : MapsTo A₀ D D)
    (hEq : ∀ n w,w∈D→e'.inv (t n) (pt (A n w))=W.onePointCongr (e.inv (s n) (pt w)))
    (hEq₀ : ∀ w∈D,e'.inv t₀ (pt (A₀ w))=W.onePointCongr (e.inv s₀ (pt w)))
    {q : ℕ→ℂ} {q₀ : ℂ} (hq : ∀ n,q n∈closure D) (hq₀ : ‖q₀‖=1)
    (hqlim : Tendsto q atTop (𝓝 q₀)) :
    Tendsto (fun n=>closedArgument (relativeArgument e e' (s n) (t n) W a (A n)) (q n))
      atTop (𝓝 (closedArgument (relativeArgument e e' s₀ t₀ W a A₀) q₀)) := by
  obtain ⟨N,r,hr,hr1,hAd,hAi,hA₀d,hA₀i,hAn,hA₀n,hclear,hclear₀,hAlim,hDlim⟩ :=
    closed_transition_common_annulus W (fun n=>zero_mem_trace e (s n)) (zero_mem_trace e s₀)
      (fun n=>zero_mem_trace e' (t n)) (zero_mem_trace e' t₀) hK hL hf hg hf₀ hg₀
      hKH hLH hW hW₀ hO hOc hOconn hKO hK₀O hFO hWF hA hA₀ hEq hEq₀
  let V := {z : ℂ|r<‖z‖ ∧ ‖z‖<r⁻¹}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hV0 (z : ℂ) (hz : z∈V) : z≠0 := norm_pos_iff.1 (hr.trans hz.1)
  have hqV : q₀∈V := by change r<‖q₀‖ ∧ ‖q₀‖<r⁻¹;rw [hq₀];exact ⟨hr1,(one_lt_inv₀ hr).2 hr1⟩
  let b (n : ℕ) := relativeArgument e e' (s (n+N)) (t (n+N)) W a (A (n+N))
  let b₀ := relativeArgument e e' s₀ t₀ W a A₀
  have hb (n : ℕ) := relative_argument_collar_spec (hf (n+N)) (hg (n+N)) W hO hFO hWF ha harg
    (hA (n+N)) (hEq (n+N)) hr hr1 (hAd n) (hAi n) (hclear n)
  have hb₀ := relative_argument_collar_spec hf₀ hg₀ W hO hFO hWF ha harg hA₀ hEq₀ hr hr1 hA₀d hA₀i hclear₀
  have hshift := tendsto_add_atTop_nat N
  have hKH' : HConv (fun n=>e.trace (s (n+N))) (e.trace s₀) :=
    fun ε hε=>(hKH ε hε).comp_tendsto hshift
  have hLH' : HConv (fun n=>e'.trace (t (n+N))) (e'.trace t₀) :=
    fun ε hε=>(hLH ε hε).comp_tendsto hshift
  have hanchor (w : ℂ) (hw : w∈D∩V) : Tendsto (fun n=>b n w) atTop (𝓝 (b₀ w)) := by
    have hwP : w∈(puncDisc:Set ℂ) := ⟨hw.1,hV0 w hw.2⟩
    obtain ⟨x,hx,heq⟩ := hclear₀ w hw
    have hx' : chart (e.inv s₀) w∈O := by
      have h := chart_spec hf₀ hwP
      rw [←heq] at h
      exact (OnePoint.coe_injective h) ▸ hx
    have ha' : ContinuousAt a (W (chart (e.inv s₀) w)) :=
      (ha _ (mem_image_of_mem W hx')).continuousAt ((W.isOpenMap O hO).mem_nhds (mem_image_of_mem W hx'))
    exact relative_argument_moving_interior (hs.comp hshift) (ht.comp hshift)
      (fun n=>hf (n+N)) (fun n=>hg (n+N)) hf₀ hg₀ hK hL hKH' hLH' W
      (fun n=>hA (n+N)) hA₀ (fun n=>hEq (n+N)) hEq₀ (fun _=>hwP) hwP tendsto_const_nhds ha'
  have h := moving_closed_argument hV hAd hAi hA₀d hA₀i hV0 hAn hA₀n hAlim hDlim
    (fun n=>(hb n).1) hb₀.1 (fun n=>(hb n).2) hb₀.2 hanchor
    (fun n=>hq (n+N)) hq₀ hqV (hqlim.comp hshift)
  exact (tendsto_add_atTop_iff_nat N).1 h

end IGBlueprint.Lib.N24_3
