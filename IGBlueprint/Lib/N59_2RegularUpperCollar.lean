import IGBlueprint.Lib.N59_2ReflectedInverse
import IGBlueprint.S04Path

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function
open ComplexConjugate
namespace IGBlueprint.Lib.N59_2

/-- A reflected regular comparison chart gives precisely the upper
collar required by the literal boundary-turn theorem. -/
theorem upperCollar_of_reflected {U : Set ℂ} {F : SphereMap} {G : ℂ→ℂ} {x y ε : ℝ}
    (hε : 0<ε) (hU : ball (x:ℂ) ε∩H⊆U)
    (hG : DifferentiableOn ℂ G (ball (x:ℂ) ε))
    (href : ∀ z∈ball (x:ℂ) ε,G (conj z)=conj (G z))
    (hM : MapsTo G (ball (x:ℂ) ε∩H) H) (hxy : G x=(y:ℂ))
    {d : ℝ} (hd : 0<d) (hder : deriv G x=(d:ℂ))
    (he : ∀ z∈ball (x:ℂ) ε∩QuantumZipper.Hbar,F (pt z)=pt (G z)) : UpperCollar U F x := by
  obtain ⟨r,hr,hrε,R,hR,hRε,J,hJd,hJi,hJr,hGm,hGi,hJG,hGJ,hGpos,hGr,hside⟩ :=
    reflected_inverse_collar hε hε hG href hM hxy hd hder
  have hsub : ball (x:ℂ) r⊆ball (x:ℂ) ε := ball_subset_ball hrε.le
  have hJx : J y=(x:ℂ) := by rw [←hxy]; exact hJG _ (mem_ball_self hr)
  have hJc : ContinuousAt J (y:ℂ) := (hJd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).continuousAt
  obtain ⟨s,hs,hsJ⟩ := Metric.eventually_nhds_iff.1 (hJc.eventually_mem (by rw [hJx]; exact ball_mem_nhds _ hr))
  let τ := min s R/2
  have hτ : 0<τ := by dsimp [τ]; positivity
  have hτs : τ<s := by dsimp [τ]; linarith [min_le_left s R]
  have hτR : τ<R := by dsimp [τ]; linarith [min_le_right s R]
  have htarget : ball (y:ℂ) τ∩H⊆localCoord F '' (ball (x:ℂ) r∩H) := by
    intro w hw
    have hwR := ball_subset_ball hτR.le hw.1
    have hJw := hsJ (ball_subset_ball hτs.le hw.1)
    have hGJw := hGJ w hwR
    have hJH : J w∈H := by
      by_contra! hn
      have hn' : (J w).im≤0 := le_of_not_gt hn
      clear hn
      rcases eq_or_lt_of_le hn' with h|h
      · have hh := hGr _ hJw h
        rw [hGJw] at hh
        exact hw.2.ne' hh
      · have hc : conj (J w)∈ball (x:ℂ) r := by rw [mem_ball,dist_conj_comm,conj_ofReal]; exact hJw
        have hcH : conj (J w)∈H := by change 0<(conj (J w)).im; simp [conj_im]; linarith
        have hp := hM ⟨hsub hc,hcH⟩
        rw [href _ (hsub hJw),hGJw] at hp
        change 0<(conj w).im at hp
        simp only [conj_im] at hp
        exact (show 0<w.im from hw.2).not_ge (by linarith)
    exact ⟨J w,⟨hJw,hJH⟩,by change value (F (pt (J w)))=w; rw [he _ ⟨hsub hJw,(show 0<(J w).im from hJH).le⟩,hGJw]; rfl⟩
  have hreal (t : ℝ) (ht : t∈Ioo (x-r) (x+r)) : (t:ℂ)∈ball (x:ℂ) r := by
    rw [mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  have hFreal (t : ℝ) (ht : t∈Ioo (x-r) (x+r)) : F (realPt t)=realPt (G t).re := by
    change F (pt (t:ℂ))=_
    rw [he _ ⟨hsub (hreal t ht),by simp [QuantumZipper.Hbar]⟩]
    congr 1
    apply Complex.ext <;> simp [hGr _ (hreal t ht) (by simp)]
  have hFcont : ContinuousOn F (pt '' (ball (x:ℂ) r∩closure H)) := by
    have hGc : ContinuousOn (pt ∘ G ∘ value) (pt '' (ball (x:ℂ) r∩closure H)) := by
      apply OnePoint.continuous_coe.continuousOn.comp
      · exact (hG.continuousOn.mono hsub).comp
          (fun p hp => by obtain ⟨z,hz,rfl⟩ := hp; exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty z)).continuousWithinAt)
          (by rintro _ ⟨z,hz,rfl⟩; exact hz.1)
      · exact mapsTo_univ _ _
    exact hGc.congr (by rintro _ ⟨z,hz,rfl⟩; have hzH : z∈closure QuantumZipper.H := hz.2; rw [InteractingSLE.closure_H] at hzH; exact he z ⟨hsub hz.1,hzH⟩)
  have hmono : StrictMonoOn (fun t : ℝ => (G t).re) (Ioo (x-r) (x+r)) := by
    have hdiff (t : ℝ) (ht : t∈Ioo (x-r) (x+r)) :=
      ((hG.differentiableAt (isOpen_ball.mem_nhds (hsub (hreal t ht)))).hasDerivAt).real_of_complex
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [isOpen_Ioo.interior_eq] at ht
    rw [(hdiff t ht).deriv]
    exact hGpos _ (hreal t ht)
  have hFx : value (F (realPt x))=(y:ℂ) := by change value (F (pt (x:ℂ)))=_; rw [he _ ⟨mem_ball_self hε,by simp [QuantumZipper.Hbar]⟩,hxy]; rfl
  refine ⟨r,hr,(inter_subset_inter_left _ hsub).trans hU,hFcont,⟨τ,hτ,by rw [hFx]; exact htarget⟩,?_,?_⟩
  · intro t ht
    rw [hFreal t ht]
    rfl
  · exact hmono.congr (fun t ht => by rw [hFreal t ht]; rfl)

end IGBlueprint.Lib.N59_2
