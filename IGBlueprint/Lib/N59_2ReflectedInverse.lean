import IGBlueprint.Lib.N4_6PositiveReal
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Function Metric
open scoped ContDiff
open ComplexConjugate
namespace IGBlueprint.Lib.N59_2
open QuantumZipper.CA

/-- A reflected regular comparison at a real driver has a reflected
holomorphic inverse on a smaller real collar, preserving both sides. -/
theorem reflected_inverse_collar {G : ℂ→ℂ} {x y ε ε' : ℝ}
    (hε : 0<ε) (hε' : 0<ε') (hG : DifferentiableOn ℂ G (ball (x:ℂ) ε))
    (href : ∀ z∈ball (x:ℂ) ε,G (conj z)=conj (G z))
    (hmap : MapsTo G (ball (x:ℂ) ε∩H) H) (hxy : G x=(y:ℂ))
    {d : ℝ} (hd : 0<d) (hder : deriv G x=(d:ℂ)) :
    ∃ r>0,r<ε ∧ ∃ R>0,R<ε' ∧ ∃ F : ℂ→ℂ,
      DifferentiableOn ℂ F (ball (y:ℂ) R) ∧ InjOn F (ball (y:ℂ) R) ∧
      (∀ z∈ball (y:ℂ) R,F (conj z)=conj (F z)) ∧
      MapsTo G (ball (x:ℂ) r) (ball (y:ℂ) R) ∧ InjOn G (ball (x:ℂ) r) ∧
      (∀ z∈ball (x:ℂ) r,F (G z)=z) ∧ (∀ z∈ball (y:ℂ) R,G (F z)=z) ∧
      (∀ z∈ball (x:ℂ) r,0<(deriv G z).re) ∧
      (∀ z∈ball (x:ℂ) r,z.im=0 → (G z).im=0) ∧
      (∀ s : Side,∀ t : ℝ,s.sign*(t-x)∈Ioo 0 r → s.sign*((G t).re-y)∈Ioo 0 R) := by
  have hx : (x:ℂ)∈ball (x:ℂ) ε := mem_ball_self hε
  have hd0 : deriv G x≠0 := by rw [hder]; exact_mod_cast hd.ne'
  have hc : ContDiffAt ℂ 1 G x := ((hG.contDiffOn isOpen_ball).contDiffAt (ball_mem_nhds _ hε))
  have hs := hc.hasStrictDerivAt (by decide : (1:WithTop ℕ∞)≠0)
  have hleft := hs.eventually_left_inverse hd0
  have hdc := (hG.deriv isOpen_ball).continuousOn
  have hpos : 0<(deriv G x).re := by rw [hder,Complex.ofReal_re]; exact hd
  have hnear := (continuous_re.continuousAt.comp ((hdc _ hx).continuousAt (ball_mem_nhds _ hε))).tendsto.eventually (Ioi_mem_nhds hpos)
  obtain ⟨η,hη,hηd⟩ := Metric.eventually_nhds_iff.1 (hleft.and hnear)
  let ρ := min η ε/2
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hρη : ρ<η := by dsimp [ρ]; linarith [min_le_left η ε]
  have hρε : ρ<ε := by dsimp [ρ]; linarith [min_le_right η ε]
  have hsub : ball (x:ℂ) ρ⊆ball (x:ℂ) ε := ball_subset_ball hρε.le
  have hGρ := hG.mono hsub
  have hi : InjOn G (ball (x:ℂ) ρ) := by
    intro z hz w hw he
    have hz' := (hηd (ball_subset_ball hρη.le hz)).1
    have hw' := (hηd (ball_subset_ball hρη.le hw)).1
    rw [he,hw'] at hz'
    exact hz'.symm
  let E := univalentOPH isOpen_ball hGρ hi
  let F : ℂ→ℂ := E.symm
  have hy : (y:ℂ)∈G '' ball (x:ℂ) ρ := ⟨x,mem_ball_self hρ,hxy⟩
  have htarget : IsOpen (G '' ball (x:ℂ) ρ) := isOpen_image_of_injOn isOpen_ball hGρ hi isOpen_ball subset_rfl
  obtain ⟨R₁,hR₁,hR₁T⟩ := Metric.mem_nhds_iff.1 (htarget.mem_nhds hy)
  let R := min R₁ ε'/2
  have hR : 0<R := by dsimp [R]; positivity
  have hR1 : R<R₁ := by dsimp [R]; linarith [min_le_left R₁ ε']
  have hR' : R<ε' := by dsimp [R]; linarith [min_le_right R₁ ε']
  have hRT : ball (y:ℂ) R⊆G '' ball (x:ℂ) ρ := (ball_subset_ball hR1.le).trans hR₁T
  have hFmap : MapsTo F (ball (y:ℂ) R) (ball (x:ℂ) ρ) := fun z hz => E.map_target (hRT hz)
  have hGF (z : ℂ) (hz : z∈ball (y:ℂ) R) : G (F z)=z := E.right_inv (hRT hz)
  have hFG (z : ℂ) (hz : z∈ball (x:ℂ) ρ) : F (G z)=z := E.left_inv hz
  have hFr (z : ℂ) (hz : z∈ball (y:ℂ) R) : F (conj z)=conj (F z) := by
    have hz' : conj z∈ball (y:ℂ) R := by rw [mem_ball,dist_conj_comm,conj_ofReal]; exact hz
    have hFz' : conj (F z)∈ball (x:ℂ) ρ := by rw [mem_ball,dist_conj_comm,conj_ofReal]; exact hFmap hz
    apply hi (hFmap hz') hFz'
    rw [hGF _ hz',href _ (hsub (hFmap hz)),hGF _ hz]
  have hGnear : ∀ᶠ z in 𝓝 (x:ℂ),G z∈ball (y:ℂ) R := by
    apply ((hG x hx).differentiableAt (ball_mem_nhds _ hε)).continuousAt.eventually_mem
    rw [hxy]
    exact ball_mem_nhds _ hR
  obtain ⟨s,hs,hsG⟩ := Metric.eventually_nhds_iff.1 hGnear
  let r := min s ρ/2
  have hr : 0<r := by dsimp [r]; positivity
  have hrs : r<s := by dsimp [r]; linarith [min_le_left s ρ]
  have hrρ : r<ρ := by dsimp [r]; linarith [min_le_right s ρ]
  have hrsub : ball (x:ℂ) r⊆ball (x:ℂ) ρ := ball_subset_ball hrρ.le
  have hpos' (z : ℂ) (hz : z∈ball (x:ℂ) r) : 0<(deriv G z).re := (hηd (ball_subset_ball hρη.le (hrsub hz))).2
  have hreal (z : ℂ) (hz : z∈ball (x:ℂ) r) (hz0 : z.im=0) : (G z).im=0 := by
    have he : conj z=z := by apply Complex.ext <;> simp [hz0]
    have hh := href z (hsub (hrsub hz))
    rw [he] at hh
    have h := congrArg Complex.im hh
    simp only [conj_im] at h
    linarith
  have hGsmall : MapsTo G (ball (x:ℂ) r) (ball (y:ℂ) R) := fun z hz => hsG (ball_subset_ball hrs.le hz)
  have hRreal (t : ℝ) (ht : t∈Ioo (x-r) (x+r)) : (t:ℂ)∈ball (x:ℂ) r := by
    rw [mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  have hmono : StrictMonoOn (fun t : ℝ => (G t).re) (Ioo (x-r) (x+r)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
    · intro t ht
      exact ((hG _ (hsub (hrsub (hRreal t ht)))).differentiableAt (isOpen_ball.mem_nhds (hsub (hrsub (hRreal t ht))))).hasDerivAt.real_of_complex.continuousAt.continuousWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [((hG _ (hsub (hrsub (hRreal t ht')))).differentiableAt (isOpen_ball.mem_nhds (hsub (hrsub (hRreal t ht'))))).hasDerivAt.real_of_complex.deriv]
      exact hpos' _ (hRreal t ht')
  refine ⟨r,hr,hrρ.trans hρε,R,hR,hR',F,(differentiableOn_univalentOPH_symm isOpen_ball hGρ hi).mono hRT,?_,hFr,hGsmall,hi.mono hrsub,fun z hz => hFG z (hrsub hz),hGF,hpos',hreal,?_⟩
  · intro a ha b hb he
    rw [←hGF a ha,←hGF b hb,he]
  · intro side t ht
    have htI : t∈Ioo (x-r) (x+r) := by cases side <;> simp [Side.sign] at ht <;> constructor <;> linarith [ht.1,ht.2]
    have hxI : x∈Ioo (x-r) (x+r) := ⟨by linarith,by linarith⟩
    have hgBall := hGsmall (hRreal t htI)
    have hgre := abs_re_le_norm (G t-y)
    rw [sub_re,Complex.ofReal_re] at hgre
    rw [mem_ball,dist_eq_norm] at hgBall
    have habs := abs_lt.1 (hgre.trans_lt hgBall)
    cases side
    · simp [Side.sign] at ht ⊢
      have he := hmono htI hxI (by linarith [ht.1])
      simp [hxy] at he
      constructor <;> linarith [habs.1]
    · simp [Side.sign] at ht ⊢
      have he := hmono hxI htI (by linarith [ht.1])
      simp [hxy] at he
      constructor <;> linarith [habs.2]

end IGBlueprint.Lib.N59_2
