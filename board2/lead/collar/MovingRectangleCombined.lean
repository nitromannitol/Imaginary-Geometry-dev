import IGBlueprint.Lib.N4_1CanonicalReflection
import InteractingSLE.Foundations.Loewner.ConformalImageFullRateMain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import IGBlueprint.Lib.N4_1MovingReflection


/-! At every protected real point the canonical reflected map-out
has a positive real derivative, with no choice of reflection. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped ComplexConjugate
open InteractingSLE QuantumZipper ConformalImage ConformalImageFull
namespace IGBlueprint.Lib.N4_1

theorem reflectMapOut_deriv_pos {E : Set ℂ} {g : ℂ → ℂ} (hE : IsHPHull E) (hg : IsMapOut E g)
    {x ρ : ℝ} (hρ : 0 < ρ) (hd : Disjoint (ball (x : ℂ) ρ) E) :
    0 < (deriv (reflectMapOut g) (x : ℂ)).re ∧
      deriv (reflectMapOut g) (x : ℂ) = ((deriv (reflectMapOut g) (x : ℂ)).re : ℂ) := by
  obtain ⟨F,hFd,hFe,hFc,-,hFl,hFi,hFu,-,hFr⟩ := ConformalImageFull.IsMapOut.exists_reflection_full hE hg hρ hd
  have he := reflectMapOut_eqOn_extension hFd.continuousOn hFe hFc
  have hp := (show IsRefl g x ρ F from ⟨hFd,hFe,hFc,hFl,hFi,hFr⟩).deriv_pos hρ
    (fun z hz => hFu z hz.1 hz.2)
  have hder : deriv (reflectMapOut g) (x : ℂ) = deriv F (x : ℂ) :=
    Filter.EventuallyEq.deriv_eq (he.eventuallyEq_of_mem (ball_mem_nhds (x : ℂ) (by positivity)))
  rwa [hder]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.reflectMapOut_deriv_pos


/-! Canonical local Schwarz reflections form one injective holomorphic
chart on a whole protected real rectangle. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped ComplexConjugate
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

def realRectangle (l r δ : ℝ) : Set ℂ := {z | z.re ∈ Ioo l r ∧ |z.im| < δ}

theorem realRectangle_isOpen (l r δ : ℝ) : IsOpen (realRectangle l r δ) :=
  (isOpen_Ioo.preimage continuous_re).inter (isOpen_lt continuous_im.abs continuous_const)

theorem reflectMapOut_rectangle {E : Set ℂ} {g : ℂ → ℂ} (hE : IsHPHull E) (hg : IsMapOut E g)
    {l r δ : ℝ} (hδ : 0 < δ) (hd : ∀ x ∈ Ioo l r, Disjoint (ball (x : ℂ) (2*δ)) E) :
    let O := realRectangle l r δ
    let F := reflectMapOut g
    DifferentiableOn ℂ F O ∧ InjOn F O ∧
      (∀ z ∈ O, F (conj z) = conj (F z)) := by
  intro O F
  have hball : ∀ z ∈ O, z ∈ ball (z.re : ℂ) ((2*δ)/2) := by
    intro z hz
    rw [mem_ball,dist_eq_norm,show z-(z.re : ℂ) = (z.im : ℂ)*I by apply Complex.ext <;> simp,
      norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    linarith [hz.2]
  have hloc := fun x hx => reflectMapOut_protected hE hg (show 0 < 2*δ by positivity) (hd x hx)
  have hFd : ∀ z ∈ O, DifferentiableAt ℂ F z := fun z hz => (hloc z.re hz.1).1.differentiableAt (isOpen_ball.mem_nhds (hball z hz))
  have hFc : ∀ z ∈ O, F (conj z) = conj (F z) := fun z hz => (hloc z.re hz.1).2.2.1 _ (hball z hz)
  have hFr : ∀ z ∈ O, z.im = 0 → (F z).im = 0 := fun z hz => (hloc z.re hz.1).2.2.2.2 _ (hball z hz)
  have hupper : ∀ z ∈ O, 0 < z.im → z ∈ H \ E := by
    intro z hz hi
    refine ⟨hi,Set.disjoint_left.1 (hd z.re hz.1) ?_⟩
    exact ball_subset_ball (by linarith : 2*δ/2 ≤ 2*δ) (hball z hz)
  have hU : ∀ z ∈ O, 0 < z.im → 0 < (F z).im := by
    intro z hz hi
    change 0 < (reflectMapOut g z).im
    rw [reflectMapOut_of_pos g hi]
    exact hg.1.2.mapsTo (hupper z hz hi)
  have hconjO : ∀ z ∈ O, conj z ∈ O := fun z hz => by
    change (conj z).re ∈ Ioo l r ∧ |(conj z).im| < δ
    change z.re ∈ Ioo l r ∧ |z.im| < δ at hz
    simpa only [conj_re,conj_im,abs_neg] using hz
  have hD : ∀ z ∈ O, z.im < 0 → (F z).im < 0 := by
    intro z hz hneg
    have h := hU (conj z) (hconjO z hz) (by simp; linarith)
    rw [hFc z hz,conj_im] at h
    linarith
  have hreal : ∀ x ∈ Ioo l r, (x : ℂ) ∈ O := fun x hx => ⟨by simpa using hx,by simpa using hδ⟩
  have hmono : StrictMonoOn (fun x : ℝ => (F x).re) (Ioo l r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo l r)
    · have hFcont : ContinuousOn F O := fun z hz => (hFd z hz).continuousAt.continuousWithinAt
      exact continuous_re.comp_continuousOn (hFcont.comp continuous_ofReal.continuousOn hreal)
    · intro x hx
      rw [interior_Ioo] at hx
      have hp := reflectMapOut_deriv_pos hE hg (show 0 < 2*δ by positivity) (hd x hx)
      have hh := (hFd _ (hreal x hx)).hasDerivAt.real_of_complex
      rw [hh.deriv]
      exact hp.1
  refine ⟨fun z hz => (hFd z hz).differentiableWithinAt,?_,hFc⟩
  intro z hz w hw he
  rcases lt_trichotomy z.im 0 with hzn|hz0|hzp
  · have hwn : w.im < 0 := by
      rcases lt_trichotomy w.im 0 with h|h|h
      · exact h
      · have h1 := hFr w hw h; have h2 := hD z hz hzn; rw [he,h1] at h2; linarith
      · have h1 := hU w hw h; have h2 := hD z hz hzn; rw [he] at h2; linarith
    have hzp' : 0 < (conj z).im := by simp; linarith
    have hwp' : 0 < (conj w).im := by simp; linarith
    have h := congrArg conj he
    rw [← hFc z hz,← hFc w hw] at h
    change reflectMapOut g (conj z) = reflectMapOut g (conj w) at h
    rw [reflectMapOut_of_pos g hzp',reflectMapOut_of_pos g hwp'] at h
    have hcw := congrArg conj (hg.1.2.injOn (hupper _ (hconjO z hz) hzp') (hupper _ (hconjO w hw) hwp') h)
    simpa only [conj_conj] using hcw
  · have hw0 : w.im = 0 := by
      rcases lt_trichotomy w.im 0 with h|h|h
      · have h1 := hD w hw h; have h2 := hFr z hz hz0; rw [he] at h2; linarith
      · exact h
      · have h1 := hU w hw h; have h2 := hFr z hz hz0; rw [he] at h2; linarith
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hz0)
    have hw' : w = (w.re : ℂ) := Complex.ext (by simp) (by simpa using hw0)
    have he' := congrArg Complex.re he
    rw [hz',hw'] at he'
    rw [hz',hw',hmono.injOn hz.1 hw.1 he']
  · have hwp : 0 < w.im := by
      rcases lt_trichotomy w.im 0 with h|h|h
      · have h1 := hD w hw h; have h2 := hU z hz hzp; rw [he] at h2; linarith
      · have h1 := hFr w hw h; have h2 := hU z hz hzp; rw [he,h1] at h2; linarith
      · exact h
    change reflectMapOut g z = reflectMapOut g w at he
    rw [reflectMapOut_of_pos g hzp,reflectMapOut_of_pos g hwp] at he
    exact hg.1.2.injOn (hupper z hz hzp) (hupper w hw hwp) he

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.realRectangle_isOpen
#print axioms IGBlueprint.Lib.N4_1.reflectMapOut_rectangle


/-! The actual moving map-out reflects over an entire common convex
rectangle, locally in time, with joint derivatives. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped ComplexConjugate
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem realRectangle_convex (l r δ : ℝ) : Convex ℝ (realRectangle l r δ) := by
  have he : realRectangle l r δ = reLm ⁻¹' Ioo l r ∩ imLm ⁻¹' Ioo (-δ) δ := by
    ext z
    change (z.re ∈ Ioo l r ∧ |z.im| < δ) ↔ (z.re ∈ Ioo l r ∧ z.im ∈ Ioo (-δ) δ)
    simp only [abs_lt,mem_Ioo]
  rw [he]
  exact ((convex_Ioo l r).linear_preimage reLm).inter ((convex_Ioo (-δ) δ).linear_preimage imLm)

theorem moving_reflection_rectangle {W V : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    (hV : Continuous V) {T : ℝ} {K : Set ℂ} (hK : IsHPHull K) {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (hd : Disjoint (closure K) (closure (fwdHull W T))) {s : ℝ → ℝ} (hs : ContinuousOn s (Icc 0 T))
    (hspos : ∀ t ∈ Icc 0 T, 0 ≤ s t)
    (hhull : ∀ t ∈ Icc 0 T, fwdHull V (s t) = φ '' fwdHull W t)
    (heq : ∀ t ∈ Icc 0 T, ∀ z ∈ H \ (K ∪ fwdHull W t),
      gmap V (s t) (φ z) = mapOut (obstacle W K t) (gmap W t z))
    {J : Set ℝ} (hJ : J ⊆ Icc 0 T) (hJc : IsCompact J) {l r δ : ℝ} (hδ : 0 < δ)
    (hO : ∀ x ∈ Ioo l r, ∀ t ∈ J, Disjoint (ball (x : ℂ) (2*δ)) (obstacle W K t)) :
    let O := realRectangle l r δ
    let F := fun t => reflectMapOut (mapOut (obstacle W K t))
    (∀ t ∈ J, DifferentiableOn ℂ (F t) O ∧ InjOn (F t) O) ∧
      ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (J ×ˢ O) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (F p.1) p.2) (J ×ˢ O) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (F p.1)) p.2) (J ×ˢ O) := by
  intro O F
  have hE : ∀ t ∈ J, IsHPHull (obstacle W K t) := by
    intro t ht
    have ht' := hJ ht
    exact (ConformalImageFull.gmap_isMapOut hW hW0 ht'.1).isHPHull_image_of_disjoint_closure
      (isHPHull_fwdHull hW ht'.1) hK (hd.mono_right (closure_mono (QuantumZipper.fwdHull_mono.1 ht'.2))).symm
  have hF : ∀ t ∈ J, DifferentiableOn ℂ (F t) O ∧ InjOn (F t) O := fun t ht => by
    obtain ⟨hhol,hinj,-⟩ := reflectMapOut_rectangle (hE t ht) (isMapOut_mapOut (hE t ht)) hδ (fun x hx => hO x hx t ht)
    exact ⟨hhol,hinj⟩
  have hcont : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (J ×ˢ O) := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    have hb : z ∈ ball (z.re : ℂ) ((2*δ)/2) := by
      rw [mem_ball,dist_eq_norm,show z-(z.re : ℂ) = (z.im : ℂ)*I by apply Complex.ext <;> simp,
        norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
      linarith [hz.2]
    have h := moving_reflection_on_disc hW hW0 hV hK hφ hd hs hspos hhull heq hJ hJc
      (show 0 < 2*δ by positivity) (hO z.re hz.1)
    refine (h.2.2.1 (t,z) ⟨ht,hb⟩).mono_of_mem_nhdsWithin ?_
    have hb' : ∀ᶠ q : ℝ × ℂ in 𝓝[J ×ˢ O] (t,z), q.2 ∈ ball (z.re : ℂ) ((2*δ)/2) :=
      ((continuous_snd.tendsto (t,z)).eventually (isOpen_ball.mem_nhds hb)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hb',self_mem_nhdsWithin] with q hq hq'
    exact ⟨hq'.1,hq⟩
  exact ⟨hF,hcont,continuousOn_deriv_family hJc (realRectangle_isOpen _ _ _) (fun t ht => (hF t ht).1) hcont,
    continuousOn_second_deriv_family hJc (realRectangle_isOpen _ _ _) (fun t ht => (hF t ht).1) hcont⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.realRectangle_convex
#print axioms IGBlueprint.Lib.N4_1.moving_reflection_rectangle
