import IGBlueprint.Lib.N25_6InverseCollar
import IGBlueprint.Lib.N25_6GroundedBounds
import IGBlueprint.Lib.N24_1TargetDiff

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N24_1 InteractingSLE QuantumZipper ConformalImage

theorem harmonic_target_strip (a_str b : ℝ) {a_t : ℂ} (ha : 0 < a_t.im) :
    Harmonic {z : ℂ | |z.im|<a_t.im} (targetDiff a_str b a_t) := by
  have hopen : IsOpen {z : ℂ | |z.im|<a_t.im} := isOpen_lt continuous_im.abs continuous_const
  have h1 : DifferentiableOn ℂ (fun w => Complex.log (I * (w - a_t))) {z : ℂ | |z.im|<a_t.im} := by
    intro w hw
    have hwim : w.im < a_t.im := (abs_lt.1 hw).2
    have hslit : I * (w - a_t) ∈ slitPlane := Or.inl (re_I_mul_sub_pos hwim)
    exact ((Complex.differentiableAt_log hslit).comp w
      ((differentiableAt_id.sub (differentiableAt_const a_t)).const_mul I)).differentiableWithinAt
  have h2 : DifferentiableOn ℂ (fun w => Complex.log (-I * (w - star a_t))) {z : ℂ | |z.im|<a_t.im} := by
    intro w hw
    have hwim : -a_t.im < w.im := (abs_lt.1 hw).1
    have hslit : -I * (w - star a_t) ∈ slitPlane := Or.inl (re_neg_I_mul_sub_star_pos hwim)
    exact ((Complex.differentiableAt_log hslit).comp w
      ((differentiableAt_id.sub (differentiableAt_const (star a_t))).const_mul (-I))).differentiableWithinAt
  have heq : EqOn (targetDiff a_str b a_t) (fun w =>
      a_str * ((Complex.log (I * (w - a_t))).im + (Complex.log (-I * (w - star a_t))).im) +
      b * ((Complex.log (I * (w - a_t))).re - (Complex.log (-I * (w - star a_t))).re))
      {z : ℂ | |z.im|<a_t.im} := by
    intro w hw
    have habs : |w.im| < a_t.im := hw
    have hn1 : ‖w - a_t‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by
      have := congrArg Complex.im h; simp at this; linarith [(abs_lt.1 habs).2]
    have hn2 : ‖w - star a_t‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by
      have := congrArg Complex.im h; simp at this; linarith [(abs_lt.1 habs).1]
    unfold targetDiff
    simp only [Complex.log_im, Complex.log_re, norm_mul, Complex.norm_I, norm_neg, one_mul]
    rw [Real.log_div hn1 hn2]
  intro w hw
  have hharm : InnerProductSpace.HarmonicAt (fun w =>
      a_str * ((Complex.log (I * (w - a_t))).im + (Complex.log (-I * (w - star a_t))).im) +
      b * ((Complex.log (I * (w - a_t))).re - (Complex.log (-I * (w - star a_t))).re)) w := by
    have ha1 := h1.analyticOnNhd hopen w hw
    have ha2 := h2.analyticOnNhd hopen w hw
    exact ((ha1.harmonicAt_im.add ha2.harmonicAt_im).const_smul (c:=a_str)).add
      ((ha1.harmonicAt_re.sub ha2.harmonicAt_re).const_smul (c:=b))
  exact (InnerProductSpace.harmonicAt_congr_nhds (Eventually.mono (hopen.mem_nhds hw) fun u hu => heq hu)).2 hharm

/-- Smooth local principal target differences are grounded along any
real boundary point, on a full disk below both target singularities. -/
theorem principal_target_smooth {a : ℂ} (ha : 0<a.im) (u b : ℝ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (targetDiff u b a) {z : ℂ | |z.im|<a.im} := by
  intro z hz
  exact (_root_.HarmonicAt.analyticAt (f:=targetDiff u b a) (x:=z)
    (harmonic_target_strip u b ha z hz)).contDiffAt.contDiffWithinAt

/-- The two genuine boundary cases produce precisely the derivative
and vertical bounds of the reusable projection approximation theorem. -/
theorem projection_local_bounds_of_collars {E : Set ℂ} (hE : IsHPHull E)
    {k F : ℂ→ℂ} (hk : IsMapOut E k)
    (hFD : MapsTo F H (H\E)) (hFk : ∀ z∈H\E,F (k z)=z)
    (hkF : ∀ w∈H,k (F w)=w)
    {K O : Set ℂ} (hK : IsCompact K) (hEK : E⊆K) (hO : IsOpen O) (hKO : K⊆O)
    {M : ℝ} (hM : ∀ w∈H,‖F w-w‖≤M)
    {a : ℂ} (ha : a∈H\E) (u b : ℝ)
    {χ ρ S d : ℂ→ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ)
    (hρOne : ∀ z∈O,ρ z=1)
    (hExterior : ∀ x : ℝ,(x:ℂ)∉O→
      ∀ᶠ z in 𝓝[H\E] (x:ℂ),
        S z+d z=(χ z-1)*targetDiff u b a z+targetDiff u b (k a) (k z))
    (hInterior : ∀ w₀ : ℂ,w₀.im=0→
      (∀ᶠ w in 𝓝[H] w₀,F w∈O)→
      ∀ᶠ w in 𝓝[H] w₀,S (F w)+d (F w)=targetDiff u b (k a) w) :
    let V := fun w=>ρ (F w)*(S (F w)+d (F w))
    ∀ w₀ : ℂ,w₀.im=0→∃ δ>0,∃ C>0,∀ w∈ball w₀ δ∩H,
      ‖fderiv ℝ V w‖≤C ∧ |V w|≤C*w.im := by
  intro V w₀ hw₀
  have ha' : 0<(k a).im := hk.1.2.mapsTo ha
  rcases inverse_collar_dichotomy hE hk hFD hkF hK hEK hO hKO hM hw₀ with
    ⟨x,hxO,hGx⟩|hNear
  · have hxK : (x:ℂ)∉K := fun h=>hxO (hKO h)
    obtain ⟨r,hr,hd⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl _ hxK
    have hdE : Disjoint (ball (x:ℂ) r) E := Set.disjoint_left.2 fun _ hz he=>hd hz (hEK he)
    obtain ⟨ε,hε,J,hJd,hJ0,hJF,hJreal⟩ := protected_inverse hE hk hFk hr hdE
    rw [hGx] at hJd hJ0 hJF hJreal
    have hJc := hJd.continuousOn.continuousAt (ball_mem_nhds w₀ hε)
    have hExtEv := eventually_nhdsWithin_iff.1 (hExterior x hxO)
    have hOldLow : ∀ᶠ w in 𝓝 w₀,|(J w).im|<a.im := by
      have h₀ : |(J w₀).im|<a.im := by rw [hJ0];simpa using (show 0<a.im from ha.1)
      exact ((continuous_abs.comp continuous_im).continuousAt.comp hJc) (Iio_mem_nhds h₀)
    have hNewLow : ∀ᶠ w in 𝓝 w₀,|w.im|<(k a).im := by
      exact (continuous_abs.comp continuous_im).continuousAt (Iio_mem_nhds (by simpa [hw₀] using ha'))
    have hExtPull : ∀ᶠ w in 𝓝 w₀,J w∈H\E→
        S (J w)+d (J w)=(χ (J w)-1)*targetDiff u b a (J w)+targetDiff u b (k a) (k (J w)) := by
      rw [←hJ0] at hExtEv
      exact hJc.eventually hExtEv
    have hAll : ∀ᶠ w in 𝓝 w₀,w∈ball w₀ ε ∧ |(J w).im|<a.im ∧
        |w.im|<(k a).im ∧
        (J w∈H\E→S (J w)+d (J w)=(χ (J w)-1)*targetDiff u b a (J w)+targetDiff u b (k a) (k (J w))) := by
      filter_upwards [ball_mem_nhds w₀ hε,hOldLow,hNewLow,hExtPull] with w h1 h2 h3 h4
      exact ⟨h1,h2,h3,h4⟩
    obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.1 hAll
    let Vext (w : ℂ) := ρ (J w)*((χ (J w)-1)*targetDiff u b a (J w)+targetDiff u b (k a) w)
    have hJcd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) J (ball w₀ δ) := by
      intro w hw
      exact ((hJd.analyticOnNhd isOpen_ball w (hball hw).1).restrictScalars.contDiffAt).contDiffWithinAt
    have hVcd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Vext (ball w₀ δ) :=
      (hρ.contDiffOn.comp hJcd (mapsTo_univ _ _)).mul
        (((hχ.contDiffOn.comp hJcd (mapsTo_univ _ _)).sub contDiffOn_const).mul
          ((principal_target_smooth ha.1 u b).comp hJcd (fun w hw=>(hball hw).2.1)) |>.add
            ((principal_target_smooth ha' u b).mono fun w hw=>(hball hw).2.2.1))
    have hEq : ∀ w∈ball w₀ δ∩H,V w=Vext w := by
      intro w ⟨hw,hwH⟩
      have hJFw := hJF ⟨(hball hw).1,hwH⟩
      have hD : J w∈H\E := hJFw.symm ▸ hFD hwH
      have he := (hball hw).2.2.2 hD
      change ρ (F w)*(S (F w)+d (F w))=_
      rw [←hJFw,he,hJFw,hkF w hwH]
      simp only [Vext,hJFw]
    have hReal : ∀ w∈ball w₀ δ,w.im=0→Vext w=0 := by
      intro w hw hwi
      have hJi := hJreal w (hball hw).1 hwi
      have he : J w=(J w).re := Complex.ext rfl (by simpa using hJi)
      have hwre : w=w.re := Complex.ext rfl (by simpa using hwi)
      have h1 : targetDiff u b a (J w)=0 := by rw [he];exact targetDiff_real u b ha.1 _
      have h2 : targetDiff u b (k a) w=0 := by rw [hwre];exact targetDiff_real u b ha' _
      simp [Vext,h1,h2]
    exact grounded_local_bounds hw₀ hδ hVcd hEq hReal
  · have hEqEv : ∀ᶠ w in 𝓝[H] w₀,V w=targetDiff u b (k a) w := by
      filter_upwards [hNear,hInterior w₀ hw₀ hNear] with w hO he
      change ρ (F w)*(S (F w)+d (F w))=_
      rw [hρOne _ hO,he,one_mul]
    have hlow : ∀ᶠ w in 𝓝 w₀,|w.im|<(k a).im :=
      (continuous_abs.comp continuous_im).continuousAt (Iio_mem_nhds (by simpa [hw₀] using ha'))
    obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.1
      (hlow.and (eventually_nhdsWithin_iff.1 hEqEv))
    exact grounded_local_bounds hw₀ hδ
      ((principal_target_smooth ha' u b).mono fun w hw=>(hball hw).1)
      (fun w hw=>(hball hw.1).2 hw.2)
      (fun w hw hi=>by
        have he : w=(w.re:ℂ) := Complex.ext rfl (by simpa using hi)
        rw [he];exact targetDiff_real u b ha' _)

end IGBlueprint.Lib.N25_6
