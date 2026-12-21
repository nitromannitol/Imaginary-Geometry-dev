import IGBlueprint.Lib.N3_2ZhanCrossTime
import IGBlueprint.Lib.N3_2ZhanVDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import IGBlueprint.Lib.N3_2ZhanSmooth

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace IGBlueprint.Lib.N3_2

/-- Zhan (4.27) in the real chart coordinates. It cancels the
apparent cross-ratio singularity against the other force gaps. -/
theorem intermediate_cross_identity {A B C O a₁ : ℝ}
    (hAB : A≠B) (hAC : A≠C) (hAO : A≠O) (hOB : O≠B) (hBC : B≠C) :
    let R := intermediateCross A B C O
    let p := a₁/(A-B)
    let q := a₁/(A-C)
    let v := a₁/(A-O)
    (R+1)/(R-1)*(p-q)=2*v-p-q := by
  dsimp only
  have he : intermediateCross A B C O-1 =
      ((A-O)*(B-C))/((A-C)*(O-B)) := by
    unfold intermediateCross
    field_simp [sub_ne_zero.mpr hAC,sub_ne_zero.mpr hOB]
    ring
  rw [he]
  unfold intermediateCross
  field_simp [sub_ne_zero.mpr hAB,sub_ne_zero.mpr hAC,sub_ne_zero.mpr hAO,
    sub_ne_zero.mpr hOB,sub_ne_zero.mpr hBC] <;> ring

/-- Actual space and frozen-noise time chain rule for the logarithm
of the Euler V factor on a protected positive cross-ratio box.
The displayed generator is the full Itô drift (4.31). -/
theorem intermediateV_log_jets {k ρ R₀ p q u v l : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hR : R₀∈Ioo (0:ℝ) 1)
    (hidentity : (R₀+1)/(R₀-1)*(p-q)=2*v-p-q)
    {X Y : ℝ→ℝ} {x t : ℝ} {J : Set ℝ}
    (hX0 : X x=R₀) (hY0 : Y t=R₀)
    (hX : HasDerivAt X (R₀*(p-q)) x)
    (hXd : HasDerivAt (deriv X) (R₀*((p-q)^2+u*(p-q)-(p^2-q^2))) x)
    (hY : HasDerivWithinAt Y (R₀*(l*(p-q)-3*u*(p-q)+2*(p^2-q^2)+2*v*(p-q))) J t)
    (hXdLocal : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ X z) :
    ∃ a b c : ℝ,
      HasDerivAt (fun z=>Real.log (intermediateV k ρ (X z))) a x ∧
      HasDerivAt (deriv (fun z=>Real.log (intermediateV k ρ (X z)))) b x ∧
      HasDerivWithinAt (fun s=>Real.log (intermediateV k ρ (Y s))) c J t ∧
      a=intermediateG k ρ R₀*(p-q)/k ∧
      c+k/2*(b+a^2)=intermediateG k ρ R₀*(p-q)/k*(l-(3-k/2)*(u-2*v))-
        ρ*(k-4-ρ)/(2*k)*(p-q)^2 := by
  let V := intermediateV k ρ
  let G := intermediateG k ρ R₀
  have hVpos : 0<V R₀ := intermediateV_pos hk hk4 hρ hR
  have hVs : ContDiffOn ℝ ∞ V (Ioo (0:ℝ) 1) := by
    have h := (intermediateU_smooth_positive hk hk4 hρ).1.mono
      (show Ioo (0:ℝ) 1⊆Ioo (-1:ℝ) 1 from fun z hz=>⟨by linarith [hz.1],hz.2⟩)
    exact (contDiffOn_id.rpow_const_of_ne (fun z hz=>hz.1.ne') (p:=ρ/k)).mul h
  have hVd (z : ℝ) (hz : z∈Ioo (0:ℝ) 1) : DifferentiableAt ℝ V z :=
    hVs.differentiableOn (by norm_num) |>.differentiableAt (isOpen_Ioo.mem_nhds hz)
  have hVdd : DifferentiableAt ℝ (deriv V) R₀ :=
    (hVs.deriv_of_isOpen isOpen_Ioo (m:=1) (by norm_num)).differentiableOn (by norm_num)
      |>.differentiableAt (isOpen_Ioo.mem_nhds hR)
  have hXa : HasDerivAt V (deriv V R₀) (X x) := hX0.symm ▸ (hVd R₀ hR).hasDerivAt
  have hXb : HasDerivAt (deriv V) (deriv (deriv V) R₀) (X x) :=
    hX0.symm ▸ hVdd.hasDerivAt
  have hYa : HasDerivAt V (deriv V R₀) (Y t) := hY0.symm ▸ (hVd R₀ hR).hasDerivAt
  let a := deriv V R₀ / V R₀ * (R₀*(p-q))
  let b := (deriv (deriv V) R₀ / V R₀-(deriv V R₀/V R₀)^2)*(R₀*(p-q))^2+
    deriv V R₀ / V R₀*(R₀*((p-q)^2+u*(p-q)-(p^2-q^2)))
  let c := deriv V R₀ / V R₀*(R₀*(l*(p-q)-3*u*(p-q)+2*(p^2-q^2)+2*v*(p-q)))
  have hfa := ((Real.hasDerivAt_log (by rw [hX0];exact hVpos.ne')).comp x
    (hXa.comp x hX))
  have hfc := ((Real.hasDerivAt_log (by rw [hY0];exact hVpos.ne')).comp_hasDerivWithinAt t
    (hYa.comp_hasDerivWithinAt t hY))
  have hEq : (fun z=>deriv V (X z)/V (X z)*deriv X z)=ᶠ[𝓝 x]
      deriv (fun z=>Real.log (V (X z))) := by
    have hXR : X x∈Ioo (0:ℝ) 1 := hX0.symm ▸ hR
    filter_upwards [hXdLocal,hX.continuousAt.eventually (isOpen_Ioo.mem_nhds hXR)] with z hdz hz
    exact (((Real.hasDerivAt_log (intermediateV_pos hk hk4 hρ hz).ne').comp z
      ((hVd (X z) hz).hasDerivAt.comp z hdz.hasDerivAt)).deriv).symm
  have hfb := (((hXb.comp x hX).div (hXa.comp x hX) (by rw [hX0];exact hVpos.ne')).mul hXd)
  refine ⟨a,b,c,?_,?_,?_,?_,?_⟩
  · simpa only [a,hX0,V] using hfa
  · apply (hfb.congr_of_eventuallyEq hEq).congr_deriv
    dsimp [b]
    rw [hX0,hX.deriv]
    field_simp [hVpos.ne']
    ring
  · simpa only [c,hY0,V] using hfc
  · obtain ⟨h₁,_⟩ := intermediateV_equations hk hk4 hρ hR
    dsimp [a,G,V]
    field_simp [hk.ne',hVpos.ne'] at h₁ ⊢
    linear_combination (p-q)*h₁
  · obtain ⟨h₁,h₂⟩ := intermediateV_equations hk hk4 hρ hR
    have h₁' : deriv V R₀/V R₀*R₀=G/k := by
      simpa only [V,G,mul_div_assoc,mul_comm] using h₁
    have h₂' : k/2*(deriv (deriv V) R₀/V R₀)*R₀^2=
        ((2-k/2)*(R₀+1)/(R₀-1)-k/2)*G/k-ρ*(k-4-ρ)/(2*k) := by
      simpa only [V,G,mul_div_assoc] using h₂
    have he : c+k/2*(b+a^2)=
        (deriv V R₀/V R₀*R₀)*(l*(p-q)+(k/2-3)*u*(p-q)+
          (2-k/2)*(p^2-q^2)+2*v*(p-q)+k/2*(p-q)^2)+
        (k/2*(deriv (deriv V) R₀/V R₀)*R₀^2)*(p-q)^2 := by
      dsimp [a,b,c]
      ring
    rw [he,h₁',h₂']
    change G/k*(l*(p-q)+(k/2-3)*u*(p-q)+(2-k/2)*(p^2-q^2)+2*v*(p-q)+k/2*(p-q)^2)+_ = _
    have hid : (R₀+1)/(R₀-1)*(p-q)^2=(2*v-p-q)*(p-q) := by
      rw [pow_two,←mul_assoc,hidentity]
    field_simp [hk.ne',sub_ne_zero.mpr hR.2.ne] at hid ⊢
    linear_combination G*(2-k/2)*hid

end IGBlueprint.Lib.N3_2
