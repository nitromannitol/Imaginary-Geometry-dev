import IGBlueprint.Lib.N62_4PoleGerm
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N62_4
open QuantumZipper.CA

/-- A normalized symmetric holomorphic germ has a smaller injective
disk and a symmetric normalized local inverse on a full neighborhood of
zero. -/
theorem exists_symmetric_local_inverse {F : ℂ → ℂ} {r : ℝ} (hr : 0<r)
    (hd : DifferentiableOn ℂ F (ball 0 r)) (h0 : F 0=0)
    (hpos : 0<deriv F 0) (hs : ∀ z∈ball (0:ℂ) r,F (conj z)=conj (F z)) :
    ∃ a>0,a<r ∧ ∃ b>0,∃ I : ℂ → ℂ,
      InjOn F (ball 0 a) ∧ DifferentiableOn ℂ I (ball 0 b) ∧
      MapsTo I (ball 0 b) (ball 0 a) ∧ I 0=0 ∧ 0<deriv I 0 ∧
      EqOn (F ∘ I) id (ball 0 b) ∧ (∀ z∈ball (0:ℂ) b,I (conj z)=conj (I z)) := by
  have h00 : (0:ℂ)∈ball 0 r := mem_ball_self hr
  have hA := hd.analyticAt (isOpen_ball.mem_nhds h00)
  have hne := ne_of_gt hpos
  let I := hA.hasStrictDerivAt.localInverse F (deriv F 0) 0 hne
  have hIa : AnalyticAt ℂ I 0 := h0 ▸ hA.analyticAt_localInverse hne
  have hI0 : I 0=0 := by
    have h := mem_of_mem_nhds (hA.hasStrictDerivAt.eventually_left_inverse hne)
    change I (F 0)=0 at h
    rwa [h0] at h
  have hleft : ∀ᶠ z in 𝓝 (0:ℂ),I (F z)=z := hA.hasStrictDerivAt.eventually_left_inverse hne
  obtain ⟨δ,hδ,hδL⟩ := Metric.eventually_nhds_iff.mp hleft
  let a := min δ r / 2
  have ha : 0<a := div_pos (lt_min hδ hr) (by norm_num)
  have har : a<r := by dsimp [a]; linarith [min_le_right δ r]
  have haδ : a≤δ := by dsimp [a]; linarith [min_le_left δ r]
  have hFi : InjOn F (ball 0 a) := by
    intro z hz w hw he
    have h1 := hδL (ball_subset_ball haδ hz)
    have h2 := hδL (ball_subset_ball haδ hw)
    exact h1.symm.trans ((congrArg I he).trans h2)
  have hright : ∀ᶠ z in 𝓝 (0:ℂ),F (I z)=z := h0 ▸ hA.hasStrictDerivAt.eventually_right_inverse hne
  have hnear : ∀ᶠ z in 𝓝 (0:ℂ),I z∈ball 0 a := by
    have h := hIa.continuousAt.tendsto
    rw [hI0] at h
    exact h.eventually (ball_mem_nhds _ ha)
  obtain ⟨b,hb,hbProps⟩ := Metric.eventually_nhds_iff.mp
    (hright.and (hnear.and (hIa.eventually_analyticAt.mono fun z hz=>hz.differentiableAt)))
  have hId : DifferentiableOn ℂ I (ball 0 b) := fun z hz=>(hbProps hz).2.2.differentiableWithinAt
  have hIm : MapsTo I (ball 0 b) (ball 0 a) := fun z hz=>(hbProps hz).2.1
  have hIr : EqOn (F ∘ I) id (ball 0 b) := fun z hz=>(hbProps hz).1
  have hD : deriv F 0 * deriv I 0=1 := by
    have h := hIr.deriv isOpen_ball (mem_ball_self hb)
    have hF : HasDerivAt F (deriv F 0) (I 0) := by rw [hI0]; exact hA.differentiableAt.hasDerivAt
    have hI := hIa.differentiableAt.hasDerivAt
    rw [(hF.comp 0 hI).deriv,deriv_id] at h
    exact h
  obtain ⟨d,hd0,hD0⟩ := Kernel.exists_ofReal_of_pos hpos
  have hIder : deriv I 0=(d:ℂ)⁻¹ := by
    rw [hD0] at hD
    rw [←one_div]
    exact (eq_div_iff (by exact_mod_cast hd0.ne')).mpr (by rwa [mul_comm] at hD)
  have hIp : 0<deriv I 0 := by
    rw [hIder,←ofReal_inv]
    exact Complex.pos_iff.mpr ⟨by simpa using inv_pos.mpr hd0,by simp⟩
  refine ⟨a,ha,har,b,hb,I,hFi,hId,hIm,hI0,hIp,hIr,?_⟩
  intro z hz
  have hbar : conj z∈ball (0:ℂ) b := by simpa using conj_mem_ball_ofReal (x:=0) (by simpa using hz)
  have hIbar : conj (I z)∈ball (0:ℂ) a := by
    rw [mem_ball_zero_iff,norm_conj]
    exact mem_ball_zero_iff.mp (hIm hz)
  apply hFi (hIm hbar) hIbar
  have h1 := hIr hbar
  change F (I (conj z))=conj z at h1
  rw [h1,hs _ (ball_subset_ball har.le (hIm hz))]
  exact congrArg conj (hIr hz).symm

end IGBlueprint.Lib.N62_4
