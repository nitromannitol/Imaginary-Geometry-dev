import IGBlueprint.Lib.N62_4ImReflection
import IGBlueprint.Lib.N4_6PhysicalClosed
import QuantumZipper.Proofs.Complex.BasicsReflection

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H Hbar)
open QuantumZipper.CA N4_6LaunchGeometry N4_6PhysicalClosed

/-- The locally reflected continuation of a holomorphic upper-side
transition on a symmetric open window. -/
theorem exists_window_reflection {U : Set ℂ} (ho : IsOpen U) (hs : MapsTo conj U U)
    {P : ℂ → ℂ} (hd : DifferentiableOn ℂ P (U∩H))
    (hlim : ∀ y : ℝ,(y:ℂ)∈U → Tendsto (fun z=>(P z).im) (𝓝[H] (y:ℂ)) (𝓝 0)) :
    ∃ G : ℂ → ℂ,DifferentiableOn ℂ G U ∧ EqOn G P (U∩H) ∧
      (∀ z∈U,z.im=0 → (G z).im=0) ∧ ∀ z∈U,G (conj z)=conj (G z) := by
  let G := schwarzReflect (closedValue P)
  have hUpper (z : ℂ) (hz : z∈H) : G z=P z := by
    have hp : 0<z.im := hz
    change (if 0≤z.im then closedValue P z else conj (closedValue P (conj z)))=P z
    rw [if_pos hp.le,closedValue,if_pos (show z∈QuantumZipper.H from hz)]
  have hLower (z : ℂ) (hz : z.im<0) : G z=conj (P (conj z)) := by
    have hcz : conj z∈H := by change 0<(conj z).im; simpa using neg_pos.mpr hz
    change (if 0≤z.im then closedValue P z else conj (closedValue P (conj z)))=conj (P (conj z))
    rw [if_neg (not_le.mpr hz),closedValue,if_pos (show conj z∈QuantumZipper.H from hcz)]
  have hloc (y : ℝ) (hy : (y:ℂ)∈U) : ∃ r>0,ball (y:ℂ) r⊆U ∧
      ∃ R : ℂ → ℂ,DifferentiableOn ℂ R (ball (y:ℂ) r) ∧
        EqOn G R (ball (y:ℂ) r) ∧ (R y).im=0 := by
    obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp ho y hy
    obtain ⟨F,hF,hFe,hFr⟩ := reflection_of_im_limit hr (hd.mono (inter_subset_inter_left _ hrU))
      (fun x hx=>hlim x (hrU hx))
    obtain ⟨R,hR,hRe,hRs⟩ := exists_reflection_extension (hF.mono inter_subset_right)
      (hF.continuousOn.mono inter_subset_right) hFr
    have hRP : EqOn R P (ball (y:ℂ) r∩H) :=
      fun z hz=>(hRe ⟨(show 0<z.im from hz.2).le,hz.1⟩).trans (hFe hz)
    have hRC : EqOn (closedValue P) R (ball (y:ℂ) r∩Hbar) := fun z hz=>
      closedValue_eq_half_extension (hR.continuousOn.mono inter_subset_left) hRP hz
    refine ⟨r,hr,hrU,R,hR,?_,?_⟩
    · intro z hz
      by_cases h : 0≤z.im
      · change (if 0≤z.im then closedValue P z else conj (closedValue P (conj z)))=R z
        rw [if_pos h]
        exact hRC ⟨hz,h⟩
      · have hcz : conj z∈ball (y:ℂ) r∩Hbar :=
          ⟨conj_mem_ball_ofReal hz,by change 0≤(conj z).im; simpa using le_of_lt (not_le.mp h)⟩
        change (if 0≤z.im then closedValue P z else conj (closedValue P (conj z)))=R z
        rw [if_neg h,hRC hcz,hRs z hz,conj_conj]
    · rw [hRe ⟨by simp [Hbar],mem_ball_self hr⟩]
      exact hFr y (mem_ball_self hr) (by simp)
  have hGd : DifferentiableOn ℂ G U := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases lt_trichotomy z.im 0 with hneg|hzero|hpos
    · have hcz : conj z∈U∩H := ⟨hs hz,by change 0<(conj z).im; simpa using neg_pos.mpr hneg⟩
      have h := (hd.differentiableAt ((ho.inter QuantumZipper.isOpen_H).mem_nhds hcz)).conj_conj
      rw [conj_conj] at h
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hneg] with w hw
      exact hLower w hw
    · have he : z=(z.re:ℂ) := Complex.ext rfl (by simp [hzero])
      obtain ⟨r,hr,-,R,hR,hEq,-⟩ := hloc z.re (he ▸ hz)
      have hzB : z∈ball (z.re:ℂ) r := he.symm ▸ mem_ball_self hr
      exact (hR.differentiableAt (isOpen_ball.mem_nhds hzB)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hzB) fun u hu=>hEq hu)
    · refine (hd.differentiableAt ((ho.inter QuantumZipper.isOpen_H).mem_nhds ⟨hz,hpos⟩)).congr_of_eventuallyEq ?_
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hpos] with w hw
      exact hUpper w hw
  have hreal (z : ℂ) (hz : z∈U) (hzi : z.im=0) : (G z).im=0 := by
    have he : z=(z.re:ℂ) := Complex.ext rfl (by simp [hzi])
    obtain ⟨r,hr,-,R,-,hEq,hR⟩ := hloc z.re (he ▸ hz)
    rw [he,hEq (mem_ball_self hr)]
    exact hR
  refine ⟨G,hGd,fun z hz=>hUpper z hz.2,hreal,?_⟩
  intro z hz
  rcases lt_trichotomy z.im 0 with hn|he|hp
  · have hc : conj z∈H := by change 0<(conj z).im; simpa using neg_pos.mpr hn
    rw [hUpper _ hc,hLower _ hn,conj_conj]
  · rw [conj_eq_iff_im.mpr he]
    exact (conj_eq_iff_im.mpr (hreal z hz he)).symm
  · have hcn : (conj z).im<0 := by rw [conj_im]; exact neg_lt_zero.mpr hp
    rw [hLower _ hcn,conj_conj,hUpper _ hp]

end IGBlueprint.Lib.N62_4
