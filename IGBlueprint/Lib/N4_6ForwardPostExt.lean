import IGBlueprint.Lib.N4_6ForwardValue
import IGBlueprint.Lib.N4_6PhysicalConformal
import QuantumZipper.Proofs.Complex.BasicsReflection

/-! The original live forward bank permits reflection of the post-stop
physical-to-Loewner coordinate at each of its real points. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex Function
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6ForwardPostExt

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6ForwardValue
open IGBlueprint.Lib.N4_6PostForward IGBlueprint.Lib.N4_6BankAccess
open IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N2_8
open QuantumZipper (Hbar fwdHull)
open QuantumZipper.CA

/-- Continuity of the finite bank chart on any compact-cap portion of a
closed half-ball. -/
theorem continuousOn_bankCoord_of_closure {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {D : Set ℂ} (hD : MapsTo pt D (closure (onSphere C.inside))) :
    ContinuousOn (localCoord A.f) D := by
  intro z hz
  have hf : A.f (pt z) ≠ pole := fun he => hA.2.2.2.2.1 ⟨pt z,hD hz,he⟩
  have hc : ContinuousWithinAt (A.f ∘ pt) D z :=
    (hA.2.1 _ (hD hz)).comp (f := pt) OnePoint.continuous_coe.continuousWithinAt hD
  exact ContinuousAt.comp_continuousWithinAt (f := A.f ∘ pt) (g := value) (N4_5.continuousAt_value hf) hc

/-- At a genuine forward contact, the centered forward coordinate extends
holomorphically across a physical half-ball within the untouched bank. -/
theorem exists_forward_post_extension {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r)
    {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life) (hrec : NewRecord a s t)
    (hcontact : pt (a.η t) = A.f (realPt x)) {y r : ℝ} (hr : 0 < r)
    (hbase : ∀ p : ℝ, (p : ℂ) ∈ ball (y : ℂ) r → p ∈ forward C s x)
    (hcol : ball (y : ℂ) r ∩ QuantumZipper.H ⊆ points C.inside)
    (hlive : MapsTo (localCoord A.f) (ball (y : ℂ) r ∩ QuantumZipper.H)
      (QuantumZipper.H \ fwdHull a.toDrive.realDriver t)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (y : ℂ) r) ∧
      EqOn G (postForward A a t) (ball (y : ℂ) r ∩ Hbar) ∧
      ∀ z ∈ ball (y : ℂ) r, z.im = 0 → (G z).im = 0 := by
  let W := a.toDrive.realDriver
  have hW' : Continuous W := hW.comp continuous_real_toNNReal
  obtain ⟨p,-,hp⟩ := exists_forward_value hC hA hx hg hW h0 ht0 ht hrec hcontact
  obtain ⟨q,-,hq⟩ := exists_bank_access_live hC hA hx hg hW h0 ht0 ht hrec hcontact
  let D := ball (y : ℂ) r ∩ Hbar
  let D₀ := ball (y : ℂ) r ∩ QuantumZipper.H
  have hD₀ : IsOpen D₀ := isOpen_ball.inter QuantumZipper.isOpen_H
  have hK : MapsTo pt D (closure (onSphere C.inside)) := by
    intro z hz
    have hzim : 0 ≤ z.im := hz.2
    rcases hzim.eq_or_lt with he | he
    · have heq : z = (z.re : ℂ) := Complex.ext rfl (by simp [he.symm])
      have hz' : (z.re : ℂ) ∈ ball (y : ℂ) r := heq ▸ hz.1
      rw [heq]
      exact realPt_mem_closure hC (Ioo_subset_Icc_self (hbase z.re hz').1)
    · exact subset_closure ⟨z,hcol ⟨hz.1,he⟩,rfl⟩
  have hc₀ := continuousOn_bankCoord_of_closure hA hK
  have hF := postForward_conformal hA hW h0 hcol hlive
  have hc : ContinuousOn (postForward A a t) D := by
    intro z hz
    have hzim : 0 ≤ z.im := hz.2
    rcases hzim.eq_or_lt with he | he
    · have heq : z = (z.re : ℂ) := Complex.ext rfl (by simp [he.symm])
      have hz' : (z.re : ℂ) ∈ ball (y : ℂ) r := heq ▸ hz.1
      have hzlive := (hq z.re (hbase z.re hz')).2.2.2
      obtain ⟨u,hu⟩ := hzlive
      have hu' : QuantumZipper.IsForwardSol W (localCoord A.f z) t u := by rwa [heq]
      exact (RealContact.Term.continuousAt_fwdMap_of_alive hW' t.coe_nonneg hu').comp_continuousWithinAt (hc₀ z hz)
    · exact ((hF.1.differentiableAt (hD₀.mem_nhds ⟨hz.1,he⟩)).continuousAt).continuousWithinAt
  have hreal (z : ℂ) (hz : z ∈ ball (y : ℂ) r) (hzr : z.im = 0) : (postForward A a t z).im = 0 := by
    have heq : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzr])
    have h := (hp z.re (hbase z.re (heq ▸ hz))).2.1
    rw [heq,h]
    simp
  obtain ⟨G,hG,hGe,-⟩ := exists_reflection_extension (hF.1.mono (by intro z hz; exact ⟨hz.2,hz.1⟩))
    (hc.mono (by intro z hz; exact ⟨hz.2,hz.1⟩)) hreal
  refine ⟨G,hG,fun z hz => hGe ⟨hz.2,hz.1⟩,?_⟩
  intro z hz hzr
  rw [hGe ⟨show z ∈ Hbar from le_of_eq hzr.symm,hz⟩]
  exact hreal z hz hzr

end IGBlueprint.Lib.N4_6ForwardPostExt
