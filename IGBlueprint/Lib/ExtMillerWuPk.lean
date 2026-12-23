import IGBlueprint.Lib.ExtMillerWuTr
import InteractingSLE.Spec.Sec5.Aux61TwoSReflect

/-!
# Miller–Wu, intersection dimension: the chart of a pocket against the inverse map

`Pk η F D`: `F` is the chart of the component `D` of the complement of the trace. Near a real point whose half disc
is mapped into `D`, the inverse map is `F` after a map which reflects (`Pk.chart`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE InteractingSLE.Sec5.Aux61TwoS
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- The chart of a component of the complement of a trace. -/
structure Pk (η : ℝ → ℂ) (F : ℂ → ℂ) (D : Set ℂ) : Prop where
  cont : ContinuousOn F Hbar
  inj : InjOn F Hbar
  diff : DifferentiableOn ℂ F QuantumZipper.H
  img : F '' QuantumZipper.H = D
  comp : ∃ z₀ ∈ QuantumZipper.H \ η '' Ici 0, D = connectedComponentIn (QuantumZipper.H \ η '' Ici 0) z₀
  ret : ∀ q ∈ Hbar, F q ∈ QuantumZipper.H → Tendsto (Function.invFunOn F QuantumZipper.H) (𝓝[D] F q) (𝓝 q)
  surj : ∀ z ∈ closure D ∩ QuantumZipper.H, ∃ q ∈ Hbar, F q = z

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {F : ℂ → ℂ} {D : Set ℂ} {τ : ℝ}

theorem H_sub_Hbar : QuantumZipper.H ⊆ Hbar := fun _ hz => (show (0 : ℝ) < _ from hz).le

namespace Pk

variable (K : Pk η F D)
include K

theorem sub : D ⊆ QuantumZipper.H \ η '' Ici 0 := by
  obtain ⟨z₀, -, h⟩ := K.comp; rw [h]; exact connectedComponentIn_subset _ _

theorem inv_mem {z : ℂ} (hz : z ∈ D) : Function.invFunOn F QuantumZipper.H z ∈ QuantumZipper.H :=
  Function.invFunOn_mem (by rw [← K.img] at hz; exact hz)

theorem F_inv {z : ℂ} (hz : z ∈ D) : F (Function.invFunOn F QuantumZipper.H z) = z :=
  Function.invFunOn_eq (by rw [← K.img] at hz; exact hz)

theorem inv_F {z : ℂ} (hz : z ∈ QuantumZipper.H) : Function.invFunOn F QuantumZipper.H (F z) = z :=
  (K.inj.mono H_sub_Hbar).leftInvOn_invFunOn hz

theorem isOpen : IsOpen D := by
  rw [← K.img]
  exact QuantumZipper.CA.isOpen_image_of_injOn' QuantumZipper.isOpen_H K.diff (K.inj.mono H_sub_Hbar)

theorem diff_inv : DifferentiableOn ℂ (Function.invFunOn F QuantumZipper.H) D := by
  have := SmallGammaGeodesics.CC.differentiableOn_leftInv QuantumZipper.isOpen_H K.diff (K.inj.mono H_sub_Hbar)
    fun z hz => K.inv_F hz
  have e : F '' QuantumZipper.H = D := K.img
  exact e ▸ this

/-- A connected set off the trace which meets the component is in it. -/
theorem sub_of_meet {A : Set ℂ} (hA : IsPreconnected A) (hs : A ⊆ QuantumZipper.H \ η '' Ici 0) {z : ℂ} (hz : z ∈ A) (hzD : z ∈ D) :
    A ⊆ D := by
  obtain ⟨z₀, -, h⟩ := K.comp
  rw [h] at hzD ⊢
  rw [connectedComponentIn_eq hzD]
  exact hA.subset_connectedComponentIn hz hs

/-- **The chart at a side of the trace.** -/
theorem chart (S : Smp W η) (hτ : 0 ≤ τ) {x δ : ℝ} (hδ : 0 < δ)
    (hD : ∀ z ∈ QuantumZipper.H ∩ ball (x : ℂ) δ, fwdMapInv W τ z ∈ D)
    (hF : ∀ x' : ℝ, (x' : ℂ) ∈ ball (x : ℂ) δ → 0 < (Fb W τ x').im) :
    ∃ G, IsPosReflect (fun z => Function.invFunOn F QuantumZipper.H (fwdMapInv W τ z)) G x δ ∧
      ∀ x' : ℝ, (x' : ℂ) ∈ ball (x : ℂ) δ → F (G x') = Fb W τ x' := by
  have hq : ∀ x' : ℝ, (x' : ℂ) ∈ ball (x : ℂ) δ → ∃ q : ℂ, q.im = 0 ∧ F q = Fb W τ x' ∧
      Tendsto (fun z => Function.invFunOn F QuantumZipper.H (fwdMapInv W τ z)) (𝓝[QuantumZipper.H] (x' : ℂ)) (𝓝 q) := by
    intro x' hx'
    have hne := FiniteEndpoint.neBot_nhdsWithin_H (z := (x' : ℂ)) (by simp)
    have hlim : Tendsto (fwdMapInv W τ) (𝓝[QuantumZipper.H] (x' : ℂ)) (𝓝[D] (Fb W τ x')) := by
      refine tendsto_nhdsWithin_iff.2 ⟨S.Fb_tendsto hτ (of_mem_Hbar x'), ?_⟩
      filter_upwards [inter_mem_nhdsWithin QuantumZipper.H (isOpen_ball.mem_nhds hx')] with z hz using hD z hz
    have hcl : Fb W τ x' ∈ closure D := mem_closure_iff_nhdsWithin_neBot.2 (@Tendsto.neBot _ _ _ _ _ hlim hne)
    obtain ⟨q, hq, he⟩ := K.surj _ ⟨hcl, hF x' hx'⟩
    refine ⟨q, ?_, he, (K.ret q hq (by rw [he]; exact hF x' hx')).comp (by rw [he]; exact hlim)⟩
    by_contra hqi
    have hqH : q ∈ QuantumZipper.H := lt_of_le_of_ne hq (Ne.symm hqi)
    have h1 : Fb W τ x' ∈ D := by rw [← he, ← K.img]; exact mem_image_of_mem F hqH
    rcases Theorem14.WalkNorm.extendFrom_real_cases S.tr S.c S.z hτ x' with h | ⟨s, hs, h⟩
    · exact (hF x' hx').ne' h
    · exact (K.sub h1).2 ⟨s, hs.1, h⟩
  have hinv := QuantumZipper.RS.differentiableOn_fwdMapInv S.c S.z hτ
  obtain ⟨G, hG⟩ := exists_isPosReflect (Ξ := fun z => Function.invFunOn F QuantumZipper.H (fwdMapInv W τ z)) hδ
    (K.diff_inv.comp (hinv.mono inter_subset_left) hD) (fun z hz => K.inv_mem (hD z hz))
    (fun z hz w hw h => by
      have h1 := congrArg F h
      simp only at h1
      rw [K.F_inv (hD z hz), K.F_inv (hD w hw)] at h1
      exact QuantumZipper.RS.injOn_fwdMapInv_H S.c S.z hτ hz.1 hw.1 h1)
    fun x' hx' => by
      obtain ⟨q, h1, -, h2⟩ := hq x' hx'
      have := (Complex.continuous_im.tendsto q).comp h2
      rwa [h1] at this
  refine ⟨G, hG, fun x' hx' => ?_⟩
  obtain ⟨q, -, h1, h2⟩ := hq x' hx'
  have hne := FiniteEndpoint.neBot_nhdsWithin_H (z := (x' : ℂ)) (by simp)
  rw [← h1, tendsto_nhds_unique (hG.tendsto hx') h2]

end Pk

end IGBlueprint.Lib.ExtMillerWu
