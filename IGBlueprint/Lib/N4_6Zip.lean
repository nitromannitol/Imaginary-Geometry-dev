import IGBlueprint.Lib.N4_6PrefixGeom
import IGBlueprint.Lib.N4_6LiftFactor
import IGBlueprint.Lib.N6_3Inv
import IGBlueprint.Lib.N1_1Access
import InteractingSLE.Foundations.Loewner.YuanCorollary13Finite

/-! Continuous unzipping charts at every strictly pre-lifetime time. The finite
trace can be continued by a vertical slit after an intermediate alive horizon,
so the standard global chart fibre results apply at the original time. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6Zip

open IGBlueprint InteractingSLE
open QuantumZipper (fwdMapInv Hbar)
open InteractingSLE.YuanCorollary13
open IGBlueprint.Lib.N1_1 (mem_cl_cases)

/-- A generated stage agrees with a global generating trace and driver on any
strictly pre-lifetime interval, after extension by a vertical slit. -/
theorem exists_global_prefix {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) :
    ∃ (r : ℝ) (V : ℝ → ℝ) (γ : ℝ → ℂ), (t : ℝ) < r ∧ Continuous V ∧ V 0 = 0 ∧
      IsLoewnerTrace V γ ∧ EqOn V a.toDrive.realDriver (Icc 0 r) ∧
        EqOn γ (fun s => a.η s.toNNReal) (Icc 0 r) := by
  obtain ⟨T,hT,hTL⟩ := exists_real_btwn_of_lt ht
  let r := ((t : ℝ)+T)/2
  have hr : (t : ℝ) < r := by dsimp [r]; linarith
  have hrT : r < T := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := t.coe_nonneg.trans hr.le
  have hTc : Continuous (frozenDrive a.W T) := continuous_frozenDrive_of_lt hW.continuousOn hTL
  have hT0 : frozenDrive a.W T 0 = 0 := by rw [frozenDrive_zero (t.coe_nonneg.trans hT.le),hW0]
  let V := extDrive (frozenDrive a.W T) r
  let γ := extTrace (frozenDrive a.W T) (fun s => a.η s.toNNReal) r
  refine ⟨r,V,γ,hr,continuous_extDrive hTc,extDrive_zero hT0 hr0,
    (hg.1.isLoewnerTraceLT hTL).isLoewnerTrace_ext hTc hT0 hr0 hrT,?_,?_⟩
  · intro s hs
    rw [show V s = _ from extDrive_eq hs.2,frozenDrive_eq ⟨hs.1,hs.2.trans hrT.le⟩]
    rfl
  · intro s hs
    exact extTrace_eq hs.2

/-- The selected zipping chart agrees on the closed half-plane with the explicit
boundary extension from a global trace continuing the original prefix. -/
theorem zipChart_of_global {a : Stage} {t : ℝ≥0} (ht : 0 < t)
    {V : ℝ → ℝ} {γ : ℝ → ℂ} (hγ : IsLoewnerTrace V γ) (hV : Continuous V) (hV0 : V 0 = 0)
    {r : ℝ} (htr : (t : ℝ) < r) (he : EqOn V a.toDrive.realDriver (Icc 0 r)) :
    ContinuousOn (a.zipChart t) (closure half) ∧
      EqOn (a.zipChart t) (N6_3Inv.uzChart V t) (closure half) := by
  have hinv : fwdMapInv V t = a.unzip t := fwdMapInv_eq_of_eqOn t.coe_nonneg htr he
  have hex : ∃ f : SphereMap, ContinuousOn f (closure half) ∧
      ∀ z ∈ H, f (pt z) = pt (a.unzip t z) :=
    ⟨N6_3Inv.uzChart V t,(N6_3Inv.continuous_uzChart hγ hV hV0 ht).continuousOn,
      fun z hz => by rw [N6_3Inv.uzChart_pt hV hV0 t.coe_nonneg hz,hinv]⟩
  have hh := Classical.epsilon_spec hex
  exact ⟨hh.1,N6_3Inv.eqOn_uzChart hγ hV hV0 ht hh.1 (fun z hz => (hh.2 z hz).trans (congrArg pt (congrFun hinv z)).symm)⟩

/-- On the closed half-plane the explicit chart uses the ordinary boundary extension. -/
theorem uzChart_coe_of_mem {V : ℝ → ℝ} {t : ℝ} {z : ℂ} (hz : z ∈ Hbar) :
    N6_3Inv.uzChart V t (pt z) = pt (extendFrom QuantumZipper.H (fwdMapInv V t) z) := by
  change pt (extendFrom QuantumZipper.H (fwdMapInv V t) (N6_3Inv.foldI z)) = _
  rw [show N6_3Inv.foldI z = z from Complex.ext rfl (abs_of_nonneg hz)]

/-- The fibres of the zipping chart on the closed half-plane are totally disconnected. -/
theorem zipChart_fibres {a : Stage} {t : ℝ≥0} (ht : 0 < t)
    {V : ℝ → ℝ} {γ : ℝ → ℂ} (hγ : IsLoewnerTrace V γ) (hV : Continuous V) (hV0 : V 0 = 0)
    {r : ℝ} (htr : (t : ℝ) < r) (he : EqOn V a.toDrive.realDriver (Icc 0 r))
    (y : Sph) : IsTotallyDisconnected (closure half ∩ a.zipChart t ⁻¹' {y}) := by
  have hZ := (zipChart_of_global ht hγ hV hV0 htr he).2
  obtain ⟨hFd,hFc,hFi,hFR⟩ := hγ.fiber_hyps hV hV0 t.coe_nonneg
  let F := extendFrom QuantumZipper.H (fwdMapInv V t)
  intro C hC hpre
  have hZC (p : Sph) (hp : p ∈ C) : N6_3Inv.uzChart V t p = y :=
    (hZ (hC hp).1).symm.trans (hC hp).2
  have hne (p : Sph) (hp : p ∈ C) (hy : y ≠ pole) : p ≠ pole := by
    intro h
    subst p
    exact hy (hZC pole hp).symm
  by_cases hy : y = pole
  · intro x hx x' hx'
    have h (p : Sph) (hp : p ∈ C) : p = pole := by
      rcases mem_cl_cases (hC hp).1 with h | ⟨z,hz,rfl⟩
      · exact h
      · have hh := hZC _ hp
        rw [uzChart_coe_of_mem hz,hy] at hh
        exact False.elim (OnePoint.coe_ne_infty _ hh)
    rw [h x hx,h x' hx']
  · have hval (p : Sph) (hp : p ∈ C) : value p ∈ Hbar ∧ F (value p) = value y := by
      rcases mem_cl_cases (hC hp).1 with h | ⟨z,hz,rfl⟩
      · exact False.elim (hne p hp hy h)
      · have hh := hZC _ hp
        rw [uzChart_coe_of_mem hz] at hh
        exact ⟨hz,congrArg value hh⟩
    have hpre' : IsPreconnected (value '' C) := hpre.image _ fun p hp =>
      (N4_5.continuousAt_value (hne p hp hy)).continuousWithinAt
    have hsub : value '' C ⊆ Hbar := by
      rintro _ ⟨p,hp,rfl⟩
      exact (hval p hp).1
    have hFv : ∀ z ∈ value '' C, F z = value y := by
      rintro _ ⟨p,hp,rfl⟩
      exact (hval p hp).2
    have hs := subsingleton_of_isPreconnected_of_forall_eq hFd hFc hFi hFR hpre' hsub hFv
    intro x hx x' hx'
    have heq := hs ⟨x,hx,rfl⟩ ⟨x',hx',rfl⟩
    rw [← N4_5.pt_value' (hne x hx hy),← N4_5.pt_value' (hne x' hx' hy),heq]

/-- Interior points have exactly one preimage among all points in the closed half-plane. -/
theorem zipChart_unique_interior {a : Stage} {t : ℝ≥0} (ht : 0 < t)
    {V : ℝ → ℝ} {γ : ℝ → ℂ} (hγ : IsLoewnerTrace V γ) (hV : Continuous V) (hV0 : V 0 = 0)
    {r : ℝ} (htr : (t : ℝ) < r) (he : EqOn V a.toDrive.realDriver (Icc 0 r))
    {p : Sph} (hp : p ∈ half) {x : Sph} (hx : x ∈ closure half)
    (hxz : a.zipChart t x = a.zipChart t p) : x = p := by
  have hZ := (zipChart_of_global ht hγ hV hV0 htr he).2
  obtain ⟨-, -,hFi,hFR⟩ := hγ.fiber_hyps hV hV0 t.coe_nonneg
  obtain ⟨z,hz,rfl⟩ := hp
  rw [hZ hx,hZ (subset_closure (show pt z ∈ half from ⟨z,hz,rfl⟩)),uzChart_coe_of_mem (InteractingSLE.H_subset_Hbar hz)] at hxz
  rcases mem_cl_cases hx with h | ⟨w,hw,rfl⟩
  · rw [h] at hxz
    exact False.elim (OnePoint.infty_ne_coe _ hxz)
  · rw [uzChart_coe_of_mem hw] at hxz
    have hF := OnePoint.coe_injective hxz
    have hwH : w ∈ QuantumZipper.H := by
      by_contra hn
      exact hFR w (le_antisymm (not_lt.1 hn) hw) ⟨z,hz,hF.symm⟩
    exact congrArg pt (hFi hwH hz hF)

end IGBlueprint.Lib.N4_6Zip
