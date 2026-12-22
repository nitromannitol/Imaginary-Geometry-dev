import IGBlueprint.Lib.N4_1ChainOde
import InteractingSLE.Spec.Supplement.Aux10FullLocal
import InteractingSLE.Spec.ZhanGT4.A1EightFinGap
import InteractingSLE.Spec.ZhanGT4.MTildeFrozen

/-!
# Loewner hulls of a driver as a chain

For the image chain (`N4_1Chain`): the boundary values of the mapping-out functions of the hulls of a driver, and the
instance `Duo.chain` of `Chain` for the hulls of a driver that stay in the core `C`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology Complex
open scoped ComplexConjugate
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.ConformalImage
open QuantumZipper (H Hbar fwdHull fwdMap IsForwardSol)

namespace IGBlueprint.Lib.N4_1Chain

variable {W : ℝ → ℝ}

theorem fwdHull_mono' {s t : ℝ} (hst : s ≤ t) : fwdHull W s ⊆ fwdHull W t :=
  (QuantumZipper.fwdHull_mono (W := W)).1 hst

theorem mapOut_fwdHull (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ H \ fwdHull W t) :
    mapOut (fwdHull W t) z = fwdMap W t z + W t :=
  (isMapOut_mapOut (isHPHull_fwdHull hW ht)).eqOn (isHPHull_fwdHull hW ht) (isMapOut_fwdMap hW hW0 ht) hz

theorem hcapSet_fwdHull (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    hcapSet (fwdHull W t) = 2 * t := by
  rw [hcapSet_eq (isHPHull_fwdHull hW ht)]; exact hcap_fwdHull hW hW0 ht

theorem alive (hW : Continuous W) (hW0 : W 0 = 0) {S x : ℝ} (hS : 0 ≤ S) (hx : IsFree (fwdHull W S) x)
    (hx0 : x ≠ 0) : ∃ v, IsForwardSol W (x : ℂ) S v := by
  obtain ⟨r, hr, hd⟩ := hx
  exact ZhanGT4.exists_isForwardSol_of_disjoint_ball hW hW0 hx0 hS hr hd

theorem isForwardSol_mono {x S t : ℝ} {v : ℝ → ℂ} (hv : IsForwardSol W (x : ℂ) S v) (ht : t ≤ S) :
    IsForwardSol W (x : ℂ) t v :=
  ⟨hv.1.mono (Icc_subset_Icc_right ht), fun s hs => hv.2 s ⟨hs.1, hs.2.trans ht⟩⟩

theorem bv_fwdHull (hW : Continuous W) (hW0 : W 0 = 0) {S x : ℝ} {v : ℝ → ℂ} (hv : IsForwardSol W (x : ℂ) S v)
    {t : ℝ} (ht : t ∈ Icc 0 S) : bv (fwdHull W t) x = (v t).re + W t ∧ fwdMap W t x + W t = (bv (fwdHull W t) x : ℂ) := by
  have h1 := (Theorem14.SB.Fm.bdryVal_fwdHull_of_alive hW hW0 ht.1 ⟨v, isForwardSol_mono hv ht.2⟩).2
  have h2 := InteractingSLE.fwdMap_eq_of_isForwardSol hW hv ht
  have h3 := ZhanGT4.fwdMap_real_im hW hv ht
  refine ⟨by rw [← h2]; exact h1, ?_⟩
  rw [show bv (fwdHull W t) x = _ from h1]
  exact Complex.ext (by simp) (by simp [h3])

theorem grow_fwdHull (hW : Continuous W) (hW0 : W 0 = 0) {S : ℝ} (hS : 0 ≤ S) :
    IsContinuouslyGrowing (fun t => fwdHull W t) W S where
  isHPHull t ht := isHPHull_fwdHull hW ht.1
  zero := QuantumZipper.RS.fwdHull_zero_eq_empty hW
  mono s _ t _ hst := fwdHull_mono' hst
  strict s hs t ht hst := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
    have heq : fwdHull W t = fwdHull W s := hne.antisymm (fwdHull_mono' hst.le)
    have h1 := hcapSet_fwdHull hW hW0 ht.1
    rw [heq, hcapSet_fwdHull hW hW0 hs.1] at h1
    linarith
  continuousOn := hW.continuousOn
  growth ε hε := by
    obtain ⟨δ, hδ, h⟩ := (ConformalImageFull.imageHyp_empty hW hW0 hS).exists_gmap_diff_subset hε
    refine ⟨δ, hδ, fun s hs t ht hst hd => ?_⟩
    have := h s hs t ht hst hd
    rintro _ ⟨z, hz, rfl⟩
    rw [mapOut_fwdHull hW hW0 hs.1 ⟨(isHPHull_fwdHull hW ht.1).1 hz.1, hz.2⟩]
    exact this ⟨z, hz, rfl⟩

variable {Ω C Ω' C' : Set ℂ} {p L R q p' L' R' q' : ℝ} {ψ φ : ℂ → ℂ} {S ρ M κ : ℝ}

theorem Side.free_L (h : Side Ω C p L R q) : IsFree C L := h.free_left le_rfl
theorem Side.free_R (h : Side Ω C p L R q) : IsFree C R := h.free_right le_rfl

/-- **The chain of a driver** whose hulls stay in the core. -/
theorem Duo.chain (h : Duo Ω C p L R q Ω' C' p' L' R' q' ψ φ) (hρ : 0 < ρ) (hM : 0 < M) (hκ : 0 < κ)
    (hf : ∀ K, IsHPHull K → K ⊆ C → IsHPHull (ψ '' K) → Refl (rf ψ K) (bv K L) (bv K R) ρ M ∧
      (∀ w ∈ Aux10.rect (bv K L) (bv K R) ρ, 0 < w.im → inv K w ∈ Ω) ∧
      rf ψ K (bv K L) = bv (ψ '' K) L' ∧ rf ψ K (bv K R) = bv (ψ '' K) R' ∧
      ∀ x ∈ Icc (bv K L) (bv K R), κ ≤ (deriv (rf ψ K) x).re)
    (hW : Continuous W) (hW0 : W 0 = 0) (hS : 0 ≤ S) (hsub : fwdHull W S ⊆ C)
    (himg : ∀ t ∈ Icc 0 S, IsHPHull (ψ '' fwdHull W t)) :
    Chain Ω C p L R q Ω' C' p' L' R' q' ψ φ (fun t => fwdHull W t) W S ρ M κ := by
  obtain ⟨u, hu⟩ := alive hW hW0 hS (h.A.free_L.mono hsub) h.A.L_neg.ne
  obtain ⟨v, hv⟩ := alive hW hW0 hS (h.A.free_R.mono hsub) h.A.R_pos.ne'
  refine ⟨h, hS, grow_fwdHull hW hW0 hS, fun t ht => (fwdHull_mono' ht.2).trans hsub, himg, fun t ht => ?_, ?_, ?_,
    hρ, hM, hκ, hf⟩
  · rw [(bv_fwdHull hW hW0 hu ht).1, (bv_fwdHull hW hW0 hv ht).1]
    have h1 := ZhanGT4.A1EightFin.re_forwardSol_lt_zero hW hu (by rw [hW0]; exact h.A.L_neg) ht
    have h2 := ZhanGT4.A1EightFin.re_forwardSol_pos hW hv (by rw [hW0]; exact h.A.R_pos) ht
    exact ⟨by linarith, by linarith⟩
  · exact ((Complex.continuous_re.comp_continuousOn hu.1).add hW.continuousOn).congr
      fun t ht => (bv_fwdHull hW hW0 hu ht).1
  · exact ((Complex.continuous_re.comp_continuousOn hv.1).add hW.continuousOn).congr
      fun t ht => (bv_fwdHull hW hW0 hv ht).1

end IGBlueprint.Lib.N4_1Chain
