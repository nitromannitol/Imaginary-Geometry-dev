import InteractingSLE.Foundations.Complex.Kernel
import SmallGammaGeodesics.CC.LocalPull
import MoT.S13KA

/-!
# 13.K, part B: charts of decreasing domains converge

`charts_converge`: if the domains decrease and the limit domain contains the interior of their intersection, the charts of S13KA and their inverses
converge locally uniformly (kernel theorem for the doubled domains).
-/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex Function
open QuantumZipper QuantumZipper.CA QuantumZipper.CA.Kernel
open scoped ComplexOrder

namespace MoT.S13K

theorem isPreconnected_slitNeg : IsPreconnected slitNeg := by
  rw [← image_slitDiskMap]
  exact (convex_ball _ _).isPreconnected.image _ differentiableOn_slitDiskMap.continuousOn

/-- The parts of a double. -/
theorem dbl_inter_H {S : Set ℂ} (hS : S ⊆ H) : dbl S ∩ H = S := by
  refine Subset.antisymm ?_ fun z hz => ⟨Or.inl (Or.inl hz), hS hz⟩
  rintro z ⟨(hz | ⟨w, hw, rfl⟩) | hz, h1⟩
  · exact hz
  · have h2 : 0 < w.im := hS hw
    have h3 : 0 < ((starRingEnd ℂ) w).im := h1
    rw [conj_im] at h3; linarith
  · exact absurd hz.1 (ne_of_gt h1)

theorem conj_mem_dbl {S : Set ℂ} {z : ℂ} (hz : z ∈ dbl S) : (starRingEnd ℂ) z ∈ dbl S := by
  rcases hz with (hz | ⟨w, hw, rfl⟩) | hz
  · exact Or.inl (Or.inr ⟨z, hz, rfl⟩)
  · rw [conj_conj]; exact Or.inl (Or.inl hw)
  · exact Or.inr ⟨by rw [conj_im, hz.1, neg_zero], by rw [conj_re]; exact hz.2⟩

theorem mem_dbl_real {S : Set ℂ} (hS : S ⊆ H) {z : ℂ} (hz : z ∈ dbl S) (h0 : z.im = 0) : z.re < 0 := by
  rcases hz with (hz | ⟨w, hw, rfl⟩) | hz
  · exact absurd h0 (ne_of_gt (hS hz))
  · rw [conj_im, neg_eq_zero] at h0; exact absurd h0 (ne_of_gt (hS hw))
  · exact hz.2

/-- **The charts of decreasing domains converge**, together with their inverses, locally uniformly, when the limit domain contains the interior of
the intersection. -/
theorem charts_converge {S : ℕ → Set ℂ} {S₀ : Set ℂ} {ψ : ℕ → ℂ → ℂ} {ψ₀ : ℂ → ℂ} (h : ∀ n, RayChart (S n) (ψ n)) (h₀ : RayChart S₀ ψ₀)
    (anti : Antitone S) (sub : ∀ n, S₀ ⊆ S n) (int : interior (⋂ n, S n) ⊆ S₀) {p : ℂ} (hp : ∀ n, ψ n (-1) = p) (hp₀ : ψ₀ (-1) = p) :
    TendstoLocallyUniformlyOn ψ ψ₀ atTop H ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ S₀ → TendstoUniformlyOn (fun n => invFunOn (ψ n) H) (invFunOn ψ₀ H) atTop K := by
  have conv : ∀ {S : Set ℂ} {ψ : ℂ → ℂ}, RayChart S ψ → ψ (-1) = p → IsOpen (dbl S) ∧ DifferentiableOn ℂ (invFunOn (schwarzReflect ψ) slitNeg) (dbl S) ∧
      BijOn (invFunOn (schwarzReflect ψ) slitNeg) (dbl S) slitNeg ∧ p ∈ dbl S ∧ invFunOn (schwarzReflect ψ) slitNeg p = -1 ∧
      0 < deriv (invFunOn (schwarzReflect ψ) slitNeg) p := by
    intro S ψ h hp
    have e : schwarzReflect ψ (-1) = p := by rw [refl_upper (by simp), hp]
    have hinv := h.bij_refl.invOn_invFunOn
    have hD : ∀ w ∈ slitNeg, HasDerivAt (invFunOn (schwarzReflect ψ) slitNeg) (deriv (schwarzReflect ψ) w)⁻¹ (schwarzReflect ψ w) := fun w hw =>
      Koebe.hasDerivAt_invFunOn_of_injOn isOpen_slitNeg h.diff_refl h.bij_refl.injOn hw
    refine ⟨?_, ?_, h.bij_refl.symm hinv.symm, e ▸ h.bij_refl.mapsTo neg_one_mem_slitNeg, e ▸ hinv.1 neg_one_mem_slitNeg, ?_⟩
    · rw [← h.bij_refl.image_eq]
      exact SmallGammaGeodesics.CC.isOpen_image_conf isOpen_slitNeg h.diff_refl h.bij_refl.injOn
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := h.bij_refl.surjOn hz
      exact (hD w hw).differentiableAt.differentiableWithinAt
    · have := (hD _ neg_one_mem_slitNeg).deriv
      rw [e] at this
      rw [this]
      simpa using inv_mul_pos_of_pos h.deriv_pos one_pos
  have hn := fun n => conv (h n) (hp n)
  have h0 := conv h₀ hp₀
  have antid : Antitone fun n => dbl (S n) := fun m n hmn => union_subset_union (union_subset_union (anti hmn) (image_mono (anti hmn))) subset_rfl
  have subd : ∀ n, dbl S₀ ⊆ dbl (S n) := fun n => union_subset_union (union_subset_union (sub n) (image_mono (sub n))) subset_rfl
  have intd : interior (⋂ n, dbl (S n)) = dbl S₀ := by
    refine Subset.antisymm (fun z hz => ?_) (interior_maximal (subset_iInter subd) h0.1)
    have hmem : ∀ z ∈ interior (⋂ n, dbl (S n)), 0 < z.im → z ∈ S₀ := fun z hz hi => by
      refine int (mem_interior.2 ⟨interior (⋂ n, dbl (S n)) ∩ H, fun w hw => mem_iInter.2 fun n => ?_, isOpen_interior.inter isOpen_H, hz, hi⟩)
      rw [← dbl_inter_H (h n).sub]
      exact ⟨mem_iInter.1 (interior_subset hw.1) n, hw.2⟩
    rcases lt_trichotomy z.im 0 with hi | hi | hi
    · have h1 : (starRingEnd ℂ) z ∈ interior (⋂ n, dbl (S n)) := by
        refine mem_interior.2 ⟨(starRingEnd ℂ) ⁻¹' interior (⋂ n, dbl (S n)), fun w hw => mem_iInter.2 fun n => ?_,
          isOpen_interior.preimage continuous_conj, by rw [mem_preimage, conj_conj]; exact hz⟩
        have := conj_mem_dbl (mem_iInter.1 (interior_subset hw) n)
        rwa [conj_conj] at this
      exact Or.inl (Or.inr ⟨_, hmem _ h1 (conj_mem_H hi), conj_conj z⟩)
    · exact Or.inr ⟨hi, mem_dbl_real (h 0).sub (mem_iInter.1 (interior_subset hz) 0) hi⟩
    · exact Or.inl (Or.inl (hmem z hz hi))
  have hconn : IsPreconnected (dbl S₀) := by
    rw [← h₀.bij_refl.image_eq]
    exact isPreconnected_slitNeg.image _ h₀.diff_refl.continuousOn
  have hker : KernelConvergesTo (fun n => dbl (S n)) (dbl S₀) p := by
    have h1 := InteractingSLE.kernelConvergesTo_connectedComponentIn_of_antitone (w₀ := p) antid (fun n => (hn n).1)
      (fun e => by
        have h1 : (1 : ℂ) ∈ dbl (S 0) := e ▸ mem_univ _
        have := mem_dbl_real (h 0).sub h1 (by simp)
        norm_num at this)
      (by rw [intd]; exact h0.2.2.2.1)
    rwa [intd, hconn.connectedComponentIn h0.2.2.2.1] at h1
  have key := kernel_theorem_slitNeg (fun n => (hn n).1) (fun n => (hn n).2.1) (fun n => (hn n).2.2.1) (fun n => (hn n).2.2.2.1)
    (fun n => (hn n).2.2.2.2.1) (fun n => (hn n).2.2.2.2.2) h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2 hker
  have back : ∀ {S : Set ℂ} {ψ : ℂ → ℂ}, RayChart S ψ → ψ (-1) = p → ∀ w ∈ slitNeg,
      invFunOn (invFunOn (schwarzReflect ψ) slitNeg) (dbl S) w = schwarzReflect ψ w := fun {S ψ} h hp w hw => by
    have hb := (conv h hp).2.2.1
    refine hb.injOn (hb.invOn_invFunOn.symm.1 hw |> fun _ => invFunOn_mem (hb.surjOn hw)) (h.bij_refl.mapsTo hw) ?_
    rw [invFunOn_eq (hb.surjOn hw), h.bij_refl.invOn_invFunOn.1 hw]
  have key1 : TendstoLocallyUniformlyOn (fun n => schwarzReflect (ψ n)) (schwarzReflect ψ₀) atTop slitNeg :=
    (key.congr fun n w hw => back (h n) (hp n) w hw).congr_right fun w hw => back h₀ hp₀ w hw
  refine ⟨((key1.mono H_subset_slitNeg).congr fun n w (hw : 0 < w.im) => refl_upper hw.le).congr_right fun w (hw : 0 < w.im) => refl_upper hw.le,
    fun K hK hKS => ?_⟩
  have key2 := tendstoUniformlyOn_of_invFunOn isOpen_slitNeg (fun n => (hn n).2.2.1) h0.2.2.1
    (fun z hz => ((h0.2.1 z hz).differentiableAt (h0.1.mem_nhds hz)).continuousAt)
    (fun n => (h n).diff_refl.congr fun w hw => back (h n) (hp n) w hw)
    (h₀.bij_refl.injOn.congr fun w hw => (back h₀ hp₀ w hw).symm) key hK (fun z hz => Or.inl (Or.inl (hKS hz)))
  have inv : ∀ {S : Set ℂ} {ψ : ℂ → ℂ}, RayChart S ψ → ∀ z ∈ S, invFunOn (schwarzReflect ψ) slitNeg z = invFunOn ψ H z := fun {S ψ} h z hz => by
    have h1 := h.bij.surjOn hz
    have h2 : invFunOn ψ H z ∈ H := invFunOn_mem h1
    have h3 : schwarzReflect ψ (invFunOn ψ H z) = z := by rw [refl_upper (le_of_lt h2), invFunOn_eq h1]
    conv_lhs => rw [← h3]
    exact h.bij_refl.invOn_invFunOn.1 (H_subset_slitNeg h2)
  exact (key2.congr (Eventually.of_forall fun n z hz => inv (h n) z (sub n (hKS hz)))).congr_right fun z hz => inv h₀ z (hKS hz)

end MoT.S13K
