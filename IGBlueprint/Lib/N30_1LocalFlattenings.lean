import IGBlueprint.Lib.N30_1CommonBanks
import IGBlueprint.Lib.N30_1SideTests
import IGBlueprint.Lib.N30_1DiskExceptions

/-! The real axis of any actual recorded simple bank locally agrees
with its full simple record. Consequently one-sidedness can be
tested in any one flattening of that local bank. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1LocalFlattenings

/-- A straightened genuine subarc of a simple record identifies the
whole record with the real axis on a sufficiently small neighborhood
of the open-bank center. -/
theorem exists_local_real_bank {c : Curve} (hc : c.Simple)
    (hfin : c.trace ⊆ pt '' (univ : Set ℂ))
    (E : ℂ ≃ₜ ℂ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (hbank : E '' (Complex.ofReal '' Ioo (-1) 1) = pt ⁻¹' (c.part s t).openTrace) :
    ∃ N : Set ℂ, IsOpen N ∧ E 0 ∈ N ∧
      ∀ z ∈ N, z ∈ c.finiteTrace ↔ (E.symm z).im = 0 := by
  let w := value ∘ c.run
  obtain ⟨-,hwc,hwi,-,hwTrace,hrecord⟩ := N30_1DiskExceptions.planar_record_data hc hfin
  have hB : E '' (Complex.ofReal '' Ioo (-1) 1) = w '' Ioo s t := by
    rw [hbank,(hrecord s t hs hst ht).2,N30_1BankShrink.arcInt_sub hst]
  have hp : E 0 ∈ w '' Ioo s t := hB ▸
    mem_image_of_mem E (mem_image_of_mem Complex.ofReal (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1))
  obtain ⟨N,hNo,hpN,hN⟩ := N30_1CommonBanks.exists_local_subarc hwc hwi hs hst ht hp
  have hps : E 0 ≠ w s := by
    rintro he
    obtain ⟨u,hu,he'⟩ := hp
    exact hu.1.ne ((hwi (Icc_subset_Icc hs ht (Ioo_subset_Icc_self hu)) ⟨hs,hst.le.trans ht⟩
      (he'.trans he)).symm)
  have hpt : E 0 ≠ w t := by
    rintro he
    obtain ⟨u,hu,he'⟩ := hp
    exact hu.2.ne (hwi (Icc_subset_Icc hs ht (Ioo_subset_Icc_self hu)) ⟨hs.trans hst.le,ht⟩
      (he'.trans he))
  let M := (N \ {w s,w t}) ∩ E '' D
  have hM : IsOpen M := (hNo.sdiff ((finite_insert.mpr (finite_singleton _)).isClosed)).inter
    (E.isOpenMap _ isOpen_ball)
  have hpM : E 0 ∈ M := ⟨⟨hpN,fun h => h.elim hps hpt⟩,mem_image_of_mem E (mem_ball_self one_pos)⟩
  refine ⟨M,hM,hpM,fun z hz => ?_⟩
  have hzD : E.symm z ∈ D := by
    obtain ⟨u,hu,rfl⟩ := hz.2
    rwa [E.symm_apply_apply]
  constructor
  · intro hzC
    obtain ⟨u,hu,he⟩ := (hN z hz.1.1).1 (hwTrace.symm ▸ hzC)
    have hu' : u ∈ Ioo s t := by
      refine ⟨lt_of_le_of_ne hu.1 (fun he' => hz.1.2 (Or.inl (he.symm.trans (congrArg w he'.symm)))),
        lt_of_le_of_ne hu.2 (fun he' => hz.1.2 (Or.inr (he.symm.trans (congrArg w he'))))⟩
    obtain ⟨q,⟨r,hr,rfl⟩,heq⟩ := hB.symm ▸ (show z ∈ w '' Ioo s t from ⟨u,hu',he⟩)
    rw [← heq,E.symm_apply_apply,Complex.ofReal_im]
  · intro hzR
    have hzE : E.symm z = ((E.symm z).re : ℂ) := Complex.ext rfl (by simp [hzR])
    have hqr : (E.symm z).re ∈ Ioo (-1 : ℝ) 1 := by
      have hh := mem_ball_zero_iff.1 hzD
      rw [hzE,Complex.norm_real,Real.norm_eq_abs,abs_lt] at hh
      exact hh
    have hzB : z ∈ E '' (Complex.ofReal '' Ioo (-1) 1) :=
      ⟨E.symm z,⟨(E.symm z).re,hqr,hzE.symm⟩,E.apply_symm_apply z⟩
    exact (hwTrace ▸ (hN z hz.1.1).2 (image_mono Ioo_subset_Icc_self (hB ▸ hzB)))

/-- Two ambient flattenings of the same local bank preserve the weak
one-sided property of a physical traversal, up to changing the sign. -/
theorem eventually_weak_side_of_same_bank {K : Set ℂ} {p : ℂ}
    (E F : ℂ ≃ₜ ℂ) (hE0 : E 0 = p) (hF0 : F 0 = p)
    {N M : Set ℂ} (hNo : IsOpen N) (hpN : p ∈ N)
    (hMo : IsOpen M) (hpM : p ∈ M)
    (hNe : ∀ z ∈ N, z ∈ K ↔ (E.symm z).im = 0)
    (hMe : ∀ z ∈ M, z ∈ K ↔ (F.symm z).im = 0)
    {X : Type*} {l : Filter X} {w : X → ℂ} (hlim : Tendsto w l (𝓝 p))
    (hside : (∀ᶠ z in l, 0 ≤ (F.symm (w z)).im) ∨ ∀ᶠ z in l, (F.symm (w z)).im ≤ 0) :
    (∀ᶠ z in l, 0 ≤ (E.symm (w z)).im) ∨ ∀ᶠ z in l, (E.symm (w z)).im ≤ 0 := by
  let T := E.symm ∘ F
  have h0 : (0 : ℂ) ∈ F ⁻¹' (N ∩ M) := by change F 0 ∈ N ∩ M; rw [hF0]; exact ⟨hpN,hpM⟩
  obtain ⟨r,hr,hrsub⟩ := Metric.isOpen_iff.1 ((hNo.inter hMo).preimage F.continuous) 0 h0
  have hreal : ∀ z ∈ ball (0 : ℂ) r, (T z).im = 0 ↔ z.im = 0 := by
    intro z hz
    have hNM := hrsub hz
    change (E.symm (F z)).im = 0 ↔ z.im = 0
    rw [← (hNe _ hNM.1),hMe _ hNM.2,F.symm_apply_apply]
  have hlim' : Tendsto (F.symm ∘ w) l (𝓝 0) := by
    have h := F.symm.continuous.continuousAt.tendsto.comp hlim
    rwa [← hF0,F.symm_apply_apply] at h
  have h := N30_1SideTests.eventually_weak_side_under_flattening
    (E.symm.continuous.comp F.continuous) hr hreal hlim' hside
  simpa only [T,Function.comp_apply,F.apply_symm_apply] using h

end IGBlueprint.Lib.N30_1LocalFlattenings
