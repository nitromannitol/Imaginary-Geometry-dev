import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4CapAngle
import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N62_4ActiveComponent
import IGBlueprint.Lib.N62_4ImReflection
import InteractingSLE.Spec.Sec7.SideHeightGeom

/-!
# Node 27.4: an interior value of the landing shore misses both traces (card 35)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open Sec2.Assembly Exist.Param12

theorem shore_miss {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {j : LocalRecSpec p} {w : Fld p.obsWin}
    {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0}
    {s₁ t₀ : ℝ} (hc : N27_4HeldCut.PocketCut σ Q P f (fun u => value ((Ψ w).1.run u))
      (fun u => value ((Ψ w).2.run u)) X φ s₁ t₀)
    (ht : localRec_tRec Ψ j w ∈ Ioo t₀ 1)
    {s : ℝ} {K S : Set ℂ}
    (h : N27_4HeldCut.HeldCut σ Q P f K S (fun u => value ((Ψ w).1.run u))
      (fun u => value ((Ψ w).2.run u)) X φ s t₀ (localRec_tRec Ψ j w))
    {u y : ℂ} (hu : u ∈ H) (hy : y ∈ H)
    (he : f u = h.shore y) :
    pt u ∉ (Ψ w).1.run '' Icc 0 1 ∪ (Ψ w).2.run '' Icc 0 (localRec_tRec Ψ j w) := by
  have hy' : extendFrom H (fwdMapInv Q.toDrive.realDriver (φ (localRec_tRec Ψ j w))) y =
      fwdMapInv Q.toDrive.realDriver (φ (localRec_tRec Ψ j w)) y := h.bdry_of_mem hy
  have hfu : f u = P (fwdMapInv Q.toDrive.realDriver (φ (localRec_tRec Ψ j w)) y) := by
    rw [he, ← hy']
    rfl
  have hv : fwdMapInv Q.toDrive.realDriver (φ (localRec_tRec Ψ j w)) y ∈
      H \ fwdHull Q.toDrive.realDriver (φ (localRec_tRec Ψ j w)) :=
    (isConformalBijection_fwdMapInv h.driver_cont h.driver_zero
      (φ (localRec_tRec Ψ j w)).coe_nonneg).2.mapsTo hy
  have hfP : f u ∈ P '' H := ⟨_, hv.1, hfu.symm⟩
  have hcont : ∀ (c : Curve) (t : ℝ), c.run t = pt u →
      ContinuousAt (fun t => f (value (c.run t))) t := fun c t hct => by
    have h1 : ContinuousAt value (c.run t) := by
      rw [hct]; exact SphereRiemann.continuousAt_value u
    have h2 : value (c.run t) = u := by rw [hct]; rfl
    have h3 : ContinuousAt f (value (c.run t)) := by
      rw [h2]; exact hc.f_cont.continuousAt (N1_1.isOpen_H.mem_nhds hu)
    exact ContinuousAt.comp (g := f) (f := fun t => value (c.run t)) h3
      (ContinuousAt.comp (g := value) (f := c.run) h1
        (N17_2Window.continuous_run c).continuousAt)
  have hnhds : ∀ (c : Curve) (t : ℝ), c.run t = pt u →
      (fun t => f (value (c.run t))) ⁻¹' (P '' H) ∈ 𝓝 t := fun c t hct => by
    refine (hcont c t hct).preimage_mem_nhds (hc.P_open.mem_nhds ?_)
    change f (value (c.run t)) ∈ P '' H
    rw [hct]; exact hfP
  rintro (⟨s', hs', hrun⟩ | ⟨t', ht', hrun⟩)
  · have hcl : s' ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
    obtain ⟨t, htP, htI⟩ := mem_closure_iff_nhds.1 hcl _ (hnhds _ _ hrun)
    exact hc.a_off t htI htP
  · rcases ht'.1.lt_or_eq with h0 | h0
    · have hmem : f (value ((Ψ w).2.run t')) ∈ P '' H := by
        rw [hrun]; exact hfP
      obtain ⟨r, hr, hrH, hfr⟩ := hc.exists_position ht (u := t') ⟨h0, ht'.2⟩ hmem
      have heq : Q.η r = fwdMapInv Q.toDrive.realDriver (φ (localRec_tRec Ψ j w)) y := by
        refine hc.P_inj (Or.inl hrH) (Or.inl hv.1) ?_
        rw [← hfr, ← hfu, hrun]
        rfl
      apply hv.2
      rw [h.trace.2.2 _ (φ (localRec_tRec Ψ j w)).coe_nonneg, ← heq]
      exact ⟨hrH, Or.inl (subset_closure ⟨(r : ℝ), ⟨r.coe_nonneg, by exact_mod_cast hr⟩,
        by simp⟩)⟩
    · subst h0
      have hcl : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
      haveI : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
      rcases hc.t_mem.1.lt_or_eq with ht0 | ht0
      · obtain ⟨t, htP, htI⟩ := mem_closure_iff_nhds.1 hcl _
          (inter_mem (hnhds _ _ hrun) (Iio_mem_nhds ht0))
        exact hc.b_past t ⟨htI.1, htP.2.le⟩ htP.1
      · have hg : Tendsto (fun t => f (value ((Ψ w).2.run t))) (𝓝[Ioo (0 : ℝ) 1] 0)
            (𝓝 (f u)) := by
          have h1 : Tendsto (fun t => f (value ((Ψ w).2.run t))) (𝓝 0)
              (𝓝 (f (value ((Ψ w).2.run 0)))) := hcont _ _ hrun
          have h2 : f (value ((Ψ w).2.run 0)) = f u := by rw [hrun]; rfl
          rw [h2] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        have hφ : Tendsto (fun t => (φ t : ℝ)) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝[Ici 0] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => (φ t).coe_nonneg⟩
          have h1 := hc.φ_cont t₀ ⟨le_rfl, hc.t_mem.2⟩
          have h2 := hc.φ_zero
          rw [← ht0] at h1 h2
          have h3 : Tendsto φ (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (φ 0)) :=
            h1.mono_left (nhdsWithin_mono _ Ioo_subset_Ico_self)
          rw [h2] at h3
          exact NNReal.tendsto_coe.2 h3
        have hη : Tendsto (fun t => Q.η (φ t)) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝[Hbar] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => hc.η_mem (φ t)⟩
          have h1 := (h.trace.2.1 0 self_mem_Ici).tendsto.comp hφ
          have h2 : Q.η (Real.toNNReal 0) = 0 := h.trace.1
          rw [h2] at h1
          exact h1.congr fun t => by simp
        have hP : Tendsto (fun t => P (Q.η (φ t))) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (P 0)) :=
          (hc.P_cont 0 (show (0 : ℂ).im ≥ 0 by simp)).tendsto.comp hη
        have heq : (fun t => P (Q.η (φ t))) =ᶠ[𝓝[Ioo (0 : ℝ) 1] 0]
            fun t => f (value ((Ψ w).2.run t)) := by
          filter_upwards [self_mem_nhdsWithin] with t htI
          exact (hc.φ_eq t ⟨by rw [← ht0]; exact htI.1, htI.2⟩).symm
        have h0P : f u = P ((0 : ℝ) : ℂ) := by
          rw [Complex.ofReal_zero]
          exact tendsto_nhds_unique hg (hP.congr' heq)
        exact hc.P_real 0 (h0P ▸ hfP)

end IGBlueprint.Lib.N27_4
