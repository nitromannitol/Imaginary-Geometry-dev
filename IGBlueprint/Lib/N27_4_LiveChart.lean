import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4CapAngle
import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N62_4ActiveComponent
import IGBlueprint.Lib.N62_4ImReflection
import IGBlueprint.Lib.N4_6Unzip
import InteractingSLE.Spec.Sec7.SideHeightGeom

/-!
# Node 27.4: the local chart stays in the live domain of the stage after the cut (card 38)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)
open Sec2.Assembly Exist.Param12

theorem live_chart {δ_col : ℝ} {g : GatePair} {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {j : LocalRecSpec p} {w : Fld p.obsWin}
    (hp : IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf)) (hb : MapsTo (localRec_F Ψ j w) (halfDisk 4) (Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8)))
    {σ : ℝ} {Q : Stage} {P f : ℂ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0}
    {s₁ t₀ : ℝ} (hc : N27_4HeldCut.PocketCut σ Q P f (fun u => value ((Ψ w).1.run u))
      (fun u => value ((Ψ w).2.run u)) X φ s₁ t₀)
    (ht : localRec_tRec Ψ j w ∈ Ioo t₀ 1)
    {S : Set ℂ}
    (h : N27_4HeldCut.HeldCut σ Q P f (Metric.closedBall j.D.center (j.D.rad : ℝ)) S (fun u => value ((Ψ w).1.run u))
      (fun u => value ((Ψ w).2.run u)) X φ (localRec_sRec Ψ j w) t₀ (localRec_tRec Ψ j w))
    {Φ : ℂ → ℂ} (hl : ∀ z ∈ H, Φ (P z) = z)
    (hΦ : DifferentiableOn ℂ Φ (P '' H)) (hf : DifferentiableOn ℂ f H)
    (hm : ∀ z ∈ halfDisk 4, ∀ u ∈ Icc 0 (localRec_tRec Ψ j w),
      localRec_F Ψ j w z ≠ value ((Ψ w).2.run u))
    (hside : CapSide Ψ j w) (hclear : ∀ z ∈ halfDisk 4, f (localRec_F Ψ j w z) ∉ S) :
    let A := fun z => Φ (f (localRec_F Ψ j w z))
    let L := N37_3.lchart Q.toDrive.realDriver (φ (localRec_tRec Ψ j w))
    MapsTo A (halfDisk 4) L.dom ∧ DifferentiableOn ℂ (L.1 ∘ A) (halfDisk 4) ∧
      InjOn (L.1 ∘ A) (halfDisk 4) ∧ MapsTo (L.1 ∘ A) (halfDisk 4) H ∧
      Bornology.IsBounded ((L.1 ∘ A) '' halfDisk 4) ∧
      ∀ z ∈ halfDisk 4, f (localRec_F Ψ j w z) = h.shore (L.1 (A z)) := by
  intro A L
  have hr : 0 < (j.D.rad : ℝ) := j.hDv.1
  have hconf := localRec_F_conformal_of_preconnected Ψ j hp
  have hFd : DifferentiableOn ℂ (localRec_F Ψ j w) (halfDisk 4) :=
    hconf.2.2.2.2.1.mono inter_subset_left
  have hFi : InjOn (localRec_F Ψ j w) H := hconf.2.2.2.2.2.1
  have hsub : Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8) ⊆
      Metric.closedBall j.D.center (j.D.rad : ℝ) := closedBall_subset_closedBall (by linarith)
  have hFK : MapsTo (localRec_F Ψ j w) (halfDisk 4) (Metric.closedBall j.D.center (j.D.rad : ℝ)) :=
    fun z hz => hsub (hb hz)
  have hFH : MapsTo (localRec_F Ψ j w) (halfDisk 4) H := fun z hz => h.K_sub (hFK hz)
  have hFP : MapsTo (fun z => f (localRec_F Ψ j w z)) (halfDisk 4) (P '' H) :=
    h.mapsTo_pocket hFd.continuousOn hFK hclear hside.frequently_incoming
  have hA : ∀ z ∈ halfDisk 4, A z ∈ H ∧ P (A z) = f (localRec_F Ψ j w z) := fun z hz => by
    obtain ⟨v, hv, hve⟩ := hFP hz
    have hAv : A z = v := by
      change Φ (f (localRec_F Ψ j w z)) = v
      have hve' : P v = f (localRec_F Ψ j w z) := hve
      rw [← hve', hl v hv]
    rw [hAv]; exact ⟨hv, hve⟩
  have hAd : DifferentiableOn ℂ A (halfDisk 4) := hΦ.comp (hf.comp hFd hFH) hFP
  obtain ⟨u, hu, hread⟩ := hside.exists_receiver (u₁ := 1) h.s_mem.2
  have hCcl : closure (localRec_F Ψ j w '' halfDisk 4) ⊆
      Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8) :=
    closure_minimal (image_subset_iff.2 hb) Metric.isClosed_closedBall
  obtain ⟨z₀, hz₀, hlive⟩ := h.exists_live (Φ := Φ) (F := localRec_F Ψ j w) (r := 4) hl hFP hu
    (hsub (hCcl hread)) hread
  have htrack : MapsTo A (halfDisk 4) (H \ Q.track (φ (localRec_tRec Ψ j w))) := by
    intro z hz
    refine ⟨(hA z hz).1, ?_⟩
    rintro ⟨r, hr', hre⟩
    obtain ⟨v, hv, hfv⟩ := hc.exists_incoming ht (r := r) hr'.2 (hre ▸ (hA z hz).1)
    have hv0 : 0 < v := h.t_mem.1.trans_lt hv.1
    have hvH : value ((Ψ w).2.run v) ∈ H := hc.b_H v ⟨hv0, hv.2.trans_lt ht.2⟩
    have h1 : f (value ((Ψ w).2.run v)) = f (localRec_F Ψ j w z) := by
      rw [← (hA z hz).2, ← hre]; exact hfv
    exact hm z hz v ⟨hv0.le, hv.2⟩ (hc.f_inj hvH (hFH hz) h1).symm
  have hpre : IsPreconnected (halfDisk 4) :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  have hliveA : MapsTo A (halfDisk 4)
      (H \ fwdHull Q.toDrive.realDriver (φ (localRec_tRec Ψ j w))) :=
    N62_4.connected_image_live h.gen (h.life ▸ ENNReal.coe_lt_top) hpre hAd.continuousOn
      htrack hz₀ hlive
  have hW := h.driver_cont
  have hW0 := h.driver_zero
  have hτ : (0 : ℝ) ≤ (φ (localRec_tRec Ψ j w) : ℝ) := (φ (localRec_tRec Ψ j w)).coe_nonneg
  have hchart := N37_3.isConformal_lchart (W := Q.toDrive.realDriver) hW hW0 hτ
  have hbij := isConformalBijection_fwdMapInv hW hW0 hτ
  have hg := isMapOut_fwdMap hW hW0 hτ
  have hL1 : ∀ v, L.1 v = fwdMap Q.toDrive.realDriver (φ (localRec_tRec Ψ j w)) v := fun _ => rfl
  have hLA : MapsTo A (halfDisk 4) L.dom := fun z hz => by
    rw [hchart.coe_dom]
    exact hbij.2.image_eq.symm ▸ hliveA hz
  have hLd : DifferentiableOn ℂ (L.1 ∘ A) (halfDisk 4) := by
    refine DifferentiableOn.comp ?_ hAd hliveA
    exact (hg.1.1.sub_const (Q.toDrive.realDriver (φ (localRec_tRec Ψ j w)) : ℂ)).congr
      fun v _ => by rw [hL1]; ring
  have hLi : InjOn (L.1 ∘ A) (halfDisk 4) := by
    intro a ha b hb' hab
    have h1 : A a = A b := by
      refine hg.1.2.injOn (hliveA ha) (hliveA hb') ?_
      change fwdMap _ _ (A a) + _ = fwdMap _ _ (A b) + _
      exact congrArg (· + _) hab
    have h2 : f (localRec_F Ψ j w a) = f (localRec_F Ψ j w b) := by
      rw [← (hA a ha).2, ← (hA b hb').2, h1]
    exact hFi ha.1 hb'.1 (hc.f_inj (hFH ha) (hFH hb') h2)
  have hLH : MapsTo (L.1 ∘ A) (halfDisk 4) H := fun z hz => by
    have h1 : 0 < (fwdMap Q.toDrive.realDriver (φ (localRec_tRec Ψ j w)) (A z) +
        (Q.toDrive.realDriver (φ (localRec_tRec Ψ j w)) : ℂ)).im := hg.1.2.mapsTo (hliveA hz)
    rw [Complex.add_im, Complex.ofReal_im, add_zero] at h1
    exact h1
  have hLb : Bornology.IsBounded ((L.1 ∘ A) '' halfDisk 4) := by
    have hCK : IsCompact (f '' Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8)) :=
      (isCompact_closedBall _ _).image_of_continuousOn
        (hf.continuousOn.mono (hsub.trans h.K_sub))
    obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.1 (hc.isBounded_preimage hCK)
    obtain ⟨M, hM⟩ := hg.exists_norm_sub_le (isHPHull_fwdHull hW hτ)
    refine isBounded_iff_forall_norm_le.2
      ⟨M + R₀ + |Q.toDrive.realDriver (φ (localRec_tRec Ψ j w))|, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h1 : ‖A z‖ ≤ R₀ := by
      refine hR₀ _ ⟨QuantumZipper.H_subset_Hbar (hA z hz).1, ?_⟩
      change P (A z) ∈ f '' Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8)
      rw [(hA z hz).2]
      exact mem_image_of_mem f (hb hz)
    have h2 := hM _ (hliveA hz)
    have h3 := norm_le_norm_add_norm_sub' (fwdMap Q.toDrive.realDriver
      (φ (localRec_tRec Ψ j w)) (A z) +
        (Q.toDrive.realDriver (φ (localRec_tRec Ψ j w)) : ℂ)) (A z)
    have h4 := norm_sub_le (fwdMap Q.toDrive.realDriver
      (φ (localRec_tRec Ψ j w)) (A z) +
        (Q.toDrive.realDriver (φ (localRec_tRec Ψ j w)) : ℂ))
      (Q.toDrive.realDriver (φ (localRec_tRec Ψ j w)) : ℂ)
    rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs] at h4
    change ‖fwdMap Q.toDrive.realDriver (φ (localRec_tRec Ψ j w)) (A z)‖ ≤ _
    linarith
  refine ⟨hLA, hLd, hLi, hLH, hLb, fun z hz => ?_⟩
  have hv : L.1 (A z) ∈ H := hLH hz
  have hinv : fwdMapInv Q.toDrive.realDriver (φ (localRec_tRec Ψ j w)) (L.1 (A z)) = A z := by
    obtain ⟨y, hy, hye⟩ := hbij.2.surjOn (hliveA hz)
    have h1 : L.1 (A z) = y := by
      rw [← hye]; exact hchart.2.2 y hy
    rw [h1]; exact hye
  have h2 : extendFrom H (fwdMapInv Q.toDrive.realDriver (φ (localRec_tRec Ψ j w))) (L.1 (A z)) =
      fwdMapInv Q.toDrive.realDriver (φ (localRec_tRec Ψ j w)) (L.1 (A z)) := h.bdry_of_mem hv
  rw [← (hA z hz).2]
  change P (A z) = P (extendFrom H (fwdMapInv Q.toDrive.realDriver (φ (localRec_tRec Ψ j w)))
    (L.1 (A z)))
  rw [h2, hinv]

end IGBlueprint.Lib.N27_4
