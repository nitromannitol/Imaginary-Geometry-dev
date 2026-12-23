import IGBlueprint.Lib.Stm32_3
import IGBlueprint.Lib.N32_3FinWs

/-!
# Node 32.3: the frozen statement from the steps

Every sample is a function of the field (`N28_4Fin.sample_eq`), so the clauses for the canonical sample (`N32_3FinCl`, `N32_3FinWs`)
pass to the space of the given sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N30_2FinA2 (recovers_pull green_pull green_int)

theorem ae_pull {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} {J : Measure Y} {Φ : Ω → Y}
    (h : HasLawOn P Φ J) {p : Y → Prop} (hp : ∀ᵐ y ∂J, p y) : ∀ᵐ x ∂P, p (Φ x) := by
  rw [← h.2] at hp
  exact ae_of_ae_map h.1 hp

/-- **The frozen statement of 32.3 from the steps.** -/
theorem n32_3_asm (s1 : SideStep) (s2 : PastStep) (s3 : MeasStep) (s4 : CodeStep) (s5 : ConfineStep) (s6 : SplitStep)
    (s6' : HalfStep) (s7 : KernelStep) : IGBlueprint.Lib.Stm.n32_3 := by
  intro Ω _ k P z h L R hk hp hl hr
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  obtain ⟨L₀, -, hL, hLe⟩ := exists_sample (good hk) hF z (π / 2)
  obtain ⟨R₀, -, hR, hRe⟩ := exists_sample (good hk) hF z (-π / 2)
  have hP := isProb_plaw (good hk)
  have hb : (Background.plane (sd k).r).fits (sd k) := fits_plane hk
  have smp : ∀ {θ : ℝ} {A : PlaneField → Ray}, RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) z θ id A → Smp k z θ A := by
    intro θ A hA
    have : ordinarySample (plaw (sd k)) (.plane (sd k).r) k z θ id A := ⟨hb, id_law k, hA⟩
    rw [sd_r hk] at this
    exact this
  have hl : ordinarySample P (.plane (sd k).r) k z (π / 2) h L := by rw [sd_r hk]; exact hl
  have hr : ordinarySample P (.plane (sd k).r) k z (-π / 2) h R := by rw [sd_r hk]; exact hr
  have hh : HasLawOn P h (plaw (sd k)) := hl.2.1
  have eL : ∀ᵐ x ∂P, L₀ (h x) = L x := (sample_eq hF hLe hh hl.2.2).mono fun _ h => h.symm
  have eR : ∀ᵐ x ∂P, R₀ (h x) = R x := (sample_eq hF hRe hh hr.2.2).mono fun _ h => h.symm
  have hl₀ := smp hL
  have hr₀ := smp hR
  have eZ : ∀ᵐ x ∂P, recd L₀ R₀ (h x) = ((L x).ground, (L x).companion (R x)) := by
    filter_upwards [eL, eR] with x h1 h2
    unfold recd; rw [h1, h2]
  have eH : ∀ᵐ x ∂P, gfld k L₀ (h x) = (L x).groundField (.flow k 0 0) (h x) := by
    filter_upwards [eL] with x h1
    unfold gfld; rw [h1]
  have eB : ∀ᵐ x ∂P, (planeBranch z (L₀ (h x)), planeBranch z (R₀ (h x))) = (planeBranch z (L x), planeBranch z (R x)) := by
    filter_upwards [eL, eR] with x h1 h2
    rw [h1, h2]
  have rfl' : ∀ {X : Type} (f : Ω → X), ∀ᵐ x ∂P, f x = f x := fun f => ae_of_all _ fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [ae_pull hh (bdry hk hF hl₀ hr₀ s1), eB] with x h1 h2
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    rw [← h3, ← h4]; exact h1
  · exact recovers_pull hh.1 hh.2 (past hk hF hl₀ hr₀ s2 s3) (rfl' _) eB
  · exact ⟨(N21_2.measurable_reduce _).comp_aemeasurable hh.1, planeContour k, (N32_2Fin.n32_2 k hk).1.1, rfl' _⟩
  · exact recovers_pull hh.1 hh.2 (field_read hk hF hl₀ hr₀ s2) (rfl' _) (rfl' _)
  · obtain ⟨w1, M, w2, w3, w4⟩ := walls hk hF hl₀ hr₀ s1 s3 s4 s5 s6 s6' s7
    have hZ : AEMeasurable (recd L₀ R₀) (plaw (sd k)) := (w1 .left).1
    refine ⟨fun s => recovers_pull hh.1 hh.2 (w1 s) eZ (rfl' _), fun x => M (h x), ?_, ?_, fun s => ⟨?_, fun φ => ?_⟩⟩
    · have h1 := green_pull hh.1 hh.2 hZ w2
      rw [N42_1Fin.readSigma_congr eZ] at h1
      refine ⟨h1.1, h1.2.1, fun φ => (condExp_congr_ae ?_).trans (h1.2.2 φ)⟩
      filter_upwards [eH] with x hx
      rw [hx]
    · exact ae_pull hh (w3)
    · refine recovers_pull hh.1 hh.2 (w4 s).1 ?_ (rfl' _)
      filter_upwards [eZ, eH] with x h1 h2
      show (recd L₀ R₀ (h x), (⟨_, restrictField _ (gfld k L₀ (h x))⟩ : Patch)) = _
      rw [h1, h2]; rfl
    · have h1 := (w4 s).2 φ
      have hs := (w4 s).1
      have hF' : AEMeasurable (fun y => ((recd L₀ R₀ y, (⟨(ctr k y).openSide z s, restrictField ((ctr k y).openSide z s)
          (gfld k L₀ y)⟩ : Patch)), (ctr k y).side z s)) (plaw (sd k)) := by
        obtain ⟨hm, a, ha, hae⟩ := id hs
        exact hm.prodMk ((ha.comp_aemeasurable hm).congr hae)
      have hi : Integrable (fun y => cis ((gfld k L₀ y - M y) φ)) (plaw (sd k)) := by
        refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun y => ?_)
        · have h2 : AEMeasurable (fun y => (gfld k L₀ y - M y) φ) (plaw (sd k)) :=
            ((N30_2Ker.measurable_eval_fld φ).comp_aemeasurable (s7 hk hF z L₀ R₀ hl₀ hr₀).1).sub
              ((N30_2Ker.measurable_eval_fld φ).comp_aemeasurable w2.1)
          have h3 : Measurable cis := by unfold cis; fun_prop
          exact (h3.comp_aemeasurable h2).aestronglyMeasurable
        · exact (N27_1Fin.norm_cis_one _).le
      have h2 := condExp_pull hh.1 hh.2 hF' hi
      have e1 : ∀ᵐ x ∂P, ((recd L₀ R₀ (h x), (⟨(ctr k (h x)).openSide z s, restrictField ((ctr k (h x)).openSide z s)
          (gfld k L₀ (h x))⟩ : Patch)), (ctr k (h x)).side z s) =
          ((((L x).ground, (L x).companion (R x)), (⟨(ctr k (h x)).openSide z s, restrictField ((ctr k (h x)).openSide z s)
          ((L x).groundField (.flow k 0 0) (h x))⟩ : Patch)), (ctr k (h x)).side z s) := by
        filter_upwards [eZ, eH] with x h1 h2
        rw [h1, h2]
      rw [N42_1Fin.readSigma_congr e1] at h2
      have h3 := ae_pull hh (h1)
      have h4 : (fun x => cis ((gfld k L₀ (h x) - M (h x)) φ)) =ᵐ[P]
          fun x => cis (((L x).groundField (.flow k 0 0) (h x) - M (h x)) φ) := by
        filter_upwards [eH] with x hx
        rw [hx]
      filter_upwards [h2.trans (condExp_congr_ae h4), h3] with x h5 h6 h7
      exact h5.symm.trans (h6 h7)

end IGBlueprint.Lib.N32_3Fin
