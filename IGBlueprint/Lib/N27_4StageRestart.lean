import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.N27_4StageLanding
import InteractingSLE.Foundations.Loewner.YuanCorollary13Slit
import InteractingSLE.Spec.Dimension.TraceBridge

/-!
# The restarted stage behind the lifted future (node 27.4)

The lifted future of a simple generated stage at a positive time is the path of a generated stage
whose trace is read by the boundary map of the inverse flow.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology InteractingSLE
open QuantumZipper (Hbar fwdHull fwdMapInv)
open scoped NNReal ENNReal

namespace IGBlueprint.N27_4StageRestart

open IGBlueprint.Lib

local notation "HH" => QuantumZipper.H

theorem exists_restart {S : Stage} (hg : S.generated) (hW : Continuous S.W) (h0 : S.W 0 = 0)
    (hl : S.life = ⊤) {τ : ℝ≥0} (hτ : 0 < τ) :
    ∃ R : Stage, R.generated ∧ Continuous R.η ∧ S.liftedFuture τ = R.path ∧ R.η 0 = 0 ∧
      (∀ u, R.η u ∈ Hbar) ∧
      ∀ u, extendFrom HH (fwdMapInv S.toDrive.realDriver τ) (R.η u) = S.η (τ + u) := by
  set V : ℝ → ℝ := S.toDrive.realDriver with hVdef
  have hV : Continuous V := hW.comp continuous_real_toNNReal
  have hV0 : V 0 = 0 := by
    change S.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, h0]
  have hγ : IsLoewnerTrace V (fun u : ℝ => S.η u.toNNReal) :=
    isLoewnerTrace_of_isGeneratingTrace (hl ▸ hg.1)
  obtain ⟨hsh, hext⟩ := hγ.isLoewnerTrace_shift_and_extendFrom hV hV0 τ.coe_nonneg
  set γ : ℝ → ℂ := loewnerTip (QuantumZipper.RS.shiftDrive V τ) with hγdef
  have hVs : Continuous (QuantumZipper.RS.shiftDrive V τ) :=
    QuantumZipper.RS.continuous_shiftDrive hV τ
  have hVs0 : QuantumZipper.RS.shiftDrive V τ 0 = 0 := QuantumZipper.RS.shiftDrive_zero V τ
  let R : Stage :=
    { W := fun u => S.W (τ + u) - S.W τ
      V := fun _ _ _ => 0
      life := ⊤
      η := fun u => γ (u : ℝ) }
  have hRW : Continuous R.W := (hW.comp (continuous_const.add continuous_id)).sub continuous_const
  have hR0 : R.W 0 = 0 := by
    change S.W (τ + 0) - S.W τ = 0
    rw [add_zero, sub_self]
  have hRη : Continuous R.η := hsh.2.1.comp_continuous NNReal.continuous_coe fun u => u.coe_nonneg
  have hRH : ∀ u, R.η u ∈ Hbar := fun u => by
    have htip := hsh.tendsto_fwdMapInv_tip hVs hVs0 u.coe_nonneg
    haveI : (𝓝[HH] (0 : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot 0
    rw [← InteractingSLE.closure_H]
    exact mem_closure_of_tendsto htip (eventually_mem_nhdsWithin.mono fun z hz =>
      (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hVs hVs0 u.coe_nonneg hz).1)
  have hdrive : ∀ r : ℝ, 0 ≤ r → R.W r.toNNReal = QuantumZipper.RS.shiftDrive V τ r := by
    intro r hr
    have hadd : ((τ : ℝ) + r).toNNReal = τ + r.toNNReal := by
      rw [Real.toNNReal_add τ.coe_nonneg hr, Real.toNNReal_coe]
    change S.W (τ + r.toNNReal) - S.W τ = S.W ((τ : ℝ) + r).toNNReal - S.W (τ : ℝ).toNNReal
    rw [hadd, Real.toNNReal_coe]
  have hread : ∀ u, extendFrom HH (fwdMapInv V τ) (R.η u) = S.η (τ + u) := fun u => by
    have h1 := hext u u.coe_nonneg
    have hadd : ((τ : ℝ) + u).toNNReal = τ + u := by
      rw [← NNReal.coe_add, Real.toNNReal_coe]
    simpa only [hadd] using h1
  -- the shifted curve is transient, since its reading by the boundary map is
  have hpt (η : ℝ≥0 → ℂ) : Tendsto (pt ∘ η) atTop (𝓝 pole) ↔ Tendsto η atTop (cocompact ℂ) := by
    change Tendsto (((↑) : ℂ → OnePoint ℂ) ∘ η) atTop (𝓝 (OnePoint.infty : OnePoint ℂ)) ↔ _
    rw [← tendsto_comap_iff, OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact]
  have hRpole : Tendsto (pt ∘ R.η) atTop (𝓝 pole) := by
    have hS : Tendsto (fun u : ℝ≥0 => S.η (τ + u)) atTop (cocompact ℂ) :=
      ((hpt S.η).1 (hg.2.2.2 hl)).comp 
        (tendsto_atTop_mono (fun u : ℝ≥0 => (le_add_self : u ≤ τ + u)) tendsto_id)
    refine (hpt R.η).2 (hasBasis_cocompact.tendsto_right_iff.2 fun C hC => ?_)
    have hBc : ContinuousOn (extendFrom HH (fwdMapInv V τ)) Hbar :=
      (hγ.hasBdryLimits hV hV0 τ.coe_nonneg).continuousOn
    have himg : IsCompact (extendFrom HH (fwdMapInv V τ) '' (C ∩ Hbar)) :=
      (hC.inter_right QuantumZipper.isClosed_Hbar).image_of_continuousOn (hBc.mono inter_subset_right)
    filter_upwards [hS himg.compl_mem_cocompact] with u hu huC
    exact hu ⟨R.η u, ⟨huC, hRH u⟩, hread u⟩
  have hRg : R.generated := by
    refine ⟨⟨hsh.1, hRη.continuousOn, fun t _ => ?_⟩, fun u _ => hRH u,
      fun u hu => absurd hu (not_le.2 ENNReal.coe_lt_top), fun _ => hRpole⟩
    have hhull : fwdHull (fun s : ℝ => R.W s.toNNReal) (t : ℝ) =
        fwdHull (QuantumZipper.RS.shiftDrive V τ) (t : ℝ) :=
      InteractingSLE.fwdHull_eq_of_eqOn t.coe_nonneg (lt_add_one (t : ℝ)) fun r hr =>
        hdrive r hr.1
    have himg : γ '' Icc 0 (t : ℝ) = R.η '' Icc 0 t := by
      ext z
      constructor
      · rintro ⟨r, hr, rfl⟩
        refine ⟨r.toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hr.2⟩, ?_⟩
        change γ ((r.toNNReal : ℝ≥0) : ℝ) = γ r
        rw [Real.coe_toNNReal r hr.1]
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, ⟨u.coe_nonneg, NNReal.coe_le_coe.2 hu.2⟩, rfl⟩
    rw [hhull, hsh.2.2 t t.coe_nonneg, himg]
    exact InteractingSLE.isFilling_fillH (isCompact_Icc.image hRη)
  refine ⟨R, hRg, hRη, ?_, hsh.1, hRH, hread⟩
  · exact N4_6Lifted.liftedFuture_eq hg hRg hW hRW h0 hR0 hτ (hl ▸ ENNReal.coe_lt_top)
      (by rw [hl]; exact (ENNReal.top_sub_coe).symm) fun _ _ => rfl

end IGBlueprint.N27_4StageRestart
