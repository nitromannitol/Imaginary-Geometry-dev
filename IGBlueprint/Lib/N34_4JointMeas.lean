import IGBlueprint.Lib.N34_4DiskFactorSums
import IGBlueprint.Lib.N34_4NoiseSplit
import IGBlueprint.Lib.N27_5BankStage
import IGBlueprint.Lib.N29_1C
import IGBlueprint.Lib.N29_7FiniteCuts
import IGBlueprint.Lib.N21_2NormalizeRestart
import IGBlueprint.Lib.N2_3Obs
import IGBlueprint.Lib.N2_3Patch

/-! Node 34.4, `bandNoise`, `disk_joint`: the measurability part of the assembly.  The wall
section of the ordinary sample is measurable, the walls together with the field off the disk
are measurable, and a field whose pairings are functions of a map is a function of the map. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N34_3 (rightEvent rightLens)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The exit time of the members of the exhaustion increases. -/
private theorem exitTime_exhauster_mono {e : PlaneRay} (he : TipProps e) {m n : ℕ}
    (hmn : m ≤ n) :
    e.exitTime (exhauster ⊤ m) ≤ e.exitTime (exhauster ⊤ n) := by
  have hm := exitTime_spec he (zero_mem_exhauster m) (isBounded_exhauster m)
  have hn := exitTime_spec he (zero_mem_exhauster n) (isBounded_exhauster n)
  by_contra h
  exact hn.1 (exhauster_mono hmn (hm.2 _ (not_le.1 h)))

/-- The index at time zero of the late members of an exit sequence is the ground index. -/
private theorem eventually_index_sequence {a : PlaneRay} (ha : TipProps a) (i : ℤ) :
    ∀ᶠ n in atTop, -((((a.addIndex i).sequence n).index 0 : ℤ) : ℝ) =
      (((a.addIndex i).sequence).groundIndex : ℝ) := by
  have hg : ((a.addIndex i).sequence).groundIndex = -((a.addIndex i).index 0) := by
    change -((Ray.atClock ⊤ (a.addIndex i).sequence 0).index 0) = _
    rw [N29_7.Cuts.atClock_sequence ha i 0, N29_7.Cuts.index_absolute _ le_rfl]
  obtain ⟨n0, hn0⟩ := exists_lt_exitTime ha 0
  filter_upwards [eventually_ge_atTop n0] with n hn
  have hT : 0 ≤ (a.addIndex i).exitTime (exhauster ⊤ n) :=
    (hn0.trans_le (exitTime_exhauster_mono ha hn)).le
  have hi : ((a.addIndex i).sequence n).index 0 = (a.addIndex i).index 0 := by
    change ((a.addIndex i).absolute ((a.addIndex i).exitTime (exhauster ⊤ n))).index 0 = _
    exact N29_7.Cuts.index_absolute _ hT
  rw [hi, hg, Int.cast_neg]

/-- **The wall section of the ordinary sample is measurable.** -/
theorem aemeasurable_wallSection (k θ : ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (z : ℂ) (h : Ω → PlaneField) (L : Ω → Ray) (hk : flowing k)
    (hl : ordinarySample P (.plane (period k)) k z θ h L) :
    AEMeasurable (wallSection k L h) P := by
  obtain ⟨-, hlawh, hS⟩ := hl
  have hh : AEMeasurable h P := hlawh.1
  have hgood : (Seed.flow k 0 0).good := PlaneTurn.flow_good hk
  have hq : (Seed.flow k 0 0).q < 4 := hk.2
  have hL : AEMeasurable L P := hS.2.1
  simp only [RaySample, Background.plane, ↓reduceIte] at hS
  obtain ⟨-, -, e, hlaw, hseq⟩ := hS
  have htip : ∀ᵐ x ∂P, TipProps (e x) := by
    have h0 : ∀ᵐ y ∂entrance (Seed.flow k 0 0), LogProps y.1 :=
      ae_of_ae_map (p := fun a : PlaneRay => LogProps a)
        measurable_fst.aemeasurable (by
          rw [N24_5.map_fst_entrance hgood]; exact ae_logProps hgood hq)
    have h1 : ∀ᵐ x ∂P, LogProps (e x) :=
      ae_of_ae_map (p := fun y : PlanePair (Seed.flow k 0 0) => LogProps y.1)
        hlaw.1 (hlaw.2.symm ▸ h0)
    exact h1.mono fun x hx => hx.toTipProps
  have hidx : AEMeasurable (fun x => (((L x).groundIndex : ℤ) : ℝ)) P := by
    refine aemeasurable_of_tendsto_metrizable_ae atTop
      (f := fun n x => -((((L x) n).index 0 : ℤ) : ℝ)) (fun n => ?_) ?_
    · have h1 : AEMeasurable (fun x => ((L x) n).index 0) P :=
        (N27_5.measurable_planeIndex 0).comp_aemeasurable
          ((measurable_pi_apply n).comp_aemeasurable hL)
      exact ((measurable_from_top (f := fun m : ℤ => (m : ℝ))).comp_aemeasurable h1).neg
    · filter_upwards [hseq, htip] with x hx ht
      obtain ⟨i, -, hγ⟩ := hx
      refine tendsto_nhds_of_eventually_eq ?_
      rw [hγ]
      exact eventually_index_sequence ht i
  change AEMeasurable (fun x => shift (h x)
    (((L x).groundIndex : ℝ) * (Seed.flow k 0 0).r)) P
  exact (N21_2.measurable_shift_eval (U := ⊤)).comp_aemeasurable
    ((hidx.mul_const _).prodMk hh)

/-- The patch of a plane field on a window is measurable in the window and the field. -/
private theorem measurable_patch_restrict :
    Measurable fun p : Window × PlaneField => (⟨p.1, restrictField p.1 p.2⟩ : Patch) := by
  refine N2_3.measurable_patch_iff.2 ⟨measurable_fst, fun φ => ?_⟩
  have e : (fun p : Window × PlaneField => (⟨p.1, restrictField p.1 p.2⟩ : Patch).read φ)
      = fun p => if tsupport φ ⊆ points p.1 then p.2 (asTest ⊤ φ) else 0 := by
    funext p
    unfold Patch.read
    by_cases hs : tsupport φ ⊆ points p.1
    · rw [if_pos hs, if_pos hs,
        N2_3R.restrictField_apply (show p.1 ≤ (⊤ : Window) from le_top)]
      exact congrArg p.2 (congrArg (asTest ⊤) (N2_3.coe_asTest φ hs))
    · rw [if_neg hs, if_neg hs]
  rw [e]
  exact Measurable.ite
    (measurable_fst (N2_3.measurableSet_subset_window φ.hasCompactSupport.isCompact))
    ((LQGMetric.measurable_distOn_apply (asTest ⊤ φ)).comp measurable_snd) measurable_const

/-- **The walls and the field off the disk are measurable.** -/
theorem aemeasurable_walls_offDisk (k : ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (z w : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hh : AEMeasurable (wallSection k L h) P)
    (hF : AEMeasurable (wallData L R) (rightEvent k P z h w))
    (hδ : ∃ δ : Walls → Window, Measurable δ ∧ ∀ᵐ x ∂(rightEvent k P z h w),
      (offDisk (rightLens k z w L R x) z (wallSection k L h x)).dom = δ (wallData L R x)) :
    AEMeasurable (fun x => (wallData L R x,
      offDisk (rightLens k z w L R x) z (wallSection k L h x))) (rightEvent k P z h w) := by
  obtain ⟨δ, hδm, hae⟩ := hδ
  have hh' : AEMeasurable (wallSection k L h) (rightEvent k P z h w) := hh.restrict
  have hm : AEMeasurable (fun x => (wallData L R x,
      (⟨δ (wallData L R x), restrictField (δ (wallData L R x)) (wallSection k L h x)⟩ : Patch)))
      (rightEvent k P z h w) :=
    hF.prodMk (measurable_patch_restrict.comp_aemeasurable
      ((hδm.comp_aemeasurable hF).prodMk hh'))
  refine hm.congr ?_
  filter_upwards [hae] with x hx
  rw [← hx]
  rfl

/-- **A field whose pairings are functions of `F` is a measurable function of `F`.** -/
theorem exists_field_factor {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W] {U : Window}
    (μ : Measure Ω) (F : Ω → W) (Y : Ω → Fld U)
    (h : ∀ φ : Test U, ∃ g : W → ℝ, Measurable g ∧ ∀ᵐ x ∂μ, Y x φ = g (F x)) :
    ∃ N : W → Fld U, Measurable N ∧ ∀ᵐ x ∂μ, N (F x) = Y x := by
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  set ev : Fld U → (ℕ × ℕ → ℝ) := fun T j => T (LQGMetric.distGen U j) with hev
  have hevm : Measurable ev :=
    measurable_pi_iff.2 fun j => LQGMetric.measurable_distOn_apply _
  have hemb : MeasurableEmbedding ev :=
    hevm.measurableEmbedding (LQGMetric.injective_distOn_pairings (U := U))
  obtain ⟨d, hdm, hd⟩ := hemb.exists_measurable_extend (g := fun T : Fld U => T)
    measurable_id (fun _ => ⟨0⟩)
  choose g hgm hg using fun j : ℕ × ℕ => h (LQGMetric.distGen U j)
  refine ⟨fun w => d (fun j => g j w), hdm.comp (measurable_pi_iff.2 hgm), ?_⟩
  filter_upwards [ae_all_iff.2 hg] with x hx
  have e : (fun j => g j (F x)) = ev (Y x) := funext fun j => (hx j).symm
  change d (fun j => g j (F x)) = Y x
  rw [e]
  exact congrFun hd (Y x)

end IGBlueprint.Lib.N34_4

end
