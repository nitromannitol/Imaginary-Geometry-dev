import IGBlueprint.Lib.N22_1FinGround

/-!
# Node 22.1: the exit prescription of the constructed law

The Green conditional law at a stop of the exit law is glued from the conditional laws at the
stops `pull` of the plane ray (`Setup.prescription`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
  IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

variable {p : Seed} {ν : Measure (PlanePair p)} {m : ℂ → ℝ} {V O U : Window} {T : ℝ}
  {M₀ : PlanePair p → PlaneField}

theorem stdAe_plane (hp : p.good) (h : ∀ᵐ x ∂ν, x.1 ∈ Good) : StdAe ν := by
  have hr := r_pos hp
  have h2 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have h3 : StandardBorelSpace (RayPath × PlaneField) := StandardBorelSpace.prod
  refine ⟨RayPath × PlaneField, inferInstance, h3, fun x => (rayCode x.1, x.2.rep),
    fun s => (rayDecode s.1, reduceField p.r s.2), ?_, ?_, ?_⟩
  · exact (measurable_rayCode.comp measurable_fst).prodMk
      ((N21_2.measurable_rep hr).comp measurable_snd)
  · exact (measurable_rayDecode.comp measurable_fst).prodMk
      ((measurable_reduceField _).comp measurable_snd)
  · filter_upwards [h] with x hx
    exact Prod.ext (rayDecode_rayCode hx) (N21_2Fin.reduce_rep hr _)

namespace Setup

variable (S : Setup p ν m V O U T M₀) {τ : PlaneRay → ℝ} (hτ : exitStop V S.law τ)
include S hτ

theorem ae_leaves : ∀ᵐ a ∂ν.map Prod.fst, a ∈ Good ∧ Leaves V a := by
  have := S.hJ.1
  have h := ae_map_of_ae' (p := fun a => a ∈ Good ∧ Leaves V a) measurable_fst
    (stdAe_plane S.hp S.ae_good_plane) (stdAe_ray (ae_good_fst S.hJ))
    (S.ae_good_plane.and (S.hleave.mono fun _ h => h.1))
  exact h

theorem ae_le_exit : ∀ᵐ x ∂S.Q, τ (ray V T M₀ x) ≤ x.1.1.exitTime V := by
  filter_upwards [S.of_law hτ.2, S.ae_of_plane S.hleave] with x h1 h2
  exact h1.trans_eq (exitTime_congr (a := x.1.1.addIndex (lvl T M₀ x)) (SamePast.absolute _ _)
    h2.1 le_rfl)

theorem aem_rcd : AEMeasurable (fun x => rcd τ (ray (U := U) V T M₀ x)) S.Q := by
  have h := aemeasurable_record S.ae_good_law hτ.1.1
  refine (h.comp_measurable S.measurable_pairMap).congr ?_
  filter_upwards [S.pairMap_eq] with x hx
  show (τ (S.pairMap x).1, (S.pairMap x).1.absolute (τ (S.pairMap x).1)) = _
  rw [hx]; rfl

/-- **The conditional law on one piece.** -/
theorem exists_piece (n : ℕ) (k : ℤ) : ∃ Γ : ℝ × PlaneRay → Fld U, Measurable Γ ∧
    (∀ᵐ x ∂S.Q, lab (rcd τ (ray V T M₀ x)) = (n, k) →
      (ray V T M₀ x).grounded p m (τ (ray V T M₀ x)) (Γ (rcd τ (ray V T M₀ x)))) ∧
    ∀ φ : Test U, ∃ v : ℝ × PlaneRay → ℝ, Measurable v ∧ (∀ y, 0 ≤ v y) ∧
      (∀ᵐ x ∂S.Q, lab (rcd τ (ray V T M₀ x)) = (n, k) →
        greenCov (points U \ (ray V T M₀ x).trace (τ (ray V T M₀ x))) φ φ =
          v (rcd τ (ray V T M₀ x))) ∧
      ∀ C, MeasurableSet C →
        ∫ x, cis (x.2 φ) * ({y | lab y = (n, k)} ∩ C).indicator 1 (rcd τ (ray V T M₀ x)) ∂S.Q =
          ∫ x, charGaussian (Γ (rcd τ (ray V T M₀ x)) φ) (v (rcd τ (ray V T M₀ x))) *
            ({y | lab y = (n, k)} ∩ C).indicator 1 (rcd τ (ray V T M₀ x)) ∂S.Q := by
  have := S.hJ.1
  have hPp : IsProbabilityMeasure (ν.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 this
  set s : ℝ := -(n : ℝ)
  set σ := pull V k s τ
  have hσ : RecordStop (ν.map Prod.fst) PlaneRay.past σ :=
    stop_lift (S.ae_leaves hτ) S.transfer hτ.1 k s
  have hσV : ∀ᵐ x ∂ν, σ x.1 ≤ x.1.exitTime V := Eventually.of_forall fun x => min_le_left _ _
  have hσT : ∀ᵐ x ∂ν, σ x.1 ≤ T := by
    filter_upwards [hσV, S.hleave] with x h1 h2 using h1.trans h2.2
  obtain ⟨M₁, n₁, h₁⟩ := exists_stopData S.hJ hσ
  obtain ⟨M, h⟩ := relift S.hp S.hJ h₁ s hσT k
  obtain ⟨g, hg, hgr, hgφ⟩ := S.exists_stage h hσV
  have hle := S.ae_le_exit hτ
  have hlvl := S.lvl_eq h hσT
  -- the identities on the piece
  have hfwd : ∀ᵐ x ∂S.Q, lab (rcd τ (ray V T M₀ x)) = (n, k) →
      dec p (rcd τ (ray V T M₀ x)) = hist σ x.1 ∧ σ x.1.1 = τ (ray V T M₀ x) ∧
        lvl T M₀ x = k - turn (x.1.1.U (min s (σ x.1.1))) := by
    filter_upwards [hle, S.ae_of_plane S.ae_good_plane] with x h1 h2 h3
    obtain ⟨-, -, h6, h7⟩ := piece_fwd h1 h3
    refine ⟨?_, h6, h7⟩
    unfold ray
    rw [rcd_eq h1, dec_eq p h2]
    show _ = x.1.1.record p.ρ (σ x.1.1)
    rw [show σ x.1.1 = _ from h6]
  refine ⟨fun y => g (dec p y), hg.comp (measurable_dec p), ?_, fun φ => ?_⟩
  · filter_upwards [hfwd, S.ae_of_plane hgr, S.ae_of_plane S.ae_good_plane, S.ae_of_plane S.hJ.2.2.1,
      hle] with x h1 h2 h3 h4 h5 h6
    obtain ⟨h7, h8, h9⟩ := h1 h6
    rw [h7]
    rw [← h9, h8] at h2
    have hsp : SamePast (x.1.1.addIndex (lvl T M₀ x)) (ray V T M₀ x) (x.1.1.exitTime V) :=
      SamePast.absolute _ _
    exact hsp.grounded (h4.2 0).1.1 h3.2.1.continuousOn h5 p h2
  · obtain ⟨v, hv, hv0, hvA, hvC⟩ := hgφ φ
    refine ⟨fun y => v (dec p y), hv.comp (measurable_dec p), fun y => hv0 _, ?_, fun C hC => ?_⟩
    · filter_upwards [hfwd, S.ae_of_plane hvA, hle] with x h1 h2 h5 h6
      obtain ⟨h7, h8, h9⟩ := h1 h6
      rw [h7, ← h2, h8]
      have hsp : SamePast (x.1.1.addIndex (lvl T M₀ x)) (ray V T M₀ x) (x.1.1.exitTime V) :=
        SamePast.absolute _ _
      rw [← hsp.trace h5]; rfl
    · set D : Set (ℝ × PlaneRay) := {y | lab y = (n, k)} ∩ C with hD
      have hDm : MeasurableSet D := (measurable_lab (measurableSet_singleton (n, k))).inter hC
      let w : PlanePair p → ℂ := fun x => D.indicator 1 (prd V k s τ x.1)
      have hw : AEStronglyMeasurable[Fst ν σ] w ν := by
        obtain ⟨g', hg', hgg⟩ := read_lift (ae_good_fst S.hJ) hσ.1 s k
        have h1 : Measurable fun y : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord =>
            D.indicator (1 : ℝ × PlaneRay → ℂ) (y.1, g' (y.1, y.2.1)) :=
          (measurable_one.indicator hDm).comp (measurable_fst.prodMk
            (hg'.comp (measurable_fst.prodMk measurable_snd.fst)))
        refine (aesm_factor (aem_hist S.hp S.hJ hσ) h1).congr ?_
        filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hgg] with x hx
        show D.indicator 1 (σ x.1, g' (σ x.1, x.1.past (σ x.1))) = D.indicator 1 (σ x.1, _)
        rw [← hx]
      have hw1 : ∃ C, ∀ᵐ x ∂ν, ‖w x‖ ≤ C := ⟨1, Eventually.of_forall fun x => by
        show ‖D.indicator 1 _‖ ≤ 1
        by_cases h1 : prd V k s τ x.1 ∈ D
        · rw [indicator_of_mem h1]; simp
        · rw [indicator_of_notMem h1]; simp⟩
      -- the indicator of the piece
      have hind : ∀ᵐ x ∂S.Q, D.indicator (1 : ℝ × PlaneRay → ℂ) (rcd τ (ray V T M₀ x)) =
          w x.1 * sel M x := by
        filter_upwards [hle, hlvl] with x h1 h2
        show _ = D.indicator 1 (prd V k s τ x.1.1) * _
        by_cases h3 : lab (rcd τ (ray V T M₀ x)) = (n, k)
        · obtain ⟨-, -, -, h7⟩ := piece_fwd h1 h3
          have h8 : lev M x = 0 := by
            have h9 : lvl T M₀ x = k - turn (x.1.1.U (min s (σ x.1.1))) := h7
            omega
          rw [show prd V k s τ x.1.1 = rcd τ (ray V T M₀ x) from prd_fwd h1 h3, sel,
            ite_eq_left h8, mul_one]
        · rw [indicator_of_notMem fun h4 => h3 h4.1]
          by_cases h8 : lev M x = 0
          · have h9 : lvl T M₀ x = k - turn (x.1.1.U (min s (σ x.1.1))) := by omega
            rw [indicator_of_notMem, zero_mul]
            intro h4
            have h10 : prd V k s τ x.1.1 = rcd τ (ray V T M₀ x) := prd_bwd h1 h9 h4.1
            exact h3 (h10 ▸ h4.1)
          · rw [sel, ite_eq_right h8, mul_zero]
      have e1 : ∫ x, cis (x.2 φ) * D.indicator 1 (rcd τ (ray V T M₀ x)) ∂S.Q =
          ∫ x, cis (x.2 φ) * (w x.1 * sel M x) ∂S.Q :=
        integral_congr_ae (hind.mono fun x hx => by
          show cis (x.2 φ) * _ = cis (x.2 φ) * _
          rw [hx])
      rw [e1, hvC w hw hw1]
      refine integral_congr_ae ?_
      filter_upwards [hind, hfwd] with x h1 h2
      show _ = charGaussian (g (dec p (rcd τ (ray V T M₀ x))) φ) (v (dec p _)) * _
      rw [← h1]
      by_cases h3 : lab (rcd τ (ray V T M₀ x)) = (n, k)
      · rw [(h2 h3).1]
      · rw [indicator_of_notMem fun h4 => h3 h4.1, mul_zero, mul_zero]

omit hτ in
/-- **The constructed law satisfies the exit prescription.** -/
theorem prescription : ExitPrescription p m V S.law := by
  refine ⟨S.gff_law, S.ae_law (R := fun y => Adm p V y.1) S.ae_adm_ray, fun τ hτ => ?_⟩
  have := S.prob
  choose Γ hΓ hgr hφ using fun i : ℕ × ℤ => S.exists_piece hτ i.1 i.2
  have hR := S.aem_rcd hτ
  have hG := glue_green (P := S.Q) (h := Prod.snd) measurable_snd hR measurable_lab
    (A := fun x => points U \ (ray V T M₀ x).trace (τ (ray V T M₀ x))) hΓ hφ
  have hH := aemeasurable_record S.ae_good_law hτ.1.1
  obtain ⟨g, hg, hgM, hgG⟩ := greenGiven_map S.measurable_pairMap S.std S.std_law hH
    (by filter_upwards [S.pairMap_eq] with x hx; rw [hx]; rfl) measurable_snd (fun _ => rfl)
    (A' := fun y : ExitPair U => points U \ y.1.trace (τ y.1))
    (by filter_upwards [S.pairMap_eq] with x hx; rw [hx]) hG
  refine ⟨fun y => g (τ y.1, y.1.absolute (τ y.1)), ?_, hgG⟩
  refine S.ae_law (R := fun y => y.1.grounded p m (τ y.1) (g (τ y.1, y.1.absolute (τ y.1)))) ?_
  filter_upwards [hgM, ae_all_iff.2 hgr] with x h1 h2
  have h3 := h2 (lab (rcd τ (ray V T M₀ x))) rfl
  have h4 : g (rcd τ (ray V T M₀ x)) = _ := h1.symm
  show (ray V T M₀ x).grounded p m _ (g (rcd τ (ray V T M₀ x)))
  rw [h4]; exact h3

end Setup

end IGBlueprint.Lib.N22_1Fin
