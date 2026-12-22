import IGBlueprint.Lib.N61_2FinCha
import IGBlueprint.Lib.N61_2FinDrp
import IGBlueprint.Lib.N61_2FinWrs
import IGBlueprint.Lib.N51_1FinTreRea
import IGBlueprint.Lib.N49_5FinPth
import IGBlueprint.Lib.N60_1FinScrMap
import IGBlueprint.Lib.N20_1Rotate

/-!
# Node 61.2: `LandStep` from `WordStep`, `JumpStep` and `MoveStep`

A jump of the driver of a circle word is moved to an interior target of a chordal word: the pole becomes the end of the chord. The poles run
through a countable dense set, and `ae_move` carries an almost sure property from one realization of the driver to another.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N61_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole exists_seen Seen)
open InteractingSLE.Sec2.Assembly (PCode enc)

/-! ### Turns -/

/-- The tip turns with the driver. -/
theorem tip_rot {W : Angle} (hW : Continuous W) {t : ℝ≥0} (hg : diskGenerated W t) (c : ℝ) :
    radialTip (fun s => c + W s) t = cis c * radialTip W t := by
  have hn : cis (c + W t) ∉ D := fun h => by
    have := mem_ball_zero_iff.1 h; rw [norm_cis] at this; exact lt_irrefl _ this
  have hs : ∀ z ∈ D, radialInv (fun s => c + W s) t z =
      Classical.epsilon fun x => x ∈ radialDomain (fun s => c + W s) t ∧ radialMap (fun s => c + W s) t x = z := fun z hz => ite_eq_left hz
  have h1 : Tendsto (radialInv W t) (𝓝[D] cis (W t)) (𝓝 (radialTip W t)) :=
    (hg.1 _ (RadSew.mem_closure_D_cis _)).mono subset_closure
  have h2 : Tendsto (fun z => cis (-c) * z) (𝓝[D] cis (c + W t)) (𝓝[D] cis (W t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => N20_1.mem_D_rotate _ hz⟩
    have h3 : cis (-c) * cis (c + W t) = cis (W t) := by rw [← cis_add]; congr 1; ring
    rw [← h3]
    exact ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
  have hne : (𝓝[D] cis (c + W t)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (RadSew.mem_closure_D_cis _)
  show radialInv (fun s => c + W s) t (cis (c + W t)) = _
  refine Eq.trans (ite_eq_right hn) (Tendsto.limUnder_eq (((h1.comp h2).const_mul (cis c)).congr' ?_))
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h4 := N20_1.radialInv_rotate hW (N20_1.mem_D_rotate (-c) hz) c (t := t)
  rw [← mul_assoc, ← cis_add, add_neg_cancel, show cis 0 = 1 by simp [cis], one_mul, hs z hz] at h4
  exact h4.symm

theorem arcW_rot {r : Radial} (hR : Whole r) (c : ℝ) (T : ℝ≥0) : arcW (fun s => c + r.W s) T = (arcW r.W T).map (rotH c) := by
  have h1 : (arcW r.W T).map (rotH c) = Curve.ofFun (rotH c ∘ fun v => pt (radialTip r.W ((T : ℝ) * v).toNNReal)) :=
    N47_2Fin.map_ofFun (hR.cont_arc T) (rotH c).continuous.continuousOn
  rw [h1]
  unfold arcW
  congr 1; funext v
  rw [tip_rot hR.cont (hR.gen _)]; rfl

/-- The jump turns with the curve. -/
theorem land_rot {A : Curve} {w₀ g : ℝ} {M : Set Sph} (c : ℝ) (h : Land A w₀ g M) :
    Land (A.map (rotH c)) (c + w₀) g (rotH c '' M) := by
  obtain ⟨σ, hσ⟩ := exists_seen (c := A) (rotH c).continuous.continuousOn (rotH c).injective.injOn
  have htr : (A.map (rotH c)).trace = rotH c '' A.trace := hσ.trace
  have hpt : rotH c (pt 0) = pt 0 := by rw [rotH_pt, mul_zero]
  have hcp : ∀ x, rotH c (cpt (w₀ + x)) = cpt (c + w₀ + x) := fun x => by rw [rotH_cpt, add_assoc]
  have hin : ∀ (S : Set Sph) (x : Sph), rotH c x ∈ rotH c '' S ↔ x ∈ S := fun S x => (rotH c).injective.mem_set_image
  refine ⟨?_, h.gap, ?_, ?_⟩
  · rw [htr, ← rotH_disc c, ← (rotH c).image_closure]; exact image_mono h.sub
  · obtain ⟨h0, h1, C, hC, h0C, h1C⟩ := h.tog
    rw [N1_1.part_zero_one] at h0 h1 hC
    refine ⟨?_, ?_, rotH c '' C, ?_, ?_, ?_⟩
    · rw [N1_1.part_zero_one, htr, ← hpt, hin]; exact h0
    · rw [N1_1.part_zero_one, htr, ← hcp, hin]; exact h1
    · rw [N1_1.part_zero_one, htr]
      nth_rw 1 [← rotH_disc c]
      rw [← image_sdiff (rotH c).injective]
      exact N60_1Fin.isComp_homeo (rotH c) hC
    · rw [← (rotH c).image_closure, ← hpt, hin]; exact h0C
    · rw [← (rotH c).image_closure, ← hcp, hin]; exact h1C
  · have hv : ∀ x, cpt (c + w₀ + x) ∈ (A.map (rotH c)).run '' Ico 0 1 ↔ cpt (w₀ + x) ∈ A.run '' Ico 0 1 := fun x => by
      rw [image_Ico hσ, ← hcp, hin]
    obtain ⟨ψ, hψ, hO⟩ := h.jump
    refine ⟨ψ, ?_, ?_⟩
    · show (A.map (rotH c)).finish = _
      rw [hσ.finish, hψ, hcp]
    · refine hO.imp ?_ ?_
      · rintro ⟨a, ⟨η, b, d⟩, e⟩
        refine ⟨a, ⟨η, b, fun φ hφ hm => d φ hφ ((hv φ).1 hm)⟩, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨φ, hφ, rfl⟩ := e z hz
        exact ⟨φ, hφ, hcp φ⟩
      · rintro ⟨a, ⟨η, b, d⟩, e⟩
        refine ⟨a, ⟨η, b, fun φ hφ hm => d φ hφ ((hv φ).1 hm)⟩, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨φ, hφ, rfl⟩ := e z hz
        exact ⟨φ, hφ, hcp φ⟩

theorem finish_rot (A : Curve) (c : ℝ) : (A.map (rotH c)).finish = rotH c A.finish := by
  obtain ⟨σ, hσ⟩ := exists_seen (c := A) (rotH c).continuous.continuousOn (rotH c).injective.injOn
  exact hσ.finish

theorem null_rot {N : Region} (hN : circleNull N) (c : ℝ) : circleNull (rotH c '' N) := by
  have h : {t : ℝ | cpt t ∈ rotH c '' N} = (fun t => t + -c) ⁻¹' {t | cpt t ∈ N} := by
    ext t
    show cpt t ∈ rotH c '' N ↔ cpt (t + -c) ∈ N
    rw [show cpt t = rotH c (cpt (t + -c)) by rw [rotH_cpt]; congr 1; ring]
    exact (rotH c).injective.mem_set_image
  show volume {t : ℝ | cpt t ∈ rotH c '' N} = 0
  rw [h, measure_preimage_add_right]; exact hN

/-! ### Another realization -/

/-- **An almost sure property of the driver does not depend on the realization.** -/
theorem ae_move {Ω Ω' : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsFiniteMeasure P]
    {P' : Measure Ω'} {X : Ω → Angle} {Y : Ω' → Angle} (hX : AEMeasurable X P) (hY : AEMeasurable Y P') (hl : P.map X = P'.map Y)
    (hXc : ∀ᵐ o ∂P, Continuous (X o)) (hYc : ∀ᵐ o ∂P', Continuous (Y o)) {p : Angle → Prop} (h : ∀ᵐ o ∂P, p (X o)) : ∀ᵐ o ∂P', p (Y o) := by
  have hm := OneStrong.measurable_enc
  have h1 : ∀ᵐ o ∂P, p (N21_1Pair.decodeAngle (enc (hX.mk X o))) := by
    filter_upwards [hX.ae_eq_mk, hXc, h] with o a1 a2 a3
    rw [← a1, N21_1Pair.decodeAngle_enc a2]; exact a3
  have h2 := AeFactor.ae_map_of_ae (hm.comp hX.measurable_mk) (p := fun x => p (N21_1Pair.decodeAngle x)) h1
  have h3 : P.map (enc ∘ hX.mk X) = P'.map (enc ∘ Y) := by
    rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hY, ← hl, ← Measure.map_congr (hX.ae_eq_mk.symm),
      Measure.map_map hm hX.measurable_mk]
  rw [h3] at h2
  have h4 := ae_of_ae_map (hm.comp_aemeasurable hY) h2
  filter_upwards [h4, hYc] with o a1 a2
  rw [Function.comp_apply, N21_1Pair.decodeAngle_enc a2] at a1; exact a1

/-- A countable set of poles, dense and away from the marks. -/
theorem poles {n : ℕ} (γ : Fin n → ℝ) : ∃ Q : Set ℝ, Q.Countable ∧ Dense Q ∧ ∀ q ∈ Q, ∀ i, γ i ≠ q := by
  obtain ⟨Q, hQ, hd⟩ := TopologicalSpace.exists_countable_dense ℝ
  refine ⟨Q \ range γ, hQ.mono sdiff_subset, hd.sdiff_finite (finite_range γ), fun q hq i e => hq.2 ⟨i, e⟩⟩

/-- **`LandStep`.** -/
theorem landStep (hW : WordStep) (hJ : JumpStep) (hV : MoveStep) : LandStep := by
  intro h35 K ε a b hK hε hb ht h0 hi J f hP hl hc N hN
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨Q, hQ, hQd, hQn⟩ := poles b.gap
  obtain ⟨hfm, hl⟩ := hl
  have key : ∀ q ∈ Q, q ∈ Ioo 0 fullTurn → ∀ᵐ h ∂J, ∀ T M, Land (arcW (f h) T) b.w q M → (∀ i, cpt (b.v i) ∈ M) → (arcW (f h) T).finish ∉ N := by
    intro q hq hqi
    obtain ⟨w, u, hw, hu, har, hmk, hlaw⟩ := hW K ε a b q hK hε hb ht h0 hi hqi (hQn q hq)
    set c := 2 * u.arg - b.w with hcd
    obtain ⟨hm, hL⟩ := N51_1Fin.Tre.law_rad h35 hK hw hu
    have hXm : AEMeasurable (fun g => fun t => (-c) + (N33_1Rep.radialTarget K w u g).W t) (w.field K) :=
      (Measurable.of_eval fun t => (measurable_pi_apply t).const_add _ : Measurable fun W : Angle => fun t => -c + W t).comp_aemeasurable
        (measurable_drv.comp_aemeasurable hm)
    have hsh : Measurable fun W : Angle => fun t => -c + W t := Measurable.of_eval fun t => (measurable_pi_apply t).const_add _
    have hsW : Measurable fun r : Radial => fun t => r.W t + c := Measurable.of_eval fun t => ((measurable_pi_apply t).comp measurable_drv).add_const _
    have hXl : (w.field K).map (fun g => fun t => (-c) + (N33_1Rep.radialTarget K w u g).W t) = J.map f := by
      rw [hl]
      have e1 : (w.field K).map (fun g => fun t => (-c) + (N33_1Rep.radialTarget K w u g).W t) =
          ((radial K 0 (w.circular K u)).map Radial.W).map fun W : Angle => fun t => -c + W t := by
        rw [← hL, AEMeasurable.map_map_of_aemeasurable measurable_drv.aemeasurable hm,
          AEMeasurable.map_map_of_aemeasurable hsh.aemeasurable (measurable_drv.comp_aemeasurable hm)]
        rfl
      rw [e1, hlaw, Measure.map_map hsh hsW]
      congr 1; funext r t
      show -c + (r.W t + c) = r.W t
      ring
    have hPw : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
    refine ae_move hXm hfm hXl ?_ hc (p := fun W => ∀ T M, Land (arcW W T) b.w q M → (∀ i, cpt (b.v i) ∈ M) → (arcW W T).finish ∉ N) ?_
    · filter_upwards [N49_5Fin.whole_ae h35 hK hw hu] with g hg
      exact continuous_const.add hg.1.cont
    · filter_upwards [N49_5Fin.whole_ae h35 hK hw hu, hJ h35 K w u hK hw hu _ (null_rot hN c)] with g hg hg' T M hL hM hf
      have hback : (arcW (fun s => -c + (N33_1Rep.radialTarget K w u g).W s) T).map (rotH c) = arcW (N33_1Rep.radialTarget K w u g).W T := by
        rw [arcW_rot hg.1, N17_2Chart.map_map (K := univ) (L := univ) isCompact_univ isCompact_univ (subset_univ _)
          (rotH (-c)).continuous.continuousOn (mapsTo_univ _ _) (rotH c).continuous.continuousOn]
        have e : rotH c ∘ rotH (-c) = id := by
          funext x
          induction x using OnePoint.rec with
          | infty => rfl
          | coe z =>
            show rotH c (rotH (-c) (pt z)) = pt z
            rw [rotH_pt, rotH_pt, ← mul_assoc, ← cis_add, add_neg_cancel]; simp [cis]
        rw [e]; exact N33_1Fin.map_id_curve _
      have h1 := land_rot c hL
      rw [hback, show c + b.w = 2 * u.arg by rw [hcd]; ring, show q = fullTurn - 2 * u.arg by rw [har]; ring] at h1
      refine hg' T _ h1 (fun x hx hx0 => ?_) ?_
      · obtain ⟨i, hi⟩ := hmk x hx hx0
        exact ⟨cpt (b.v i), hM i, by rw [hi, rotH_cpt, add_comm]⟩
      · rw [← hback, finish_rot]; exact mem_image_of_mem _ hf
  have key' : ∀ᵐ h ∂J, ∀ q ∈ Q, q ∈ Ioo 0 fullTurn → ∀ T M, Land (arcW (f h) T) b.w q M → (∀ i, cpt (b.v i) ∈ M) → (arcW (f h) T).finish ∉ N := by
    refine (ae_ball_iff hQ).2 fun q hq => ?_
    by_cases hqi : q ∈ Ioo 0 fullTurn
    · filter_upwards [key q hq hqi] with h hh _ using hh
    · exact ae_of_all _ fun _ h => absurd h hqi
  filter_upwards [key'] with h hh T g M A hL hM
  have h1 := hV A b.w g M hL
  obtain ⟨V, hV1, hV2, hV3⟩ := mem_nhds_iff.1 h1
  obtain ⟨q, hqV, hq⟩ := hQd.inter_open_nonempty V hV2 ⟨g, hV3⟩
  have hqL := hV1 hqV
  exact hh q hq hqL.gap T M hqL hM

end IGBlueprint.Lib.N61_2Fin
