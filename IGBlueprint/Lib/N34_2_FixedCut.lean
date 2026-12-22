import IGBlueprint.Lib.N34_2_SelectedScalar
import IGBlueprint.Lib.N34_2_SelectedProjection
import IGBlueprint.Lib.N34_2_Winner
import IGBlueprint.Lib.N34_2_WinnerLimit
import IGBlueprint.Lib.N34_2_TailRead
import IGBlueprint.Lib.N34_2_SurveyProbability
import IGBlueprint.Lib.N34_2_TimeLimits
import IGBlueprint.Lib.N34_2_DriverNoise
import IGBlueprint.Lib.N34_2_PastRead
import IGBlueprint.Lib.N34_2_WinnerPass
import IGBlueprint.Lib.N27_1DiskCongr

/-!
Card 17 of node 34.2: the projection test and the scalar law at a fixed time after visit `j`,
obtained from the finite winners by passing to right limits.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical Distributions

namespace IGBlueprint.Lib.N34_2

open LQGMetric
open IGBlueprint.Lib.N21_1Pair
open InteractingSLE.Sec2.Assembly (PCode enc)

variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

set_option maxHeartbeats 1000000 in
theorem FixedCut (hp : p.good) (hK : 4 < p.q) (hr : p.P/2 ≤ p.r) (P : Measure Ω)
    (d : InwardSurvey p Ω Y) (hd : d.valid P) (ht : d.tests P) (j : ℕ) (t : ℝ≥0)
    (X : Ω → Fld dWin) (hXm : Measurable X) (hXe : X =ᵐ[d.law P j] d.chart j) :
    let Q := d.law P j
    let R := fun x => (d.Z j x,(d.tail j x).past t)
    ProjectionTest (Q) (readSigma Q R) X 0 (fun x => (d.tail j x).dom t) ∧
       ∀ φ : DiskTest, ∀ᵐ x ∂(Q), tsupport φ ⊆ (fun x => (d.tail j x).dom t) x →
         condExp (readSigma Q R) (Q) (fun y => cis ((d.chart j) y φ)) x =
           charGaussian (against ((fun x => (d.tail j x).survivorMean (d.Z j x).2.2 p.q p.b
             (p.C+p.P) t) x) φ) (greenCov ((fun x => (d.tail j x).dom t) x) φ φ) := by
  intro Q R
  let mΩ : MeasurableSpace Ω := by assumption
  obtain ⟨hPprob, hlawfin⟩ := SurveyProbability hp P d hd
  have : IsProbabilityMeasure P := hPprob
  have : IsFiniteMeasure Q := hlawfin j
  have hZj : AEMeasurable (d.Z j) Q := (hd.2.2 j).2.1
  have hR : AEMeasurable R Q :=
    hZj.prodMk ((measurable_past t).comp_aemeasurable (TailRead P d hd j))
  set R' := hR.mk R with hR'
  have hR'm : Measurable R' := hR.measurable_mk
  have hR'e : R =ᵐ[Q] R' := hR.ae_eq_mk
  set G := readSigma Q R with hG
  letI : MeasurableSpace Ω := mΩ
  have hGle : G ≤ mΩ := readSigma_le Q R
  have hR'G : Measurable[G] R' := measurable_readSigma_version Q hR'm hR'e
  set κ := fun x => (R' x).2 with hκ
  have hκG : Measurable[G] κ := measurable_snd.comp hR'G
  -- the winner sets
  set E : ℕ → ℕ → Set Ω := fun n i => {x | x ∈ d.active j ∧ x ∈ d.active i ∧
      d.s j x + t < d.s i x ∧
      ∀ l ≤ n, x ∈ d.active l → d.s j x + t < d.s l x →
        d.time i x < d.time l x ∨ (d.time i x = d.time l x ∧ i ≤ l)} with hEdef
  have hEn (n i : ℕ) (hi : i ≤ n) : NullMeasurableSet (E n i) P := by
    obtain ⟨⟨B, hB, hBE⟩, -⟩ := Winner P d hd j t n i hi
    have hZi : AEMeasurable (d.Z i) (d.law P i) := (hd.2.2 i).2.1
    have hEi : E n i ⊆ d.active i := fun x hx => hx.2.1
    obtain ⟨T, hT, rfl⟩ := hB
    have h1 : NullMeasurableSet (d.Z i ⁻¹' T) (d.law P i) := hZi.nullMeasurableSet_preimage hT
    have h2 : NullMeasurableSet (E n i) (d.law P i) := h1.congr (Filter.EventuallyEq.symm
      (by filter_upwards [hBE] with x hx using propext hx))
    obtain ⟨B', hBm, hBe⟩ := h2
    have hact : NullMeasurableSet (d.active i) P := (hd.2.2 i).1
    have h3 : E n i =ᵐ[P] (B' ∩ d.active i : Set Ω) := by
      have h4 := (ae_restrict_iff'₀ hact).1 (show ∀ᵐ x ∂P.restrict (d.active i),
        (x ∈ E n i) = (x ∈ B') from hBe)
      filter_upwards [h4] with x hx
      refine propext ⟨fun h => ?_, fun h => ?_⟩
      · exact ⟨(hx (hEi h)) ▸ h, hEi h⟩
      · exact (hx h.2).symm ▸ h.1
    exact (hBm.nullMeasurableSet.inter hact).congr h3.symm
  set E' : ℕ → ℕ → Set Ω := fun n i => toMeasurable P (E n i) with hE'def
  have hE'm (n i : ℕ) : MeasurableSet (E' n i) := measurableSet_toMeasurable _ _
  have hE'e (n i : ℕ) (hi : i ≤ n) : E' n i =ᵐ[P] E n i := (hEn n i hi).toMeasurable_ae_eq
  have hE'P : ∀ᵐ x ∂P, ∀ n i, i ≤ n → (x ∈ E' n i ↔ x ∈ E n i) := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro i
    by_cases hi : i ≤ n
    · filter_upwards [hE'e n i hi] with x hx _
      exact Iff.of_eq hx
    · exact ae_of_all _ fun x h => (hi h).elim
  have hQP : Q ≪ P := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hres (n i : ℕ) (hi : i ≤ n) : Q.restrict (E' n i) = P.restrict (E n i) := by
    change (P.restrict (d.active j)).restrict (E' n i) = _
    rw [Measure.restrict_restrict (hE'm n i)]
    refine Measure.restrict_congr_set ?_
    have h : (E n i ∩ d.active j : Set Ω) = E n i := inter_eq_left.2 fun x hx => hx.1
    exact ((hE'e n i hi).inter (ae_eq_refl (d.active j))).trans (Filter.EventuallyEq.of_eq h)
  have hdisj : ∀ᵐ x ∂Q, ∀ n i k, i ≤ n → k ≤ n → x ∈ E' n i → x ∈ E' n k → i = k := by
    filter_upwards [hQP.ae_le hE'P] with x hx n i k hi hk hxi hxk
    have h1 := (hx n i hi).1 hxi
    have h2 := (hx n k hk).1 hxk
    have a := h1.2.2.2 k hk h2.2.1 h2.2.2.1
    have b := h2.2.2.2 i hi h1.2.1 h1.2.2.1
    rcases a with a | ⟨a, a'⟩ <;> rcases b with b | ⟨b, b'⟩
    · exact absurd (a.trans b) (lt_irrefl _)
    · exact absurd (b ▸ a) (lt_irrefl _)
    · exact absurd (a ▸ b) (lt_irrefl _)
    · exact le_antisymm a' b'
  -- recovery of the data of visit `j` from visit `i`
  have hGJ (n i : ℕ) (hi : i ≤ n) : G ≤ readSigma (P.restrict (E n i)) (d.Z i) := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro A ⟨hA, B, hB, hAB⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨hA, ?_⟩
    obtain ⟨T, hT, rfl⟩ := hB
    obtain ⟨-, -, g, hg, hge⟩ := Winner P d hd j t n i hi
    have hle : P.restrict (E n i) ≪ Q :=
      Measure.absolutelyContinuous_of_le (Measure.restrict_mono (fun x hx => hx.1) le_rfl)
    refine ⟨d.Z i ⁻¹' ((fun z => ((g z).1, (g z).2.1)) ⁻¹' T),
      ⟨_, (hg.fst.prodMk hg.snd.fst) hT, rfl⟩, ?_⟩
    filter_upwards [hle.ae_le hAB, hge] with x hx hgx
    rw [hx]
    change R x ∈ T ↔ ((g (d.Z i x)).1, (g (d.Z i x)).2.1) ∈ T
    rw [hgx]
  -- continuity of the tail paths
  have htail : ∀ᵐ x ∂Q, Continuous (d.tail j x).W ∧ ∀ l, Continuous ((d.tail j x).V l) := by
    have hch : ∀ᵐ x ∂Q, (d.e x).chain := hQP.ae_le (hd.2.1.mono fun x hx => hx.1)
    filter_upwards [hch] with x hx
    have hw : Continuous (d.e x).w := continuousOn_univ.1 hx.2.1.1
    have hv : Continuous (d.e x).v := continuousOn_univ.1 hx.2.1.2.1
    have hc : ∀ g : ℝ → ℝ, Continuous g →
        Continuous fun u : ℝ≥0 => g (d.s j x + u) + (d.turn j x : ℝ)*fullTurn := fun g hg =>
      (hg.comp (continuous_const.add NNReal.continuous_coe)).add continuous_const
    refine ⟨hc _ hw, fun l => ?_⟩
    by_cases hl : l = 0
    · subst hl; exact hc _ hv
    · have : (d.tail j x).V l = fun _ => 0 := by
        funext u; exact if_neg hl
      rw [this]; exact continuous_const
  -- the radial path read from the record
  set code : Angle × (ℕ → Angle) × ℝ≥0∞ → RadialCode :=
    fun a => (enc a.1, (fun i => enc (a.2.1 i), a.2.2)) with hcode
  have hcodem : Measurable code := by
    refine (IGBlueprint.Lib.OneStrong.measurable_enc.comp measurable_fst).prodMk
      ((Measurable.of_eval fun i => ?_).prodMk measurable_snd.snd)
    exact IGBlueprint.Lib.OneStrong.measurable_enc.comp
      ((measurable_pi_apply i).comp measurable_snd.fst)
  have hrad : ∀ᵐ x ∂Q, Continuous (decodeRadial (code (κ x))).W ∧
      EqOn (decodeRadial (code (κ x))).W (d.tail j x).W (Iic t) ∧
      (∀ i, EqOn ((decodeRadial (code (κ x))).V i) ((d.tail j x).V i) (Iic t)) := by
    filter_upwards [hR'e, htail] with x hx hc
    have he : κ x = (d.tail j x).past t := (congrArg Prod.snd hx).symm
    have hW : Continuous fun s => (d.tail j x).W (min t s) :=
      hc.1.comp (continuous_const.min continuous_id)
    have hV (i : ℕ) : Continuous fun s => (d.tail j x).V i (min t s) :=
      (hc.2 i).comp (continuous_const.min continuous_id)
    have hW' : (decodeRadial (code (κ x))).W = fun s => (d.tail j x).W (min t s) := by
      rw [he]; exact decodeAngle_enc hW
    have hV' (i : ℕ) : (decodeRadial (code (κ x))).V i = fun s => (d.tail j x).V i (min t s) := by
      rw [he]; exact decodeAngle_enc (hV i)
    refine ⟨continuous_decodeAngle _, fun s hs => ?_, fun i s hs => ?_⟩
    · rw [hW']; dsimp only; rw [min_eq_right (mem_Iic.1 hs)]
    · rw [hV']; dsimp only; rw [min_eq_right (mem_Iic.1 hs)]
  -- the domain event at time `t`
  have hBm (K : Set ℂ) (hKc : IsCompact K) :
      MeasurableSet {a : Angle × (ℕ → Angle) × ℝ≥0∞ |
        K ⊆ radialDomain (decodeAngle (enc a.1)) t} :=
    (measurableSet_compact_radialDomain t K hKc).preimage
      (IGBlueprint.Lib.OneStrong.measurable_enc.comp measurable_fst)
  have hSiff : ∀ᵐ x ∂Q, ∀ K : Set ℂ,
      (K ⊆ radialDomain (decodeAngle (enc (κ x).1)) t ↔ K ⊆ (d.tail j x).dom t) := by
    filter_upwards [hrad] with x hx K
    have h : radialDomain (decodeAngle (enc (κ x).1)) t = (d.tail j x).dom t :=
      N27_1.DiskCongr.radialDomain_congr hx.2.1
    rw [h]
  -- a finite winner arbitrarily close to the fixed time, with the test still alive
  have hwin : ∀ᵐ x ∂Q, ∀ K : Set ℂ, IsCompact K → K ⊆ (d.tail j x).dom t →
      ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ n in atTop, ∃ i, i ≤ n ∧ x ∈ E' n i ∧
        t ≤ (d.s i x - d.s j x).toNNReal ∧ (d.s i x - d.s j x).toNNReal < t + δ ∧
        K ⊆ (d.tail j x).dom ((d.s i x - d.s j x).toNNReal) := by
    filter_upwards [WinnerLimit P d hd j t, hQP.ae_le hE'P, htail]
      with x hx hxE hc K hKc hsub δ hδ
    obtain ⟨T, htT, hT⟩ := radial_persist hc.1 hKc hsub
    have hm : (0 : ℝ) < min (δ : ℝ) ((T : ℝ) - t) :=
      lt_min (NNReal.coe_pos.2 hδ) (sub_pos.2 (NNReal.coe_lt_coe.2 htT))
    filter_upwards [hx _ hm] with n hn
    obtain ⟨i, ⟨hi, hmem, hlt⟩, -⟩ := hn
    have h1 : d.s j x + t < d.s i x := hmem.2.2.1
    have h0 : (0 : ℝ) ≤ d.s i x - d.s j x := by linarith [t.coe_nonneg]
    have hu : (((d.s i x - d.s j x).toNNReal : ℝ≥0) : ℝ) = d.s i x - d.s j x :=
      Real.coe_toNNReal _ h0
    have hmin1 := min_le_left (δ : ℝ) ((T : ℝ) - t)
    have hmin2 := min_le_right (δ : ℝ) ((T : ℝ) - t)
    have htu : t ≤ (d.s i x - d.s j x).toNNReal := by
      rw [← NNReal.coe_le_coe, hu]; linarith
    have huT : (d.s i x - d.s j x).toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, hu]; linarith
    refine ⟨i, hi, (hxE n i hi).2 hmem, htu, ?_, ?_⟩
    · rw [← NNReal.coe_lt_coe, hu, NNReal.coe_add]; linarith
    · exact hT.trans (radial_dom_subset_before huT)
  have hXc : ∀ᵐ x ∂Q, X x = d.chart j x := hXe
  refine ⟨?_, ?_⟩
  · -- the projection test
    intro nn v hv a
    set Yf : Ω → ℂ := fun x => cis (∑ i, a i * coefficients v 0 (X x) i) with hYf
    change ∀ᵐ x ∂Q, (∀ i, tsupport (v i) ⊆ (d.tail j x).dom t) →
      (Q[Yf|G ⊔ observed (remainder v 0 ∘ X)]) x = charGaussian 0 (∑ i, (a i)^2)
    have hXr : Measurable fun x => remainder v 0 (X x) := by
      have h : Measurable (remainder v 0 : DiskField → DiskField) := by
        refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
        have he : (fun h : DiskField => remainder v 0 h φ) =
            fun h => h φ - ∑ i, coefficients v 0 h i * regular dWin (v i) φ := by
          funext h
          unfold remainder
          rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply]
          rfl
        rw [he]
        refine (LQGMetric.measurable_distOn_apply _).sub
          (Finset.measurable_sum _ fun i _ => Measurable.mul_const ?_ _)
        exact (LQGMetric.measurable_distOn_apply _).comp
          (IGBlueprint.Lib.N25_2.measurable_sub_fld _)
      exact h.comp hXm
    have hYm : Measurable Yf := by
      have hc : Continuous cis := by unfold cis; fun_prop
      refine hc.measurable.comp (Finset.measurable_sum _ fun i _ => Measurable.const_mul ?_ _)
      have h : Measurable fun h : DiskField => coefficients v 0 h i :=
        (LQGMetric.measurable_distOn_apply _).comp (IGBlueprint.Lib.N25_2.measurable_sub_fld _)
      exact h.comp hXm
    have hYb (x : Ω) : ‖Yf x‖ ≤ 1 := by
      change ‖cis _‖ ≤ 1
      unfold cis
      rw [Complex.norm_exp_ofReal_mul_I]
    set K : Set ℂ := ⋃ k, tsupport (v k) with hKdef
    have hKc : IsCompact K := isCompact_iUnion fun k => (v k).hasCompactSupport.isCompact
    set S := {x | K ⊆ radialDomain (decodeAngle (enc (κ x).1)) t} with hSdef
    have hSG : MeasurableSet[G] S := hκG (hBm K hKc)
    have hJle : G ⊔ observed (remainder v 0 ∘ X) ≤ mΩ := sup_le hGle hXr.comap_le
    have hfix : ∀ᵐ x ∂Q, x ∈ S →
        (Q[Yf|G ⊔ observed (remainder v 0 ∘ X)]) x = charGaussian 0 (∑ i, (a i)^2) := by
      refine condExp_of_winners' (G ⊔ observed (remainder v 0 ∘ X)) Q hJle Yf
        (fun _ => charGaussian 0 (∑ i, (a i)^2)) hYm.aestronglyMeasurable hYb
        stronglyMeasurable_const S ((le_sup_left : G ≤ _) _ hSG) E' (fun n i _ => hE'm n i) hdisj
        (fun n i => readSigma (P.restrict (E n i)) (d.Z i) ⊔ observed (remainder v 0 ∘ X))
        (fun n i _ => sup_le (readSigma_le _ _) hXr.comap_le)
        (fun n i hi => sup_le_sup_right (hGJ n i hi) _)
        (fun n i x => ∀ k, tsupport (v k) ⊆
          (d.tail j x).dom ((d.s i x - d.s j x).toNNReal))
        (fun _ _ _ => charGaussian 0 (∑ i, (a i)^2)) (fun n i hi => ?_) ?_
      · rw [hres n i hi]
        exact SelectedProjection hp hK hr P d hd ht j t n i hi X hXm hXe nn v hv a
      filter_upwards [hwin, hSiff] with x hx hxS hmem ε hε
      have hsub : K ⊆ (d.tail j x).dom t := (hxS K).1 hmem
      filter_upwards [hx K hKc hsub 1 one_pos] with n hn
      obtain ⟨i, hi, hxi, -, -, hK'⟩ := hn
      refine ⟨i, hi, hxi, fun k => ?_, by simpa using hε⟩
      exact (subset_iUnion (fun k => tsupport (v k)) k).trans hK'
    filter_upwards [hfix, hSiff] with x hx hxS hA
    exact hx ((hxS K).2 (iUnion_subset hA))
  · -- the scalar law
    intro φ
    set K : Set ℂ := tsupport φ with hKdef
    have hKc : IsCompact K := φ.hasCompactSupport.isCompact
    set Yf : Ω → ℂ := fun x => cis (X x φ) with hYf
    have hYm : Measurable Yf := by
      have hc : Continuous cis := by unfold cis; fun_prop
      exact hc.measurable.comp ((LQGMetric.measurable_distOn_apply _).comp hXm)
    have hYb (x : Ω) : ‖Yf x‖ ≤ 1 := by
      change ‖cis _‖ ≤ 1
      unfold cis
      rw [Complex.norm_exp_ofReal_mul_I]
    choose Rm hRm hRv using fun w => IGBlueprint.Lib.N21_2.exists_reciprocal_survivor_read p t w
    set B : Set (Angle × (ℕ → Angle) × ℝ≥0∞) :=
      {a | K ⊆ radialDomain (decodeAngle (enc a.1)) t} with hBdef
    have hB : MeasurableSet B := hBm K hKc
    set f : (Angle × (ℕ → Angle) × ℝ≥0∞) → ℂ → ℝ := fun a w =>
      if a ∈ B ∧ w ∈ K then (Rm w (decodeRadial (code a)) + p.P) * φ w else 0 with hfdef
    have hshift : ∀ (r : Radial) (c : CircleWord) (u : ℝ≥0) (w : ℂ),
        r.survivorMean c p.q p.b (p.C+p.P) u w = r.survivorMean c p.q p.b p.C u w + p.P := by
      intro r c u w
      unfold Radial.survivorMean CircleWord.harmonic
      ring
    have hfeq : ∀ a, a ∈ B → ∀ c₁ c₂ : ℝ, f a = fun w =>
        (decodeRadial (code a)).survivorMean (CircleWord.reciprocal c₁ c₂ p.ρ) p.q p.b
          (p.C+p.P) t w * φ w := by
      intro a ha c₁ c₂
      funext w
      by_cases hw : w ∈ K
      · have hw' : w ∈ (decodeRadial (code a)).dom t := ha hw
        have hc : Continuous (decodeRadial (code a)).W := continuous_decodeAngle _
        simp only [hfdef]
        rw [if_pos ⟨ha, hw⟩, hRv w _ hc hw' c₁ c₂, hshift]
      · simp only [hfdef]
        rw [if_neg (fun h => hw h.2), image_eq_zero_of_notMem_tsupport hw, mul_zero]
    have hfc (a) : Continuous (f a) := by
      by_cases ha : a ∈ B
      · rw [hfeq a ha 0 0]
        have hc : Continuous (decodeRadial (code a)).W := continuous_decodeAngle _
        have hU : IsOpen ((decodeRadial (code a)).dom t) :=
          RadGen.isOpen_radialDomain (hc.comp continuous_real_toNNReal).continuousOn
        have hh := N21_1Pair.survivorMean_harmonic (decodeRadial (code a)) hc
          (CircleWord.reciprocal 0 0 p.ρ) p.q p.b (p.C+p.P) t
        exact continuous_mul_of_tsupport hU
          (fun w hw => (hh w hw).1.continuousAt.continuousWithinAt) φ.continuous ha
      · have : f a = fun _ => 0 := by
          funext w
          exact if_neg (fun h => ha h.1)
        rw [this]; exact continuous_const
    have hfm (w : ℂ) : Measurable fun a => f a w := by
      refine Measurable.ite (hB.inter (MeasurableSet.const (w ∈ K))) ?_ measurable_const
      exact (((hRm w).comp (measurable_decodeRadial.comp hcodem)).add_const _).mul_const _
    have hMm : Measurable fun a => ∫ w, f a w := measurable_integral_family _ hfc hfm
    set Cf : (Angle × (ℕ → Angle) × ℝ≥0∞) → ℂ := fun a =>
      if a ∈ B then charGaussian (∫ w, f a w) (energyRead t φ (enc a.1)) else 0 with hCf
    have hCm : Measurable Cf := by
      have hc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
        unfold charGaussian; fun_prop
      refine Measurable.ite hB (hc.measurable.comp (hMm.prodMk
        ((measurable_energyRead t φ).comp
          (IGBlueprint.Lib.OneStrong.measurable_enc.comp measurable_fst)))) measurable_const
    set S := {x | K ⊆ radialDomain (decodeAngle (enc (κ x).1)) t} with hSdef
    have hSG : MeasurableSet[G] S := hκG hB
    set F : Ω → ℝ≥0 → ℂ := fun x u => charGaussian (against ((d.tail j x).survivorMean
      (d.Z j x).2.2 p.q p.b (p.C+p.P) u) φ) (greenCov ((d.tail j x).dom u) φ φ) with hF
    have hcF : ∀ᵐ x ∂Q, x ∈ S → Cf (κ x) = F x t := by
      filter_upwards [hrad, hSiff] with x hx hxS hmem
      have hsub : K ⊆ (d.tail j x).dom t := (hxS K).1 hmem
      have hκB : κ x ∈ B := hmem
      have hdom : radialDomain (decodeAngle (enc (κ x).1)) t = (d.tail j x).dom t :=
        N27_1.DiskCongr.radialDomain_congr hx.2.1
      have hmean : (∫ w, f (κ x) w) = against ((d.tail j x).survivorMean
          (d.Z j x).2.2 p.q p.b (p.C+p.P) t) φ := by
        have hword : (d.Z j x).2.2 = CircleWord.reciprocal
            ((d.e x).w (d.s j x) + (d.turn j x : ℝ)*fullTurn)
            ((d.e x).v (d.s j x) + (d.turn j x : ℝ)*fullTurn) p.ρ := rfl
        rw [hword, hfeq (κ x) hκB ((d.e x).w (d.s j x) + (d.turn j x : ℝ)*fullTurn)
          ((d.e x).v (d.s j x) + (d.turn j x : ℝ)*fullTurn)]
        have hcongr : ∀ c : CircleWord, (decodeRadial (code (κ x))).survivorMean c p.q p.b
            (p.C+p.P) t = (d.tail j x).survivorMean c p.q p.b (p.C+p.P) t := by
          intro c
          have hD : (decodeRadial (code (κ x))).dom t = (d.tail j x).dom t :=
            N27_1.DiskCongr.radialDomain_congr hx.2.1
          have hg : (decodeRadial (code (κ x))).g t = (d.tail j x).g t :=
            N27_1.DiskCongr.radialMap_congr hx.2.1
          have hat : (decodeRadial (code (κ x))).atCut c t = (d.tail j x).atCut c t := by
            unfold Radial.atCut
            simp only [hx.2.1 (self_mem_Iic), fun i => hx.2.2 i (self_mem_Iic)]
          funext w
          unfold Radial.survivorMean
          rw [hD, hg, hat]
        unfold against
        rw [hcongr]
      simp only [hCf, hF]
      rw [if_pos hκB, hmean, energyRead_eq hmem, hdom]
    have hfix : ∀ᵐ x ∂Q, x ∈ S → (Q[Yf|G]) x = Cf (κ x) := by
      refine condExp_of_winners' G Q hGle Yf (fun x => Cf (κ x)) hYm.aestronglyMeasurable hYb
        (hCm.comp hκG).stronglyMeasurable S hSG E' (fun n i _ => hE'm n i) hdisj
        (fun n i => readSigma (P.restrict (E n i)) (d.Z i)) (fun n i _ => readSigma_le _ _) hGJ
        (fun n i x => K ⊆ (d.tail j x).dom ((d.s i x - d.s j x).toNNReal))
        (fun n i x => F x ((d.s i x - d.s j x).toNNReal)) (fun n i hi => ?_) ?_
      · rw [hres n i hi]
        have hle : P.restrict (E n i) ≪ Q :=
          Measure.absolutelyContinuous_of_le (Measure.restrict_mono (fun x hx => hx.1) le_rfl)
        have hYc : Yf =ᵐ[P.restrict (E n i)] fun y => cis (d.chart j y φ) := by
          filter_upwards [hle.ae_le hXc] with x hx
          simp only [hYf, hx]
        have h16 := SelectedScalar hp hK hr P d hd ht j t n i hi φ
        filter_upwards [h16, condExp_congr_ae (m := readSigma (P.restrict (E n i)) (d.Z i)) hYc]
          with x hx hc hsub
        rw [hc]
        exact hx hsub
      filter_upwards [hwin, hSiff, hcF, htail] with x hx hxS hcx hc hmem ε hε
      have hsub : K ⊆ (d.tail j x).dom t := (hxS K).1 hmem
      have hFt : Tendsto (F x) (𝓝[Ici t] t) (𝓝 (F x t)) := by
        refine tendsto_of_seq_tendsto fun u hu => ?_
        obtain ⟨hu1, hu2⟩ := tendsto_nhdsWithin_iff.1 hu
        set s : ℕ → ℝ≥0 := fun n => max t (u n) with hs
        have hsl : Tendsto s atTop (𝓝 t) := by
          have h := (tendsto_const_nhds (x := t)).max hu1
          simpa only [max_self] using h
        have hlim := radial_right_limits (d.tail j x) (d.Z j x).2.2 p.q p.b (p.C+p.P) hc φ
          hsub hsl (fun n => le_max_left _ _)
        have hcg : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
          unfold charGaussian; fun_prop
        have h := (hcg.tendsto _).comp (hlim.2.1.prodMk_nhds hlim.2.2)
        refine h.congr' ?_
        filter_upwards [hu2] with n hn
        change F x (max t (u n)) = F x (u n)
        rw [max_eq_right (mem_Ici.1 hn)]
      have hev : ∀ᶠ u in 𝓝[Ici t] t, ‖F x u - F x t‖ < ε := by
        filter_upwards [Metric.tendsto_nhds.1 hFt ε hε] with u hu
        rwa [dist_eq_norm] at hu
      obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
      have hδ : (0 : ℝ≥0) < η.toNNReal := Real.toNNReal_pos.2 hη
      filter_upwards [hx K hKc hsub _ hδ] with n hn
      obtain ⟨i, hi, hxi, htu, hlt, hK'⟩ := hn
      refine ⟨i, hi, hxi, hK', ?_⟩
      rw [hcx hmem]
      refine hball ⟨?_, htu⟩
      rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 htu))]
      have h := NNReal.coe_lt_coe.2 hlt
      rw [NNReal.coe_add, Real.coe_toNNReal _ hη.le] at h
      linarith
    have hYc : Yf =ᵐ[Q] fun y => cis (d.chart j y φ) := by
      filter_upwards [hXc] with x hx
      simp only [hYf, hx]
    filter_upwards [hfix, hSiff, hcF, condExp_congr_ae (m := G) hYc] with x hx hxS hcx hc hsub
    have hmem : x ∈ S := (hxS K).2 hsub
    rw [← hc, hx hmem, hcx hmem]

end IGBlueprint.Lib.N34_2
