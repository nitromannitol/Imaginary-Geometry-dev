import IGBlueprint.Lib.ChordLaunchSeparation
import IGBlueprint.Lib.N6_3Seeded
import IGBlueprint.Lib.N6_2Germ
import IGBlueprint.Lib.N6_2Parts
import IGBlueprint.Lib.N1_1Lift
import InteractingSLE.Spec.Supplement.CounterflowSeedGerm
import InteractingSLE.Spec.Restart.FCK2TermZero
import InteractingSLE.Frozen.Spec.IsIntegratedSLEEvolution_ae_exists_isGeneratingTrace
import QuantumZipper.Proofs.RS.GenerationBasic

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_1

open IGBlueprint InteractingSLE InteractingSLE.CfNoReturn

universe u

/-! ### The germ of the driver -/

/-- **IG I, Theorem 1.3 for the two-seed word.** -/
theorem complete_twoSeed {κ : ℝ} (hκ : 0 < κ) (rL rR : ℝ) :
    LP.IsCompleteForceWord.{u} κ LP.twoSeedXL LP.twoSeedXR (fun _ => rL) (fun _ => rR) := by
  intro Ω mΩ P _ 𝓕 W VL VR B ζ hE
  filter_upwards [IsIntegratedSLEEvolution.ae_exists_isGeneratingTrace hκ
    ⟨fun _ _ _ => le_rfl, fun _ => le_rfl, fun _ _ _ => le_rfl, fun _ => le_rfl⟩ hE] with ω h
  exact h.2

/-- The germ property, carried by a continuous driver from `0` agreeing near `0`. -/
def GermRep (κ SL SR : ℝ) (w : ℝ≥0 → ℝ) : Prop :=
  ∃ w₀ : ℝ≥0 → ℝ, Continuous w₀ ∧ w₀ 0 = 0 ∧ (∃ ε : ℝ≥0, 0 < ε ∧ ∀ s, s < ε → w₀ s = w s) ∧
    DriverGerm κ SL SR w₀

theorem germRep_congr {κ SL SR : ℝ} {w w' : ℝ≥0 → ℝ}
    (hag : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s : ℝ≥0, s < ε → w s = w' s) (h : GermRep κ SL SR w) :
    GermRep κ SL SR w' := by
  obtain ⟨w₀, h1, h2, ⟨ε, hε, h3⟩, h4⟩ := h
  obtain ⟨δ, hδ, hag⟩ := hag
  exact ⟨w₀, h1, h2, ⟨min ε δ, lt_min hε hδ, fun s hs =>
    (h3 s (hs.trans_le (min_le_left _ _))).trans (hag s (hs.trans_le (min_le_right _ _)))⟩, h4⟩

/-- **The germ of the driver at `κ > 4`** for an evolution with a mark at `0` on each side. -/
theorem ae_driverGerm {K : ℝ} (hK : 4 < K) {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} (hF : IsOrderedForceWord xL xR) {pL : Fin nL}
    {pR : Fin nR} (hpL : xL pL = 0) (hpR : xR pR = 0)
    (hthr : ¬ ForceWord.ThresholdCondition ρL ρR 0 xL xR)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : IsIntegratedSLEEvolution K xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hc : ∀ᵐ ω ∂P, (Continuous fun t => W t ω) ∧ W 0 ω = 0) :
    ∀ᵐ ω ∂P, DriverGerm K (seedWeightL xL ρL) (seedWeightR xR ρR) (fun t => W t ω) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨hsL, hsR⟩ := (Sec2.not_thr_iff_seedSum xL xR ρL ρR).1 hthr
  have hG := N6_2Germ.ae_of_twoSeed' hK0 hF hpL hpR hthr hE
    (Φ := GermRep K (seedWeightL xL ρL) (seedWeightR xR ρR))
    (fun _ _ hag h => germRep_congr hag h)
    (fun Q _ 𝓖 Gw Gl Gr Bh ζG hG => by
      filter_upwards [ae_driverGerm_twoSeed hK hsL hsR (complete_twoSeed hK0 _ _) hG,
        N6_2Germ.good_twoSeed hK0 hsL hsR hG] with ω hd hg
      exact ⟨_, hg.1, hg.2, ⟨1, one_pos, fun _ _ => rfl⟩, hd⟩)
  filter_upwards [hG, hc] with ω h hcω
  obtain ⟨w₀, h1, h2, hag, h4⟩ := h
  exact driverGerm_congr h1 hcω.1 h2 hcω.2 hag h4

/-! ### Pathwise consequences -/

theorem nhdsH_neBot : (𝓝[QuantumZipper.H] (0 : ℂ)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (by rw [InteractingSLE.closure_H]; simp [QuantumZipper.Hbar])

/-- Before the lifetime the Loewner tip is the trace. -/
theorem tip_eq {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) :
    loewnerTip (fun s : ℝ => a.W s.toNNReal) t = a.η t := by
  have hI := InteractingSLE.Sec7.IsGeneratingTrace.isGeneratingTraceIcc hg.1 hW.continuousOn hW0 ht
  have := nhdsH_neBot
  exact hI.2.2.limUnder_eq

/-- **A swallowed positive point is visited beyond**, before the lifetime. -/
theorem visit_of_swallow {w : ℝ≥0 → ℝ} {U : ℝ≥0∞} {γ : ℝ≥0 → ℂ}
    (hγ : IsGeneratingTrace w U γ) (hw : Continuous w) (hw0 : w 0 = 0) {x : ℝ} (hx : 0 < x)
    {T : ℝ≥0} (hT : (T : ℝ≥0∞) < U)
    (hs : ZhanGT4.IsSwallowedBy (fun s : ℝ => w s.toNNReal) x T) :
    ∃ s : ℝ≥0, 0 < s ∧ s ≤ T ∧ ∃ r : ℝ, 0 < r ∧ γ s = r := by
  by_contra hno
  have hoff : ∀ s ≤ T, ∀ y : ℝ, x ≤ y → γ s ≠ y := fun s hs y hy he => by
    apply hno
    refine ⟨s, ?_, hs, y, hx.trans_le hy, he⟩
    rcases (show (0 : ℝ≥0) ≤ s from zero_le).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, hγ.1] at he
      have : (0 : ℝ) = y := by exact_mod_cast he
      linarith
  have hal := Restart.FCPlumb.alive_of_trace_off_global hγ hw hw0 hT hx hoff
  exact hs ⟨_, WangWu.isForwardSol_of_alive (hw.comp continuous_real_toNNReal) hal⟩

/-- Once both real rays are visited, the remaining unbounded domain stays away from `0`. -/
theorem live_domain_far_after {a : Stage} (hg : a.generated)
    {tL tR : ℝ≥0} {xL xR : ℝ} (hxL : xL < 0) (hxR : 0 < xR) (hL : a.η tL = xL)
    (hR : a.η tR = xR) (hb : ((max tL tR : ℝ≥0) : ℝ≥0∞) < a.life)
    (hnz : ∀ r : ℝ≥0, min tL tR ≤ r → r ≤ max tL tR → a.η r ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ s : ℝ≥0, max tL tR ≤ s → (s : ℝ≥0∞) < a.life →
      ∀ z ∈ QuantumZipper.H \ QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) s,
        d ≤ ‖z‖ := by
  set α := min tL tR with hα
  set β := max tL tR with hβ
  have hηc : ContinuousOn a.η (Icc α β) := hg.1.2.1.mono fun r hr =>
    show (r : ℝ≥0∞) ≤ a.life from (ENNReal.coe_le_coe.2 hr.2).trans hb.le
  set J₀ : Set ℂ := a.η '' Icc α β with hJ₀
  have hJcpt : IsCompact J₀ := isCompact_Icc.image_of_continuousOn hηc
  have hJpc : IsPreconnected J₀ := isPreconnected_Icc.image _ hηc
  have hJH : ∀ z ∈ J₀, 0 ≤ z.im := by
    rintro _ ⟨r, hr, rfl⟩
    exact hg.2.1 r ((ENNReal.coe_le_coe.2 hr.2).trans hb.le)
  have hJ0 : (0 : ℂ) ∉ J₀ := by
    rintro ⟨r, hr, he⟩
    exact hnz r hr.1 hr.2 he
  have hLJ : (xL : ℂ) ∈ J₀ := ⟨tL, ⟨min_le_left _ _, le_max_left _ _⟩, hL⟩
  have hRJ : (xR : ℂ) ∈ J₀ := ⟨tR, ⟨min_le_right _ _, le_max_right _ _⟩, hR⟩
  obtain ⟨R, hR'⟩ := hJcpt.isBounded.subset_ball (0 : ℂ)
  set J : Set ℂ := J₀ ∪ (starRingEnd ℂ) '' J₀ with hJ
  have hJcl : IsClosed J := (hJcpt.union (hJcpt.image Complex.continuous_conj)).isClosed
  have h0J : (0 : ℂ) ∉ J := by
    rintro (h | ⟨z, hz, hz0⟩)
    · exact hJ0 h
    · rw [map_eq_zero] at hz0
      exact hJ0 (hz0 ▸ hz)
  obtain ⟨d, hd, hdJ⟩ := Metric.isOpen_iff.1 hJcl.isOpen_compl 0 h0J
  have hball : ball (0 : ℂ) d ⊆ connectedComponentIn Jᶜ 0 :=
    (convex_ball (0 : ℂ) d).isPreconnected.subset_connectedComponentIn (mem_ball_self hd) hdJ
  refine ⟨d, hd, fun s hs hsl => ?_⟩
  set Wr : ℝ → ℝ := fun r => a.W r.toNNReal with hWr
  obtain ⟨⟨z₀, hz₀, hcomp⟩, hunb⟩ := hg.1.2.2 s hsl
  set D : Set ℂ := QuantumZipper.H \ QuantumZipper.fwdHull Wr s with hD
  have hDpc : IsPreconnected D := by
    rw [← hcomp]; exact isPreconnected_connectedComponentIn
  have hDsub : D ⊆ QuantumZipper.H \ a.η '' Icc 0 s := by
    rw [← hcomp]; exact connectedComponentIn_subset _ _
  have hDJ : D ⊆ Jᶜ := by
    intro v hv hvJ
    have hvs := hDsub hv
    have hvim : 0 < v.im := hvs.1
    rcases hvJ with ⟨r, hr, rfl⟩ | ⟨u, hu, rfl⟩
    · exact hvs.2 ⟨r, ⟨zero_le, hr.2.trans hs⟩, rfl⟩
    · have := hJH u hu
      simp only [Complex.conj_im] at hvim
      linarith
  -- a far point of the domain
  obtain ⟨v, hvD, hvR⟩ : ∃ v ∈ D, R < ‖v‖ := by
    by_contra hno
    push Not at hno
    exact hunb ((isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun v hv => by
      simpa [mem_closedBall, dist_zero_right] using hno v hv)
  show ∀ z ∈ D, d ≤ ‖z‖
  intro z hz
  by_contra hlt
  push Not at hlt
  have hz0 : z ∈ connectedComponentIn Jᶜ 0 := hball (mem_ball_zero_iff.2 hlt)
  have hv' : v ∈ connectedComponentIn Jᶜ z := hDpc.subset_connectedComponentIn hz hDJ hvD
  rw [← connectedComponentIn_eq hz0] at hv'
  exact separates hJcpt hJpc hJH hJ0 hxL hxR hLJ hRJ
    (fun u hu => (mem_ball_zero_iff.1 (hR' hu)).trans hvR) hv'

/-- **Once both rays are visited, the tip stays away from `0`.** -/
theorem far_after {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {tL tR : ℝ≥0} {xL xR : ℝ} (hxL : xL < 0) (hxR : 0 < xR) (hL : a.η tL = xL)
    (hR : a.η tR = xR) (hb : ((max tL tR : ℝ≥0) : ℝ≥0∞) < a.life)
    (hnz : ∀ r : ℝ≥0, min tL tR ≤ r → r ≤ max tL tR → a.η r ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ s : ℝ≥0, max tL tR ≤ s → (s : ℝ≥0∞) < a.life → d ≤ ‖a.η s‖ := by
  obtain ⟨d, hd, hfar⟩ := live_domain_far_after hg hxL hxR hL hR hb hnz
  refine ⟨d, hd, fun s hs hsl => ?_⟩
  have hI := InteractingSLE.Sec7.IsGeneratingTrace.isGeneratingTraceIcc hg.1 hW.continuousOn hW0 hsl
  have := nhdsH_neBot
  have himg := QuantumZipper.RS.image_fwdMapInv_H (hW.comp continuous_real_toNNReal)
    (by simpa using hW0) s.coe_nonneg
  simp only [Function.comp_def] at himg
  refine ge_of_tendsto hI.2.2.norm (eventually_nhdsWithin_of_forall fun u hu => hfar s hs hsl _ ?_)
  rw [← himg]
  exact mem_image_of_mem _ hu

theorem exists_pos_lt_life {a : Stage} (hl : 0 < a.life) :
    ∃ T : ℝ≥0, 0 < T ∧ (T : ℝ≥0∞) < a.life := by
  obtain ⟨T, hT0, hT⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hl
  exact ⟨T, by exact_mod_cast hT0, hT⟩

/-- Early visits of the right ray from the germ. -/
theorem visit_right {K SL SR : ℝ} {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) (hG : DriverGerm K SL SR a.W) (hS : SR < K / 2 - 2) {T : ℝ≥0}
    (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < a.life) :
    ∃ s : ℝ≥0, 0 < s ∧ s ≤ T ∧ ∃ r : ℝ, 0 < r ∧ a.η s = r := by
  obtain ⟨x, hx, hs⟩ := hG.2.1 hS T hT0
  exact visit_of_swallow hg.1 hW hW0 hx hT hs

/-- Early visits of the left ray from the germ, by reflection. -/
theorem visit_left {K SL SR : ℝ} {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) (hG : DriverGerm K SL SR a.W) (hS : SL < K / 2 - 2) {T : ℝ≥0}
    (hT0 : 0 < T) (hT : (T : ℝ≥0∞) < a.life) :
    ∃ s : ℝ≥0, 0 < s ∧ s ≤ T ∧ ∃ r : ℝ, r < 0 ∧ a.η s = r := by
  obtain ⟨x, hx, hs⟩ := hG.2.2 hS T hT0
  have hs' : ZhanGT4.IsSwallowedBy (fun s : ℝ => (-a.W) s.toNNReal) x T := hs
  obtain ⟨s, hs0, hsT, r, hr, he⟩ := visit_of_swallow (LP.isGeneratingTrace_reflect hg.1) hW.neg
    (by simp [hW0]) hx hT hs'
  refine ⟨s, hs0, hsT, -r, by linarith, ?_⟩
  have := congrArg LP.reflectC he
  rw [LP.reflectC_reflectC] at this
  rw [this]
  apply Complex.ext <;> simp [LP.reflectC]

/-- **No return and early visits of both rays** on a generated stage with the germ. -/
theorem stage_facts {K SL SR : ℝ} {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) (hl : 0 < a.life) (hG : DriverGerm K SL SR a.W) (hSL : SL < K / 2 - 2)
    (hSR : SR < K / 2 - 2) :
    (∀ v : ℝ≥0, 0 < v → a.η v ≠ 0) ∧ ∀ (s : Side) (δ : ℝ), 0 < δ →
      ∃ v : ℝ≥0, 0 < v ∧ (v : ℝ) < δ ∧ pt (a.η v) ∈ s.physicalRay := by
  obtain ⟨T₁, hT₁, hT₁l⟩ := exists_pos_lt_life hl
  obtain ⟨T₀, hT₀, hne⟩ := hG.1
  refine ⟨fun v hv => ?_, fun s δ hδ => ?_⟩
  · set T := min T₀ T₁ with hT
    have hT0 : 0 < T := lt_min hT₀ hT₁
    have hTl : (T : ℝ≥0∞) < a.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right _ _)) hT₁l
    obtain ⟨tR, htR0, htRT, xR, hxR, hR⟩ := visit_right hg hW hW0 hG hSR hT0 hTl
    obtain ⟨tL, htL0, htLT, xL, hxL, hL⟩ := visit_left hg hW hW0 hG hSL hT0 hTl
    have hsmall : ∀ r : ℝ≥0, 0 < r → r ≤ T → a.η r ≠ 0 := fun r hr hrT => by
      have hrl : (r : ℝ≥0∞) < a.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hrT) hTl
      rw [← tip_eq hg hW hW0 hrl]
      exact hne r hr (hrT.trans (min_le_left _ _))
    have hbT : max tL tR ≤ T := max_le htLT htRT
    have hbl : ((max tL tR : ℝ≥0) : ℝ≥0∞) < a.life :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 hbT) hTl
    obtain ⟨d, hd, hfar⟩ := far_after hg hW hW0 hxL hxR hL hR hbl fun r hr1 hr2 =>
      hsmall r (lt_of_lt_of_le (lt_min htL0 htR0) hr1) (hr2.trans hbT)
    rcases le_total v (max tL tR) with hvb | hvb
    · exact hsmall v hv (hvb.trans hbT)
    · by_cases hvl : (v : ℝ≥0∞) < a.life
      · intro h0
        have := hfar v hvb hvl
        rw [h0, norm_zero] at this
        linarith
      · have hfin : a.life ≠ ⊤ := fun h => hvl (h ▸ ENNReal.coe_lt_top)
        rw [hg.2.2.1 v (not_lt.1 hvl)]
        set L := a.life.toNNReal with hL'
        have hLe : (L : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin
        have hbL : max tL tR < L := by
          rw [← ENNReal.coe_lt_coe, hLe]; exact hbl
        have hc : ContinuousWithinAt a.η (Iio L) L :=
          (hg.1.2.1 L (show (L : ℝ≥0∞) ≤ a.life from hLe.le)).mono fun r hr =>
            show (r : ℝ≥0∞) ≤ a.life from hLe ▸ ENNReal.coe_le_coe.2 (le_of_lt hr)
        have : (𝓝[<] L).NeBot := nhdsLT_neBot_of_exists_lt ⟨_, hbL⟩
        have hle : d ≤ ‖a.η L‖ := ge_of_tendsto hc.tendsto.norm (by
          filter_upwards [Ioo_mem_nhdsLT hbL] with r hr
          exact hfar r hr.1.le (hLe ▸ ENNReal.coe_lt_coe.2 hr.2))
        intro h0
        rw [h0, norm_zero] at hle
        linarith
  · have hδ2 : (0 : ℝ≥0) < min T₁ (δ / 2).toNNReal := lt_min hT₁ (Real.toNNReal_pos.2 (by linarith))
    have hTl : ((min T₁ (δ / 2).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_left _ _)) hT₁l
    have hTδ : ∀ v : ℝ≥0, v ≤ min T₁ (δ / 2).toNNReal → (v : ℝ) < δ := fun v hv => by
      have h1 : (v : ℝ) ≤ δ / 2 := by
        have := (hv.trans (min_le_right _ _))
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)] at this
        exact this
      linarith
    cases s with
    | right =>
      obtain ⟨v, hv0, hvT, r, hr, he⟩ := visit_right hg hW hW0 hG hSR hδ2 hTl
      refine ⟨v, hv0, hTδ v hvT, (N6_2Core.mem_physicalRay_iff _ _).2 ⟨by simp [he], ?_⟩⟩
      simp [he, Side.sign, hr]
    | left =>
      obtain ⟨v, hv0, hvT, r, hr, he⟩ := visit_left hg hW hW0 hG hSL hδ2 hTl
      refine ⟨v, hv0, hTδ v hvT, (N6_2Core.mem_physicalRay_iff _ _).2 ⟨by simp [he], ?_⟩⟩
      simp [he, Side.sign]
      linarith

/-! ### The chord -/

/-- **The run facts**: on every run of a ready word with a mark at `0` on each side and both seed
weights below `K/2 - 2`, almost surely no return and early visits of both rays. -/
theorem run_facts {K : ℝ} (hK : 4 < K) {w : Word} (hw : w.ready) {l : Fin w.left.length}
    {k : Fin w.right.length} (hl : w.xL l = 0) (hk : w.xR k = 0)
    (hSL : w.cum .left 0 < K / 2 - 2) (hSR : w.cum .right 0 < K / 2 - 2) {e : Experiment}
    {X : e.space → Stage} (hR : Runs K w e.law X) :
    ∀ᵐ ω ∂e.law, (X ω).generated ∧ 0 < (X ω).life ∧ (∀ v : ℝ≥0, 0 < v → (X ω).η v ≠ 0) ∧
      ∀ (s : Side) (δ : ℝ), 0 < δ →
        ∃ v : ℝ≥0, 0 < v ∧ (v : ℝ) < δ ∧ pt ((X ω).η v) ∈ s.physicalRay := by
  obtain ⟨-, ⟨F, B, hP, hE⟩, hae⟩ := hR
  have := hP
  have hc : ∀ᵐ ω ∂e.law, (Continuous fun t => (X ω).W t) ∧ (X ω).W 0 = 0 := by
    filter_upwards [hae, hE.2.2.2.2] with ω h hp
    exact ⟨h.1.1, hp.1⟩
  have hG := ae_driverGerm hK hw.1 hl hk hw.2 hE hc
  have hSL' : seedWeightL w.xL w.ρL < K / 2 - 2 := by
    have e : seedWeightL w.xL w.ρL = w.cum .left 0 := (N6_2Runs.cum_eq_left w).symm
    rw [e]; exact hSL
  have hSR' : seedWeightR w.xR w.ρR < K / 2 - 2 := by
    have e : seedWeightR w.xR w.ρR = w.cum .right 0 := (N6_2Runs.cum_eq_right w).symm
    rw [e]; exact hSR
  filter_upwards [hG, hc, hae, hE.2.2.2.2] with ω hg hcω h hp
  have hlife : 0 < (X ω).life := N6_2Runs.life_pos hp hw.2
  obtain ⟨h1, h2⟩ := stage_facts h.2 hcω.1 hcω.2 hlife hg hSL' hSR'
  exact ⟨h.2, hlife, h1, h2⟩

theorem seeded_xL (w : Word) (h : 0 < (N6_3.seeded w).left.length) :
    (N6_3.seeded w).xL ⟨0, h⟩ = 0 := rfl

theorem seeded_xR (w : Word) (h : 0 < (N6_3.seeded w).right.length) :
    (N6_3.seeded w).xR ⟨0, h⟩ = 0 := rfl

theorem seeded_ready {w : Word} (hw : w.ready) : (N6_3.seeded w).ready := by
  refine ⟨N6_3.ordered_more hw.1, ?_⟩
  obtain ⟨h1, h2⟩ := (Sec2.not_thr_iff_seedSum w.xL w.xR w.ρL w.ρR).1 hw.2
  refine (Sec2.not_thr_iff_seedSum _ _ _ _).2 ⟨?_, ?_⟩
  · have e1 : Sec2.seedSum (N6_3.seeded w).xL (N6_3.seeded w).ρL = (N6_3.seeded w).cum .left 0 :=
      (N6_2Runs.cum_eq_left _).symm
    have e2 : Sec2.seedSum w.xL w.ρL = w.cum .left 0 := (N6_2Runs.cum_eq_left _).symm
    rw [e1, N6_3.cum_more, ← e2]; exact h1
  · have e1 : Sec2.seedSum (N6_3.seeded w).xR (N6_3.seeded w).ρR = (N6_3.seeded w).cum .right 0 :=
      (N6_2Runs.cum_eq_right _).symm
    have e2 : Sec2.seedSum w.xR w.ρR = w.cum .right 0 := (N6_2Runs.cum_eq_right _).symm
    rw [e1, N6_3.cum_more, ← e2]; exact h2

end IGBlueprint.Lib.N15_1
