import IGBlueprint.Lib.N13_1FinCon

/-!
# Node 13.1: the conditional law of a weighted chord

`conditioned_of`: when the input of the channel is the normalization of the weighted image of the chord, and the
weighted image is finite and not zero, the law given the end segments is the normalized weighted law of the node.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N7_2Fin (Shp Vals turnV resB)
open IGBlueprint.Lib.N17_2Chart (mem_half aff aff_pt pole_mem pt_zero_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {G : Channel} {p : Profile} {k n : ℝ}

/-- The image of a middle curve under the frame. -/
theorem Fr.path {F : SphereMap} {Ω : Region} (h : Fr F Ω) {X : Curve} (hX : Middle X) :
    Middle (X.map F) ∧ (X.map F).openTrace ⊆ Ω := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (Fine.of_emb h.emb h.zero).path hX
  refine ⟨⟨⟨h2.trans h.zero, h3.trans h.emb.inf, ?_⟩, h1, h5.trans (image_subset_iff.2 h.emb.up)⟩, by rwa [← h.img]⟩
  rw [h4]
  exact (image_mono hX.1.2.2).trans (image_subset_iff.2 h.emb.maps)

/-- The image of the chord. -/
def P0 (G : Channel) (p : Profile) (k : ℝ) : Measure Curve := inChart (fr G) (chordal k (G.data p k))

theorem P0_map (hG : G.good) (hp : p.valid) (hw : p.one = none) (hk : ordinary k) :
    AEMeasurable (fun X : Curve => X.map (fr G)) (chordal k ((dS p hp G).word (dV p hp k G))) ∧
      P0 G p k = (chordal k ((dS p hp G).word (dV p hp k G))).map fun X => X.map (fr G) := by
  refine ⟨N14_1.aemeasurable_map_chordal hk.1 (Shp.ordered _ _) (fr_spec hG).emb.cont, ?_⟩
  unfold P0 inChart
  rw [(dat hp hw k hG).word]

theorem P0_mid (hG : G.good) (hp : p.valid) (hw : p.one = none) (hk : ordinary k) :
    IsProbabilityMeasure (P0 G p k) ∧ ∀ᵐ x ∂P0 G p k, Middle x ∧ x.openTrace ⊆ G.region := by
  obtain ⟨h1, h2⟩ := P0_map hG hp hw hk
  have := StageLaw.isProbabilityMeasure_chordal hk.1 (Shp.ordered (dS p hp G) (dV p hp k G))
  rw [h2]
  refine ⟨(Measure.isProbabilityMeasure_map_iff h1).2 this, ?_⟩
  exact ae_image h1 ((ae_mid hk (dat hp hw k hG).ge).mono fun X hX => (fr_spec hG).path hX)

/-- **Comparison, in the terms of the node.** -/
theorem compare' (hG : G.good) (hp : p.valid) (hw : p.one = none) (hk : ordinary k) (hn : 0 < n)
    (hT : AEMeasurable (tw G p k) (P0 G p k)) (hfin : ∫⁻ x, tw G p k x ∂P0 G p k ≠ ⊤) {g₁ g₂ : Curve → ℝ≥0∞}
    (h1 : AEMeasurable g₁ (P0 G p k)) (h2 : AEMeasurable g₂ (P0 G p k))
    (h : ∀ {e : StubPair} {A B : SphereMap} {a b : Curve} {h₁ h₂ : SphereMap} {r₁ r₂ : Side → ℝ → ℝ}
      (T : Two (fr G) e A B a b h₁ h₂ r₁ r₂), e.inside G.region n → G.R p k e univ < ⊤ →
        T.inn k (dV p hp k G) g₁ = T.inn k (dV p hp k G) g₂) :
    ∫⁻ x, g₁ x ∂P0 G p k = ∫⁻ x, g₂ x ∂P0 G p k := by
  obtain ⟨m, e⟩ := P0_map hG hp hw hk
  have hF := fr_spec hG
  rw [e] at hT hfin h1 h2 ⊢
  rw [lintegral_map' hT m] at hfin
  rw [lintegral_map' h1 m, lintegral_map' h2 m]
  refine compare (g := ![tw G p k, g₁, g₂]) hF.emb hF.zero hk (dat hp hw k hG).ge hn ?_ hfin ?_
  · intro i
    fin_cases i
    · exact hT.comp_aemeasurable m
    · exact h1.comp_aemeasurable m
    · exact h2.comp_aemeasurable m
  · intro e A B a b h₁ h₂ r₁ r₂ T he h0
    rw [hF.img] at he
    refine h T he ?_
    have := T.inn_eq hG hp hw hk he MeasurableSet.univ
    rw [indicator_univ] at this
    rw [← this]
    exact h0

/-- The weighted integral of a multiple. -/
theorem Two.inn_const {F A B h₁ h₂ : SphereMap} {e : StubPair} {a b : Curve} {r₁ r₂ : Side → ℝ → ℝ}
    (T : Two F e A B a b h₁ h₂ r₁ r₂) (k : ℝ) {S : Shp} (σ : Vals S) (g : Curve → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    T.inn k σ (fun x => c * g x) = c * T.inn k σ g := by
  unfold Two.inn
  rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_congr fun C => mul_left_comm _ _ _

theorem Two.inn_zero {F A B h₁ h₂ : SphereMap} {e : StubPair} {a b : Curve} {r₁ r₂ : Side → ℝ → ℝ}
    (T : Two F e A B a b h₁ h₂ r₁ r₂) (k : ℝ) {S : Shp} (σ : Vals S) : T.inn k σ (fun _ => 0) = 0 := by
  unfold Two.inn
  simp

/-- **The law given the end segments.** -/
theorem conditioned_of (hG : G.good) (hp : p.valid) (hw : p.one = none) (hk : ordinary k) (hn : 0 < n)
    (hT : AEMeasurable (tw G p k) (P0 G p k)) (hfin : ∫⁻ x, tw G p k x ∂P0 G p k ≠ ⊤)
    (hpos : ∫⁻ x, tw G p k x ∂P0 G p k ≠ 0)
    (hμ : G.input p k = normalize ((P0 G p k).withDensity (tw G p k))) :
    G.conditioned p k n (G.input p k) := by
  obtain ⟨hP, hmid⟩ := P0_mid hG hp hw hk
  set P := P0 G p k
  set Q := P.withDensity (tw G p k) with hQ
  have hu : Q univ = ∫⁻ x, tw G p k x ∂P := by rw [hQ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hms := measurable_stubs n
  have hin : ∀ᵐ x ∂P, (takeStubs n x).inside G.region n := hmid.mono fun x hx => stubs_inside hx.1 hx.2 hn
  obtain ⟨J, K, hJ, hJP, hJi, hK, hKe, hκ⟩ := finite_part (ν := P.map (takeStubs n)) hG hp hw hk
    (AeFactor.ae_map_of_ae hms hin)
  set κ : StubPair → Measure Curve := K.indicator fun e => normalize (G.R p k e) with hκd
  have hJx : ∀ᵐ x ∂P, takeStubs n x ∈ J := ae_of_ae_map hms.aemeasurable hJP
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  -- the total mass is finite at almost all end segments
  have hKx : ∀ᵐ x ∂Q, takeStubs n x ∈ K := by
    have hS : MeasurableSet (takeStubs n ⁻¹' (J \ K)) := hms (hJ.diff hK)
    have h0 : Q (takeStubs n ⁻¹' (J \ K)) = 0 := by
      rw [hQ, withDensity_apply _ hS, ← lintegral_indicator hS]
      rw [compare' hG hp hw hk hn hT hfin (hT.indicator hS) (aemeasurable_const (b := 0)) ?_, lintegral_zero]
      intro e A B a b h₁ h₂ r₁ r₂ T he hR
      refine T.inn_congr hG hp hw hk he fun x hx => indicator_of_notMem (fun h => ?_) _
      rw [mem_preimage, hx] at h
      exact h.2 ((hKe e).2 ⟨h.1, hR⟩)
    have h1 : ∀ᵐ x ∂Q, x ∉ takeStubs n ⁻¹' (J \ K) := measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [h1, hQP.ae_le hJx] with x h2 h3
    by_contra h4
    exact h2 ⟨h3, h4⟩
  have hc0 : (Q univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (by rw [hu]; exact hfin)
  have hct : (Q univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by rw [hu]; exact hpos)
  have hμ' : G.input p k = (Q univ)⁻¹ • Q := hμ
  rw [hμ']
  set c := (Q univ)⁻¹
  have hcQ : c • Q ≪ Q := Measure.smul_absolutelyContinuous
  have hKm : ∀ᵐ e ∂(c • Q).map (takeStubs n), e ∈ K :=
    (ae_map_iff hms.aemeasurable hK).2 (hcQ.ae_le hKx)
  have hfac : ∀ e ∈ K, e.inside G.region n ∧ 0 < G.R p k e univ ∧ G.R p k e univ < ⊤ := fun e he => by
    obtain ⟨h1, h2⟩ := (hKe e).1 he
    exact ⟨hJi e h1, (part_two hG hp hw hk (hJi e h1)).2.2.2.1, h2⟩
  refine ⟨⟨hms.aemeasurable, aemeasurable_id, ?_, ?_, fun A B hA hB => ?_⟩, hKm.mono hfac⟩
  · refine hκ.aemeasurable.congr (hKm.mono fun e he => ?_)
    show κ e = _
    rw [hκd, indicator_of_mem he]
    rfl
  · refine hKm.mono fun e he => ?_
    obtain ⟨-, h1, h2⟩ := hfac e he
    refine ⟨?_⟩
    show normalize (G.R p k e) univ = 1
    unfold normalize
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h1.ne' h2.ne
  -- the integral identity
  have hA' : MeasurableSet (takeStubs n ⁻¹' A) := hms hA
  have hκB : Measurable fun x => κ (takeStubs n x) B := (Measure.measurable_coe hB).comp (hκ.comp hms)
  have hnorm : ∀ e ∈ J, normalize (G.R p k e) = κ e := fun e he => by
    by_cases h : e ∈ K
    · rw [hκd, indicator_of_mem h]
    · have : G.R p k e univ = ⊤ := by
        by_contra h'
        exact h ((hKe e).2 ⟨he, lt_top_iff_ne_top.2 h'⟩)
      rw [hκd, indicator_of_notMem h]
      unfold normalize
      rw [this, ENNReal.inv_top, zero_smul]
  have key : Q (takeStubs n ⁻¹' A ∩ B) = ∫⁻ x in takeStubs n ⁻¹' A, normalize (G.R p k (takeStubs n x)) B ∂Q := by
    have hae : ∀ᵐ x ∂P, κ (takeStubs n x) B = normalize (G.R p k (takeStubs n x)) B :=
      hJx.mono fun x hx => by rw [hnorm _ hx]
    have e1 : ∫⁻ x in takeStubs n ⁻¹' A, normalize (G.R p k (takeStubs n x)) B ∂Q =
        ∫⁻ x, (takeStubs n ⁻¹' A).indicator (fun x => normalize (G.R p k (takeStubs n x)) B * tw G p k x) x ∂P := by
      rw [lintegral_indicator hA', hQ, restrict_withDensity hA',
        lintegral_withDensity_eq_lintegral_mul₀ hT.restrict
          (hκB.aemeasurable.congr (ae_restrict_of_ae hae))]
      exact lintegral_congr fun x => mul_comm _ _
    rw [e1, hQ, withDensity_apply _ (hA'.inter hB), ← lintegral_indicator (hA'.inter hB)]
    refine compare' hG hp hw hk hn hT hfin (hT.indicator (hA'.inter hB)) ?_ ?_
    · refine AEMeasurable.indicator ?_ hA'
      exact (hκB.aemeasurable.congr hae).mul hT
    intro e A' B' a b h₁ h₂ r₁ r₂ T he hR
    by_cases h : e ∈ A
    · have hpo := (part_two hG hp hw hk he).2.2.2.1
      have i1 : T.inn k (dV p hp k G) ((takeStubs n ⁻¹' A ∩ B).indicator (tw G p k)) = G.R p k e B := by
        rw [← T.inn_eq hG hp hw hk he hB]
        refine T.inn_congr hG hp hw hk he fun x hx => ?_
        have hxA : x ∈ takeStubs n ⁻¹' A := by rw [mem_preimage, hx]; exact h
        by_cases hxB : x ∈ B
        · rw [indicator_of_mem hxB, indicator_of_mem (show x ∈ takeStubs n ⁻¹' A ∩ B from ⟨hxA, hxB⟩)]
        · rw [indicator_of_notMem hxB, indicator_of_notMem fun h => hxB h.2]
      have hle : normalize (G.R p k e) B ≠ ⊤ := by
        unfold normalize
        rw [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hpo.ne') ((measure_mono (subset_univ _)).trans_lt hR).ne
      have i2 := T.inn_const k (dV p hp k G) (tw G p k) hle
      have i3 : T.inn k (dV p hp k G) (tw G p k) = G.R p k e univ := by
        rw [← T.inn_eq hG hp hw hk he MeasurableSet.univ, indicator_univ]
      rw [i1]
      refine Eq.trans ?_ (i2.symm.trans (T.inn_congr hG hp hw hk he fun x hx => ?_))
      · rw [i3]
        unfold normalize
        rw [Measure.smul_apply, smul_eq_mul, mul_comm (G.R p k e univ)⁻¹, mul_assoc,
          ENNReal.inv_mul_cancel hpo.ne' hR.ne, mul_one]
      · have hxA : x ∈ takeStubs n ⁻¹' A := by rw [mem_preimage, hx]; exact h
        rw [indicator_of_mem hxA, hx]
    · refine T.inn_congr hG hp hw hk he fun x hx => ?_
      have hxA : x ∉ takeStubs n ⁻¹' A := by rw [mem_preimage, hx]; exact h
      rw [indicator_of_notMem hxA, indicator_of_notMem fun h => hxA h.1]
  show (c • Q) (takeStubs n ⁻¹' A ∩ B) = ∫⁻ x in takeStubs n ⁻¹' A, normalize (G.R p k (takeStubs n x)) B ∂(c • Q)
  rw [Measure.restrict_smul, lintegral_smul_measure, Measure.smul_apply, key]

end IGBlueprint.Lib.N13_1Fin
