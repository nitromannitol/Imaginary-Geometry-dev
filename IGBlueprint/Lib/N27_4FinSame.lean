import IGBlueprint.Lib.N5_3Closed
import IGBlueprint.Lib.N14_1Cum

/-!
# Node 27.4: the law of the path with its field depends only on the cumulative weights

`paired_eq_of_cum`: legal words with the same cumulative weights have the same coupled law of the
path and the field. The conditional law of the field given the path is read from the pocket
heights, which agree.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K
open IGBlueprint.Lib.N4_5ZR IGBlueprint.Lib.N4_7

variable {k : ℝ} {v w : Word} {c : Curve}

theorem mean_agree (hc : Good c) (hh : v.heights k = w.heights k) {m₁ m₂ : ℂ → ℝ}
    (h1 : ∀ p : Pocket, p.ofChord c → PointMean k v p m₁)
    (h2 : ∀ p : Pocket, p.ofChord c → PointMean k w p m₂) :
    ∀ z ∈ (offTr c : Set ℂ), m₁ z = m₂ z := by
  rintro z ⟨hz, hzc⟩
  obtain ⟨p, hp, u, hu, he⟩ := exists_pocket_at hc (z := pt z) ⟨⟨z, hz, rfl⟩, hzc⟩
  have hzp : z ∈ points p.dom := (OnePoint.coe_injective he) ▸ hu
  obtain ⟨ζ, hζ, hζz⟩ : ∃ ζ ∈ QuantumZipper.H, localCoord p.chart ζ = z := by
    obtain ⟨x, ⟨ζ, hζ, rfl⟩, hx⟩ := hp.2.2.2.2.1.1.1.1.2.2.1.surjOn (⟨z, hzp, rfl⟩ : pt z ∈ onSphere p.dom)
    exact ⟨ζ, hζ, by show value (p.chart (pt ζ)) = z; rw [hx]; rfl⟩
  obtain ⟨u₁, a1, b1⟩ := h1 p hp
  obtain ⟨u₂, a2, b2⟩ := h2 p hp
  have e := ext_unique (preimage_finite hp v) (preimage_finite hp w) a1 a2 finite_empty fun x _ => by
    show p.pocketHeights v k x = p.pocketHeights w k x
    unfold Pocket.pocketHeights
    rw [hh]
  rw [← hζz, b1 ζ hζ, b2 ζ hζ, e hζ]

/-- **The coupled law of the path and the field depends only on the cumulative weights.** -/
theorem paired_eq_of_cum (hk : ordinary k) (hv : v.legal) (hw : w.legal)
    (hc : ∀ s r, 0 ≤ r → v.cum s r = w.cum s r) : paired k v = paired k w := by
  have hh := N14_1.heights_eq_of_cum (k := k) hv.1 hw.1 hc
  have hch := N14_1.chordal_eq_of_cum hk.1 hv.1 hw.1 hc
  have hPv := isProb_paired hk (N5_2.ready_of_legal hv)
  have hPw := isProb_paired hk (N5_2.ready_of_legal hw)
  have hfv : (paired k v).fst = chordal k v := N15_6.paired_fst hk.1 hv.1
  have hfw : (paired k w).fst = chordal k w := N15_6.paired_fst hk.1 hw.1
  obtain ⟨M₁, -, h1⟩ := single_char hk hv
  obtain ⟨M₂, -, h2⟩ := single_char hk hw
  obtain ⟨S₁, hS₁, hN₁, ha₁⟩ := exists_sobolev_set hk hv (s := 1 / 8) (by norm_num)
  obtain ⟨S₂, hS₂, hN₂, ha₂⟩ := exists_sobolev_set hk hw (s := 1 / 8) (by norm_num)
  have hdis (u : Word) (hu : u.ordered) [IsProbabilityMeasure (paired k u)] {S : Set HField}
      (hS : MeasurableSet S) (h : ∀ᵐ f ∂u.field k, f ∈ S) :
      ∀ᵐ c ∂(paired k u).fst, ∀ᵐ f ∂(paired k u).condKernel c, f ∈ S := by
    have h3 := field_ae hk.1 hu h
    rw [← (paired k u).disintegrate (paired k u).condKernel] at h3
    exact Measure.ae_ae_of_ae_compProd h3
  have hd : ENNReal.ofReal (1 + k / 8) < ENNReal.ofReal (2 - 2 * (1 / 8)) := by
    refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_
    have := hk.2
    linarith
  have key : ∀ᵐ c ∂chordal k w, (paired k v).condKernel c = (paired k w).condKernel c := by
    have a3 := hdis v hv.1 hS₁ ha₁
    have a4 := hdis w hw.1 hS₂ ha₂
    rw [hfv, hch] at a3
    rw [hfw] at a4
    rw [hch] at h1
    filter_upwards [h1, h2, a3, a4, N4_7Meas.conj1 k hk w (N5_2.ready_of_legal hw),
      legal_good hk hw] with c b1 b2 b3 b4 b5 b6
    have hm := mean_agree b6 hh b1.2.1 b2.2.1
    refine law_unique (s := 1 / 8) (N4_5K.isClosed_finiteTrace c) (by norm_num) (by norm_num)
      (b5.trans_lt hd) (b3.mono fun f hf => hN₁ f hf) (b4.mono fun f hf => hN₂ f hf) fun t j ht => ?_
    have hs : tsupport (ψt t j : ℂ → ℝ) ⊆ offTr c := (tsupport_ψt t j).trans ht
    rw [b1.2.2.2 _ hs, b2.2.2.2 _ hs]
    unfold gCF
    congr 3
    refine congrArg _ (integral_congr_ae (Eventually.of_forall fun z => ?_))
    show M₁ c z * _ = M₂ c z * _
    by_cases hz : z ∈ tsupport (ψt t j : ℂ → ℝ)
    · rw [hm z (hs hz)]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  rw [← (paired k v).disintegrate (paired k v).condKernel,
    ← (paired k w).disintegrate (paired k w).condKernel, hfv, hfw, hch]
  exact Measure.compProd_congr key

end IGBlueprint.Lib.N27_4Fin
