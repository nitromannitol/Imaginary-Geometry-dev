import IGBlueprint.Lib.PrintedP4General
import IGBlueprint.Lib.PrintedP4GeneralAcProof
import IGBlueprint.Lib.PrintedIV17Holds
import IGBlueprint.Lib.P4K4Rays

/-!
# Two lines from the boundary for data that are piecewise constant only near the start

The rule of the contacts for the lines seen up to their exit from `V`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.General

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_4Fin
  IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.P4K4 InteractingSLE

/-! ## A property of a function of a random element -/

/-- An almost sure property of `r x` is an almost sure property for the law of `r x`, whether or not the
property is measurable. -/
theorem ae_map_of_ae_comp {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace α]
    [Nonempty α] [StandardBorelSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {r : α → β}
    (hr : Measurable r) {p : β → Prop} (h : ∀ᵐ x ∂μ, p (r x)) : ∀ᵐ y ∂μ.map r, p y := by
  obtain ⟨M, hsub, hM, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hpair : Measurable fun x => (r x, x) := hr.prodMk measurable_id
  set ρ : Measure (β × α) := μ.map fun x => (r x, x) with hρ
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).2 inferInstance
  have hfst : ρ.fst = μ.map r := Measure.fst_map_prodMk hr measurable_id
  let := upgradeStandardBorel β
  have hD : MeasurableSet {q : β × α | q.2 ∈ M ∨ r q.2 ≠ q.1} :=
    (measurable_snd hM).union
      (measurableSet_eq_fun (hr.comp measurable_snd) measurable_fst).compl
  have h0 : ρ {q : β × α | q.2 ∈ M ∨ r q.2 ≠ q.1} = 0 := by
    rw [hρ, Measure.map_apply hpair hD]
    refine measure_mono_null (fun x hx => ?_) hM0
    rcases hx with hx | hx
    · exact hx
    · exact absurd rfl hx
  rw [← ρ.disintegrate ρ.condKernel, Measure.compProd_apply hD, lintegral_eq_zero_iff
    (Kernel.measurable_kernel_prodMk_left hD), hfst] at h0
  filter_upwards [h0] with y hy
  have : ∃ x, x ∉ M ∧ r x = y := by
    by_contra hc
    push Not at hc
    have hall : Prod.mk y ⁻¹' {q : β × α | q.2 ∈ M ∨ r q.2 ≠ q.1} = univ := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, mem_univ, iff_true]
      by_cases hx : x ∈ M
      · exact Or.inl hx
      · exact Or.inr (hc x hx)
    simp only [hall, measure_univ, Pi.zero_apply, one_ne_zero] at hy
  obtain ⟨x, hx, rfl⟩ := this
  by_contra hp
  exact hx (hsub hp)

/-! ## A passage that is an initial part of another one -/

/-- `a` runs along an initial part of `a'`: the time `s` of `a` is the time `σ s` of `a'`. -/
structure Sub (a a' : Passage) (σ : ℝ → ℝ) : Prop where
  I : a.I = Ioo 0 1
  I' : a'.I = Ioo 0 1
  maps : MapsTo σ (Ioo 0 1) (Ioo 0 1)
  mono : StrictMonoOn σ (Ioo 0 1)
  cont : ∀ s ∈ Ioo (0 : ℝ) 1, ContinuousAt σ s
  init : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, v ≤ σ s → ∃ u ∈ Ioo (0 : ℝ) 1, σ u = v
  pos : ∀ s ∈ Ioo (0 : ℝ) 1, a'.pos (σ s) = a.pos s
  arg : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, r < w → a.arg r w = a'.arg (σ r) (σ w)
  offset : a.offset = a'.offset
  path : IsPath a
  path' : IsPath a'

theorem isPath_of_rides {a : Passage} {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {τ : ℝ → ℝ≥0} (h : Rides a Γ ζ τ) :
    IsPath a := by
  refine ⟨h.I ▸ ordConnected_Ioo, fun s hs => ?_⟩
  rw [h.I] at hs
  have hd : 0 < min s (1 - s) / 2 := by
    have := lt_min hs.1 (sub_pos.2 hs.2)
    positivity
  have h1 := min_le_left s (1 - s)
  have h2 := min_le_right s (1 - s)
  have hsub : Icc (s - min s (1 - s) / 2) (s + min s (1 - s) / 2) ⊆ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.1, hs.1], by linarith [hx.2, hs.2]⟩
  have hsub' := hsub.trans Ioo_subset_Ico_self
  refine ⟨_, hd, h.I ▸ hsub, h.posCont.mono hsub', h.posInj.mono hsub', ?_⟩
  have hs' : secantDomain (Icc (s - min s (1 - s) / 2) (s + min s (1 - s) / 2)) ⊆
      secantDomain (Ico 0 1) := fun p hp => ⟨hsub' hp.1, hsub' hp.2.1, hp.2.2⟩
  exact ⟨h.sec.1.mono hs', fun p hp => h.sec.2 p (hs' hp)⟩

theorem sub_of_rides {a a' : Passage} {Γ : ℝ≥0 → ℂ} {ζ₀ ζ : ℝ≥0∞} {τ τ' : ℝ → ℝ≥0}
    (h : Rides a Γ ζ₀ τ) (h' : Rides a' Γ ζ τ') (hle : ζ₀ ≤ ζ) (ho : a.offset = a'.offset) :
    ∃ σ, Sub a a' σ := by
  set σ : ℝ → ℝ := fun r => Function.invFunOn τ' (Ico 0 1) (τ r) with hσdef
  have hσ : ∀ r ∈ Ico (0 : ℝ) 1, σ r ∈ Ico (0 : ℝ) 1 ∧ τ' (σ r) = τ r := fun r hr => by
    have hex : ∃ v ∈ Ico (0 : ℝ) 1, τ' v = τ r := h'.surj _ ((h.lt r hr).trans_le hle)
    exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩
  have hmono : StrictMonoOn σ (Ico 0 1) := fun r hr w hw hrw => by
    rw [← h'.mono.lt_iff_lt (hσ r hr).1 (hσ w hw).1, (hσ r hr).2, (hσ w hw).2]
    exact h.mono hr hw hrw
  have h00 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have h0 : σ 0 = 0 := h'.mono.injOn (hσ 0 h00).1 h00 (by rw [(hσ 0 h00).2, h.zero, h'.zero])
  have hinit : ∀ r ∈ Ico (0 : ℝ) 1, ∀ v ∈ Icc 0 (σ r), ∃ u ∈ Ico (0 : ℝ) 1, σ u = v := by
    intro r hr v hv
    have hv1 : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1, hv.2.trans_lt (hσ r hr).1.2⟩
    have hτ : τ' v ≤ τ r := (hσ r hr).2 ▸ h'.mono.monotoneOn hv1 (hσ r hr).1 hv.2
    obtain ⟨u, hu, hue⟩ := h.surj (τ' v) (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hτ) (h.lt r hr))
    exact ⟨u, hu, h'.mono.injOn (hσ u hu).1 hv1 (by rw [(hσ u hu).2, hue])⟩
  have himg : ∀ r ∈ Ico (0 : ℝ) 1, ∀ w ∈ Ico (0 : ℝ) 1, r < w → Icc 0 (σ w) ⊆ σ '' Ico 0 1 := by
    intro r _ w hw _ v hv
    obtain ⟨u, hu, hue⟩ := hinit w hw v hv
    exact ⟨u, hu, hue⟩
  have hat : ∀ s ∈ Ioo (0 : ℝ) 1, ContinuousAt σ s := by
    intro s hs
    obtain ⟨w, hsw, hw1⟩ := exists_between hs.2
    have hsI := Ioo_subset_Ico_self hs
    have hwI : w ∈ Ico (0 : ℝ) 1 := ⟨(hs.1.trans hsw).le, hw1⟩
    refine hmono.continuousAt_of_image_mem_nhds (Ico_mem_nhds hs.1 hs.2) ?_
    refine mem_of_superset (Icc_mem_nhds ?_ (hmono hsI hwI hsw)) (himg s hsI w hwI hsw)
    exact h0 ▸ hmono h00 hsI hs.1
  have hcont : ContinuousOn σ (Ico 0 1) := by
    intro s hs
    rcases hs.1.lt_or_eq with h1 | h1
    · exact (hat s ⟨h1, hs.2⟩).continuousWithinAt
    · subst h1
      have hh : (2⁻¹ : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hlt : σ 0 < σ 2⁻¹ := hmono h00 hh (by norm_num)
      refine (hmono.continuousWithinAt_right_of_image_mem_nhdsWithin
        (Ico_mem_nhdsGE (one_pos : (0 : ℝ) < 1)) ?_).mono fun x hx => hx.1
      refine mem_of_superset (Icc_mem_nhdsGE hlt) ?_
      rw [h0]
      exact himg 0 h00 2⁻¹ hh (by norm_num)
  have hIoo : ∀ r ∈ Ioo (0 : ℝ) 1, σ r ∈ Ioo (0 : ℝ) 1 := fun r hr =>
    ⟨h0 ▸ hmono h00 (Ioo_subset_Ico_self hr) hr.1, (hσ r (Ioo_subset_Ico_self hr)).1.2⟩
  have hpos : ∀ r ∈ Ico (0 : ℝ) 1, a'.pos (σ r) = a.pos r := fun r hr => by
    rw [h'.pos _ (hσ r hr).1, (hσ r hr).2, h.pos r hr]
  -- the two lifted arguments of the secants agree
  have hmap : MapsTo (fun p : ℝ × ℝ => (σ p.1, σ p.2)) (secantDomain (Ico 0 1)) (secantDomain (Ico 0 1)) :=
    fun p hp => ⟨(hσ _ hp.1).1, (hσ _ hp.2.1).1, hmono hp.1 hp.2.1 hp.2.2⟩
  have hconv : Convex ℝ (secantDomain (Ico (0 : ℝ) 1)) := by
    have e : secantDomain (Ico (0 : ℝ) 1) =
        (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) ∩ {p : ℝ × ℝ | p.1 - p.2 < 0} := by
      ext p
      simp [secantDomain, sub_neg, and_assoc]
    rw [e]
    exact ((convex_Ico _ _).prod (convex_Ico _ _)).inter
      (convex_halfSpace_lt ((LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear) 0)
  set D : ℝ × ℝ → ℝ := fun p => a.arg p.1 p.2 - a'.arg (σ p.1) (σ p.2) with hD
  have hDc : ContinuousOn D (secantDomain (Ico 0 1)) := by
    refine h.sec.1.sub (h'.sec.1.comp ?_ hmap)
    exact (hcont.comp continuousOn_fst fun p hp => hp.1).prodMk
      (hcont.comp continuousOn_snd fun p hp => hp.2.1)
  have hDm : MapsTo D (secantDomain (Ico 0 1)) (AddSubgroup.zmultiples (2 * π)) := by
    intro p hp
    have e1 := (h.sec.2 p hp).2
    have e2 := (h'.sec.2 _ (hmap hp)).2
    simp only [hpos _ hp.1, hpos _ hp.2.1] at e2
    have hn : (‖a.pos p.2 - a.pos p.1‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.2 (h.sec.2 p hp).1
    have e3 := mul_left_cancel₀ hn (e1.symm.trans e2)
    simp only [cis] at e3
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e3
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    rw [zsmul_eq_mul, hD]
    dsimp only
    linarith
  have harg : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, r < w → a.arg r w = a'.arg (σ r) (σ w) := by
    intro r hr w hw hrw
    have m1 : ((0 : ℝ), w) ∈ secantDomain (Ico (0 : ℝ) 1) := ⟨h00, Ioo_subset_Ico_self hw, hw.1⟩
    have m2 : (r, w) ∈ secantDomain (Ico (0 : ℝ) 1) :=
      ⟨Ioo_subset_Ico_self hr, Ioo_subset_Ico_self hw, hrw⟩
    have e := hconv.isPreconnected.constant_of_mapsTo
      (isDiscrete_iff_discreteTopology.2 (inferInstance :
        DiscreteTopology (AddSubgroup.zmultiples (2 * π)))) hDc hDm m2 m1
    have e00 : a'.pos 0 = a.pos 0 := by
      have := hpos 0 h00
      rwa [h0] at this
    have e0 : D (0, w) = 0 := by
      show a.arg 0 w - a'.arg (σ 0) (σ w) = 0
      rw [h0, h.start w hw, h'.start _ (hIoo w hw), hpos w (Ioo_subset_Ico_self hw), e00, sub_self]
    rw [e0] at e
    exact sub_eq_zero.1 e
  refine ⟨σ, h.I, h'.I, hIoo, hmono.mono Ioo_subset_Ico_self, hat, fun s hs v hv hle' => ?_,
    fun s hs => hpos s (Ioo_subset_Ico_self hs), harg, ho, isPath_of_rides h, isPath_of_rides h'⟩
  obtain ⟨u, hu, hue⟩ := hinit s (Ioo_subset_Ico_self hs) v ⟨hv.1.le, hle'⟩
  refine ⟨u, ⟨hu.1.lt_of_ne fun e => ?_, hu.2⟩, hue⟩
  rw [← e, h0] at hue
  exact hv.1.ne hue

namespace Sub

variable {a a' b b' : Passage} {σ ρ : ℝ → ℝ} {k s t T : ℝ}

theorem posI (h : Sub a a' σ) (hs : s ∈ a.I) : a'.pos (σ s) = a.pos s := h.pos s (h.I ▸ hs)

theorem memI (h : Sub a a' σ) (hs : s ∈ a.I) : σ s ∈ a'.I := h.I' ▸ h.maps (h.I ▸ hs)

theorem image_Iic (h : Sub a a' σ) (hT : T ∈ a.I) : σ '' (a.I ∩ Iic T) = a'.I ∩ Iic (σ T) := by
  rw [h.I] at hT ⊢
  rw [h.I']
  ext v
  constructor
  · rintro ⟨u, ⟨hu, huT⟩, rfl⟩
    exact ⟨h.maps hu, h.mono.monotoneOn hu hT huT⟩
  · rintro ⟨hv, hvT⟩
    obtain ⟨u, hu, rfl⟩ := h.init T hT v hv hvT
    exact ⟨u, ⟨hu, (h.mono.le_iff_le hu hT).1 hvT⟩, rfl⟩

theorem image_Iio (h : Sub a a' σ) (hT : T ∈ a.I) : σ '' (a.I ∩ Iio T) = a'.I ∩ Iio (σ T) := by
  rw [h.I] at hT ⊢
  rw [h.I']
  ext v
  constructor
  · rintro ⟨u, ⟨hu, huT⟩, rfl⟩
    exact ⟨h.maps hu, h.mono hu hT huT⟩
  · rintro ⟨hv, hvT⟩
    obtain ⟨u, hu, rfl⟩ := h.init T hT v hv (le_of_lt hvT)
    exact ⟨u, ⟨hu, (h.mono.lt_iff_lt hu hT).1 hvT⟩, rfl⟩

theorem pos_image (h : Sub a a' σ) {J : Set ℝ} (hJ : J ⊆ a.I) : a'.pos '' (σ '' J) = a.pos '' J := by
  rw [image_image]
  exact image_congr fun x hx => h.posI (hJ hx)

theorem isolatedIn (h : Sub a a' σ) (hT : T ∈ a.I) (hi : a.isolatedIn (a.I ∩ Iic T) s) :
    a'.isolatedIn (a'.I ∩ Iic (σ T)) (σ s) := by
  obtain ⟨-, hsJ, hN⟩ := hi
  have hsI : s ∈ a.I := hsJ.1
  refine ⟨h.path'.arc _ (h.memI hsI), h.image_Iic hT ▸ mem_image_of_mem σ hsJ, fun N hN' hc => ?_⟩
  have hpre : σ ⁻¹' N ∈ 𝓝 s := (h.cont s (h.I ▸ hsI)).preimage_mem_nhds hN'
  refine hN _ hpre ?_
  rw [← h.posI hsI]
  refine closure_mono ?_ hc
  rintro z ⟨v, ⟨hvJ, hvN⟩, rfl⟩
  rw [← h.image_Iic hT] at hvJ
  obtain ⟨u, hu, rfl⟩ := hvJ
  exact ⟨u, ⟨hu, hvN⟩, (h.posI hu.1).symm⟩

theorem fresh (h : Sub a a' σ) (hf : a.fresh s) : a'.fresh (σ s) := by
  have hs : s ∈ a.I := hf.2.1.1
  exact h.isolatedIn hs hf

theorem firstAt (ha : Sub a a' σ) (hb : Sub b b' ρ) (h : a.firstAt b T s t) :
    a'.firstAt b' (σ T) (σ s) (ρ t) := by
  obtain ⟨hT, hsT, hi, hf, hp, hdis⟩ := h
  have hs : s ∈ a.I := hi.2.1.1
  have ht : t ∈ b.I := hf.2.1.1
  refine ⟨ha.memI hT, ha.mono (ha.I ▸ hs) (ha.I ▸ hT) hsT, ha.isolatedIn hT hi, hb.fresh hf, ?_, ?_⟩
  · rw [ha.posI hs, hb.posI ht, hp]
  · rw [← hb.image_Iio ht, ← ha.image_Iic hT, hb.pos_image inter_subset_left,
      ha.pos_image inter_subset_left]
    exact hdis

theorem freshAt (ha : Sub a a' σ) (hb : Sub b b' ρ) (h : a.freshAt b s t) :
    a'.freshAt b' (σ s) (ρ t) := by
  obtain ⟨hf, hg, hp⟩ := h
  refine ⟨ha.fresh hf, hb.fresh hg, ?_⟩
  rw [ha.posI hf.2.1.1, hb.posI hg.2.1.1, hp]

theorem twin (h : Sub a a' σ) (hk : chi k ≠ 0) (hs : s ∈ a.I) : Twin a a' s (σ s) := by
  have hs' : s ∈ Ioo (0 : ℝ) 1 := h.I ▸ hs
  obtain ⟨d, hd, h1, -⟩ := h.path.arc s hs
  have hsub : Icc (s - d) (s + d) ⊆ Ioo (0 : ℝ) 1 := h.I ▸ h1
  have hT : Track a a' k (s - d) (s + d) σ := by
    refine ⟨fun x hx => (h.cont x (hsub hx)).continuousWithinAt, h.mono.mono hsub,
      fun r hr => h.pos r (hsub hr), fun x _ => Eventually.of_forall fun z h1' h2' h3' => ?_⟩
    simp only [hgt]
    rw [h.offset, h.arg z.1 (hsub h1') z.2 (hsub h2') h3']
  exact Twin.ofInterior hk hT h.offset ⟨by linarith, by linarith⟩ h.path h.path' h1
    fun r hr => h.I' ▸ h.maps (hsub hr)

end Sub

/-- The rules of the contacts of two passages pass to their initial parts. -/
theorem contacts_of_sub {a a' b b' : Passage} {σ ρ : ℝ → ℝ} {k : ℝ} (hk : chi k ≠ 0) (ha : Sub a a' σ)
    (hb : Sub b b' ρ) {W : Set ℂ}
    (h1 : ∀ T s t, a'.firstAt b' T s t → a'.pos s ∈ H → a'.rule b' k s t)
    (h2 : ∀ s t, a'.freshAt b' s t → a'.pos s ∈ H → Meets k a' b' s t) :
    (∀ T s t, a.firstAt b T s t → a.pos s ∈ H ∩ W → a.rule b k s t) ∧
      (∀ s t, a.freshAt b s t → a.pos s ∈ H ∩ W → Meets k a b s t) := by
  refine ⟨fun T s t hf hp => ?_, fun s t hf hp => ?_⟩
  · have hs : s ∈ a.I := hf.2.2.1.2.1.1
    have ht : t ∈ b.I := hf.2.2.2.1.2.1.1
    have r := h1 _ _ _ (ha.firstAt hb hf) (by rw [ha.posI hs]; exact hp.1)
    exact rule_tr (ha.twin hk hs).symm (hb.twin hk ht).symm r
  · have hs : s ∈ a.I := hf.1.2.1.1
    have ht : t ∈ b.I := hf.2.1.2.1.1
    have r := h2 _ _ (ha.freshAt hb hf) (by rw [ha.posI hs]; exact hp.1)
    exact RuleAt.tr (ha.twin hk hs) (hb.twin hk ht) r

/-! ## The line stopped at the exit -/

theorem exit_pos {V : Set ℂ} (hV : IsOpen V) {x : ℝ} (hx : (x : ℂ) ∈ V) {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}
    (h : Nice x Γ ζ) : 0 < exitTime V Γ ζ := by
  have hc : ContinuousWithinAt Γ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ} 0 := h.reg.1 0 (by simp)
  have hmem : Γ ⁻¹' V ∈ 𝓝[{t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ}] 0 :=
    hc.preimage_mem_nhdsWithin (hV.mem_nhds (h.zero ▸ hx))
  obtain ⟨N, hN, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hmem
  obtain ⟨e, he, heN⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨c, hc0, hce⟩ : ∃ c : ℝ≥0, 0 < c ∧ (c : ℝ) < e :=
    ⟨(e / 2).toNNReal, Real.toNNReal_pos.2 (half_pos he), by
      rw [Real.coe_toNNReal _ (half_pos he).le]; linarith⟩
  have hm : 0 < min (c : ℝ≥0∞) ζ := lt_min (ENNReal.coe_pos.2 hc0) h.pos
  refine lt_of_lt_of_le hm (le_min (min_le_right _ _) (le_iInf₂ fun t ht => ?_))
  by_contra hlt
  push Not at hlt
  have htc : t < c := ENNReal.coe_lt_coe.1 (hlt.trans_le (min_le_left _ _))
  refine ht (hsub ⟨heN ?_, (hlt.trans_le (min_le_right _ _)).le⟩)
  rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg]
  exact (NNReal.coe_lt_coe.2 htc).trans hce

theorem sub_upTo {V : Set ℂ} (hV : IsOpen V) {x : ℝ} (hx : (x : ℂ) ∈ V) {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}
    (h : Nice x Γ ζ) (k θ : ℝ) :
    ∃ σ, Sub (boundaryPassage k θ (upTo V Γ ζ)) (boundaryPassage k θ (completedTrace Γ ζ)) σ := by
  have hle : exitTime V Γ ζ ≤ ζ := min_le_left _ _
  have h0 : (Γ 0).im = 0 := by rw [h.zero]; simp
  have hr : Regular Γ (exitTime V Γ ζ) := by
    refine ⟨h.reg.1.mono fun t ht => le_trans ht hle, fun htop => h.reg.2 ?_⟩
    exact top_le_iff.1 (htop ▸ hle)
  obtain ⟨τ, R⟩ := rides_ct hr (h.inj.mono fun t ht => lt_of_lt_of_le ht hle) (exit_pos hV hx h) h0
    (fun t ht => h.im t (ht.le.trans hle)) k θ
  obtain ⟨τ', R'⟩ := rides_ct h.reg h.inj h.pos h0 (fun t ht => h.im t ht.le) k θ
  exact sub_of_rides R R' hle rfl

/-! ## The rule of the contacts -/

/-- **Theorem 1.7 for such data**: two lines from the boundary, at contacts in `V`. -/
theorem interaction_general {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (g : ℝ → ℝ) (S : Set ℝ) (u : ℂ → ℝ) (b : Steps) (V : Set ℂ)
    (hd : NearData g S u b V) (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h g S)
    (hlaw : HasLawOn P h (gffLaw hWin u)) (x₁ x₂ θ₁ θ₂ : ℝ) (hx₁ : (x₁ : ℂ) ∈ V) (hx₂ : (x₂ : ℂ) ∈ V)
    (hr₁ : (b.word k x₁ θ₁).ready) (hr₂ : (b.word k x₂ θ₂).ready) (X Y : Ω → Curve)
    (hX : LineUpTo k b x₁ θ₁ V hd.open_ P h X) (hY : LineUpTo k b x₂ θ₂ V hd.open_ P h Y) :
    ∀ᵐ ω ∂P,
      let A := boundaryPassage k θ₁ (X ω)
      let B := boundaryPassage k θ₂ (Y ω)
      (∀ T s t, A.firstAt B T s t → A.pos s ∈ H ∩ V → A.rule B k s t) ∧
      (∀ s t, A.freshAt B s t → A.pos s ∈ H ∩ V → Meets k A B s t) := by
  obtain ⟨-, F₁, η₁, ζ₁, hF₁, hfl₁, hup₁, hP₁⟩ := hX
  obtain ⟨-, F₂, η₂, ζ₂, hF₂, hfl₂, hup₂, hP₂⟩ := hY
  have hb := hd.valid
  have : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld (win V hd.open_)) := LQGMetric.standardBorelSpace_distOn _
  have hG := gff_law hb
  have hlawb : HasLawOn b.law (id : HField → HField) b.law := ⟨aemeasurable_id, Measure.map_id⟩
  set r : HField → Fld (win V hd.open_) := restrictField (win V hd.open_) with hrdef
  have hr : Measurable r := N2_3R.measurable_restrictField (inf_le_right : win V hd.open_ ≤ hWin)
  have hA₁ : IGBlueprint.PrintedIV.Domain.IsLine k b b.law id (.bdry x₁) θ₁
      (fun y => boundaryPassage k θ₁ (completedTrace (η₁ y) (ζ₁ y))) :=
    ⟨hr₁, _, ⟨N6_3Line.aemeasurable_completed hk.1 hfl₁, η₁, ζ₁, hfl₁, Eventually.of_forall fun _ => rfl⟩, rfl⟩
  have hA₂ : IGBlueprint.PrintedIV.Domain.IsLine k b b.law id (.bdry x₂) θ₂
      (fun y => boundaryPassage k θ₂ (completedTrace (η₂ y) (ζ₂ y))) :=
    ⟨hr₂, _, ⟨N6_3Line.aemeasurable_completed hk.1 hfl₂, η₂, ζ₂, hfl₂, Eventually.of_forall fun _ => rfl⟩, rfl⟩
  let p : Fld (win V hd.open_) → Prop := fun f =>
      (∀ T s t, (boundaryPassage k θ₁ (F₁ f)).firstAt (boundaryPassage k θ₂ (F₂ f)) T s t →
            (boundaryPassage k θ₁ (F₁ f)).pos s ∈ H ∩ V →
            (boundaryPassage k θ₁ (F₁ f)).rule (boundaryPassage k θ₂ (F₂ f)) k s t) ∧
          (∀ s t, (boundaryPassage k θ₁ (F₁ f)).freshAt (boundaryPassage k θ₂ (F₂ f)) s t →
            (boundaryPassage k θ₁ (F₁ f)).pos s ∈ H ∩ V →
            Meets k (boundaryPassage k θ₁ (F₁ f)) (boundaryPassage k θ₂ (F₂ f)) s t)
  have key : ∀ᵐ y ∂b.law, p (r y) := by
    filter_upwards [IGBlueprint.PrintedIV.Assembly.flow_line_interaction_halfPlane b.law k hk b hb id hG hlawb
        (.bdry x₁) (.bdry x₂) θ₁ θ₂ _ _ hA₁ hA₂,
      ae_nice hk hb hG hr₁ hfl₁, ae_nice hk hb hG hr₂ hfl₂, hup₁, hup₂] with y hI n₁ n₂ u₁ u₂
    obtain ⟨σ, s₁⟩ := sub_upTo hd.open_ hx₁ n₁ k θ₁
    obtain ⟨ρ, s₂⟩ := sub_upTo hd.open_ hx₂ n₂ k θ₂
    rw [u₁] at s₁
    rw [u₂] at s₂
    have hchi : chi k ≠ 0 := (IGBlueprint.Lib.N43_1Fin.chi_pos hk).ne'
    exact contacts_of_sub hchi s₁ s₂ hI.1 hI.2.1
  have key' : ∀ᵐ f ∂(gffLaw hWin u).map r, p f :=
    (local_data_ac g S u b V hd).1.ae_le (ae_map_of_ae_comp b.law (p := p) hr key)
  have : IsProbabilityMeasure (gffLaw hWin u) := by
    rw [← hlaw.2]
    exact (Measure.isProbabilityMeasure_map_iff hlaw.1).2 inferInstance
  have key'' : ∀ᵐ ω ∂P, p (r (h ω)) := ae_of_ae_map hlaw.1 (by rw [hlaw.2]; exact ae_of_ae_map hr.aemeasurable key')
  filter_upwards [key'', hP₁, hP₂] with ω h1 e1 e2
  rw [e1, e2]
  exact h1

end IGBlueprint.PrintedIV.General
