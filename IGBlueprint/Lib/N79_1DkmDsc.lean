import IGBlueprint.Lib.GaMarkov79
import IGBlueprint.Lib.N79_1DiscMarkov

/-!
# Node 79.1: the Markov property of the field in finitely many discs, with the variance between two Green values

Taken over from the other group: `proposals/open-pieces/79.1/DiscMarkov.lean`, branch `group-a/open-pieces`, commit 7af7395b. The definitions and lemmas of that file which stand word for word in
`GaMarkov79` are imported. `DiscMarkov`, `weak` and `markov_of` have the names of older statements of `GaMarkov79` with other words, so the five declarations below are in the name space
`IGBlueprint.Lib.N79_1Dkm` instead of `IGBlueprint.QMarkov`; their text is unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dkm

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.QMarkov
open IGBlueprint.Lib.N79_1Cross IGBlueprint.Lib.N79_1Field
open scoped Topology ENNReal Distributions Classical

variable {p : PairParameters}

/-- `DiscMarkov` (Gaussian field theory, no lines; proved below as `disc_markov`): the Markov property of the field of
`I` in finitely many discs, the harmonic part being the conditional mean of the pairing. The conditional variance `v` lies
between the Green forms of the windows inside the discs and around them. -/
def DiscMarkov (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → ∀ l : List Disc, (block l : Set ℂ) ⊆ points I.window →
    ∀ f : Test (⊤ : Window), tsupport (f : ℂ → ℝ) ⊆ coreSet l → ∃ v : ℝ,
      (((I.gaussian p)[fun h => cis (h (asTest I.window f)) | outside I l])
        =ᵐ[I.gaussian p]
      fun h => cis (((I.gaussian p)[fun h' => h' (asTest I.window f) | outside I l]) h) *
        Complex.exp (-(v : ℂ) / 2)) ∧
      (∀ W : Window, W ≤ I.window → (W : Set ℂ) ⊆ block l → tsupport (f : ℂ → ℝ) ⊆ W →
        QuantumZipper.zeroGFFTestCov W f f ≤ v) ∧
      (∀ V : Window, (block l : Set ℂ) ⊆ V → V ≤ I.window → tsupport (f : ℂ → ℝ) ⊆ V →
        v ≤ QuantumZipper.zeroGFFTestCov V f f)

theorem disc_markov (hadm : CutAdmissible p) : DiscMarkov p := by
  intro I hI l hbl f hf
  obtain ⟨hU, hm⟩ := hadm I hI
  have hP := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw hU hm
  have hfU : tsupport (f : ℂ → ℝ) ⊆ points I.window := hf.trans ((core_sub_block l).trans hbl)
  have e := asTest_coe' f hfU
  have hz := IGBlueprint.Lib.N25_2.isZeroBoundaryGFF_gffLaw hU hm
  obtain ⟨v, h1, h2, h3⟩ := IGBlueprint.Lib.N79_1Markov.condExp_cis I.window hU hz (fun T => T)
    (fun φ => regular I.window (I.physicalMean p) φ) (fun T φ => by simp) (block l) (block l).isCompact
    (asTest I.window f)
  rw [e] at h2 h3
  exact ⟨v, h1, h2, h3⟩

/-- Variances squeezed between the Green forms of the discs inside `J` and of `J` give the field of `J`. -/
lemma var_limit (hadm : CutAdmissible p) (J : AnnularCut) (hJ : J.marked) (f : Test (⊤ : Window))
    (hf : tsupport (f : ℂ → ℝ) ⊆ points J.window) (v : ℕ → ℝ)
    (hb : ∀ᶠ n in atTop, QuantumZipper.zeroGFFTestCov (points (win (block (inside J n) : Set ℂ))) f f ≤ v n ∧
      v n ≤ QuantumZipper.zeroGFFTestCov (points J.window) f f) :
    Tendsto (fun n => Complex.exp (-(v n : ℂ) / 2) * cis (meanPair p J f)) atTop (𝓝 (charInt p J f)) := by
  have eW := asTest_coe' f hf
  have hex : ∀ C, IsCompact C → C ⊆ points J.window →
      ∀ᶠ n in atTop, C ⊆ points (win (block (inside J n) : Set ℂ)) := fun C hC hCJ =>
    (cover J hC hCJ).mono fun n hn => hn.trans
      (interior_maximal (core_sub_block _) (isOpen_biUnion fun _ _ => Metric.isOpen_ball))
  have hlim := IGBlueprint.Lib.N79_1Disc.tendsto_zeroGFFTestCov
    (V := fun n => points (win (block (inside J n) : Set ℂ))) (W := J.window)
    (fun a b h => interior_mono (iUnion₂_subset fun d hd =>
      subset_biUnion_of_mem (u := fun d => (Lib.N79_1Cross.disc d : Set ℂ)) ((inside_sublist J h).subset hd)))
    (fun n => interior_subset.trans (block_inside J n)) hex (hadm J hJ).1 (asTest J.window f) (asTest J.window f)
  rw [eW] at hlim
  have hv : Tendsto v atTop (𝓝 (QuantumZipper.zeroGFFTestCov (points J.window) f f)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds (hb.mono fun _ h => h.1)
      (hb.mono fun _ h => h.2)
  have hexp : Tendsto (fun n => Complex.exp (-(v n : ℂ) / 2)) atTop
      (𝓝 (Complex.exp (-(QuantumZipper.zeroGFFTestCov (points J.window) f f : ℂ) / 2))) := by
    have h := (Complex.continuous_ofReal.tendsto _).comp hv
    exact (Complex.continuous_exp.tendsto _).comp (h.neg.div_const 2)
  have hR : charInt p J f =
      Complex.exp (-(QuantumZipper.zeroGFFTestCov (points J.window) f f : ℂ) / 2) * cis (meanPair p J f) := by
    unfold charInt meanPair
    rw [show J.gaussian p = gffLaw J.window (J.physicalMean p) from rfl,
      IGBlueprint.Lib.N79_1Disc.integral_cis_gffLaw (hadm J hJ).1 (hadm J hJ).2, eW, mul_comm]
    rfl
  rw [hR]
  exact hexp.mul_const _

theorem weak (hadm : CutAdmissible p) (hmeas : CutMeasurable p) (hloc : CutLocal p)
    (hcm : CutMean p) (I : AnnularCut) (s : ℝ) (F : Fld I.window → AnnularCut)
    (hG : Grown p I s F) (f : Test (⊤ : Window)) (B : Set AnnularCut) (hB : MeasurableSet B) :
    ∫ h in {h | F h ∈ B ∧ tsupport (f : ℂ → ℝ) ⊆ points (F h).window},
        cis (h (asTest I.window f)) ∂I.gaussian p =
      ∫ h in {h | F h ∈ B ∧ tsupport (f : ℂ → ℝ) ⊆ points (F h).window},
        charInt p (F h) f ∂I.gaussian p := by
  classical
  obtain ⟨hmk, hsep, hs, hF, hgrow⟩ := hG
  have hG' : Grown p I s F := ⟨hmk, hsep, hs, hF, hgrow⟩
  set P := I.gaussian p with hPdef
  have hP : IsProbabilityMeasure P := cutLaw_of hadm I hmk
  have hdm := disc_markov hadm
  set φ := asTest I.window f with hφ
  set T := tsupport (f : ℂ → ℝ) with hTdef
  have hT : IsCompact T := f.hasCompactSupport.isCompact
  set G := {h : Fld I.window | F h ∈ B ∧ T ⊆ points (F h).window} with hGdef
  have hwin : ∀ C : Set ℂ, IsCompact C →
      NullMeasurableSet {J : AnnularCut | C ⊆ points J.window} (P.map F) := (hmeas I s F hG').1
  have hGm : NullMeasurableSet G P := (hF.nullMeasurable hB).inter (npre hF (hwin T hT))
  have hle : ∀ᵐ h ∂P, (F h).window ≤ I.window := hgrow.mono fun h hh => window_le hh
  have hmarked : ∀ᵐ h ∂P, (F h).marked := hgrow.mono fun h ⟨_, _, hc⟩ => hc.2.1
  set m : List Disc → Fld I.window → ℝ := fun l => P[fun h' => h' φ | outside I l] with hm
  set g : Fld I.window → ℂ := fun h => cis (h φ) with hg
  have hgm : Measurable g := measurable_cis_apply φ
  have hgi : Integrable g P :=
    Integrable.of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall fun h => by simp [hg, norm_cis'])
  set vr : List Disc → ℝ := fun l => if h : (block l : Set ℂ) ⊆ points I.window ∧ T ⊆ coreSet l then
    Classical.choose (hdm I hmk l h.1 f h.2) else 0 with hvr
  set D : List Disc → ℂ := fun l => Complex.exp (-(vr l : ℂ) / 2) with hD
  set q : ℕ → Fld I.window → ℂ := fun n h => cis (m (inside (F h) n) h) * D (inside (F h) n) with hq
  set Gn : ℕ → Set (Fld I.window) := fun n => G ∩ {h | T ⊆ coreSet (inside (F h) n)} with hGn
  have hstep : ∀ n, NullMeasurableSet (Gn n) P ∧ AEStronglyMeasurable (q n) (P.restrict (Gn n)) ∧
      (∀ᵐ h ∂P.restrict (Gn n), ‖q n h‖ ≤ 1) ∧ ∫ h in Gn n, g h ∂P = ∫ h in Gn n, q n h ∂P := by
    intro n
    set L := (List.range n).map dsc with hL
    set S : Finset (List Disc) := (L.sublists.toFinset).filter fun l => T ⊆ coreSet l with hS
    set A : List Disc → Set (Fld I.window) := fun l => G ∩ {h | inside (F h) n = l} with hA
    have hSl : ∀ l, NullMeasurableSet {J : AnnularCut | inside J n = l} (P.map F) := fun l =>
      nm_filter (fun d (J : AnnularCut) => Lib.N79_1Cross.disc d ⊆ points J.window)
        (fun d => hwin _ (by exact isCompact_closedBall _ _)) L l
    have hAm : ∀ l, NullMeasurableSet (A l) P := fun l => hGm.inter (npre hF (hSl l))
    have hcover : Gn n = ⋃ l ∈ S, A l := by
      ext h
      simp only [hGn, hA, mem_inter_iff, mem_setOf_eq, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨inside (F h) n, ?_, h1, rfl⟩
        rw [hS, Finset.mem_filter, List.mem_toFinset, List.mem_sublists]
        exact ⟨List.filter_sublist, h2⟩
      · rintro ⟨l, hl, h1, rfl⟩
        rw [hS, Finset.mem_filter] at hl
        exact ⟨h1, hl.2⟩
    have hdisj : (S : Set (List Disc)).Pairwise (Function.onFun (AEDisjoint P) A) := by
      intro l _ l' _ hne
      refine Disjoint.aedisjoint (Set.disjoint_left.2 fun h h1 h2 => hne ?_)
      exact h1.2.symm.trans h2.2
    have hl1 : ∀ l ∈ S, AEStronglyMeasurable (q n) (P.restrict (A l)) ∧
        (∀ᵐ h ∂P.restrict (A l), ‖q n h‖ ≤ 1) ∧ ∫ h in A l, g h ∂P = ∫ h in A l, q n h ∂P := by
      intro l hl
      have hTl : T ⊆ coreSet l := (Finset.mem_filter.1 hl).2
      by_cases hbl : (block l : Set ℂ) ⊆ points I.window
      · obtain ⟨S', hS', eS⟩ : ∃ S', MeasurableSet S' ∧ S' =ᵐ[P.map F] {J : AnnularCut | inside J n = l} :=
          ⟨toMeasurable (P.map F) _, measurableSet_toMeasurable _ _, (hSl l).toMeasurable_ae_eq⟩
        obtain ⟨W', hW', eW⟩ : ∃ W', MeasurableSet W' ∧ W' =ᵐ[P.map F] {J : AnnularCut | T ⊆ points J.window} :=
          ⟨toMeasurable (P.map F) _, measurableSet_toMeasurable _ _, (hwin T hT).toMeasurable_ae_eq⟩
        obtain ⟨E, hE, hEe⟩ := hloc I s F hG' (B ∩ W' ∩ S') ((hB.inter hW').inter hS') l hbl
        have hEA : E =ᵐ[P] A l := by
          have h1 := ae_of_ae_map hF eS.mem_iff
          have h2 := ae_of_ae_map hF eW.mem_iff
          refine eventuallyEq_set.2 ?_
          filter_upwards [hEe, h1, h2] with h hh h1 h2
          rw [hh, mem_inter_iff, mem_inter_iff, h1, h2]
          constructor
          · rintro ⟨⟨⟨hb, hw⟩, hi⟩, -⟩
            exact ⟨⟨hb, hw⟩, hi⟩
          · rintro ⟨⟨hb, hw⟩, hi⟩
            refine ⟨⟨⟨hb, hw⟩, hi⟩, ?_⟩
            have hi' : inside (F h) n = l := hi
            rw [← hi']
            exact block_inside _ _
        have hr : P.restrict (A l) = P.restrict E := (Measure.restrict_congr_set hEA).symm
        have hcm' := (Classical.choose_spec (hdm I hmk l hbl f hTl)).1
        have hvl : vr l = Classical.choose (hdm I hmk l hbl f hTl) := dif_pos ⟨hbl, hTl⟩
        set c : Fld I.window → ℂ := fun h => cis (m l h) * D l with hc
        have hqc : q n =ᵐ[P.restrict (A l)] c := by
          refine (ae_restrict_iff'₀ (hAm l)).2 (Eventually.of_forall fun h hh => ?_)
          have hi : inside (F h) n = l := hh.2
          simp only [hq, hc, hi]
        have hce : P[g | outside I l] =ᵐ[P] c := by
          have e : c = fun h => cis (m l h) *
              Complex.exp (-((Classical.choose (hdm I hmk l hbl f hTl) : ℝ) : ℂ) / 2) := by
            funext h
            simp only [hc, hD, hvl]
          rw [e]
          exact hcm'
        have hcsm : AEStronglyMeasurable c P :=
          ((stronglyMeasurable_condExp.mono (outside_le I l)).aestronglyMeasurable).congr hce
        have hb1 : ∀ᵐ h ∂P, ‖c h‖ ≤ 1 := by
          have h1 : ∀ᵐ h ∂P, ‖(P[g | outside I l]) h‖ ≤ (P[fun h => ‖g h‖ | outside I l]) h :=
            norm_condExp_le g
          have h2 : (fun h => ‖g h‖) = fun _ : Fld I.window => (1 : ℝ) :=
            funext fun h => norm_cis' _
          rw [h2, condExp_const (outside_le I l)] at h1
          filter_upwards [h1, hce] with h h1 h3
          rwa [← h3]
        refine ⟨(hcsm.restrict).congr hqc.symm, ?_, ?_⟩
        · filter_upwards [hqc, ae_restrict_of_ae hb1] with h h1 h2
          rwa [h1]
        · rw [integral_congr_ae hqc, hr,
            ← setIntegral_condExp (outside_le I l) hgi hE]
          exact integral_congr_ae (ae_restrict_of_ae hce)
      · have h0 : P (A l) = 0 := by
          refine measure_eq_zero_iff_ae_notMem.2 ?_
          filter_upwards [hle] with h hh hmem
          refine hbl (subset_trans ?_ hh)
          have hi : inside (F h) n = l := hmem.2
          rw [← hi]
          exact block_inside _ _
        have hr : P.restrict (A l) = 0 := Measure.restrict_eq_zero.2 h0
        rw [hr]
        exact ⟨aestronglyMeasurable_zero_measure _, by simp, by simp⟩
    have hsm : AEStronglyMeasurable (q n) (P.restrict (Gn n)) := by
      have e : Gn n = ⋃ l : S, A l.1 := by
        rw [hcover]
        ext h
        simp
      rw [e]
      exact aestronglyMeasurable_iUnion_iff.2 fun l => (hl1 l.1 l.2).1
    have hbd : ∀ᵐ h ∂P.restrict (Gn n), ‖q n h‖ ≤ 1 := by
      rw [hcover, ae_restrict_biUnion_finset_iff]
      exact fun l hl => (hl1 l hl).2.1
    have hGnm : NullMeasurableSet (Gn n) P := by
      rw [hcover]
      exact Finset.nullMeasurableSet_biUnion S fun l _ => hAm l
    have hsplit : ∀ k : Fld I.window → ℂ, IntegrableOn k (Gn n) P →
        ∫ h in Gn n, k h ∂P = ∑ l : S, ∫ h in A l.1, k h ∂P := by
      intro k hk
      have e : Gn n = ⋃ l : S, A l.1 := by
        rw [hcover]
        ext h
        simp
      rw [e] at hk ⊢
      rw [integral_iUnion_ae (fun l : S => hAm l.1)
        (fun a b hab => hdisj a.2 b.2 fun h => hab (Subtype.ext h)) hk, tsum_fintype]
    refine ⟨hGnm, hsm, hbd, ?_⟩
    rw [hsplit g hgi.integrableOn, hsplit (q n) (Integrable.of_bound hsm 1 hbd)]
    exact Finset.sum_congr rfl fun l _ => (hl1 l.1 l.2).2.2
  have hmem : ∀ h ∈ G, ∀ᶠ n in atTop, h ∈ Gn n := fun h hh =>
    (cover (F h) hT hh.2).mono fun n hn => ⟨hh, hn⟩
  have hnot : ∀ h ∉ G, ∀ n, h ∉ Gn n := fun h hh n hn => hh hn.1
  have lim1 : Tendsto (fun n => ∫ h, (Gn n).indicator g h ∂P) atTop (𝓝 (∫ h, G.indicator g h ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => hgm.aestronglyMeasurable.indicator₀ (hstep n).1) (integrable_const _)
      (fun n => Eventually.of_forall fun h => ?_) (Eventually.of_forall fun h => ?_)
    · exact le_trans (norm_indicator_le_norm_self _ _) (by simp [hg, norm_cis'])
    · by_cases hh : h ∈ G
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hmem h hh] with n hn
        rw [indicator_of_mem hn, indicator_of_mem hh]
      · simp only [indicator_of_notMem hh, fun n => indicator_of_notMem (hnot h hh n) g]
        exact tendsto_const_nhds
  have lim2 : Tendsto (fun n => ∫ h, (Gn n).indicator (q n) h ∂P) atTop
      (𝓝 (∫ h, G.indicator (fun h => charInt p (F h) f) h ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (aestronglyMeasurable_indicator_iff₀ (hstep n).1).2 (hstep n).2.1) (integrable_const _)
      (fun n => ?_) ?_
    · have := (ae_restrict_iff'₀ (hstep n).1).1 (hstep n).2.2.1
      filter_upwards [this] with h hh
      by_cases hmemn : h ∈ Gn n
      · rw [indicator_of_mem hmemn]
        exact hh hmemn
      · rw [indicator_of_notMem hmemn, norm_zero]
        exact zero_le_one
    · filter_upwards [hcm I s F hG' f, hmarked, hle] with h hmean hmk' hw
      by_cases hh : h ∈ G
      · have h1 : Tendsto (fun n => q n h) atTop (𝓝 (charInt p (F h) f)) := by
          have hvb : ∀ᶠ n in atTop,
              QuantumZipper.zeroGFFTestCov (points (win (block (inside (F h) n) : Set ℂ))) f f ≤ vr (inside (F h) n) ∧
              vr (inside (F h) n) ≤ QuantumZipper.zeroGFFTestCov (points (F h).window) f f := by
            refine (cover (F h) hT hh.2).mono fun n hn => ?_
            have hbl : (block (inside (F h) n) : Set ℂ) ⊆ points I.window := (block_inside _ _).trans hw
            have hvl : vr (inside (F h) n) = Classical.choose (hdm I hmk _ hbl f hn) := dif_pos ⟨hbl, hn⟩
            obtain ⟨-, hlo, hhi⟩ := Classical.choose_spec (hdm I hmk _ hbl f hn)
            rw [hvl]
            exact ⟨hlo (win (block (inside (F h) n) : Set ℂ)) (interior_subset.trans hbl) interior_subset
                (hn.trans (interior_maximal (core_sub_block _) (isOpen_biUnion fun _ _ => Metric.isOpen_ball))),
              hhi (F h).window (block_inside _ _) hw hh.2⟩
          have a := var_limit hadm (F h) hmk' f hh.2 (fun n => vr (inside (F h) n)) hvb
          have b : Tendsto (fun n => cis (m (inside (F h) n) h - meanPair p (F h) f)) atTop (𝓝 (cis 0)) := by
            have hc : Continuous cis := by
              unfold cis
              fun_prop
            refine (hc.tendsto 0).comp ?_
            have := (hmean hh.2).sub_const (meanPair p (F h) f)
            simpa only [sub_self, hm] using this
          have c := a.mul b
          have e0 : cis 0 = 1 := by simp [cis]
          rw [e0, mul_one] at c
          refine c.congr fun n => ?_
          have e : cis (meanPair p (F h) f) * cis (m (inside (F h) n) h - meanPair p (F h) f) =
              cis (m (inside (F h) n) h) := by
            unfold cis
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          show D (inside (F h) n) * cis (meanPair p (F h) f) *
              cis (m (inside (F h) n) h - meanPair p (F h) f) = q n h
          rw [mul_assoc, e, mul_comm]
        rw [indicator_of_mem hh]
        refine h1.congr' ?_
        filter_upwards [hmem h hh] with n hn
        rw [indicator_of_mem hn]
      · simp only [indicator_of_notMem hh, fun n => indicator_of_notMem (hnot h hh n) (q n)]
        exact tendsto_const_nhds
  have heq : ∀ n, ∫ h, (Gn n).indicator g h ∂P = ∫ h, (Gn n).indicator (q n) h ∂P := fun n => by
    rw [integral_indicator₀ (hstep n).1, integral_indicator₀ (hstep n).1]
    exact (hstep n).2.2.2
  have := tendsto_nhds_unique (lim1.congr heq) lim2
  rwa [integral_indicator₀ hGm, integral_indicator₀ hGm] at this

theorem markov_of (hadm : CutAdmissible p) (hmeas : CutMeasurable p) (hloc : CutLocal p)
    (hcm : CutMean p) : IGBlueprint.QRoot.Markov p := by
  classical
  intro I hmk hsep s hs F hF hgrow
  have hG : Grown p I s F := ⟨hmk, hsep, hs, hF, hgrow⟩
  set P := I.gaussian p with hPdef
  have hP : IsProbabilityMeasure P := cutLaw_of hadm I hmk
  have hsb : StandardBorelSpace (Fld I.window) := LQGMetric.standardBorelSpace_distOn I.window
  have hne : Nonempty (Fld I.window) := ⟨0⟩
  set K := condDistrib id F P with hK
  have hμF : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  have hpair : AEMeasurable (fun h => (F h, h)) P := hF.prodMk aemeasurable_id
  have hdis : (P.map F) ⊗ₘ K = P.map (fun h => (F h, h)) := compProd_map_condDistrib hF aemeasurable_id
  refine ⟨K, ⟨hF, aemeasurable_id, K.measurable.aemeasurable, Eventually.of_forall fun J => inferInstance,
    fun A B hA hB => ?_⟩, ?_⟩
  · have h1 := congrArg (fun κ : Measure (AnnularCut × Fld I.window) => κ (A ×ˢ B)) hdis
    simp only [Measure.compProd_apply_prod hA hB] at h1
    rw [Measure.map_apply_of_aemeasurable hpair (hA.prod hB),
      Measure.restrict_map_of_aemeasurable hF hA,
      lintegral_map' (K.measurable_coe hB).aemeasurable (hF.restrict.mono_measure (by exact le_rfl))] at h1
    exact h1.symm
  · have hmarkedJ : ∀ᵐ J ∂P.map F, J.marked :=
      IGBlueprint.Lib.N79_1Image.ae_map_of_standard hF (hgrow.mono fun h ⟨_, _, hc⟩ => hc.2.1)
    have hleJ : ∀ᵐ J ∂P.map F, J.window ≤ I.window :=
      IGBlueprint.Lib.N79_1Image.ae_map_of_standard hF (hgrow.mono fun h hh => window_le hh)
    have hchar : ∀ f : Test (⊤ : Window), ∀ᵐ J ∂P.map F, tsupport (f : ℂ → ℝ) ⊆ points J.window →
        ∫ k, cis (k (asTest I.window f)) ∂K J = charInt p J f := by
      intro f
      set W := {J : AnnularCut | tsupport (f : ℂ → ℝ) ⊆ points J.window} with hW
      have hWm : NullMeasurableSet W (P.map F) := (hmeas I s F hG).1 _ f.hasCompactSupport.isCompact
      obtain ⟨T, hT, eT⟩ : ∃ T, MeasurableSet T ∧ T =ᵐ[P.map F] W :=
        ⟨toMeasurable (P.map F) _, measurableSet_toMeasurable _ _, hWm.toMeasurable_ae_eq⟩
      set ν := (P.map F).restrict T with hν
      have hνW : ν = (P.map F).restrict W := Measure.restrict_congr_set eT
      set g : AnnularCut × Fld I.window → ℂ := fun z => cis (z.2 (asTest I.window f)) with hg
      have hgm : Measurable g := (measurable_cis_apply _).comp measurable_snd
      set u : AnnularCut → ℂ := fun J => ∫ k, cis (k (asTest I.window f)) ∂K J with hu
      set v : AnnularCut → ℂ := fun J => charInt p J f with hv
      have husm : StronglyMeasurable u :=
        (measurable_cis_apply (asTest I.window f)).stronglyMeasurable.integral_kernel (κ := K)
      have hui : Integrable u ν := by
        refine Integrable.of_bound husm.aestronglyMeasurable 1 (Eventually.of_forall fun J => ?_)
        refine le_trans (norm_integral_le_of_norm_le_const (C := 1)
          (Eventually.of_forall fun k => (norm_cis' _).le)) ?_
        simp
      have hvm : AEMeasurable v ν := by
        rw [hνW]
        exact (hmeas I s F hG).2 f
      have hvi : Integrable v ν := by
        refine Integrable.of_bound hvm.aestronglyMeasurable 1 ?_
        filter_upwards [ae_restrict_of_ae hmarkedJ] with J hJ
        have := cutLaw_of hadm J hJ
        refine le_trans (norm_integral_le_of_norm_le_const (C := 1)
          (Eventually.of_forall fun k => (norm_cis' _).le)) ?_
        simp
      have hae : u =ᵐ[ν] v := by
        refine Integrable.ae_eq_of_forall_setIntegral_eq u v hui hvi fun B hB _ => ?_
        have hBT : MeasurableSet (B ∩ T) := hB.inter hT
        have e1 : ν.restrict B = (P.map F).restrict (B ∩ T) := Measure.restrict_restrict hB
        have hsets : F ⁻¹' (B ∩ T) =ᵐ[P] {h | F h ∈ B ∧ tsupport (f : ℂ → ℝ) ⊆ points (F h).window} := by
          refine eventuallyEq_set.2 ?_
          filter_upwards [ae_of_ae_map hF eT.mem_iff] with h hh
          exact and_congr Iff.rfl hh
        have lhs : ∫ J in B ∩ T, u J ∂P.map F = ∫ h in F ⁻¹' (B ∩ T), cis (h (asTest I.window f)) ∂P := by
          have a : ∫ z in (B ∩ T) ×ˢ univ, g z ∂((P.map F) ⊗ₘ K) =
              ∫ J in B ∩ T, ∫ k in univ, g (J, k) ∂K J ∂P.map F := by
            refine Measure.setIntegral_compProd hBT MeasurableSet.univ ?_
            exact (Integrable.of_bound hgm.aestronglyMeasurable 1
              (Eventually.of_forall fun z => (norm_cis' _).le)).integrableOn
          simp only [Measure.restrict_univ] at a
          rw [hdis, setIntegral_map (hBT.prod MeasurableSet.univ) hgm.aestronglyMeasurable hpair] at a
          have e2 : (fun h => (F h, h)) ⁻¹' ((B ∩ T) ×ˢ univ) = F ⁻¹' (B ∩ T) := by
            ext h
            simp
          rw [e2] at a
          exact a.symm
        have rhs : ∫ J in B ∩ T, v J ∂P.map F = ∫ h in F ⁻¹' (B ∩ T), charInt p (F h) f ∂P := by
          have e3 : (P.map F).restrict (B ∩ T) = (P.restrict (F ⁻¹' (B ∩ T))).map F :=
            Measure.restrict_map_of_aemeasurable hF hBT
          have hvs : AEStronglyMeasurable v ((P.restrict (F ⁻¹' (B ∩ T))).map F) := by
            rw [← e3]
            exact hvm.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
          rw [e3, integral_map hF.restrict hvs]
        rw [e1, lhs, rhs, setIntegral_congr_set hsets, setIntegral_congr_set hsets]
        exact weak hadm hmeas hloc hcm I s F hG f B hB
      rw [hνW] at hae
      exact (ae_restrict_iff'₀ hWm).1 hae
    have hall : ∀ᵐ J ∂P.map F, ∀ c : Index →₀ ℚ, tsupport (comb c : ℂ → ℝ) ⊆ points J.window →
        ∫ k, cis (k (asTest I.window (comb c))) ∂K J = charInt p J (comb c) :=
      ae_all_iff.2 fun c => hchar (comb c)
    filter_upwards [hall, hmarkedJ, hleJ] with J hc hm hle
    have hres := measurable_restrictField (U := I.window) hle
    refine ⟨hres.aemeasurable, ?_⟩
    have h1 : IsProbabilityMeasure ((K J).map (restrictField J.window)) :=
      (Measure.isProbabilityMeasure_map_iff hres.aemeasurable).2 inferInstance
    have h2 : IsProbabilityMeasure (J.gaussian p) := cutLaw_of hadm J hm
    refine law_ext J.window _ _ fun c hfit => ?_
    have hsupp := tsupport_comb c hfit
    rw [integral_map hres.aemeasurable (measurable_cis_apply _).aestronglyMeasurable]
    refine Eq.trans ?_ (hc c hsupp)
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    show cis (restrictField J.window k (asTest J.window (comb c))) = cis (k (asTest I.window (comb c)))
    rw [IGBlueprint.Lib.N2_3R.restrictField_apply hle]
    rw [asTest_coe' (comb c) hsupp]

end IGBlueprint.Lib.N79_1Dkm
