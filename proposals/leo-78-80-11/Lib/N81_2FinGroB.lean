import IGBlueprint.Lib.N81_2FinGroA

/-!
# Node 81.2, `GrowthAlong` from its pieces

`sameCut_of`. (`growthAlong_of` itself is replaced by `growthAlong` in `N81_2FinGro`.)

Taken over from `81.2/GrowthAlong.lean` of the other group (lines 657 to 1148), text and names unchanged; what the library has already is left out.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.QMeas
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
attribute [-instance] curveTopology
attribute [local instance] IGBlueprint.Lib.CurveMeas.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric

/-- **The grown cut is determined by the observation and the paths**, from the fall of the modulus and the lift of the
driver and the force. -/
theorem sameCut_of (hMF : ModulusFalls) (hSL : SameLift) : SameCut := by
  intro s
  have main : ∀ x x' : OuterTrial, x.success → x'.success → stubGeometry x.full.1 → Lib.N15_3R.NoReturn x.full.1 → pole ∉ x.crossing.1.trace →
      pole ∉ x'.crossing.1.trace → x.observation = x'.observation → x.full = x'.full → ∀ J J',
      x.data.growthCut x.crossing.1 s J → x'.data.growthCut x'.crossing.1 s J' →
      x.data.time ≤ x'.data.time → J = J' := by
    intro x x' hx hx' hsg hnr hp hp' ho hf J J' hg hg' htime
    have hsg' : stubGeometry x'.full.1 := hf ▸ hsg
    have hJ := stubPrefix_of hx hp hsg hg
    have hJ' := stubPrefix_of hx' hp' hsg' hg'
    rw [← hf] at hJ'
    have hgc := line_cont hx hp
    have hxo : x.data.outer = x'.data.outer := by rw [← hx.1, ← hx'.1, ho]
    have hL := hSL x x' hx hx' hsg hnr hp hp' ho hf s J J' hg hg'
    obtain ⟨-, hm, -, -, hmp, -, hcr, hlog, -⟩ := hx
    obtain ⟨hJo, hJm, hJs, -, -, T1, hT1, hjoin, -⟩ := hg
    obtain ⟨hJo', hJm', hJs', hJt', -⟩ := hg'
    set I := x.data with hI
    set F := x.full.1 with hF
    set A := x.crossing.1 with hA
    set e := coordinateRay F with he
    obtain ⟨hpath, hgen, -, hmono, -, -, htop, -⟩ := hsg
    have hsingle : F.times (pt (e.η I.time)) = {e.capTime F I.time} := hmp.2
    obtain ⟨κ, h, hκ, -, -⟩ := Lib.N79_1StubAfter.stub_data hpath hgen hmono htop hsingle
    have h0 : I.stub = e.prefixTo I.time := hmp.1
    have hlog1 : A.map (I.logPoint ∘ value) =
        F.part (F.firstTime {(e.prefixTo I.time).finish}) (F.firstTime (frontier I.outer.region)) := by
      rw [← h0]
      exact hlog.1
    have hin := fun t => ray_in (t := t) hm h hpath
    have hd1 : F.firstTime (frontier I.outer.region) ≤ 1 := by
      refine csInf_le ⟨0, ?_⟩ (mem_insert _ _)
      rintro v (rfl | hv)
      · exact zero_le_one
      · exact hv.1.1
    have hI0 := hin I.time (h0 ▸ stub_in_region hm)
    have hJ'in : (e.prefixTo J'.time).trace ⊆ I.outer.region := by
      have hh := stub_in_region hJm'
      rw [hJ', hJo', ← hxo] at hh
      exact hh
    have hJ'd := hin _ hJ'in
    have htt : I.time < J'.time := htime.trans_lt hJt'
    obtain ⟨T2, hT2, hstub2⟩ := Lib.N79_1StubAfter.stub_after (g := I.logPoint ∘ value) hpath hgen hmono htop
      hsingle hgc hlog1 htt (by rw [hκ]; exact hJ'd.1) hd1 (by rw [hκ]; exact hJ'd.2)
    have h2 : J'.stub = I.stub.join ((A.part 0 T2).map (I.logPoint ∘ value)) := by
      rw [hJ', h0]
      exact hstub2.symm
    -- a time of the line in the open strip, after both pieces
    have hAs : A.Simple := (hcr.1.1 false).1
    have hAst : A.start = I.start false := (hcr.1.1 false).2.1
    have hAfin : A.finish ∈ I.oneEdge := (hcr.1.1 false).2.2.1
    have hAcl : A.trace ⊆ closure I.strip := (hcr.1.1 false).2.2.2.1
    have hAfirst : A.firstTime I.oneEdge = 1 := (hcr.1.1 false).2.2.2.2.1
    have hmod : (0 : ℝ) < I.modulus := hm.2.2.2.1
    set z : ℝ → ℂ := fun u => value (A.run u) with hz
    have hmemA : ∀ u ∈ unitInterval, A.run u ∈ A.trace := fun u hu => ⟨u, hu, rfl⟩
    have hrz : ∀ u ∈ unitInterval, A.run u = pt (z u) := by
      intro u hu
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (fun h : A.run u = pole => hp (h ▸ hmemA u hu))
      rw [hz]
      beta_reduce
      rw [← hw]
      rfl
    have hzc : ContinuousOn (fun u => (z u).re) unitInterval := by
      refine Complex.continuous_re.comp_continuousOn fun u hu => ?_
      have hv : ContinuousAt value (A.run u) := by
        rw [hrz u hu]
        show ContinuousAt value ((z u : OnePoint ℂ))
        rw [OnePoint.continuousAt_coe]
        exact continuousAt_id
      exact (hv.comp (Lib.N17_2Window.continuous_run A).continuousAt).continuousWithinAt
    have hrange : ∀ u ∈ unitInterval, (z u).re ∈ Icc 0 I.modulus := by
      intro u hu
      have h1 : (pt (z u) : Sph) ∈ closure I.strip := by
        rw [← hrz u hu]
        exact hAcl (hmemA u hu)
      have h3 := OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_subset_closure_preimage
        (s := I.strip) h1
      rw [show ((↑) : ℂ → Sph) ⁻¹' I.strip = {v : ℂ | v.re ∈ Ioo 0 I.modulus} from
        preimage_image_eq _ OnePoint.coe_injective] at h3
      have hcl : IsClosed {v : ℂ | v.re ∈ Icc 0 I.modulus} := isClosed_Icc.preimage Complex.continuous_re
      have hsub : {v : ℂ | v.re ∈ Ioo 0 I.modulus} ⊆ {v : ℂ | v.re ∈ Icc 0 I.modulus} :=
        preimage_mono Ioo_subset_Icc_self
      exact closure_minimal hsub hcl h3
    have hlt : ∀ u ∈ unitInterval, u < 1 → (z u).re < I.modulus := by
      intro u hu hu1
      refine lt_of_le_of_ne (hrange u hu).2 fun heq => ?_
      have hmemE : A.run u ∈ I.oneEdge := by
        rw [hrz u hu]
        exact ⟨z u, heq, rfl⟩
      have : A.firstTime I.oneEdge ≤ u := by
        refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨hu, hmemE⟩)
        rintro v (rfl | hv)
        · exact zero_le_one
        · exact hv.1.1
      rw [hAfirst] at this
      exact (not_le.2 hu1) this
    have h0I : (0 : ℝ) ∈ unitInterval := by simp
    have h1I : (1 : ℝ) ∈ unitInterval := by simp
    have hz0 : (z 0).re = 0 := by
      have h1 : (pt (z 0) : Sph) = pt ((I.driver : ℂ) * Complex.I) := by
        rw [← hrz 0 h0I]
        exact hAst
      rw [OnePoint.coe_injective h1]
      simp
    have hz1 : (z 1).re = I.modulus := by
      have h1 : (pt (z 1) : Sph) ∈ I.oneEdge := by
        rw [← hrz 1 h1I]
        exact hAfin
      obtain ⟨v, hv, hvz⟩ := h1
      rw [← OnePoint.coe_injective hvz]
      exact hv
    obtain ⟨r, hrpos, hrT⟩ : ∃ r : ℝ, 0 < (z r).re ∧ r ∈ Ioo (max T1 T2) 1 := by
      have hev : ∀ᶠ u in 𝓝[unitInterval] (1 : ℝ), 0 < (z u).re :=
        (hzc 1 h1I).eventually (lt_mem_nhds (show (0 : ℝ) < (z 1).re by rw [hz1]; exact hmod))
      have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[unitInterval] 1 :=
        nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one)
      exact ((hev.filter_mono hle).and (Ioo_mem_nhdsLT (max_lt hT1.2 hT2.2))).exists
    have hT1r : T1 < r := (le_max_left _ _).trans_lt hrT.1
    have hT2r : T2 < r := (le_max_right _ _).trans_lt hrT.1
    have hr0 : 0 < r := hT1.1.trans hT1r
    have hrI : r ∈ unitInterval := ⟨hr0.le, hrT.2.le⟩
    have hstrip : ∀ u ∈ unitInterval, 0 < (z u).re → (z u).re < I.modulus → A.run u ∈ I.strip := by
      intro u hu h1 h2'
      rw [hrz u hu]
      exact ⟨z u, ⟨h1, h2'⟩, rfl⟩
    have hinj : ∀ u ∈ unitInterval, ∀ v ∈ unitInterval, (z u).re ∈ Ioo 0 I.modulus → (z v).re ∈ Ioo 0 I.modulus →
        (I.logPoint ∘ value) (A.run u) = (I.logPoint ∘ value) (A.run v) → (z u).re = (z v).re := by
      intro u _ v _ hu hv heq
      have hring : ∀ w : ℂ, w.re ∈ Ioo 0 I.modulus →
          pt (Complex.exp (w - (I.modulus : ℂ))) ∈ pt '' AnnularCut.ring I.modulus := by
        intro w hw
        refine mem_image_of_mem _ ⟨?_, ?_⟩
        · rw [Complex.norm_exp]
          refine Real.exp_lt_exp.2 ?_
          simp only [Complex.sub_re, Complex.ofReal_re]
          linarith [hw.1]
        · rw [Complex.norm_exp, Real.exp_lt_one_iff]
          simp only [Complex.sub_re, Complex.ofReal_re]
          linarith [hw.2]
      have h1 := hm.2.2.2.2.1.1.2.2.1.injOn (hring _ hu) (hring _ hv) heq
      have h3 := congrArg norm (OnePoint.coe_injective h1)
      rw [Complex.norm_exp, Complex.norm_exp] at h3
      have h4 := Real.exp_injective h3
      simp only [Complex.sub_re, Complex.ofReal_re] at h4
      linarith
    have har : (z r).re < I.modulus := hlt r hrI hrT.2
    have hnc0 : ∃ u ∈ Icc 0 r, (I.logPoint ∘ value) (A.run u) ≠ (I.logPoint ∘ value) (A.run 0) := by
      obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hr0.le (hzc.mono (Icc_subset_Icc le_rfl hrT.2.le))
        (show (z r).re / 2 ∈ Icc ((z 0).re) ((z r).re) by
          rw [hz0]; exact ⟨by linarith, by linarith⟩)
      beta_reduce at hue
      have huI : u ∈ unitInterval := ⟨hu.1, hu.2.trans hrT.2.le⟩
      by_contra hcon
      push Not at hcon
      have h1 := hinj u huI r hrI (by rw [hue]; exact ⟨by linarith, by linarith⟩) ⟨hrpos, har⟩
        ((hcon u hu).trans (hcon r ⟨hr0.le, le_rfl⟩).symm)
      linarith
    have hnc1 : ∃ u ∈ Icc r 1, (I.logPoint ∘ value) (A.run u) ≠ (I.logPoint ∘ value) (A.run r) := by
      obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hrT.2.le (hzc.mono (Icc_subset_Icc hr0.le le_rfl))
        (show ((z r).re + I.modulus) / 2 ∈ Icc ((z r).re) ((z 1).re) by
          rw [hz1]; exact ⟨by linarith, by linarith⟩)
      beta_reduce at hue
      have huI : u ∈ unitInterval := ⟨hr0.le.trans hu.1, hu.2⟩
      refine ⟨u, hu, fun heq => ?_⟩
      have h1 := hinj u huI r hrI (by rw [hue]; exact ⟨by linarith, by linarith⟩) ⟨hrpos, har⟩ heq
      linarith
    obtain ⟨t, htlt, -, hjr⟩ := Lib.N79_1StubAfter.stub_continue (g := I.logPoint ∘ value) (T := r) hpath hgen
      hmono htop hsingle hgc hlog1 (by rw [hκ]; exact hI0.1) hd1 hrI hnc0 hnc1
    have hD : Driven I (A.part 0 r) := ⟨e, hgen, h0, t, htlt, by rw [h0]; exact hjr⟩
    have hLD : (A.part 0 r).Simple ∧ (A.part 0 r).start = I.start false ∧ (A.part 0 r).finish ∈ I.strip ∧
        (A.part 0 r).trace ⊆ I.strip ∪ I.base := by
      refine ⟨Lib.N79_1PrefixLine.simple_part hAs h0I hrI hr0, ?_, ?_, ?_⟩
      · rw [Lib.N1_1J.part_start]
        exact hAst
      · rw [Lib.N1_1J.part_finish]
        exact hstrip r hrI hrpos har
      · rw [Lib.N79_1StubPrefix.trace_part_image]
        rintro y ⟨v, hv, rfl⟩
        have hm' : 0 + (r - 0) * v ∈ Icc 0 r := by
          rw [zero_add, sub_zero]
          exact ⟨mul_nonneg hr0.le hv.1, mul_le_of_le_one_right hr0.le hv.2⟩
        have hmI : 0 + (r - 0) * v ∈ unitInterval := ⟨hm'.1, hm'.2.trans hrT.2.le⟩
        rcases (hrange _ hmI).1.lt_or_eq with h1 | h1
        · exact Or.inl (hstrip _ hmI h1 (hlt _ hmI (hm'.2.trans_lt hrT.2)))
        · refine Or.inr ?_
          show A.run (0 + (r - 0) * v) ∈ I.base
          rw [hrz _ hmI]
          exact ⟨_, h1.symm, rfl⟩
    have hpp : ∀ U ∈ Icc 0 r, (A.part 0 r).part 0 (U / r) = A.part 0 U := by
      intro U hU
      rw [Lib.N79_1StubPrefix.part_part_initial A hrI h0I ⟨div_nonneg hU.1 hr0.le, (div_le_one hr0).2 hU.2⟩,
        mul_zero, mul_div_cancel₀ _ hr0.ne']
    have fall : ∀ (K K' : AnnularCut) (U V : ℝ), 0 < U → U < V → V < r → K.marked → K'.marked →
        K.outer = I.outer → K'.outer = I.outer → K.stub = I.stub.join ((A.part 0 U).map (I.logPoint ∘ value)) →
        K'.stub = I.stub.join ((A.part 0 V).map (I.logPoint ∘ value)) → K'.modulus < K.modulus := by
      intro K K' U V hU hUV hV hK hK' hKo hKo' hKs hKs'
      refine hMF I K K' (A.part 0 r) (U / r) (V / r) hm hLD hD (div_pos hU hr0)
        (div_lt_div_of_pos_right hUV hr0) ((div_lt_one hr0).2 hV) hK hK' hKo hKo' ?_ ?_
      · rw [hpp U ⟨hU.le, (hUV.trans hV).le⟩]; exact hKs
      · rw [hpp V ⟨(hU.trans hUV).le, hV.le⟩]; exact hKs'
    have hJo'' : J'.outer = I.outer := hJo'.trans hxo.symm
    have hTT : T1 = T2 := by
      rcases lt_trichotomy T1 T2 with hh | hh | hh
      · have := fall J J' T1 T2 hT1.1 hh hT2r hJm hJm' hJo hJo'' hjoin h2
        rw [hJs, hJs'] at this
        exact absurd this (lt_irrefl _)
      · exact hh
      · have := fall J' J T2 T1 hT2.1 hh hT1r hJm' hJm hJo'' hJo h2 hjoin
        rw [hJs, hJs'] at this
        exact absurd this (lt_irrefl _)
    have hstubeq : J.stub = J'.stub := by rw [hjoin, h2, hTT]
    have htimeq : J.time = J'.time := by
      refine Lib.N79_1StubPrefix.time_of_trace hgen hgen ?_
      show (orderedPrefix F J.time).trace = (orderedPrefix F J'.time).trace
      rw [← hJ, ← hJ', hstubeq]
    obtain ⟨hdr, hfo⟩ := hL hstubeq (hJs.trans hJs'.symm)
    have hout : J.outer = J'.outer := hJo.trans hJo''.symm
    have hmo : J.modulus = J'.modulus := hJs.trans hJs'.symm
    clear hL fall hJ hJ'
    obtain ⟨o1, st1, ti1, mo1, dr1, fo1⟩ := J
    obtain ⟨o2, st2, ti2, mo2, dr2, fo2⟩ := J'
    simp only at hout hstubeq htimeq hmo hdr hfo
    subst hout hstubeq htimeq hmo hdr hfo
    rfl
  intro x x' hx hx' hsg hnr hp hp' ho hf J J' hg hg'
  rcases le_total x.data.time x'.data.time with h | h
  · exact main x x' hx hx' hsg hnr hp hp' ho hf J J' hg hg' h
  · exact (main x' x hx' hx (hf ▸ hsg) (hf ▸ hnr) hp' hp ho.symm hf.symm J' J hg' hg h).symm

end IGBlueprint.QMeas
