import IGBlueprint.Lib.N81_1FinRev
import IGBlueprint.Lib.N27_1StoppedRead
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.DefectA06Cut
import IGBlueprint.Lib.N77_2FinMea
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N30_1PastGeometry
import IGBlueprint.Lib.N2_9Base
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N22_1FinPathMeas
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N15_3Return
import IGBlueprint.Lib.N36_3NullAnalytic
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.S77OrderedData
import IGBlueprint.S79GaussianData
import IGBlueprint.S81EndsData

/-!
# Node 81.1: the first end of a curve as a germ at its start

Taken over from `81.1/FirstEndExists.lean` of the other group (lines 4070 to 4575), text and names unchanged.
-/

section GermFile

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real unitInterval

namespace IGBlueprint.Root811.Germ

open IGBlueprint.Lib.N81_1Fin (NC run_iso rep_nc)

def germLift (A : Curve) (δ : ℝ) (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Ioo 0 δ) ∧
    ∀ t ∈ Ioo (0 : ℝ) δ, A.run t ≠ pole ∧ A.run t ≠ pt 0 ∧
      cis (θ t) = value (A.run t)/‖value (A.run t)‖

def germEnd (p : PairParameters) (A : Curve) (c : ℝ) : Prop :=
  A.run 0 = pt 0 ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ θ, germLift A δ θ ∧
    Tendsto (fun r => -(AnnularCut.γ p)*θ (A.firstRadius r)/Real.log r) (𝓝[>] 0) (𝓝 c)

theorem contAt_value {q : Sph} (h : q ≠ pole) : ContinuousAt value q := by
  induction q using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_id

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem mem_radiusSet {q : Sph} {r : ℝ} (hr : 0 < r) :
    q ∈ radiusSet r ↔ q ≠ pole ∧ ‖value q‖ = r := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨OnePoint.coe_ne_infty z, hz⟩
  · rintro ⟨h, hv⟩
    induction q using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe z => exact ⟨z, hv, rfl⟩

/-- **Transport along a clock.** -/
theorem germ_transport (p : PairParameters) {A B : Curve} {h : ℝ → ℝ} {a c : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hc : ContinuousOn h (Icc 0 a)) (hm : StrictMonoOn h (Icc 0 a)) (h0 : h 0 = 0) (h1 : h a ≤ 1)
    (hrun : ∀ s ∈ Icc 0 a, B.run (h s) = A.run s) (hA0 : A.run 0 = pt 0) (hB : germEnd p B c) :
    germEnd p A c := by
  obtain ⟨-, δ, hδ, hδ1, θ, ⟨hθc, hθ⟩, hlim⟩ := hB
  have hz : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, ha.le⟩
  have hpos : ∀ s ∈ Ioc 0 a, 0 < h s := fun s hs => by
    have := hm hz (Ioc_subset_Icc_self hs) hs.1
    rwa [h0] at this
  obtain ⟨a0, ha0, ha0a, hsm⟩ : ∃ a0, 0 < a0 ∧ a0 ≤ a ∧ h a0 < δ := by
    have ht : Tendsto h (𝓝[Ioc 0 a] 0) (𝓝 0) := by
      have := (hc 0 hz).mono (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := a))
      rwa [ContinuousWithinAt, h0] at this
    have hne : (𝓝[Ioc 0 a] (0 : ℝ)).NeBot := left_nhdsWithin_Ioc_neBot ha
    obtain ⟨a0, h2, h3⟩ := ((ht.eventually (Iio_mem_nhds hδ)).and self_mem_nhdsWithin).exists
    exact ⟨a0, h3.1, h3.2, h2⟩
  have hsub : Icc 0 a0 ⊆ Icc 0 a := Icc_subset_Icc_right ha0a
  have hin : ∀ s ∈ Ioc 0 a0, h s ∈ Ioo 0 δ := fun s hs => by
    refine ⟨hpos s ⟨hs.1, hs.2.trans ha0a⟩, lt_of_le_of_lt ?_ hsm⟩
    exact hm.monotoneOn (hsub (Ioc_subset_Icc_self hs)) (hsub ⟨ha0.le, le_rfl⟩) hs.2
  have hA : ∀ s ∈ Ioc 0 a0, A.run s ≠ pole ∧ A.run s ≠ pt 0 ∧
      cis (θ (h s)) = value (A.run s)/‖value (A.run s)‖ := fun s hs => by
    rw [← hrun s (hsub (Ioc_subset_Icc_self hs))]
    exact hθ _ (hin s hs)
  have hA' : ∀ s ∈ Icc 0 a0, A.run s ≠ pole := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with h' | h'
    · rw [← h', hA0]
      exact OnePoint.coe_ne_infty 0
    · exact (hA s ⟨h', hs.2⟩).1
  set f := fun s => ‖value (A.run s)‖ with hf
  have hfc : ContinuousOn f (Icc 0 a0) := by
    intro s hs
    have h01 : Icc 0 a0 ⊆ unitInterval := Icc_subset_Icc_right (ha0a.trans ha1)
    have := (contAt_value (hA' s hs)).comp_continuousWithinAt
      (((IGBlueprint.Lib.N1_2.continuousOn_run A) s (h01 hs)).mono h01)
    exact this.norm
  have hf0 : f 0 = 0 := by simp only [hf, hA0, value_pt, norm_zero]
  have hfa : 0 < f a0 := by
    have h2 := hA a0 ⟨ha0, le_rfl⟩
    refine norm_pos_iff.2 fun h3 => ?_
    have h4 : A.run a0 ∈ radiusSet 0 ∨ True := Or.inr trivial
    have h5 : ∀ q : Sph, q ≠ pole → value q = 0 → q = pt 0 := by
      intro q hq hv
      induction q using OnePoint.rec with
      | infty => exact absurd rfl hq
      | coe z => exact congrArg pt hv
    exact h2.2.1 (h5 _ h2.1 h3)
  refine ⟨hA0, a0, ha0, ha0a.trans ha1, θ ∘ h, ⟨?_, fun s hs => hA s (Ioo_subset_Ioc_self hs)⟩, ?_⟩
  · refine hθc.comp (hc.mono (Ioo_subset_Icc_self.trans hsub)) fun s hs => ?_
    exact hin s (Ioo_subset_Ioc_self hs)
  refine hlim.congr' ?_
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < f a0 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hfa)
  filter_upwards [hsmall, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  set K := Icc 0 a0 ∩ f ⁻¹' {r} with hK
  have hKc : IsCompact K :=
    isCompact_Icc.of_isClosed_subset (hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  have hKne : K.Nonempty := by
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc ha0.le hfc (show r ∈ Icc (f 0) (f a0) from
      ⟨by rw [hf0]; exact hr0.le, hr.le⟩)
    exact ⟨s, hs, he⟩
  obtain ⟨T, hTK, hTmin⟩ := hKc.exists_isLeast hKne
  have hT0 : 0 < T := by
    refine lt_of_le_of_ne hTK.1.1 fun h' => ?_
    have : f T = r := hTK.2
    rw [← h', hf0] at this
    exact hr0.ne this
  have hTmem : A.run T ∈ radiusSet r := (mem_radiusSet hr0).2 ⟨hA' T hTK.1, hTK.2⟩
  have hTa : T ∈ Icc 0 a := hsub hTK.1
  have hA1 : A.firstRadius r = T := by
    refine IsLeast.csInf_eq ⟨Or.inr ⟨⟨hTK.1.1, hTK.1.2.trans (ha0a.trans ha1)⟩, hTmem⟩, fun t ht => ?_⟩
    rcases ht with rfl | ⟨htI, ht⟩
    · exact hTK.1.2.trans (ha0a.trans ha1)
    rcases le_or_gt t a0 with h' | h'
    · exact hTmin ⟨⟨htI.1, h'⟩, ((mem_radiusSet hr0).1 ht).2⟩
    · exact hTK.1.2.trans h'.le
  have hhT : h T ≤ 1 := (hm.monotoneOn hTa ⟨ha.le, le_rfl⟩ hTa.2).trans h1
  have hB1 : B.firstRadius r = h T := by
    refine IsLeast.csInf_eq ⟨Or.inr ⟨⟨(hpos T ⟨hT0, hTa.2⟩).le, hhT⟩, ?_⟩, fun u hu => ?_⟩
    · rwa [hrun T hTa]
    rcases hu with rfl | ⟨huI, hu⟩
    · exact hhT
    by_contra hlt
    push Not at hlt
    have himg : u ∈ h '' Icc 0 T := by
      have hcT : ContinuousOn h (Icc 0 T) := hc.mono (Icc_subset_Icc_right hTa.2)
      exact intermediate_value_Icc hT0.le hcT ⟨by rw [h0]; exact huI.1, hlt.le⟩
    obtain ⟨s, hs, rfl⟩ := himg
    have hsa : s ∈ Icc 0 a := ⟨hs.1, hs.2.trans hTa.2⟩
    rw [hrun s hsa] at hu
    have h2 : T ≤ s := hTmin ⟨⟨hs.1, hs.2.trans hTK.1.2⟩, ((mem_radiusSet hr0).1 hu).2⟩
    rw [le_antisymm hs.2 h2] at hlt
    exact lt_irrefl _ hlt
  simp only [Function.comp, hA1, hB1]

/-! ## Clocks of curves constant on no interval -/

def ext (e : unitInterval ≃o unitInterval) (x : ℝ) : ℝ := e (projIcc 0 1 zero_le_one x)

theorem ext_coe (e : unitInterval ≃o unitInterval) (t : unitInterval) : ext e t = e t := by
  rw [ext, projIcc_val]

theorem ext_mem (e : unitInterval ≃o unitInterval) (x : ℝ) : ext e x ∈ unitInterval := (e _).2

theorem ext_cont (e : unitInterval ≃o unitInterval) : Continuous (ext e) :=
  continuous_subtype_val.comp (e.continuous.comp continuous_projIcc)

theorem ext_mono (e : unitInterval ≃o unitInterval) : StrictMonoOn (ext e) (Icc 0 1) := by
  intro x hx y hy hxy
  have h1 := ext_coe e ⟨x, hx⟩
  have h2 := ext_coe e ⟨y, hy⟩
  simp only at h1 h2
  rw [h1, h2]
  exact e.strictMono (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) hxy

theorem ext_zero (e : unitInterval ≃o unitInterval) : ext e 0 = 0 := by
  have h := ext_coe e ⊥
  have hb : ((⊥ : unitInterval) : ℝ) = 0 := rfl
  rw [e.map_bot, hb] at h
  exact h

theorem ext_one (e : unitInterval ≃o unitInterval) : ext e 1 = 1 := by
  have h := ext_coe e ⊤
  have hb : ((⊤ : unitInterval) : ℝ) = 1 := rfl
  rw [e.map_top, hb] at h
  exact h

theorem ext_symm (e : unitInterval ≃o unitInterval) {x : ℝ} (hx : x ∈ unitInterval) :
    ext e (ext e.symm x) = x := by
  have h1 := ext_coe e.symm ⟨x, hx⟩
  simp only at h1
  rw [h1, ext_coe, e.apply_symm_apply]

/-- The path of the prefix of a ray. -/
def pre (e : PlaneRay) (T s : ℝ) : Sph := if s ≤ 0 then pt 0 else pt (e.η (T + Real.log s))

theorem prefix_eq (e : PlaneRay) (T : ℝ) : e.prefixTo T = Curve.ofFun (pre e T) := rfl

theorem pre_cont {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) : ContinuousOn (pre e T) unitInterval := by
  set G := fun s : ℝ => if s ≤ 0 then (0 : ℂ) else e.η (T + Real.log s) with hG
  have he : pre e T = fun s => pt (G s) := by
    funext s
    simp only [pre, hG]
    split_ifs <;> rfl
  rw [he]
  refine OnePoint.continuous_coe.comp_continuousOn fun s hs => ?_
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst h
    have h0 : G 0 = 0 := by simp [hG]
    rw [ContinuousWithinAt, h0, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have h1 : ∀ᶠ x in atBot, dist (e.η x) 0 < ε := Metric.tendsto_nhds.1 hg.1 ε hε
    obtain ⟨M, hM⟩ := eventually_atBot.1 h1
    refine ⟨Real.exp (M - T), Real.exp_pos _, fun {x} hx hd => ?_⟩
    simp only [hG]
    split_ifs with h2
    · simpa using hε
    push Not at h2
    refine hM _ ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos h2] at hd
    have := (Real.log_lt_log h2 hd).le
    rw [Real.log_exp] at this
    linarith
  · have hat : ContinuousWithinAt (fun x => e.η (T + Real.log x)) (unitInterval ∩ Ioi 0) s := by
      have hmap : MapsTo (fun x => T + Real.log x) (unitInterval ∩ Ioi 0) (Iic T) := fun x hx => by
        have := Real.log_nonpos hx.1.1 hx.1.2
        show T + Real.log x ≤ T
        linarith
      have hl : ContinuousWithinAt (fun x => T + Real.log x) (unitInterval ∩ Ioi 0) s :=
        (continuousAt_const.add (Real.continuousAt_log h.ne')).continuousWithinAt
      exact ContinuousWithinAt.comp (g := e.η) (f := fun x => T + Real.log x) (s := unitInterval ∩ Ioi 0)
        (t := Iic T) (x := s) (hg.2.2.1 _ (hmap ⟨hs, h⟩)) hl hmap
    have h2 : ContinuousWithinAt G (unitInterval ∩ Ioi 0) s := by
      refine hat.congr (fun x hx => ?_) ?_
      · simp only [hG, if_neg (not_le.2 (show 0 < x from hx.2))]
      · simp only [hG, if_neg (not_le.2 h)]
    exact h2.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (Ioi_mem_nhds h))

theorem pre_nc {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) : NC (pre e T) := by
  intro a ha b hb hab
  by_contra hn
  push Not at hn
  set a' := (a+b)/2 with ha'
  have h1 : a < a' := by simp only [ha']; linarith
  have h2 : a' < b := by simp only [ha']; linarith
  have h3 : 0 < a' := lt_of_le_of_lt ha.1 h1
  have hb0 : 0 < b := h3.trans h2
  have hl : T + Real.log b ≤ T := by
    have := Real.log_nonpos hb0.le hb.2
    linarith
  have hlt : T + Real.log a' < T + Real.log b := by
    have := Real.log_lt_log h3 h2
    linarith
  have hconst : ∀ x ∈ Icc (T + Real.log a') (T + Real.log b), pt (e.η x) = pre e T a := by
    intro x hx
    set u := Real.exp (x - T) with hu
    have hu1 : a' ≤ u := by
      rw [hu, ← Real.exp_log h3]
      exact Real.exp_le_exp.2 (by linarith [hx.1])
    have hu2 : u ≤ b := by
      rw [hu, ← Real.exp_log hb0]
      exact Real.exp_le_exp.2 (by linarith [hx.2])
    have := hn u ⟨h1.le.trans hu1, hu2⟩
    rw [← this]
    simp only [pre, if_neg (not_le.2 (Real.exp_pos (x - T))), hu, Real.log_exp]
    rw [show T + (x - T) = x by ring]
  refine IGBlueprint.Lib.N27_1.StoppedRead.not_const_eta_to hg hlt hl fun x hx => ?_
  exact OnePoint.coe_injective ((hconst x hx).trans (hconst _ ⟨le_rfl, hlt.le⟩).symm)

/-- The canonical run of a ray prefix. -/
theorem pre_run {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) :
    ∃ d : unitInterval ≃o unitInterval, ∀ s ∈ unitInterval, (e.prefixTo T).run (ext d s) = pre e T s := by
  obtain ⟨d, hd⟩ := run_iso (pre_cont hg) (pre_nc hg)
  refine ⟨d, fun s hs => ?_⟩
  have h1 := ext_coe d ⟨s, hs⟩
  simp only at h1
  rw [h1, prefix_eq]
  exact hd ⟨s, hs⟩

theorem pre_start {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) : (e.prefixTo T).run 0 = pt 0 := by
  obtain ⟨d, hd⟩ := pre_run hg
  have := hd 0 ⟨le_rfl, zero_le_one⟩
  rw [ext_zero] at this
  rw [this, pre, if_pos le_rfl]

theorem prefix_nc {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) : NC (e.prefixTo T).run := by
  obtain ⟨d, hd⟩ := pre_run hg
  intro a ha b hb hab
  have hab' : ext d.symm a < ext d.symm b := ext_mono d.symm ha hb hab
  obtain ⟨t, ht, hne⟩ := pre_nc hg _ (ext_mem d.symm a) _ (ext_mem d.symm b) hab'
  have htI : t ∈ unitInterval := ⟨(ext_mem d.symm a).1.trans ht.1, ht.2.trans (ext_mem d.symm b).2⟩
  have hmo := (ext_mono d).monotoneOn
  refine ⟨ext d t, ⟨?_, ?_⟩, ?_⟩
  · have := hmo (ext_mem d.symm a) htI ht.1
    rwa [ext_symm d ha] at this
  · have := hmo htI (ext_mem d.symm b) ht.2
    rwa [ext_symm d hb] at this
  · rw [hd t htI]
    have h2 := hd _ (ext_mem d.symm a)
    rw [ext_symm d ha] at h2
    rwa [h2]

/-- **A ray prefix and a longer curve have the same first end.** -/
theorem germ_of_prefix (p : PairParameters) {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) {B : Curve}
    (hB : NC B.run) (hp : Curve.Prefix (e.prefixTo T) B) (c : ℝ) :
    germEnd p (e.prefixTo T) c ↔ germEnd p B c := by
  obtain ⟨t, htI, ht⟩ := hp
  set A := e.prefixTo T with hA
  have hA0 : A.run 0 = pt 0 := pre_start hg
  have hGc : ContinuousOn (fun s => B.run (t*s)) unitInterval := by
    refine (IGBlueprint.Lib.N1_2.continuousOn_run B).comp (continuousOn_const.mul continuousOn_id)
      fun s hs => ⟨mul_nonneg htI.1 hs.1, mul_le_one₀ htI.2 hs.1 hs.2⟩
  have hAo : A = Curve.ofFun fun s => B.run (t*s) := by
    rw [← ht]
    simp only [Curve.part, zero_add, sub_zero]
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne htI.1 fun h => ?_
    obtain ⟨u, -, hne⟩ := prefix_nc hg 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_lt_one
    have hc : A = Curve.ofFun fun _ => B.run 0 := by
      rw [hAo, ← h]
      simp only [zero_mul]
    have h1 : ∀ y, A.run y = B.run 0 := fun y => by
      have := IGBlueprint.Lib.N10_9Fin.run_mem (Curve.const (B.run 0)) y
      rw [IGBlueprint.Lib.DefectA06.trace_const, mem_singleton_iff] at this
      rw [show A = Curve.const (B.run 0) from hc]
      exact this
    have hconst : ∀ x, A.run x = A.run 0 := fun x => (h1 x).trans (h1 0).symm
    exact hne (hconst u)
  have hGn : NC fun s => B.run (t*s) := by
    intro a ha b hb hab
    have hm : ∀ x ∈ unitInterval, t*x ∈ unitInterval := fun x hx =>
      ⟨mul_nonneg htI.1 hx.1, mul_le_one₀ htI.2 hx.1 hx.2⟩
    obtain ⟨u, hu, hne⟩ := hB _ (hm a ha) _ (hm b hb) (mul_lt_mul_of_pos_left hab ht0)
    refine ⟨u/t, ⟨(le_div_iff₀ ht0).2 (by rw [mul_comm]; exact hu.1),
      (div_le_iff₀ ht0).2 (by rw [mul_comm b]; exact hu.2)⟩, ?_⟩
    simpa only [mul_div_cancel₀ _ ht0.ne'] using hne
  obtain ⟨d, hd⟩ := run_iso hGc hGn
  rw [← hAo] at hd
  have hAB : ∀ s ∈ unitInterval, A.run (ext d s) = B.run (t*s) := fun s hs => by
    have h1 := ext_coe d ⟨s, hs⟩
    simp only at h1
    rw [h1]
    exact hd ⟨s, hs⟩
  have hB0 : B.run 0 = pt 0 := by
    have := hAB 0 ⟨le_rfl, zero_le_one⟩
    rwa [ext_zero, mul_zero, hA0, eq_comm] at this
  constructor
  · intro h
    refine germ_transport p (h := fun s => ext d (s/t)) (a := t) ht0 htI.2
      ((ext_cont d).comp (continuous_id.div_const t)).continuousOn ?_ ?_ ?_ ?_ hB0 h
    · intro x hx y hy hxy
      have hm : ∀ z ∈ Icc (0 : ℝ) t, z/t ∈ Icc (0 : ℝ) 1 := fun z hz =>
        ⟨div_nonneg hz.1 ht0.le, (div_le_one ht0).2 hz.2⟩
      exact ext_mono d (hm x hx) (hm y hy) (div_lt_div_of_pos_right hxy ht0)
    · simp only [zero_div, ext_zero]
    · simp only [div_self ht0.ne', ext_one, le_refl]
    · intro s hs
      have hm : s/t ∈ unitInterval := ⟨div_nonneg hs.1 ht0.le, (div_le_one ht0).2 hs.2⟩
      have := hAB _ hm
      rwa [mul_div_cancel₀ _ ht0.ne'] at this
  · intro h
    refine germ_transport p (h := fun s => t * ext d.symm s) (a := 1) zero_lt_one le_rfl
      (continuous_const.mul (ext_cont d.symm)).continuousOn ?_ ?_ ?_ ?_ hA0 h
    · intro x hx y hy hxy
      exact mul_lt_mul_of_pos_left (ext_mono d.symm hx hy hxy) ht0
    · simp only [ext_zero, mul_zero]
    · simp only [ext_one, mul_one]
      exact htI.2
    · intro s hs
      have := hAB _ (ext_mem d.symm s)
      rwa [ext_symm d hs, eq_comm] at this

/-- Two prefixes of one ray have the same first end. -/
theorem germ_ray (p : PairParameters) {e : PlaneRay} {S T : ℝ} (hST : S ≤ T) (hg : e.geometricTo T)
    (c : ℝ) : germEnd p (e.prefixTo S) c ↔ germEnd p (e.prefixTo T) c := by
  have hgS : e.geometricTo S := IGBlueprint.Lib.N30_1PastGeometry.geometricTo_mono hg hST
  obtain ⟨dS, hS⟩ := pre_run hgS
  obtain ⟨dT, hT⟩ := pre_run hg
  set k := Real.exp (S - T) with hk
  have hk0 : 0 < k := Real.exp_pos _
  have hk1 : k ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hkI : ∀ x ∈ unitInterval, k*x ∈ unitInterval := fun x hx =>
    ⟨mul_nonneg hk0.le hx.1, mul_le_one₀ hk1 hx.1 hx.2⟩
  have hF : ∀ x ∈ unitInterval, pre e S x = pre e T (k*x) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h, mul_zero, pre, pre, if_pos le_rfl, if_pos le_rfl]
    rw [pre, pre, if_neg (not_le.2 h), if_neg (not_le.2 (mul_pos hk0 h)), Real.log_mul hk0.ne' h.ne', hk,
      Real.log_exp, show T + (S - T + Real.log x) = S + Real.log x by ring]
  have hdk : ext dT k ≤ 1 := (ext_mem dT k).2
  have hdk0 : 0 < ext dT k := by
    have := ext_mono dT ⟨le_rfl, zero_le_one⟩ ⟨hk0.le, hk1⟩ hk0
    rwa [ext_zero] at this
  constructor
  · intro h
    -- the longer prefix, up to the time of `S`
    have hb : ∀ s ∈ Icc 0 (ext dT k), ext dT.symm s ∈ Icc 0 k := fun s hs => by
      have hsI : s ∈ unitInterval := ⟨hs.1, hs.2.trans hdk⟩
      refine ⟨(ext_mem _ _).1, ?_⟩
      by_contra hn
      push Not at hn
      have := ext_mono dT ⟨hk0.le, hk1⟩ (ext_mem dT.symm s) hn
      rw [ext_symm dT hsI] at this
      exact (not_lt.2 hs.2) this
    have hdiv : ∀ s ∈ Icc 0 (ext dT k), ext dT.symm s / k ∈ unitInterval := fun s hs =>
      ⟨div_nonneg (hb s hs).1 hk0.le, (div_le_one hk0).2 (hb s hs).2⟩
    refine germ_transport p (h := fun s => ext dS (ext dT.symm s / k)) (a := ext dT k) hdk0 hdk
      ((ext_cont dS).comp ((ext_cont dT.symm).div_const k)).continuousOn ?_ ?_ ?_ ?_ (pre_start hg) h
    · intro x hx y hy hxy
      have hxI : x ∈ unitInterval := ⟨hx.1, hx.2.trans hdk⟩
      have hyI : y ∈ unitInterval := ⟨hy.1, hy.2.trans hdk⟩
      exact ext_mono dS (hdiv x hx) (hdiv y hy)
        (div_lt_div_of_pos_right (ext_mono dT.symm hxI hyI hxy) hk0)
    · simp only [ext_zero, zero_div]
    · exact (ext_mem _ _).2
    · intro s hs
      have hsI : s ∈ unitInterval := ⟨hs.1, hs.2.trans hdk⟩
      rw [hS _ (hdiv s hs), hF _ (hdiv s hs), mul_div_cancel₀ _ hk0.ne', ← hT _ (ext_mem _ _),
        ext_symm dT hsI]
  · intro h
    refine germ_transport p (h := fun s => ext dT (k * ext dS.symm s)) (a := 1) zero_lt_one le_rfl
      ((ext_cont dT).comp (continuous_const.mul (ext_cont dS.symm))).continuousOn ?_ ?_ ?_ ?_
      (pre_start hgS) h
    · intro x hx y hy hxy
      exact ext_mono dT (hkI _ (ext_mem _ _)) (hkI _ (ext_mem _ _))
        (mul_lt_mul_of_pos_left (ext_mono dS.symm hx hy hxy) hk0)
    · simp only [ext_zero, mul_zero]
    · exact (ext_mem _ _).2
    · intro s hs
      rw [hT _ (hkI _ (ext_mem _ _)), ← hF _ (ext_mem _ _), ← hS _ (ext_mem _ _), ext_symm dS hs]

theorem first_hit {A : Curve} {a r : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hA0 : A.run 0 = pt 0)
    (hA : ∀ s ∈ Icc 0 a, A.run s ≠ pole) (hr : 0 < r) (hra : r < ‖value (A.run a)‖) :
    A.firstRadius r ∈ Ioc 0 a := by
  set f := fun s => ‖value (A.run s)‖ with hf
  have h01 : Icc 0 a ⊆ unitInterval := Icc_subset_Icc_right ha1
  have hfc : ContinuousOn f (Icc 0 a) := fun s hs =>
    ((contAt_value (hA s hs)).comp_continuousWithinAt
      (((IGBlueprint.Lib.N1_2.continuousOn_run A) s (h01 hs)).mono h01)).norm
  have hf0 : f 0 = 0 := by simp only [hf, hA0, value_pt, norm_zero]
  set K := Icc 0 a ∩ f ⁻¹' {r} with hK
  have hKc : IsCompact K :=
    isCompact_Icc.of_isClosed_subset (hfc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  have hKne : K.Nonempty := by
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc ha.le hfc (show r ∈ Icc (f 0) (f a) from
      ⟨by rw [hf0]; exact hr.le, hra.le⟩)
    exact ⟨s, hs, he⟩
  obtain ⟨T, hTK, hTmin⟩ := hKc.exists_isLeast hKne
  have hT0 : 0 < T := by
    refine lt_of_le_of_ne hTK.1.1 fun h' => ?_
    have : f T = r := hTK.2
    rw [← h', hf0] at this
    exact hr.ne this
  have hTmem : A.run T ∈ radiusSet r := (mem_radiusSet hr).2 ⟨hA T hTK.1, hTK.2⟩
  have h1 : A.firstRadius r = T := by
    refine IsLeast.csInf_eq ⟨Or.inr ⟨h01 hTK.1, hTmem⟩, fun t ht => ?_⟩
    rcases ht with rfl | ⟨htI, ht⟩
    · exact hTK.1.2.trans ha1
    rcases le_or_gt t a with h' | h'
    · exact hTmin ⟨⟨htI.1, h'⟩, ((mem_radiusSet hr).1 ht).2⟩
    · exact hTK.1.2.trans h'.le
  rw [h1]
  exact ⟨hT0, hTK.1.2⟩

/-- A germ extends to a lift of the whole curve when the curve does not come back. -/
theorem argLift_of_germ (p : PairParameters) {A : Curve} {c : ℝ} (h : germEnd p A c) (hA0 : A.run 0 = pt 0)
    (hA : ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ≠ pole ∧ A.run t ≠ pt 0) :
    ∃ θ : ℝ → ℝ, A.argLift θ ∧
      Tendsto (fun r => -(AnnularCut.γ p)*θ (A.firstRadius r)/Real.log r) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨-, δ, hδ, hδ1, θ, ⟨hθc, hθ⟩, hlim⟩ := h
  set J := Ioo (0 : ℝ) 1 with hJ
  have hsc : ContractibleSpace J := (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1/2, by norm_num [hJ]⟩
  have hlp : LocallyPathConnectedSpace J := isOpen_Ioo.locallyPathConnectedSpace
  have hv : ∀ t : J, value (A.run t) ≠ 0 := fun t h0 => by
    have h2 := hA t t.2
    refine h2.2 ?_
    induction hq : A.run t using OnePoint.rec with
    | infty => exact absurd hq h2.1
    | coe z =>
      rw [hq] at h0
      exact congrArg pt h0
  have hvc : Continuous fun t : J => value (A.run t) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h1 : ContinuousAt A.run (t : ℝ) :=
      (IGBlueprint.Lib.N1_2.continuousOn_run A).continuousAt (Icc_mem_nhds t.2.1 t.2.2)
    exact ContinuousAt.comp (g := value) (f := fun t : J => A.run t) (contAt_value (hA t t.2).1)
      (ContinuousAt.comp (g := A.run) (f := Subtype.val) h1 continuousAt_subtype_val)
  have hmem : ∀ t : J, value (A.run t) / (‖value (A.run t)‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := fun t => by
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 (hv t))]
  let f : C(J, Circle) := ⟨fun t => ⟨_, hmem t⟩,
    (hvc.div (Complex.continuous_ofReal.comp hvc.norm) fun t =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hv t))).subtype_mk hmem⟩
  have hexp : ∀ (u : ℝ) (t : J), cis u = value (A.run t) / (‖value (A.run t)‖ : ℂ) → Circle.exp u = f t :=
    fun u t h => Subtype.ext h
  have h2 : δ/2 ∈ Ioo (0 : ℝ) δ := ⟨by linarith, by linarith⟩
  have h2J : δ/2 ∈ J := ⟨h2.1, lt_of_lt_of_le h2.2 hδ1⟩
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f ⟨δ/2, h2J⟩
    (θ (δ/2)) (hexp _ ⟨δ/2, h2J⟩ (hθ _ h2).2.2)
  set θ' : ℝ → ℝ := fun x => if hx : x ∈ J then F ⟨x, hx⟩ else 0 with hθ'
  have hθF : ∀ t : J, θ' t = F t := fun t => by simp only [hθ', dif_pos t.2]
  have hlift : ∀ t : J, cis (θ' t) = value (A.run t) / (‖value (A.run t)‖ : ℂ) := fun t => by
    rw [hθF]
    exact congrArg (fun z : Circle => (z : ℂ)) (congrFun hF t)
  have hθ'c : ContinuousOn θ' J := by
    rw [continuousOn_iff_continuous_restrict]
    exact F.continuous.congr fun t => (hθF t).symm
  have hsub : Ioo (0 : ℝ) δ ⊆ J := Ioo_subset_Ioo_right hδ1
  have hagree : EqOn θ' θ (Ioo 0 δ) := by
    have : PreconnectedSpace (Ioo (0 : ℝ) δ) := Subtype.preconnectedSpace isPreconnected_Ioo
    have he := Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun t : Ioo (0 : ℝ) δ => θ' t) (g₂ := fun t : Ioo (0 : ℝ) δ => θ t)
      (continuousOn_iff_continuous_restrict.1 (hθ'c.mono hsub))
      (continuousOn_iff_continuous_restrict.1 hθc)
      (funext fun t => (hexp _ ⟨t, hsub t.2⟩ (hlift ⟨t, hsub t.2⟩)).trans
        (hexp _ ⟨t, hsub t.2⟩ (hθ t t.2).2.2).symm)
      ⟨δ/2, h2⟩ (by
        show θ' (δ/2) = θ (δ/2)
        rw [show θ' (δ/2) = F ⟨δ/2, h2J⟩ from hθF ⟨δ/2, h2J⟩]
        exact hF0)
    exact fun t ht => congrFun he ⟨t, ht⟩
  refine ⟨θ', ⟨hθ'c, fun t ht => ⟨(hA t ht).1, (hA t ht).2, hlift ⟨t, ht⟩⟩⟩, ?_⟩
  refine hlim.congr' ?_
  have hpos : 0 < ‖value (A.run (δ/2))‖ := norm_pos_iff.2 (hv ⟨δ/2, h2J⟩)
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ‖value (A.run (δ/2))‖ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hpos)
  filter_upwards [hsmall, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  have h3 := first_hit (A := A) h2.1 h2J.2.le hA0 (fun s hs => by
    rcases eq_or_lt_of_le hs.1 with h' | h'
    · rw [← h', hA0]
      exact OnePoint.coe_ne_infty 0
    · exact (hθ s ⟨h', lt_of_le_of_lt hs.2 h2.2⟩).1) hr0 hr
  rw [hagree (show A.firstRadius r ∈ Ioo 0 δ from ⟨h3.1, lt_of_le_of_lt h3.2 h2.2⟩)]

/-! ## An earlier prefix is read from a later one by its capacity -/

end IGBlueprint.Root811.Germ

end
end GermFile
