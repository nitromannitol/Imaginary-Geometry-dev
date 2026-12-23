import IGBlueprint.Lib.N46_1SheetDefs
import IGBlueprint.Lib.N46_1SlitBoundary
import IGBlueprint.Lib.N46_1RunsOn
import IGBlueprint.Lib.N46_1ArmSimple
import IGBlueprint.Lib.N46_1SampleMeas
import IGBlueprint.Lib.N46_1SlitMeas
import IGBlueprint.Lib.N34_3_SepRays
import IGBlueprint.Lib.N28_4Classes
import IGBlueprint.Lib.N29_1B
import IGBlueprint.Lib.N73_1FinJoin
import IGBlueprint.Lib.N15_6R
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N1_1LiftMeas

/-! Piece A of `wall_value` (m.sheet_reading of 46.1): for late clock times of an arm which runs
on a sheet of the lower wall, a sub-arc between two samples is a sub-arc of the sheet line, with
an admissible half disk which sees the wall only along it, all chosen measurably from the
samples. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib

/-! ### Measurable choice -/

private theorem measurable_at {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Countable γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] {g : Ω → γ} (hg : Measurable g)
    {F : γ → Ω → β} (hF : ∀ q, Measurable (F q)) : Measurable fun x => F (g x) x := by
  intro S hS
  have : (fun x => F (g x) x) ⁻¹' S = ⋃ q, (g ⁻¹' {q} ∩ F q ⁻¹' S) := by
    ext x; simp
  rw [this]
  exact MeasurableSet.iUnion fun q => (hg (measurableSet_singleton q)).inter (hF q hS)

private theorem firstIdx_ex {Ω : Type*} (Q : Ω → ℕ → Prop) (x : Ω) :
    ∃ n, Q x n ∨ ∀ j, ¬Q x j := by
  by_cases h : ∃ n, Q x n
  · obtain ⟨n, hn⟩ := h; exact ⟨n, Or.inl hn⟩
  · exact ⟨0, Or.inr (not_exists.1 h)⟩

private def firstIdx {Ω : Type*} (Q : Ω → ℕ → Prop) (x : Ω) : ℕ := Nat.find (firstIdx_ex Q x)

private theorem firstIdx_spec {Ω : Type*} {Q : Ω → ℕ → Prop} {x : Ω} (h : ∃ n, Q x n) :
    Q x (firstIdx Q x) := by
  obtain ⟨n, hn⟩ := h
  rcases Nat.find_spec (firstIdx_ex Q x) with h | h
  · exact h
  · exact absurd hn (h n)

private theorem measurable_firstIdx {Ω : Type*} [MeasurableSpace Ω] {Q : Ω → ℕ → Prop}
    (hQ : ∀ n, MeasurableSet {x | Q x n}) : Measurable (firstIdx Q) := by
  refine measurable_find (firstIdx_ex Q) fun n => ?_
  refine (hQ n).union ?_
  have : {x | ∀ j, ¬Q x j} = ⋂ j, {x | Q x j}ᶜ := by ext; simp
  show MeasurableSet {x | ∀ j, ¬Q x j}
  rw [this]; exact MeasurableSet.iInter fun j => (hQ j).compl

/-! ### A time change along a line with two ends -/

private theorem time_change {e u : ℝ → ℂ} (hec : Continuous e) (hei : Function.Injective e)
    (hbot : Tendsto (fun t => (e t).re) atBot atBot)
    (htop : Tendsto (fun t => (e t).re) atTop atTop)
    (hu : Continuous u) (hui : InjOn u (Ici 0)) {T : ℝ} (hT : 0 ≤ T) {σ : ℝ → ℝ}
    (hm : MonotoneOn σ (Ici T)) (hσ : Tendsto σ atTop atTop) (he : ∀ t ≥ T, u t = e (σ t)) :
    ContinuousOn σ (Ici T) ∧ StrictMonoOn σ (Ici T) ∧ ∀ w, σ T ≤ w → ∃ t ≥ T, σ t = w := by
  have hcoc : Tendsto e (cocompact ℝ) (cocompact ℂ) := by
    rw [cocompact_eq_atBot_atTop, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_sup.2 ⟨?_, ?_⟩
    · exact tendsto_atTop_mono (fun t => (neg_le_abs _).trans (Complex.abs_re_le_norm _))
        (tendsto_neg_atBot_atTop.comp hbot)
    · exact tendsto_atTop_mono (fun t => (le_abs_self _).trans (Complex.abs_re_le_norm _)) htop
  have hp : IsProperMap e := isProperMap_iff_tendsto_cocompact.2 ⟨hec, hcoc⟩
  have hemb : Topology.IsClosedEmbedding e :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hec hei hp.isClosedMap
  have hc : ContinuousOn σ (Ici T) := by
    rw [hemb.isInducing.continuousOn_iff]
    exact hu.continuousOn.congr fun t ht => (he t ht).symm
  refine ⟨hc, fun a ha b hb hab => ?_, fun w hw => ?_⟩
  · refine lt_of_le_of_ne (hm ha hb hab.le) fun h => hab.ne ?_
    exact hui (hT.trans ha) (hT.trans hb) (by rw [he a ha, he b hb, h])
  · obtain ⟨t1, ht1, ht1'⟩ := ((hσ.eventually_ge_atTop w).and (eventually_ge_atTop T)).exists
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc ht1' (hc.mono Icc_subset_Ici_self) ⟨hw, ht1⟩
    exact ⟨t, ht.1, h⟩

/-! ### The clock of a simple arm -/

private theorem arm_size_zero (a : OffRay) (ha : Continuous a.u) : a.size 0 = 0 := by
  have h := size_scale a ha one_pos (0 : unitInterval)
  rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, mul_zero, N4_3Rep.clock_zero] at h
  exact h

private theorem arm_size_on (a : OffRay) (ha : Continuous a.u) {T : ℝ} (hT : 0 < T) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    a.size t = Curve.clock (armRaw a ha T) (projIcc 0 1 zero_le_one (t / T)) := by
  have h1 : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
  rw [← size_scale a ha hT, projIcc_of_mem zero_le_one h1]
  show a.size t = a.size (T * (t / T))
  rw [mul_div_cancel₀ t hT.ne']

private theorem armRaw_injective (a : OffRay) (ha : Continuous a.u) (hi : InjOn a.u (Ici 0))
    {T : ℝ} (hT : 0 < T) : Function.Injective (armRaw a ha T) := by
  intro v w h
  have h1 : a.u (T * v) = a.u (T * w) := OnePoint.coe_injective h
  have := hi (mul_nonneg hT.le v.2.1) (mul_nonneg hT.le w.2.1) h1
  exact Subtype.ext (mul_left_cancel₀ hT.ne' this)

private theorem clock_strictMono {p : RawCurve} (hp : Function.Injective p) :
    StrictMono (Curve.clock p) := fun v w h =>
  lt_of_le_of_ne (N4_3Rep.clock_mono p h.le) fun e =>
    h.ne (hp (N4_3Rep.eq_of_clock_eq p h.le e))

private theorem arm_size_strictMono (a : OffRay) (ha : Continuous a.u) (hi : InjOn a.u (Ici 0)) :
    StrictMonoOn a.size (Ici 0) := by
  intro s (hs : 0 ≤ s) t (ht : 0 ≤ t) hst
  have hT : (0 : ℝ) < t + 1 := by linarith
  have hs' : s / (t + 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs hT.le, (div_le_one hT).2 (by linarith)⟩
  have ht' : t / (t + 1) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht hT.le, (div_le_one hT).2 (by linarith)⟩
  rw [arm_size_on a ha hT ⟨hs, by linarith⟩, arm_size_on a ha hT ⟨ht, by linarith⟩,
    projIcc_of_mem zero_le_one hs', projIcc_of_mem zero_le_one ht']
  refine clock_strictMono (armRaw_injective a ha hi hT) ?_
  exact Subtype.mk_lt_mk.2 (div_lt_div_of_pos_right hst hT)

private theorem arm_size_cont (a : OffRay) (ha : Continuous a.u) {T : ℝ} (hT : 0 < T) :
    ContinuousOn a.size (Icc 0 T) := by
  refine ContinuousOn.congr (f := fun t => Curve.clock (armRaw a ha T)
    (projIcc 0 1 zero_le_one (t / T))) ?_ fun t ht => arm_size_on a ha hT ht
  exact ((N4_3Rep.continuous_clock _).comp
    (continuous_projIcc.comp (continuous_id.div_const T))).continuousOn

private theorem arm_sample (a : OffRay) (ha : Continuous a.u) (hi : InjOn a.u (Ici 0)) {q : ℚ}
    {t : ℝ} (ht : 0 ≤ t) (h : a.size t = q) : a.sample q = some (a.liftedPart t) := by
  have hex : ∃ t : ℝ, 0 ≤ t ∧ a.size t = q := ⟨t, ht, h⟩
  have hS : {s : ℝ | 0 ≤ s ∧ a.size s = q} = {t} := by
    ext s
    constructor
    · rintro ⟨hs, hq⟩
      exact (arm_size_strictMono a ha hi).injOn hs ht (hq.trans h.symm)
    · intro hs
      rw [mem_singleton_iff] at hs
      subst hs
      exact ⟨ht, h⟩
  unfold OffRay.sample
  rw [if_pos hex, hS, csInf_singleton]

private theorem arm_time (a : OffRay) (ha : Continuous a.u) (hi : InjOn a.u (Ici 0)) {q : ℚ}
    {c : Curve} (h : a.sample q = some c) :
    ∃ t : ℝ, 0 ≤ t ∧ a.size t = q ∧ c = a.liftedPart t := by
  have hex : ∃ t : ℝ, 0 ≤ t ∧ a.size t = q := by
    by_contra hn
    unfold OffRay.sample at h
    rw [if_neg hn] at h
    exact absurd h.symm (Option.some_ne_none _)
  obtain ⟨t, ht, hq⟩ := hex
  exact ⟨t, ht, hq, Option.some.inj (h.symm.trans (arm_sample a ha hi ht hq))⟩

private theorem arm_rat (a : OffRay) (ha : Continuous a.u) (hi : InjOn a.u (Ici 0)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) : ∃ q : ℚ, ∃ τ ∈ Ioo s t, a.size τ = q := by
  have h := arm_size_strictMono a ha hi hs (show (0 : ℝ) ≤ t from hs.trans hst.le) hst
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
  have hT : 0 < t := hs.trans_lt hst
  obtain ⟨τ, hτ, hq⟩ := intermediate_value_Icc hst.le
    ((arm_size_cont a ha hT).mono (Icc_subset_Icc hs le_rfl)) ⟨h1.le, h2.le⟩
  refine ⟨q, τ, ⟨lt_of_le_of_ne hτ.1 fun e => ?_, lt_of_le_of_ne hτ.2 fun e => ?_⟩, hq⟩
  · rw [← e] at hq
    exact h1.ne hq
  · rw [e] at hq
    exact h2.ne' hq

private theorem arm_finish (a : OffRay) (ha : Continuous a.u) (t : ℝ) :
    (a.liftedPart t).finish = pt (a.u t) := by
  have h : a.liftedPart t = Curve.ofRaw (armRaw a ha t) :=
    N17_2Chart.ofFun_eq (p := armRaw a ha t) fun _ => rfl
  rw [h, N4_3Rep.finish_ofRaw]
  show pt (a.u (t * ((1 : unitInterval) : ℝ))) = _
  rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, mul_one]

/-! ### A sub-arc between two samples is a sub-arc of the line -/

private theorem part_eq_subArc (a : OffRay) (ha : Continuous a.u) (hi : InjOn a.u (Ici 0))
    (S : Passage) (hSc : Continuous S.pos) {T : ℝ} (hT : 0 ≤ T) {σ : ℝ → ℝ} (hm : StrictMonoOn σ (Ici T))
    (hsur : ∀ w, σ T ≤ w → ∃ t ≥ T, σ t = w) (he : ∀ t ≥ T, a.u t = S.pos (σ t))
    {tu tv : ℝ} (h0 : T ≤ tu) (huv : tu < tv) :
    (a.liftedPart tv).part (a.size tu / a.size tv) 1 = subArc S (σ tu) (σ tv) := by
  have htu : 0 ≤ tu := hT.trans h0
  have htv : 0 < tv := htu.trans_lt huv
  set p := armRaw a ha tv with hp
  have hpi : Function.Injective p := armRaw_injective a ha hi htv
  have hd : a.liftedPart tv = Curve.ofRaw p :=
    N17_2Chart.ofFun_eq (p := armRaw a ha tv) fun _ => rfl
  have hsv : a.size tv = Curve.clock p 1 := by rw [hp, ← size_eq a ha]
  have hsu0 : 0 ≤ a.size tu := by
    rw [← arm_size_zero a ha]
    exact (arm_size_strictMono a ha hi).monotoneOn (show (0 : ℝ) ≤ 0 from le_rfl) htu htu
  have hlt : a.size tu < a.size tv := arm_size_strictMono a ha hi htu htv.le huv
  have hv0 : 0 < a.size tv := hsu0.trans_lt hlt
  have hL : 0 < Curve.clock p 1 := hsv ▸ hv0
  set α := a.size tu / a.size tv with hα
  have hα1 : α < 1 := (div_lt_one hv0).2 hlt
  have hα0 : 0 ≤ α := div_nonneg hsu0 hv0.le
  have h1α : (0 : ℝ) < 1 - α := by linarith
  set w : ℝ → ℝ := fun s => σ tu + s * (σ tv - σ tu) with hw
  have hστ : σ tu < σ tv := hm h0 (h0.trans huv.le) huv
  have hwmem : ∀ s ∈ unitInterval, σ tu ≤ w s ∧ w s ≤ σ tv := fun s hs => by
    have h1 := mul_nonneg hs.1 (sub_pos.2 hστ).le
    have h2 := mul_le_mul_of_nonneg_right hs.2 (sub_pos.2 hστ).le
    simp only [hw]
    exact ⟨by linarith, by linarith⟩
  set τ : ℝ → ℝ := fun s => Function.invFunOn σ (Ici T) (w s) with hτ
  have hex : ∀ s ∈ unitInterval, ∃ t ∈ Ici T, σ t = w s := fun s hs => by
    have hTu : σ T ≤ σ tu := hm.monotoneOn (show T ≤ T from le_rfl) h0 h0
    obtain ⟨t, ht, h⟩ := hsur (w s) (hTu.trans (hwmem s hs).1)
    exact ⟨t, ht, h⟩
  have hτm : ∀ s ∈ unitInterval, T ≤ τ s := fun s hs => Function.invFunOn_mem (hex s hs)
  have hτσ : ∀ s ∈ unitInterval, σ (τ s) = w s := fun s hs => Function.invFunOn_eq (hex s hs)
  have hτI : ∀ s ∈ unitInterval, τ s ∈ Icc tu tv := fun s hs => by
    have h1 := hwmem s hs
    rw [← hτσ s hs] at h1
    exact ⟨(hm.le_iff_le h0 (hτm s hs)).1 h1.1,
      (hm.le_iff_le (hτm s hs) (h0.trans huv.le)).1 h1.2⟩
  have hτmono : MonotoneOn τ unitInterval := fun s hs s' hs' h => by
    have h1 : w s ≤ w s' := by
      have := mul_le_mul_of_nonneg_right h (sub_pos.2 hστ).le
      simp only [hw]; linarith
    rw [← hτσ s hs, ← hτσ s' hs'] at h1
    exact (hm.le_iff_le (hτm s hs) (hτm s' hs')).1 h1
  have hτc : ContinuousOn τ unitInterval := by
    have hinj : Function.Injective fun t : Icc tu tv => a.u t := fun x y h =>
      Subtype.ext (hi (htu.trans x.2.1) (htu.trans y.2.1) h)
    have hemb := Continuous.isClosedEmbedding
      (show Continuous fun t : Icc tu tv => a.u t from ha.comp continuous_subtype_val) hinj
    rw [continuousOn_iff_continuous_domRestrict]
    set g : unitInterval → Icc tu tv := fun s => ⟨τ s, hτI s s.2⟩ with hg
    have hgc : Continuous g := by
      rw [hemb.isInducing.continuous_iff]
      have : (fun t : Icc tu tv => a.u t) ∘ g = fun s : unitInterval => S.pos (w s) := by
        funext s
        show a.u (τ s) = _
        rw [he _ (hτm s s.2), hτσ s s.2]
      rw [this]
      exact hSc.comp (continuous_const.add (continuous_subtype_val.mul continuous_const))
    exact continuous_subtype_val.comp hgc
  set Φ := N4_3Rep.Phi p with hΦ
  set θ : ℝ → unitInterval := fun s => projIcc 0 1 zero_le_one (τ s / tv) with hθ
  set φ : ℝ → ℝ := fun s => ((Φ (θ s) : ℝ) - α) / (1 - α) with hφ
  have hθv : ∀ s ∈ unitInterval, (θ s : ℝ) = τ s / tv := fun s hs => by
    have h1 := hτI s hs
    simp only [hθ]
    rw [projIcc_of_mem zero_le_one ⟨div_nonneg (htu.trans h1.1) htv.le, (div_le_one htv).2 h1.2⟩]
  have hτ0 : τ 0 = tu := by
    have h1 := hτσ 0 ⟨le_rfl, zero_le_one⟩
    rw [show w 0 = σ tu by simp [hw]] at h1
    exact hm.injOn (hτm 0 ⟨le_rfl, zero_le_one⟩) h0 h1
  have hτ1 : τ 1 = tv := by
    have h1 := hτσ 1 ⟨zero_le_one, le_rfl⟩
    rw [show w 1 = σ tv by simp [hw]] at h1
    exact hm.injOn (hτm 1 ⟨zero_le_one, le_rfl⟩) (h0.trans huv.le) h1
  have hsI : tu / tv ∈ unitInterval := ⟨div_nonneg htu htv.le, (div_le_one htv).2 huv.le⟩
  have hΦα : (Φ ⟨tu / tv, hsI⟩ : ℝ) = α := by
    rw [hΦ, N4_3Rep.Phi_coe p hL, hα, hsv]
    congr 1
    rw [hp, ← size_scale a ha htv]
    show a.size (tv * (tu / tv)) = a.size tu
    rw [mul_div_cancel₀ tu htv.ne']
  have hθ0 : θ 0 = ⟨tu / tv, hsI⟩ := Subtype.ext (by rw [hθv 0 ⟨le_rfl, zero_le_one⟩, hτ0])
  have hθ1 : θ 1 = 1 := Subtype.ext (by
    rw [hθv 1 ⟨zero_le_one, le_rfl⟩, hτ1, div_self htv.ne']; rfl)
  have hθmono : MonotoneOn θ unitInterval := fun s hs s' hs' h =>
    monotone_projIcc zero_le_one (div_le_div_of_nonneg_right (hτmono hs hs' h) htv.le)
  have hφmono : MonotoneOn φ unitInterval := fun s hs s' hs' h => by
    have h1 : (Φ (θ s) : ℝ) ≤ Φ (θ s') := N4_3Rep.Phi_mono p (hθmono hs hs' h)
    exact div_le_div_of_nonneg_right (by linarith) h1α.le
  have hφ0 : φ 0 = 0 := by simp only [hφ]; rw [hθ0, hΦα, sub_self, zero_div]
  have hφ1 : φ 1 = 1 := by
    have h1 : Φ 1 = 1 := N4_3Rep.Phi_one p hL
    simp only [hφ]
    rw [hθ1, h1]
    exact div_self h1α.ne'
  have hφI : ∀ s ∈ unitInterval, φ s ∈ unitInterval := fun s hs => by
    refine ⟨?_, ?_⟩
    · rw [← hφ0]; exact hφmono ⟨le_rfl, zero_le_one⟩ hs hs.1
    · rw [← hφ1]; exact hφmono hs ⟨zero_le_one, le_rfl⟩ hs.2
  have hφc : ContinuousOn φ unitInterval := by
    have h1 : ContinuousOn θ unitInterval :=
      continuous_projIcc.comp_continuousOn (hτc.div_const tv)
    have h2 : ContinuousOn (fun s => (Φ (θ s) : ℝ)) unitInterval :=
      (continuous_subtype_val.comp (N4_3Rep.Phi_continuous p)).comp_continuousOn h1
    exact (h2.sub continuousOn_const).div_const _
  set d := Curve.ofRaw p with hdd
  set F : ℝ → Sph := fun s => d.run (α + (1 - α) * s) with hF
  have hrun : ∀ x (hx : x ∈ unitInterval), d.run x = d.rep ⟨x, hx⟩ := fun x hx => by
    unfold Curve.run
    rw [dif_pos hx]
  have hdc : ContinuousOn d.run unitInterval := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : unitInterval.domRestrict d.run = fun x : unitInterval => d.rep x := by
      funext x
      exact hrun x x.2
    rw [this]
    exact d.rep.continuous
  have hFmap : ∀ s ∈ unitInterval, α + (1 - α) * s ∈ unitInterval := fun s hs => by
    have h1 := mul_nonneg h1α.le hs.1
    have h2 := mul_le_mul_of_nonneg_left hs.2 h1α.le
    exact ⟨by linarith, by linarith⟩
  have hFc : ContinuousOn F unitInterval :=
    hdc.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hFmap
  have key : Curve.ofFun (F ∘ φ) = Curve.ofFun F :=
    N5_2.ofFun_comp hFc hφI hφc hφmono hφ0 hφ1
  rw [hd]
  show Curve.ofFun F = subArc S (σ tu) (σ tv)
  rw [← key]
  refine N5_2.ofFun_congr fun s hs => ?_
  have h1 : α + (1 - α) * φ s = (Φ (θ s) : ℝ) := by
    simp only [hφ]
    rw [mul_div_cancel₀ _ h1α.ne']
    ring
  show d.run (α + (1 - α) * φ s) = pt (S.pos (w s))
  rw [h1, hrun _ (Φ (θ s)).2, Subtype.coe_eta, hdd, hΦ, N1_1.rep_ofRaw_Phi hL]
  show pt (a.u (tv * (θ s : ℝ))) = _
  rw [hθv s hs, mul_div_cancel₀ _ htv.ne', he _ (hτm s hs), hτσ s hs]

/-! ### The data read from the samples -/

private abbrev Samples := ℚ → Option Curve

private def rn : ℕ → ℚ := Classical.choose (exists_surjective_nat ℚ)
private theorem rn_surj : Function.Surjective rn := Classical.choose_spec (exists_surjective_nat ℚ)

private def cv (q : ℚ) (m : Samples) : Curve := (m q).getD default

private theorem measurable_cv (q : ℚ) : Measurable (cv q) :=
  (N21_1Pair.measurable_option_getD (default : Curve)).comp (measurable_pi_apply q)

private theorem measurableSet_live (q : ℚ) : MeasurableSet {m : Samples | m q ≠ none} := by
  have h : MeasurableSet ({none} : Set (Option Curve)) :=
    MeasurableSpace.measurableSet_generateFrom (Set.mem_insert _ _)
  have h2 : Measurable fun m : Samples => m q := measurable_pi_apply q
  have h3 := h2 h
  exact h3.compl

private def late (k : ℕ) (m : Samples) (n : ℕ) : Prop :=
  m (rn n) ≠ none ∧ (k : ℝ) + 2 < (value (cv (rn n) m).finish).re

private def uq (k : ℕ) (m : Samples) : ℚ := rn (firstIdx (late k) m)

private theorem measurable_value_finish (q : ℚ) :
    Measurable fun m : Samples => (value (cv q m).finish).re :=
  Complex.measurable_re.comp (N1_1.measurable_value.comp
    ((N1_1.measurable_run 1).comp (measurable_cv q)))

private theorem measurable_uq (k : ℕ) : Measurable (uq k) :=
  (measurable_of_countable rn).comp (measurable_firstIdx fun n =>
    (measurableSet_live (rn n)).inter
      (measurableSet_lt measurable_const (measurable_value_finish (rn n))))

private def next (k : ℕ) (m : Samples) (n : ℕ) : Prop := uq k m < rn n ∧ m (rn n) ≠ none

private def vq (k : ℕ) (m : Samples) : ℚ := rn (firstIdx (next k) m)

private theorem measurable_vq (k : ℕ) : Measurable (vq k) :=
  (measurable_of_countable rn).comp (measurable_firstIdx fun n =>
    ((measurable_uq k) (show MeasurableSet {q : ℚ | q < rn n} from
      (Set.to_countable _).measurableSet)).inter (measurableSet_live (rn n)))

private def arc (k : ℕ) (m : Samples) : Curve :=
  (cv (vq k m) m).part ((uq k m : ℝ) / (vq k m : ℝ)) 1

private theorem measurable_arc (k : ℕ) : Measurable (arc k) := by
  have h1 : Measurable fun m : Samples => cv (vq k m) m :=
    measurable_at (measurable_vq k) (F := fun q m => cv q m) measurable_cv
  have hc : Measurable fun q : ℚ => (q : ℝ) := measurable_of_countable _
  have h2 : Measurable fun m : Samples => (uq k m : ℝ) / (vq k m : ℝ) :=
    (hc.comp (measurable_uq k)).div (hc.comp (measurable_vq k))
  exact CurveMeas.measurable_part.comp (h1.prodMk (h2.prodMk measurable_const))

private def Good (k : ℕ) (m : Samples) : Prop := (arc k m).Simple ∧ pole ∉ (arc k m).trace

private theorem measurableSet_good (k : ℕ) : MeasurableSet {m | Good k m} :=
  ((measurable_arc k) N15_6P.measurableSet_simple).inter
    ((measurable_arc k) (N15_3.measurableSet_mem_trace' pole)).compl

/-- The slit chart of the chosen arc, where it is a simple arc away from infinity. -/
private def ev (k : ℕ) (z : ℂ) (m : Samples) : Sph :=
  if m ∈ {m | Good k m} then (arc k m).slitChart (pt z) else pole

private theorem measurable_ev (k : ℕ) {z : ℂ} (hz : 0 ≤ z.im) : Measurable (ev k z) := by
  refine Measurable.dite (s := {m | Good k m})
    (f := fun m => (arc k m.1).slitChart (pt z)) (g := fun _ => pole) ?_ measurable_const
    (measurableSet_good k)
  exact measurable_slitChart (c := fun m : {m | Good k m} => arc k m.1)
    ((measurable_arc k).comp measurable_subtype_coe) (fun m => m.2.1) (fun m => m.2.2) hz

private theorem ev_good {k : ℕ} {m : Samples} (h : Good k m) (z : ℂ) :
    ev k z m = (arc k m).slitChart (pt z) := if_pos h

private def mk (n : ℕ) : ℚ := if n = 0 then 5/4 else if n = 1 then 3/2 else 7/4

private def inner (k : ℕ) (m : Samples) (n : ℕ) : Prop :=
  n < 3 ∧ ev k ((mk n : ℝ) : ℂ) m ≠ (arc k m).start ∧
    ev k ((mk n : ℝ) : ℂ) m ≠ (arc k m).finish

private def yq (k : ℕ) (m : Samples) : ℚ := mk (firstIdx (inner k) m)

private theorem measurable_yq (k : ℕ) : Measurable (yq k) := by
  haveI : BorelSpace Sph := ⟨rfl⟩
  haveI := CurveBorel.sph_secondCountable
  refine (measurable_of_countable mk).comp (measurable_firstIdx fun n => ?_)
  have h1 : Measurable (ev k ((mk n : ℝ) : ℂ)) := measurable_ev k (by simp)
  have h2 : Measurable fun m => (arc k m).start :=
    (N1_1.measurable_run 0).comp (measurable_arc k)
  have h3 : Measurable fun m => (arc k m).finish :=
    (N1_1.measurable_run 1).comp (measurable_arc k)
  exact (MeasurableSet.const (n < 3)).inter
    ((measurableSet_eq_fun h1 h2).compl.inter (measurableSet_eq_fun h1 h3).compl)

/-- The value of the chart at the chosen mark. -/
private def mid (k : ℕ) (m : Samples) : ℂ := value (ev k ((yq k m : ℝ) : ℂ) m)

private theorem measurable_mid (k : ℕ) : Measurable (mid k) :=
  N1_1.measurable_value.comp (measurable_at (measurable_yq k)
    (F := fun q m => ev k ((q : ℝ) : ℂ) m) fun q => measurable_ev k (by simp))

private def rho (j : ℕ) : ℚ := 1 / ((j : ℚ) + 2)

private theorem rho_pos (j : ℕ) : (0 : ℝ) < rho j := by
  unfold rho; push_cast; positivity

private theorem rho_le (j : ℕ) : (rho j : ℝ) ≤ 1/2 := by
  unfold rho; push_cast
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [j.cast_nonneg (α := ℝ)])

/-- The rest of the arm and its deck translates keep away from the value at the mark. -/
private def Sep (k l : ℕ) (m : Samples) : Prop :=
  ∀ q : ℚ, ∀ i : ℤ, m q ≠ none → (i ≠ 0 ∨ q ≤ uq k m ∨ vq k m ≤ q) →
    (rho l : ℝ) ≤ ‖mid k m - value (cv q m).finish - (i : ℂ) * (2 * π * Complex.I)‖

private theorem measurableSet_sep (k l : ℕ) : MeasurableSet {m | Sep k l m} := by
  have e : {m | Sep k l m} = ⋂ q : ℚ, ⋂ i : ℤ,
      ({m : Samples | m q ≠ none}ᶜ ∪
        (({m : Samples | i ≠ 0} ∩ Set.univ) ∪ {m | q ≤ uq k m} ∪ {m | vq k m ≤ q})ᶜ ∪
        {m | (rho l : ℝ) ≤
          ‖mid k m - value (cv q m).finish - (i : ℂ) * (2 * π * Complex.I)‖}) := by
    ext m
    simp only [Sep, mem_setOf_eq, mem_iInter, mem_union, mem_compl_iff, mem_inter_iff, mem_univ,
      and_true]
    refine forall_congr' fun q => forall_congr' fun i => ?_
    tauto
  rw [e]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun i => ?_
  refine ((measurableSet_live q).compl.union (MeasurableSet.compl ?_)).union ?_
  · refine (((MeasurableSet.const (i ≠ 0)).inter MeasurableSet.univ).union ?_).union ?_
    · exact (measurable_uq k) (show MeasurableSet {r : ℚ | q ≤ r} from
        (Set.to_countable _).measurableSet)
    · exact (measurable_vq k) (show MeasurableSet {r : ℚ | r ≤ q} from
        (Set.to_countable _).measurableSet)
  · have h1 : Measurable fun m : Samples => value (cv q m).finish :=
      N1_1.measurable_value.comp ((N1_1.measurable_run 1).comp (measurable_cv q))
    exact measurableSet_le measurable_const
      (((measurable_mid k).sub h1).sub measurable_const).norm

private def dn : ℕ → ℂ := TopologicalSpace.denseSeq ℂ

/-- The chart maps the half disk of radius `rho j` near the value at the mark. -/
private def Close (k j l : ℕ) (m : Samples) : Prop :=
  ∀ n, dn n ∈ halfDisk (rho j) →
    ev k (dn n + ((yq k m : ℝ) : ℂ)) m ≠ pole ∧
      ‖value (ev k (dn n + ((yq k m : ℝ) : ℂ)) m) - mid k m‖ ≤ (rho l : ℝ) / 4

private theorem measurableSet_close (k j l : ℕ) : MeasurableSet {m | Close k j l m} := by
  haveI : BorelSpace Sph := ⟨rfl⟩
  haveI := CurveBorel.sph_secondCountable
  have e : {m | Close k j l m} = ⋂ n, ⋂ _ : dn n ∈ halfDisk (rho j),
      {m | ev k (dn n + ((yq k m : ℝ) : ℂ)) m ≠ pole} ∩
      {m | ‖value (ev k (dn n + ((yq k m : ℝ) : ℂ)) m) - mid k m‖ ≤ (rho l : ℝ) / 4} := by
    ext m
    simp only [Close, mem_setOf_eq, mem_iInter, mem_inter_iff]
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun hn => ?_
  have him : 0 ≤ (dn n).im := le_of_lt hn.1
  have h1 : Measurable fun m => ev k (dn n + ((yq k m : ℝ) : ℂ)) m :=
    measurable_at (measurable_yq k) (F := fun q m => ev k (dn n + ((q : ℝ) : ℂ)) m)
      fun q => measurable_ev k (by simpa using him)
  refine MeasurableSet.inter ?_ ?_
  · exact (measurableSet_eq_fun h1 measurable_const).compl
  · exact measurableSet_le ((N1_1.measurable_value.comp h1).sub (measurable_mid k)).norm
      measurable_const

private def both (k : ℕ) (m : Samples) (n : ℕ) : Prop :=
  Sep k n.unpair.2 m ∧ Close k n.unpair.1 n.unpair.2 m

private def rq (k : ℕ) (m : Samples) : ℚ := rho (firstIdx (both k) m).unpair.1

private theorem measurable_choice (k : ℕ) : Measurable (firstIdx (both k)) :=
  measurable_firstIdx fun _ => (measurableSet_sep k _).inter (measurableSet_close k _ _)

private def dat (k : ℕ) (m : Samples) : ℚ × ℚ × ℚ × ℚ := (uq k m, vq k m, yq k m, rq k m)

private theorem measurable_dat (k : ℕ) : Measurable (dat k) :=
  (measurable_uq k).prodMk ((measurable_vq k).prodMk ((measurable_yq k).prodMk
    ((measurable_of_countable fun n : ℕ => rho n.unpair.1).comp (measurable_choice k))))

/-! ### The slit chart on the real line -/

private theorem slit_real_mem {c : Curve} (hs : c.Simple) (hp : pole ∉ c.trace) (t : ℝ) :
    c.slitChart (pt (t : ℂ)) ∈ c.trace := by
  have hS := N46_2Fin.slit_spec hs hp
  set f := c.slitChart with hf
  set K := c.trace with hK
  have hext : Extended f half Kᶜ := hS.1
  have hKcl : IsClosed K := (N19_2.isCompact_trace c).isClosed
  have hg := N46_2Fin.disc_ext hext
  have hne : (t : ℂ) + Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this
  have hT : HydroBdry.T (pt (t : ℂ)) = cpt (π + 2 * Real.arctan t) := by
    rw [HydroBdry.T_pt hne, cayley_ofReal]
    rfl
  have hgf : (f ∘ HydroBdry.T.symm) (cpt (π + 2 * Real.arctan t)) = f (pt (t : ℂ)) := by
    rw [← hT]
    show f (HydroBdry.T.symm (HydroBdry.T (pt (t : ℂ)))) = _
    rw [HydroBdry.T.symm_apply_apply]
  have hc : cpt (π + 2 * Real.arctan t) ∈ unitCircle :=
    ⟨cis (π + 2 * Real.arctan t), by
      show cis (π + 2 * Real.arctan t) ∈ circle
      exact mem_sphere_zero_iff_norm.2 (ArcNonconstancy.norm_cis _), rfl⟩
  have := ArcNonconstancy.mapsTo_frontier hg hc
  rw [hgf, frontier_compl] at this
  exact hKcl.frontier_subset this

private theorem pt_value {s : Sph} (h : s ≠ pole) : pt (value s) = s := by
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  rfl

/-! ### The facts about the wall -/

private theorem sector_avoid {K : ℝ} {p : Seed} (hK : 8 ≤ K) (hp : p.sector K) :
    avoid p.q ≤ p.ρ := by
  have hK0 : 0 < K := by linarith
  have hq : p.q = 16 / K := by rw [hp.2.1]; rfl
  have hq0 : 0 < p.q := hp.2.2.1.1
  have hq2 : p.q ≤ 2 := by rw [hq, div_le_iff₀ hK0]; linarith
  obtain ⟨s, hs0, hps⟩ : ∃ s : ℝ, 0 < s ∧ p.q = s^2 :=
    ⟨Real.sqrt p.q, Real.sqrt_pos.2 hq0, (Real.sq_sqrt hq0.le).symm⟩
  have hlam : lam p.q = π / s := by
    unfold lam InteractingSLE.sleLambda
    rw [hps, Real.sqrt_sq hs0.le]
  have hper : period p.q = (4 - p.q) * lam p.q := by
    rw [hlam]
    unfold period chi QuantumZipper.chiC
    rw [hps, Real.sqrt_sq hs0.le]
    field_simp
    ring
  have hlam0 : 0 < lam p.q := by rw [hlam]; exact div_pos Real.pi_pos hs0
  have h := hp.2.2.2
  rw [hper] at h
  unfold Seed.r at h
  have h' : (4 - p.q) / 2 ≤ p.ρ + 2 := by
    refine le_of_mul_le_mul_right ?_ hlam0
    linarith
  unfold avoid
  linarith

private theorem ae_wall_nice {p : Seed} (hp : p.good) (hq : p.q < 4) (hav : avoid p.q ≤ p.ρ)
    (φ : ℝ) :
    ∀ᵐ h ∂wpField p.r,
      let e := planeVersion p (reduceField p.r (shift h.rep (φ*p.σ)))
      N28_4.Nice e ∧ ∀ i : ℤ, N34_3.NiceRay ((e.addIndex i).sequence) := by
  have h0 : ∀ᵐ y ∂wpField p.r, N28_4.Nice (planeVersion p y) ∧
      ∀ i : ℤ, N34_3.NiceRay (((planeVersion p y).addIndex i).sequence) := by
    obtain ⟨G, Λ, -, -, hGn, hGae⟩ := N34_3.exists_reader_all hp hq hav
    have hF := N40_2Rep.planeVersion_spec hp hq
    have h1 : ∀ᵐ x ∂entrance p, N28_4.Nice x.1 ∧ ∀ i : ℤ, (x.1.addIndex i).sequence ∈ G := by
      refine (N28_4.ae_entrance_nice hp hq).and ?_
      rw [← N24_5.Closed.map_fst_entrance hp] at hGae
      exact ae_of_ae_map measurable_fst.aemeasurable hGae
    rw [N29_2Closed.entrance_eq_map hp hF] at h1
    have h2 := ae_of_ae_map (hF.1.prodMk measurable_id).aemeasurable h1
    filter_upwards [h2] with y hy
    exact ⟨hy.1, fun i => (hGn _ (hy.2 i)).1⟩
  have hr := N21_2.seed_r_pos hp
  rw [← N29_1.wpField_map_raise hp (φ*p.σ)] at h0
  filter_upwards [ae_of_ae_map (N29_1.measurable_modField_raise hr (φ*p.σ)).aemeasurable h0]
    with h hh
  exact hh

/-! ### Late sub-arcs -/

theorem late_subarcs_ray (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (h29 : type_of% @IGBlueprint.n29_12) :
    ∃ I : ℕ → (ℚ → Option Curve) → ℚ × ℚ × ℚ × ℚ, (∀ k, Measurable (I k)) ∧
      ∀ φ : ℝ, ∀ᵐ x ∂wpField p.r, ∀ n : ℤ,
        (∃ T : ℝ, ∃ σ : ℝ → ℝ, MonotoneOn σ (Ici T) ∧ Tendsto σ atTop atTop ∧
          ∀ t ≥ T, σ t ∈ (sheets p (π/2) (originRay p φ x.rep).sequence n).I ∧
            (regularArms p x.rep u).1.u t
              = (sheets p (π/2) (originRay p φ x.rep).sequence n).pos (σ t)) → ∀ᶠ k in atTop,
          let a := (regularArms p x.rep u).1
          let m := (regularPair p x.rep u).1.1
          let S := sheets p (π/2) (originRay p φ x.rep).sequence n
          (I k m).1 < (I k m).2.1 ∧
          ∃ c d : Curve, a.sample (I k m).1 = some c ∧ a.sample (I k m).2.1 = some d ∧
          ∃ σ₁ σ₂ : ℝ, (k : ℝ) ≤ σ₁ ∧ σ₁ < σ₂ ∧ Icc σ₁ σ₂ ⊆ S.I ∧
            d.after c = subArc S σ₁ σ₂ ∧
            Admissible (d.after c) (I k m).2.2.1 (I k m).2.2.2 ∧
            Clear S (d.after c) (I k m).2.2.1 (I k m).2.2.2 σ₁ σ₂ := by
  refine ⟨dat, measurable_dat, fun φ => ?_⟩
  have hq : p.q < 4 := N40_2Rep.sector_q_lt hp
  filter_upwards [ae_wall_nice hp.2.2.1 hq (sector_avoid hK hp) φ, ae_arms_simple K p hK hp u]
    with x hW hA
  intro n hrun
  set a := (regularArms p x.rep u).1 with haDef
  obtain ⟨ha, -, hinj⟩ := hA.1
  set e0 := planeVersion p (reduceField p.r (shift x.rep (φ*p.σ))) with he0
  obtain ⟨hLP, hNR⟩ := hW
  set j0 : ℤ := Classical.epsilon fun j => (e0.addIndex j).aligned p (shift x.rep (φ*p.σ)) with hj0
  set P : ℝ → ℂ := Ray.logPath ⊤ (e0.addIndex (j0 + n)).sequence with hP
  obtain ⟨hPc, hbot, htop, hexp, -⟩ := hNR (j0 + n)
  have hPinj : Function.Injective P := fun s t h => hexp (by simp only [← hP, h])
  set S := sheets p (π/2) (originRay p φ x.rep).sequence n with hS
  have hTip := hLP.2.2.2.1
  have hPt : ∀ t, P t = deck (j0 + n) (e0.tipLog t) := fun t =>
    N29_1.logPath_sequence hTip.toTipProps (j0 + n) t
  have hSP : S.pos = P := by
    have h1 : S.pos = deck (j0 + n) ∘ e0.tipLog :=
      N29_1.logLine_pos hTip.toTipProps j0 n ⊤ rfl p (π/2)
    rw [h1]
    exact funext fun t => (hPt t).symm
  have hSI : S.I = univ := N29_1.logLine_I hTip.toTipProps j0 n p (π/2)
  -- the arm on the sheet
  obtain ⟨T0, σ, hσm, hσt, hσ⟩ := hrun
  set T := max T0 0 with hTd
  have hT0 : 0 ≤ T := le_max_right _ _
  have hσ' : ∀ t ≥ T, a.u t = P (σ t) := fun t ht => by
    have := (hσ t ((le_max_left _ _).trans ht)).2
    rw [← hSP]
    exact this
  have htoInf : a.toInfinity := by
    refine (htop.comp hσt).congr' ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    show (P (σ t)).re = (a.u t).re
    rw [hσ' t ht]
  have hi := hinj htoInf
  obtain ⟨-, hstrict, hsur⟩ := time_change hPc hPinj hbot htop ha hi hT0
    (hσm.mono (Ici_subset_Ici.2 (le_max_left _ _))) hσt hσ'
  -- Koebe: the real part of the sheet line is at most its parameter plus log four
  have hKoebe : ∀ t, (P t).re ≤ Real.log 4 + t := fun t => by
    have h1 : Complex.exp (e0.tipLog t) = e0.η t := N29_1.exp_tipLog (hTip.tip t) (hTip.ne t)
    have h2 : ‖e0.η t‖ ≤ 4 * Real.exp t := N73_1Fin.early_norm_le (s := t) hLP.1 le_rfl
    have h3 : Real.exp (e0.tipLog t).re ≤ Real.exp (Real.log 4 + t) := by
      rw [← Complex.norm_exp, h1, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 4)]
      exact h2
    have h4 := Real.exp_le_exp.1 h3
    have h5 : (P t).re = (e0.tipLog t).re := by rw [hPt]; simp [deck, fullTurn]
    rw [h5]
    exact h4
  have hlog4 : Real.log 4 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith
  have hcre : Continuous fun t => (a.u t).re := Complex.continuous_re.comp ha
  obtain ⟨Ma, hMa⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).bddAbove_image hcre.continuousOn
  set M := max (Real.log 4 + σ T) Ma with hM
  obtain ⟨R1, hR1⟩ := eventually_atTop.1
    (((show Tendsto (fun t => (a.u t).re) atTop atTop from htoInf)).eventually_gt_atTop (M + 2))
  set R2 := max R1 (T + 1) with hR2
  obtain ⟨Mr, hMr⟩ := (isCompact_Icc (a := (0:ℝ)) (b := R2)).bddAbove_image hcre.continuousOn
  obtain ⟨k0, hk0⟩ := exists_nat_ge Mr
  filter_upwards [eventually_ge_atTop k0] with k hk
  have hkM : Mr ≤ (k : ℝ) := hk0.trans (by exact_mod_cast hk)
  intro a' m S'
  have hm : m = a.sample := rfl
  show (dat k m).1 < (dat k m).2.1 ∧
    ∃ c d : Curve, a.sample (dat k m).1 = some c ∧ a.sample (dat k m).2.1 = some d ∧
    ∃ σ₁ σ₂ : ℝ, (k : ℝ) ≤ σ₁ ∧ σ₁ < σ₂ ∧ Icc σ₁ σ₂ ⊆ S.I ∧
      d.after c = subArc S σ₁ σ₂ ∧
      Admissible (d.after c) (dat k m).2.2.1 (dat k m).2.2.2 ∧
      Clear S (d.after c) (dat k m).2.2.1 (dat k m).2.2.2 σ₁ σ₂
  have hmono := arm_size_strictMono a ha hi
  have hlive : ∀ q : ℚ, m q ≠ none → ∃ t : ℝ, 0 ≤ t ∧ a.size t = q ∧ cv q m = a.liftedPart t := by
    intro q hq'
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hq'
    obtain ⟨t, ht, hs, rfl⟩ := arm_time a ha hi (hm ▸ hc)
    exact ⟨t, ht, hs, by simp [cv, hc]⟩
  have hsome : ∀ (q : ℚ) (t : ℝ), 0 ≤ t → a.size t = q → m q = some (a.liftedPart t) :=
    fun q t ht h => hm ▸ arm_sample a ha hi ht h
  have hval : ∀ (q : ℚ) (t : ℝ), 0 ≤ t → a.size t = q → value (cv q m).finish = a.u t := by
    intro q t ht h
    have : cv q m = a.liftedPart t := by simp [cv, hsome q t ht h]
    rw [this, arm_finish a ha]
    rfl
  -- the first time
  have hex1 : ∃ j, late k m j := by
    obtain ⟨R, hR⟩ := eventually_atTop.1
      (((show Tendsto (fun t => (a.u t).re) atTop atTop from htoInf)).eventually_gt_atTop
        ((k:ℝ) + 2))
    obtain ⟨q, τ, hτ, hsz⟩ := arm_rat a ha hi (le_max_right R 0)
      (show max R 0 < max R 0 + 1 by linarith)
    have hτ0 : 0 ≤ τ := (le_max_right R 0).trans hτ.1.le
    obtain ⟨j, hj⟩ := rn_surj q
    refine ⟨j, ?_, ?_⟩
    · rw [hj, hsome q τ hτ0 hsz]; exact Option.some_ne_none _
    · rw [hj, hval q τ hτ0 hsz]
      exact hR τ ((le_max_left R 0).trans hτ.1.le)
  have hlate := firstIdx_spec hex1
  obtain ⟨tu, htu0, htus, -⟩ := hlive (uq k m) hlate.1
  have hreu : (k : ℝ) + 2 < (a.u tu).re := by
    have := hlate.2
    rwa [show rn (firstIdx (late k) m) = uq k m from rfl, hval (uq k m) tu htu0 htus] at this
  have htuR : R2 < tu := by
    by_contra h
    have := hMr ⟨tu, ⟨htu0, not_lt.1 h⟩, rfl⟩
    have : (a.u tu).re ≤ Mr := this
    linarith
  have htuT : T < tu := by
    have : T + 1 ≤ R2 := le_max_right _ _
    linarith
  -- the second time
  have hex2 : ∃ j, next k m j := by
    obtain ⟨q, τ, hτ, hsz⟩ := arm_rat a ha hi htu0 (show tu < tu + 1 by linarith)
    have hτ0 : 0 ≤ τ := htu0.trans hτ.1.le
    obtain ⟨j, hj⟩ := rn_surj q
    refine ⟨j, ?_, ?_⟩
    · have h1 := hmono htu0 hτ0 hτ.1
      rw [htus, hsz] at h1
      rw [hj]; exact_mod_cast h1
    · rw [hj, hsome q τ hτ0 hsz]; exact Option.some_ne_none _
  have hnext := firstIdx_spec hex2
  have huv : uq k m < vq k m := hnext.1
  obtain ⟨tv, htv0, htvs, -⟩ := hlive (vq k m) hnext.2
  have htuv : tu < tv := by
    refine (hmono.lt_iff_lt htu0 htv0).1 ?_
    rw [htus, htvs]; exact_mod_cast huv
  set c := a.liftedPart tu with hc
  set d := a.liftedPart tv with hd
  have hsc : a.sample (uq k m) = some c := arm_sample a ha hi htu0 htus
  have hsd : a.sample (vq k m) = some d := arm_sample a ha hi htv0 htvs
  set σ₁ := σ tu with hσ1
  set σ₂ := σ tv with hσ2
  have h12 : σ₁ < σ₂ := hstrict htuT.le (htuT.le.trans htuv.le) htuv
  have hSc : Continuous S.pos := hSP ▸ hPc
  have hpart : d.part ((uq k m : ℝ) / (vq k m : ℝ)) 1 = subArc S σ₁ σ₂ := by
    have := part_eq_subArc a ha hi S hSc hT0 hstrict hsur
      (fun t ht => by rw [hSP]; exact hσ' t ht) htuT.le htuv
    rwa [htus, htvs] at this
  have hafter : d.after c = d.part ((uq k m : ℝ) / (vq k m : ℝ)) 1 :=
    after_sample a ha huv hsc hsd
  have harc : arc k m = d.after c := by
    have : cv (vq k m) m = d := by
      have hsd' : m (vq k m) = some d := hsd
      unfold cv
      rw [hsd']
      rfl
    rw [hafter, arc, this]
  have hsub : d.after c = subArc S σ₁ σ₂ := hafter.trans hpart
  have hk1 : (k : ℝ) ≤ σ₁ := by
    have h1 : (a.u tu).re = (P σ₁).re := by rw [hσ' tu htuT.le]
    have h2 := hKoebe σ₁
    linarith
  refine ⟨huv, c, d, hsc, hsd, σ₁, σ₂, hk1, h12, by rw [hSI]; exact subset_univ _, hsub, ?_⟩
  -- the arc
  have hAc : Continuous fun s : unitInterval => pt (P (σ₁ + (s:ℝ) * (σ₂ - σ₁))) :=
    OnePoint.continuous_coe.comp (hPc.comp (continuous_const.add
      (continuous_subtype_val.mul continuous_const)))
  set w : RawCurve := ⟨fun s => pt (P (σ₁ + (s:ℝ) * (σ₂ - σ₁))), hAc⟩ with hw
  have hwinj : Function.Injective w := by
    intro s t h
    have h1 := hPinj (OnePoint.coe_injective h)
    exact Subtype.ext (mul_right_cancel₀ (sub_pos.2 h12).ne' (by linarith))
  have hcw : arc k m = Curve.ofRaw w := by
    rw [harc, hsub]
    unfold subArc
    rw [hSP]
    exact N17_2Chart.ofFun_eq (p := w) fun _ => rfl
  have hsimple : (arc k m).Simple := by rw [hcw]; exact N46_2Fin.ofRaw_simple hwinj
  have htr : (arc k m).trace = range w := by rw [hcw]; exact N15_3G1Cut.trace_ofRaw w
  have hpole : pole ∉ (arc k m).trace := by
    rw [htr]
    rintro ⟨s, hs⟩
    exact OnePoint.coe_ne_infty _ hs
  have hgood : Good k m := ⟨hsimple, hpole⟩
  have hst : (arc k m).start = pt (a.u tu) := by
    rw [hcw, N4_3Rep.start_ofRaw]
    show pt (P (σ₁ + ((0 : unitInterval) : ℝ) * (σ₂ - σ₁))) = _
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_mul, add_zero, hσ' tu htuT.le]
  have hfi : (arc k m).finish = pt (a.u tv) := by
    rw [hcw, N4_3Rep.finish_ofRaw]
    show pt (P (σ₁ + ((1 : unitInterval) : ℝ) * (σ₂ - σ₁))) = _
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, one_mul, add_sub_cancel,
      hσ' tv (htuT.le.trans htuv.le)]
  -- the mark
  have hex3 : ∃ j, inner k m j := by
    by_contra hno
    have h3 : ∀ j < 3, ev k ((mk j : ℝ) : ℂ) m = (arc k m).start ∨
        ev k ((mk j : ℝ) : ℂ) m = (arc k m).finish := fun j hj => by
      by_contra h
      rw [not_or] at h
      exact hno ⟨j, hj, h.1, h.2⟩
    have hd' : ∀ i j : ℕ, 0 < (mk i : ℝ) → (mk i : ℝ) < mk j →
        ev k ((mk i : ℝ) : ℂ) m ≠ ev k ((mk j : ℝ) : ℂ) m := fun i j h1 h2 => by
      rw [ev_good hgood, ev_good hgood]
      exact slit_injOn_reals hsimple hpole h1 h2
    have e0' : (mk 0 : ℝ) = 5/4 := by norm_num [mk]
    have e1 : (mk 1 : ℝ) = 3/2 := by norm_num [mk]
    have e2 : (mk 2 : ℝ) = 7/4 := by norm_num [mk]
    have h01 := hd' 0 1 (by rw [e0']; norm_num) (by rw [e0', e1]; norm_num)
    have h02 := hd' 0 2 (by rw [e0']; norm_num) (by rw [e0', e2]; norm_num)
    have h12' := hd' 1 2 (by rw [e1]; norm_num) (by rw [e1, e2]; norm_num)
    rcases h3 0 (by norm_num) with x0 | x0 <;> rcases h3 1 (by norm_num) with x1 | x1 <;>
      rcases h3 2 (by norm_num) with x2 | x2
    all_goals first
      | exact h01 (x0.trans x1.symm)
      | exact h02 (x0.trans x2.symm)
      | exact h12' (x1.trans x2.symm)
  have hinner := firstIdx_spec hex3
  set y : ℚ := yq k m with hy
  have hy54 : (5:ℝ)/4 ≤ y := by
    have : (5:ℚ)/4 ≤ y := by
      rw [hy]; unfold yq mk; split_ifs <;> norm_num
    have h := (Rat.cast_le (K := ℝ)).2 this
    push_cast at h
    exact h
  set f := (arc k m).slitChart with hf
  have hfy : ev k ((y : ℝ) : ℂ) m = f (pt ((y : ℝ) : ℂ)) := ev_good hgood _
  have htrP : (arc k m).trace = (fun t => pt (P t)) '' Icc σ₁ σ₂ := by
    rw [htr]
    apply Subset.antisymm
    · rintro _ ⟨s, rfl⟩
      refine ⟨σ₁ + (s:ℝ) * (σ₂ - σ₁), ⟨?_, ?_⟩, rfl⟩
      · have := mul_nonneg s.2.1 (sub_pos.2 h12).le
        linarith
      · have := mul_le_mul_of_nonneg_right s.2.2 (sub_pos.2 h12).le
        linarith
    · rintro _ ⟨t, ht, rfl⟩
      have h0 : (0:ℝ) < σ₂ - σ₁ := sub_pos.2 h12
      refine ⟨⟨(t - σ₁) / (σ₂ - σ₁), div_nonneg (by linarith [ht.1]) h0.le,
        (div_le_one h0).2 (by linarith [ht.2])⟩, ?_⟩
      show pt (P (σ₁ + (t - σ₁) / (σ₂ - σ₁) * (σ₂ - σ₁))) = pt (P t)
      rw [div_mul_cancel₀ _ h0.ne', add_sub_cancel]
  obtain ⟨τs, hτs, hτv⟩ : ∃ τ ∈ Ioo tu tv, f (pt ((y : ℝ) : ℂ)) = pt (a.u τ) := by
    have h1 : f (pt ((y : ℝ) : ℂ)) ∈ (arc k m).trace := slit_real_mem hsimple hpole _
    rw [htrP] at h1
    obtain ⟨v, hv, hv'⟩ := h1
    have hTu : σ T ≤ σ₁ := hstrict.monotoneOn (show T ≤ T from le_rfl) htuT.le htuT.le
    obtain ⟨τ, hτ, rfl⟩ := hsur v (hTu.trans hv.1)
    have h2 : f (pt ((y : ℝ) : ℂ)) = pt (a.u τ) := by rw [← hv', hσ' τ hτ]
    have h3 : tu ≤ τ := (hstrict.le_iff_le htuT.le hτ).1 hv.1
    have h4 : τ ≤ tv := (hstrict.le_iff_le hτ (htuT.le.trans htuv.le)).1 hv.2
    refine ⟨τ, ⟨lt_of_le_of_ne h3 fun h => ?_, lt_of_le_of_ne h4 fun h => ?_⟩, h2⟩
    · refine hinner.2.1 ?_
      show ev k ((y : ℝ) : ℂ) m = _
      rw [hfy, h2, hst, h]
    · refine hinner.2.2 ?_
      show ev k ((y : ℝ) : ℂ) m = _
      rw [hfy, h2, hfi, h]
  have hmid : mid k m = a.u τs := by
    unfold mid
    rw [← hy, hfy, hτv]
    rfl
  -- the arm keeps away from the value at the mark
  have hτsR : R1 ≤ τs := by
    have : R1 ≤ R2 := le_max_left _ _
    linarith [hτs.1]
  have hreP : M + 2 < (a.u τs).re := hR1 τs hτsR
  have hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → ∀ i : ℤ, (i ≠ 0 ∨ t ≤ tu ∨ tv ≤ t) →
      δ ≤ ‖a.u τs - a.u t - (i : ℂ) * (2 * π * Complex.I)‖ := by
    obtain ⟨R, hR⟩ := eventually_atTop.1
      (((show Tendsto (fun t => (a.u t).re) atTop atTop from htoInf)).eventually_gt_atTop
        ((a.u τs).re + 1))
    obtain ⟨Mi, hMi⟩ := (isCompact_Icc (a := (0:ℝ)) (b := R)).bddAbove_image
      (show Continuous fun t => |(a.u t).im| from
        (Complex.continuous_im.comp ha).abs).continuousOn
    obtain ⟨N, hN⟩ := exists_nat_ge (|(a.u τs).im| + Mi + 1)
    set g : ℤ × ℝ → ℝ := fun z =>
      ‖a.u τs - a.u z.2 - (z.1 : ℂ) * (2 * π * Complex.I)‖ with hg
    set Kc : Set (ℤ × ℝ) := ((Icc (-(N:ℤ)) N) ×ˢ Icc 0 R) ∩
      {z | z.1 ≠ 0 ∨ z.2 ≤ tu ∨ tv ≤ z.2} with hKc
    have hKcpt : IsCompact Kc := by
      refine (((finite_Icc _ _).isCompact).prod isCompact_Icc).inter_right ?_
      have h1 : IsClosed {z : ℤ × ℝ | z.1 ≠ 0} :=
        (isClosed_discrete ({0}ᶜ : Set ℤ)).preimage continuous_fst
      exact h1.union ((isClosed_le continuous_snd continuous_const).union
        (isClosed_le continuous_const continuous_snd))
    have hgc : Continuous g :=
      ((continuous_const.sub (ha.comp continuous_snd)).sub
        (((continuous_of_discreteTopology (f := fun i : ℤ => (i : ℂ))).comp continuous_fst).mul
          continuous_const)).norm
    have hpos : ∀ z ∈ Kc, 0 < g z := by
      rintro ⟨i, t⟩ ⟨⟨-, ht⟩, hc'⟩
      refine norm_pos_iff.2 fun h0 => ?_
      have h1 : a.u τs = a.u t + (i : ℂ) * (2 * π * Complex.I) := by
        rw [sub_sub, sub_eq_zero] at h0
        exact h0
      by_cases hi0 : i = 0
      · subst hi0
        rw [Int.cast_zero, zero_mul, add_zero] at h1
        have h2 := hi (htu0.trans hτs.1.le) ht.1 h1
        rcases hc' with hc' | hc' | hc'
        · exact hc' rfl
        · change t ≤ tu at hc'
          linarith [hτs.1]
        · change tv ≤ t at hc'
          linarith [hτs.2]
      · have hτsT : T ≤ τs := htuT.le.trans hτs.1.le
        rcases le_or_gt T t with htT | htT
        · have h2 : Complex.exp (P (σ τs)) = Complex.exp (P (σ t)) := by
            rw [← hσ' τs hτsT, ← hσ' t htT, h1]
            exact Complex.exp_eq_exp_iff_exists_int.2 ⟨i, rfl⟩
          have h3 : σ τs = σ t := hexp h2
          have h4 : τs = t := hstrict.injOn hτsT htT h3
          rw [← h4] at h1
          have h5 : (i : ℂ) * (2 * π * Complex.I) = 0 := by
            have := congrArg (fun z => z - a.u τs) h1
            simpa using this.symm
          exact (mul_ne_zero (Int.cast_ne_zero.2 hi0) Complex.two_pi_I_ne_zero) h5
        · have h2 : (a.u τs).re = (a.u t).re := by
            rw [h1]; simp
          have h3 : (a.u t).re ≤ Ma := hMa ⟨t, ⟨ht.1, htT.le⟩, rfl⟩
          have h4 : Ma ≤ M := le_max_right _ _
          linarith
    obtain ⟨δ, hδ, hδg⟩ := hKcpt.exists_forall_le' hgc.continuousOn hpos
    refine ⟨min δ 1, lt_min hδ one_pos, fun t ht i hc' => ?_⟩
    rcases le_or_gt t R with htR | htR
    swap
    · have h1 := hR t htR.le
      have h2 := Complex.abs_re_le_norm (a.u τs - a.u t - (i : ℂ) * (2 * π * Complex.I))
      have h3 : (a.u τs - a.u t - (i : ℂ) * (2 * π * Complex.I)).re
          = (a.u τs).re - (a.u t).re := by simp
      rw [h3, abs_of_neg (by linarith)] at h2
      exact (min_le_right _ _).trans (by linarith)
    by_cases hiN : i ∈ Icc (-(N:ℤ)) N
    · exact (min_le_left _ _).trans (hδg (i, t) ⟨⟨hiN, ht, htR⟩, hc'⟩)
    · refine (min_le_right _ _).trans ?_
      have h1 : (N:ℝ) + 1 ≤ |(i:ℝ)| := by
        have : (N:ℤ) + 1 ≤ |i| := by
          rw [mem_Icc, ← abs_le, not_le] at hiN
          omega
        exact_mod_cast this
      have h2 := Complex.abs_im_le_norm (a.u τs - a.u t - (i : ℂ) * (2 * π * Complex.I))
      have h3 : (a.u τs - a.u t - (i : ℂ) * (2 * π * Complex.I)).im
          = (a.u τs).im - (a.u t).im - (i:ℝ) * (2 * π) := by simp
      rw [h3] at h2
      have h4 : |(a.u t).im| ≤ Mi := hMi ⟨t, ⟨ht, htR⟩, rfl⟩
      have h5 : |(i:ℝ) * (2 * π)| = |(i:ℝ)| * (2 * π) := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]
      have h6 : |(i:ℝ)| * 1 ≤ |(i:ℝ)| * (2 * π) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) (abs_nonneg _)
      have h7 := abs_sub_abs_le_abs_sub ((i:ℝ) * (2 * π)) ((a.u τs).im - (a.u t).im)
      rw [abs_sub_comm ((i:ℝ) * (2 * π))] at h7
      have h8 := abs_sub (a.u τs).im (a.u t).im
      linarith
  have hsize0 : ∀ t : ℝ, 0 ≤ t → a.size t ≤ a.size tu → t ≤ tu :=
    fun t ht h => (hmono.le_iff_le ht htu0).1 h
  have hex4 : ∃ j, both k m j := by
    obtain ⟨δ, hδ, hδs⟩ := hsep
    obtain ⟨l, hl⟩ := exists_nat_one_div_lt hδ
    have hlδ : (rho l : ℝ) ≤ δ := by
      have h1 : (rho l : ℝ) ≤ 1 / ((l:ℝ) + 1) := by
        unfold rho; push_cast
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hSep : Sep k l m := by
      intro q i hq' hcond
      obtain ⟨t, ht, hts, -⟩ := hlive q hq'
      rw [hmid, hval q t ht hts]
      refine hlδ.trans (hδs t ht i ?_)
      rcases hcond with h | h | h
      · exact Or.inl h
      · refine Or.inr (Or.inl ((hmono.le_iff_le ht htu0).1 ?_))
        rw [hts, htus]; exact_mod_cast h
      · refine Or.inr (Or.inr ((hmono.le_iff_le htv0 ht).1 ?_))
        rw [hts, htvs]; exact_mod_cast h
    have hext : Extended f half (arc k m).traceᶜ := (N46_2Fin.slit_spec hsimple hpole).1
    have hfc := hext.2
    set h : ℂ → Sph := fun z => f (pt (z + ((y:ℝ) : ℂ))) with hh
    have hhc : ContinuousOn h {z | 0 ≤ z.im} := by
      refine hfc.comp (OnePoint.continuous_coe.comp
        (continuous_id.add continuous_const)).continuousOn fun z hz => ?_
      exact N46_2Fin.pt_mem_closure (by simpa using hz)
    have h0 : h 0 = pt (a.u τs) := by simp only [hh, zero_add]; exact hτv
    have hopen : IsOpen (pt '' Metric.ball (a.u τs) ((rho l : ℝ)/4)) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
    have hev : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] 0, h z ∈ pt '' Metric.ball (a.u τs) ((rho l : ℝ)/4) := by
      refine (hhc 0 (by simp)).eventually (hopen.mem_nhds ?_)
      rw [h0]
      exact mem_image_of_mem _ (Metric.mem_ball_self (by have := rho_pos l; linarith))
    obtain ⟨ε, hε, hεb⟩ := Metric.mem_nhdsWithin_iff.1 hev
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    have hjε : (rho j : ℝ) < ε := by
      have h1 : (rho j : ℝ) ≤ 1 / ((j:ℝ) + 1) := by
        unfold rho; push_cast
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    refine ⟨Nat.pair j l, ?_⟩
    unfold both
    rw [Nat.unpair_pair]
    refine ⟨hSep, fun n' hn' => ?_⟩
    have h1 : h (dn n') ∈ pt '' Metric.ball (a.u τs) ((rho l : ℝ)/4) := by
      refine hεb ⟨?_, le_of_lt (show 0 < (dn n').im from hn'.1)⟩
      have h2 := hn'.2
      rw [Metric.mem_ball] at h2 ⊢
      exact h2.trans hjε
    obtain ⟨v, hv, hv'⟩ := h1
    have h3 : ev k (dn n' + ((y:ℝ):ℂ)) m = pt v := by rw [ev_good hgood]; exact hv'.symm
    rw [← hy, h3, hmid]
    refine ⟨OnePoint.coe_ne_infty _, ?_⟩
    rw [show value (pt v) = v from rfl, ← dist_eq_norm]
    exact (Metric.mem_ball.1 hv).le
  have hboth := firstIdx_spec hex4
  set j := (firstIdx (both k) m).unpair.1 with hj
  set l := (firstIdx (both k) m).unpair.2 with hl
  have hSep : Sep k l m := hboth.1
  have hClose : Close k j l m := hboth.2
  have hr : rq k m = rho j := rfl
  show Admissible (d.after c) y (rq k m) ∧ Clear S (d.after c) y (rq k m) σ₁ σ₂
  rw [← harc, hr]
  set r : ℝ := ((rho j : ℚ) : ℝ) with hrd
  have hr0 : 0 < r := rho_pos j
  have hr12 : r ≤ 1/2 := rho_le j
  have hclos : closure (halfDisk r) ⊆ {z | 0 ≤ z.im ∧ ‖z‖ ≤ r} := by
    refine closure_minimal (fun z hz => ⟨le_of_lt hz.1, ?_⟩)
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le continuous_norm continuous_const))
    have := hz.2
    rw [Metric.mem_ball, dist_zero_right] at this
    exact this.le
  have hreg : ∀ z ∈ closure (halfDisk r), z + ((y:ℝ):ℂ) ∈
      {z : ℂ | 0 ≤ z.im ∧ (z.im = 0 → 0 < z.re)} := by
    intro z hz
    have h1 := hclos hz
    refine ⟨by simpa using h1.1, fun _ => ?_⟩
    have h2 := Complex.abs_re_le_norm z
    have h3 : -r ≤ z.re := by
      have := neg_le_of_abs_le (h2.trans h1.2)
      exact this
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hfc := ((N46_2Fin.slit_spec hsimple hpole).1 : Extended f half (arc k m).traceᶜ).2
  set h : ℂ → Sph := fun z => f (pt (z + ((y:ℝ) : ℂ))) with hh
  have hnear : ∀ z ∈ closure (halfDisk r),
      h z ∈ pt '' Metric.closedBall (a.u τs) ((rho l : ℝ)/4) := by
    have hhc : ContinuousOn h (closure (halfDisk r)) := by
      refine hfc.comp (OnePoint.continuous_coe.comp
        (continuous_id.add continuous_const)).continuousOn fun z hz => ?_
      exact N46_2Fin.pt_mem_closure (by simpa using (hclos hz).1)
    have hopen : IsOpen (halfDisk r) := BankTest.isOpen_H.inter Metric.isOpen_ball
    set s : Set ℂ := halfDisk r ∩ range dn with hs
    have h1 : closure s = closure (halfDisk r) := by
      refine Subset.antisymm (closure_mono inter_subset_left) (closure_minimal ?_ isClosed_closure)
      exact (TopologicalSpace.denseRange_denseSeq ℂ).open_subset_closure_inter hopen
    have h2 : h '' s ⊆ pt '' Metric.closedBall (a.u τs) ((rho l : ℝ)/4) := by
      rintro _ ⟨_, ⟨hz, n', rfl⟩, rfl⟩
      obtain ⟨h3, h4⟩ := hClose n' hz
      rw [← hy, ev_good hgood] at h3 h4
      refine ⟨value (h (dn n')), ?_, pt_value h3⟩
      rw [Metric.mem_closedBall, dist_eq_norm, ← hmid]
      exact h4
    have h5 : IsClosed (pt '' Metric.closedBall (a.u τs) ((rho l : ℝ)/4)) :=
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    intro z hz
    have h6 := (h1.symm ▸ hhc : ContinuousOn h (closure s)).image_closure
    exact closure_minimal h2 h5 (h6 ⟨z, h1.symm ▸ hz, rfl⟩)
  have hfz : ∀ z ∈ closure (halfDisk r), h z ≠ pole ∧ markChart (arc k m) y z = value (h z) ∧
      ‖markChart (arc k m) y z - a.u τs‖ ≤ (rho l : ℝ)/4 := by
    intro z hz
    obtain ⟨v, hv, hv'⟩ := hnear z hz
    have h1 : markChart (arc k m) y z = value (h z) := rfl
    refine ⟨by rw [← hv']; exact OnePoint.coe_ne_infty _, h1, ?_⟩
    rw [h1, ← hv', ← dist_eq_norm]
    exact Metric.mem_closedBall.1 hv
  have hl4 : (rho l : ℝ)/4 ≤ 1/8 := by linarith [rho_le l]
  refine ⟨⟨hsimple, hpole, ?_, ?_, fun z hz => (hfz z hz).1, ?_⟩, ?_⟩
  · show (0:ℚ) < rho j
    exact Rat.cast_pos.1 (rho_pos j)
  · have h1 : (rho j : ℝ) < |(y:ℝ)| := by
      rw [abs_of_pos (by linarith)]
      linarith
    exact_mod_cast h1
  · intro z hz z' hz' he'
    obtain ⟨i, hi'⟩ := Complex.exp_eq_exp_iff_exists_int.1 he'
    have h1 := (hfz z hz).2.2
    have h2 := (hfz z' hz').2.2
    have h3 : ‖(i : ℂ) * (2 * π * Complex.I)‖ ≤ 1/4 := by
      have : (i : ℂ) * (2 * π * Complex.I)
          = (markChart (arc k m) y z - a.u τs) - (markChart (arc k m) y z' - a.u τs) := by
        rw [hi']; ring
      rw [this]
      exact (norm_sub_le _ _).trans (by linarith)
    have h4 : i = 0 := by
      by_contra hi0
      have h5 : (1:ℝ) ≤ |(i:ℝ)| := by exact_mod_cast Int.one_le_abs hi0
      have h6 : ‖(i : ℂ) * (2 * π * Complex.I)‖ = |(i:ℝ)| * (2 * π) := by
        simp [abs_of_pos Real.pi_pos]
      rw [h6] at h3
      nlinarith [Real.pi_gt_three]
    rw [h4, Int.cast_zero, zero_mul, add_zero] at hi'
    have h7 : h z = h z' := by
      rw [← pt_value (hfz z hz).1, ← pt_value (hfz z' hz').1, ← (hfz z hz).2.1,
        ← (hfz z' hz').2.1, hi']
    exact add_right_cancel (slit_injOn hsimple hpole (hreg z hz) (hreg z' hz') h7)
  · intro z hz t _ he'
    obtain ⟨i, hi'⟩ := Complex.exp_eq_exp_iff_exists_int.1 he'
    have h1 := (hfz z hz).2.2
    rw [hSP] at hi'
    have h1' : ‖a.u τs - markChart (arc k m) y z‖ ≤ (rho l : ℝ)/4 := by
      rw [norm_sub_rev]; exact h1
    have htT : σ T ≤ t := by
      by_contra hlt
      have h2 := hKoebe t
      have h3 : (markChart (arc k m) y z).re = (P t).re := by rw [hi']; simp
      have h4 := Complex.abs_re_le_norm (a.u τs - markChart (arc k m) y z)
      rw [Complex.sub_re, h3] at h4
      have h5 := (abs_le.1 (h4.trans (h1'.trans hl4))).2
      have h6 : Real.log 4 + σ T ≤ M := le_max_left _ _
      linarith [not_le.1 hlt]
    obtain ⟨τ, hτ, rfl⟩ := hsur t htT
    have hτ0 : 0 ≤ τ := hT0.trans hτ
    have hfa : markChart (arc k m) y z = a.u τ + (i : ℂ) * (2 * π * Complex.I) := by
      rw [hi', ← hσ' τ hτ]
    set G : Set ℝ := {t | (rho l : ℝ) ≤ ‖a.u τs - a.u t - (i : ℂ) * (2 * π * Complex.I)‖} with hG
    have hGc : IsClosed G :=
      isClosed_le continuous_const ((continuous_const.sub ha).sub continuous_const).norm
    have hsmall : τ ∉ G := by
      intro h2
      change (rho l : ℝ) ≤ _ at h2
      rw [sub_sub, ← hfa] at h2
      linarith [rho_pos l]
    have hcond : i = 0 ∧ tu < τ ∧ τ < tv := by
      by_contra hno
      refine hsmall ?_
      have hrat : ∀ (t : ℝ) (q : ℚ), 0 ≤ t → a.size t = q →
          (i ≠ 0 ∨ t ≤ tu ∨ tv ≤ t) → t ∈ G := by
        intro t q ht hts hc'
        have h2 := hSep q i (by rw [hsome q t ht hts]; exact Option.some_ne_none _) (by
          rcases hc' with h | h | h
          · exact Or.inl h
          · refine Or.inr (Or.inl ?_)
            have := hmono.monotoneOn ht htu0 h
            rw [hts, htus] at this
            exact_mod_cast this
          · refine Or.inr (Or.inr ?_)
            have := hmono.monotoneOn htv0 ht h
            rw [hts, htvs] at this
            exact_mod_cast this)
        rwa [hmid, hval q t ht hts] at h2
      have happ : ∀ b : ℝ, τ < b → (∀ t ∈ Ioo τ b, i ≠ 0 ∨ t ≤ tu ∨ tv ≤ t) → τ ∈ G := by
        intro b hb hc'
        have h2 : τ ∈ closure G := by
          refine Metric.mem_closure_iff.2 fun ε hε => ?_
          obtain ⟨q, t, ht, hts⟩ := arm_rat a ha hi hτ0 (lt_min hb (show τ < τ + ε by linarith))
          refine ⟨t, hrat t q (hτ0.trans ht.1.le) hts (hc' t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩), ?_⟩
          have h3 := ht.2.trans_le (min_le_right b (τ + ε))
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [ht.1])]
          linarith
        rwa [hGc.closure_eq] at h2
      by_cases hi0 : i ≠ 0
      · exact happ (τ + 1) (by linarith) fun _ _ => Or.inl hi0
      · have hi0' : i = 0 := not_not.1 hi0
        rcases lt_trichotomy τ tu with h | h | h
        · exact happ tu h fun t ht => Or.inr (Or.inl ht.2.le)
        · exact hrat τ (uq k m) hτ0 (h ▸ htus) (Or.inr (Or.inl h.le))
        · rcases lt_or_ge τ tv with h' | h'
          · exact absurd ⟨hi0', h, h'⟩ hno
          · exact happ (τ + 1) (by linarith) fun t ht => Or.inr (Or.inr (h'.trans ht.1.le))
    obtain ⟨hi0, h3, h4⟩ := hcond
    rw [hi0, Int.cast_zero, zero_mul, add_zero] at hfa
    have hmem : σ τ ∈ Icc σ₁ σ₂ :=
      ⟨(hstrict.monotoneOn htuT.le hτ h3.le), (hstrict.monotoneOn hτ (htuT.le.trans htuv.le) h4.le)⟩
    refine ⟨?_, hmem⟩
    by_contra him
    have hzim : 0 < z.im := lt_of_le_of_ne (hclos hz).1 (Ne.symm him)
    have hext : Extended f half (arc k m).traceᶜ := (N46_2Fin.slit_spec hsimple hpole).1
    obtain ⟨⟨-, -, hbij, -, -⟩, -⟩ := id hext
    have h5 : h z ∈ (arc k m).traceᶜ :=
      hbij.mapsTo ⟨z + ((y:ℝ):ℂ), show 0 < (z + ((y:ℝ):ℂ)).im by simpa using hzim, rfl⟩
    refine h5 ?_
    rw [htrP]
    refine ⟨σ τ, hmem, ?_⟩
    show pt (P (σ τ)) = h z
    rw [← pt_value (hfz z hz).1, ← (hfz z hz).2.1, hfa, hσ' τ hτ]

/-- The sheets of a ray from `0` are simple lines which join the two ends of the cylinder. -/
theorem ray_lines (p : Seed) (hp : p.good) (hq : p.q < 4) (hav : avoid p.q ≤ p.ρ) (φ : ℝ) :
    ∀ᵐ x ∂wpField p.r, ∀ n : ℤ,
      let S := sheets p (π/2) (originRay p φ x.rep).sequence n
      Continuous S.pos ∧ Function.Injective S.pos ∧
        Tendsto (fun t => (S.pos t).re) atBot atBot ∧
        Tendsto (fun t => (S.pos t).re) atTop atTop := by
  filter_upwards [ae_wall_nice hp hq hav φ] with x hW n
  intro S
  obtain ⟨hLP, hNR⟩ := hW
  set e0 := planeVersion p (reduceField p.r (shift x.rep (φ*p.σ))) with he0
  set j0 : ℤ := Classical.epsilon fun j => (e0.addIndex j).aligned p (shift x.rep (φ*p.σ)) with hj0
  have hTip := hLP.2.2.2.1
  have h1 : S.pos = deck (j0 + n) ∘ e0.tipLog :=
    N29_1.logLine_pos hTip.toTipProps j0 n ⊤ rfl p (π/2)
  have h2 : S.pos = Ray.logPath ⊤ (e0.addIndex (j0 + n)).sequence := by
    rw [h1]
    exact funext fun t => (N29_1.logPath_sequence hTip.toTipProps (j0 + n) t).symm
  rw [h2]
  obtain ⟨hc, hbot, htop, hexp, -⟩ := hNR (j0 + n)
  exact ⟨hc, fun s t h => hexp (by simp only [h]), hbot, htop⟩

theorem late_subarcs (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (h29 : type_of% @IGBlueprint.n29_12) :
    ∃ I : ℕ → (ℚ → Option Curve) → ℚ × ℚ × ℚ × ℚ, (∀ k, Measurable (I k)) ∧
      ∀ᵐ x ∂wpField p.r, ∀ n : ℤ,
        RunsOn p (sectorWalls p x.rep) (regularArms p x.rep u).1 n → ∀ᶠ k in atTop,
          let a := (regularArms p x.rep u).1
          let m := (regularPair p x.rep u).1.1
          let S := wallSheet p x.rep n
          (I k m).1 < (I k m).2.1 ∧
          ∃ c d : Curve, a.sample (I k m).1 = some c ∧ a.sample (I k m).2.1 = some d ∧
          ∃ σ₁ σ₂ : ℝ, (k : ℝ) ≤ σ₁ ∧ σ₁ < σ₂ ∧ Icc σ₁ σ₂ ⊆ S.I ∧
            d.after c = subArc S σ₁ σ₂ ∧
            Admissible (d.after c) (I k m).2.2.1 (I k m).2.2.2 ∧
            Clear S (d.after c) (I k m).2.2.1 (I k m).2.2.2 σ₁ σ₂ := by
  obtain ⟨I, hI, h⟩ := late_subarcs_ray K p hK hp u h29
  exact ⟨I, hI, h (π/2)⟩

end IGBlueprint.Lib.N46_1
