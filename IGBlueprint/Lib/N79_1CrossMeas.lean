import IGBlueprint.Lib.N79_1CrossSets
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N4_5B

/-! Universal measurability of the conditions on a pair of crossing lines (node 79.1): the lines, the common arcs and
the assembly. The data of the cut enter as Borel functions of a parameter; `I.crossing` is `Cross` with `rfl` lines. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Cross

open MeasureTheory Set Filter IGBlueprint
open scoped Topology Pointwise unitInterval

attribute [local instance] sph_borel

noncomputable section

/-- Equality of points of the sphere is a measurable relation. -/
theorem sph_measurableEq : MeasurableEq Sph := by
  refine ⟨?_⟩
  have e : diagonal Sph = (Prod.fst ⁻¹' {OnePoint.infty} ∩ Prod.snd ⁻¹' {OnePoint.infty}) ∪
      (((Prod.fst ⁻¹' {OnePoint.infty})ᶜ ∩ (Prod.snd ⁻¹' {OnePoint.infty})ᶜ) ∩
        {p : Sph × Sph | value p.1 = value p.2}) := by
    ext ⟨a, b⟩
    simp only [mem_diagonal_iff, mem_union, mem_inter_iff, mem_preimage, mem_singleton_iff,
      mem_compl_iff]
    constructor
    · rintro rfl
      by_cases h : a = OnePoint.infty
      · exact Or.inl ⟨h, h⟩
      · exact Or.inr ⟨⟨h, h⟩, rfl⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h⟩)
      · rw [h1, h2]
      · rw [← pt_value h1, ← pt_value h2]
        exact congrArg pt h
  rw [e]
  have h1 : MeasurableSet (Prod.fst ⁻¹' {OnePoint.infty} : Set (Sph × Sph)) :=
    measurable_fst (measurableSet_singleton _)
  have h2 : MeasurableSet (Prod.snd ⁻¹' {OnePoint.infty} : Set (Sph × Sph)) :=
    measurable_snd (measurableSet_singleton _)
  exact (h1.inter h2).union ((h1.compl.inter h2.compl).inter
    (measurableSet_eq_fun (measurable_value.comp measurable_fst)
      (measurable_value.comp measurable_snd)))

attribute [local instance] sph_measurableEq

/-! ### The extended line -/

def ext (B : Curve) (t : ℝ) : ℂ :=
  if t < 0 then value B.start + t else if t ≤ 1 then value (B.run t) else value B.finish + ((t - 1 : ℝ) : ℂ)

def line (m : ℝ) (B : Curve) : Passage := ⟨univ, ext B, 0, m⟩

def lineSet (B : Curve) (c : ℂ) : Set ℂ := range fun t => ext B t + c

/-- The discontinuous pieces all give this curve. -/
noncomputable def junk : Curve := Curve.ofRaw (Classical.epsilon fun _ : RawCurve => False)

theorem run_eq (B : Curve) : B.run = fun t => B.rep (projIcc 0 1 zero_le_one t) := by
  funext t
  by_cases h : t ∈ unitInterval
  · exact run_projIcc B t h
  · unfold Curve.run
    rw [dif_neg h]
    by_cases h0 : t < 0
    · rw [if_pos h0, projIcc_of_le_left _ h0.le]; rfl
    · have h1 : 1 ≤ t := by
        by_contra hc
        exact h ⟨not_lt.1 h0, (not_le.1 hc).le⟩
      rw [if_neg h0, projIcc_of_right_le _ h1]; rfl

theorem continuous_run (B : Curve) : Continuous B.run := by
  rw [run_eq]
  exact B.rep.continuous.comp continuous_projIcc

theorem trace_eq (B : Curve) : B.trace = B.run '' Icc 0 1 := rfl

theorem isCompact_trace (B : Curve) : IsCompact B.trace := by
  rw [trace_eq]
  exact isCompact_Icc.image (continuous_run B)

theorem range_ext (B : Curve) : range (ext B) =
    (fun t : ℝ => value B.start + (t : ℂ)) '' Iic 0 ∪ (value '' B.trace ∪
      (fun t : ℝ => value B.finish + (t : ℂ)) '' Ici 0) := by
  have h0 : ext B 0 = value B.start := by
    simp [ext, Curve.start]
  have h1 : ext B 1 = value B.finish := by
    simp [ext, Curve.finish]
  have hmid : ∀ t ∈ Icc (0:ℝ) 1, ext B t = value (B.run t) := fun t ht => by
    simp only [ext, if_neg (not_lt.2 ht.1), if_pos ht.2]
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    by_cases ht0 : t < 0
    · exact Or.inl ⟨t, ht0.le, by simp [ext, ht0]⟩
    by_cases ht1 : t ≤ 1
    · refine Or.inr (Or.inl ⟨B.run t, ⟨t, ⟨not_lt.1 ht0, ht1⟩, rfl⟩, ?_⟩)
      exact (hmid t ⟨not_lt.1 ht0, ht1⟩).symm
    · refine Or.inr (Or.inr ⟨t - 1, ?_, by simp [ext, ht0, ht1]⟩)
      exact mem_Ici.2 (by linarith [not_le.1 ht1])
  · rintro z (⟨t, ht, rfl⟩ | ⟨w, ⟨t, ht, rfl⟩, rfl⟩ | ⟨t, ht, rfl⟩)
    · rcases (mem_Iic.1 ht).lt_or_eq with h | rfl
      · exact ⟨t, by simp [ext, h]⟩
      · exact ⟨0, by simp [h0]⟩
    · exact ⟨t, hmid t ht⟩
    · rcases (mem_Ici.1 ht).lt_or_eq with h | rfl
      · refine ⟨t + 1, ?_⟩
        have a : ¬ t + 1 < 0 := by linarith
        have b : ¬ t + 1 ≤ 1 := by linarith
        simp [ext, a, b]
      · exact ⟨1, by simp [h1]⟩

theorem value_image {K : Set Sph} :
    value '' K = pt ⁻¹' K ∪ ({_z | OnePoint.infty ∈ K} ∩ {0}) := by
  apply Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    induction w using OnePoint.rec with
    | infty => exact Or.inr ⟨hw, rfl⟩
    | coe z => exact Or.inl hw
  · rintro z (h | ⟨h, rfl⟩)
    · exact ⟨pt z, h, rfl⟩
    · exact ⟨OnePoint.infty, h, rfl⟩

theorem isClosed_lineSet (B : Curve) (c : ℂ) : IsClosed (lineSet B c) := by
  have e : lineSet B c = (fun w => w + c) '' range (ext B) := by
    rw [← range_comp]; rfl
  rw [e]
  refine (Homeomorph.addRight c).isClosed_image.2 ?_
  rw [range_ext]
  have hray : ∀ (v : ℂ) (S : Set ℝ), IsClosed S → IsClosed ((fun t : ℝ => v + (t : ℂ)) '' S) := fun v S hS =>
    ((Homeomorph.addLeft v).isClosedEmbedding.comp Complex.isometry_ofReal.isClosedEmbedding).isClosedMap S hS
  refine (hray _ _ isClosed_Iic).union (IsClosed.union ?_ (hray _ _ isClosed_Ici))
  rw [value_image]
  refine ((isCompact_trace B).isClosed.preimage continuous_pt).union ?_
  by_cases h : (OnePoint.infty : Sph) ∈ B.trace
  · simp [h]
  · simp [h]

/-! ### The data of a crossing line -/

structure Good (m : ℝ) (B : Curve) : Prop where
  simple : B.Simple
  start_ne : B.start ≠ OnePoint.infty
  finish_ne : B.finish ≠ OnePoint.infty
  start_re : (value B.start).re = 0
  finish_re : (value B.finish).re = m
  width : 0 ≤ m
  re_mem : ∀ t ∈ Icc (0:ℝ) 1, B.run t ≠ OnePoint.infty → (value (B.run t)).re ∈ Icc 0 m

/-- The line as a path in the sphere: `∞` where the curve passes `∞`. -/
noncomputable def sph (B : Curve) (c : ℂ) (t : ℝ) : Sph :=
  if t ≤ 0 then pt (value B.start + t + c)
  else if t ≤ 1 then Homeomorph.onePointCongr (Homeomorph.addRight c) (B.run t)
  else pt (value B.finish + ((t - 1 : ℝ) : ℂ) + c)

variable {m : ℝ} {B : Curve} {c : ℂ}

theorem congr_pt (c z : ℂ) : Homeomorph.onePointCongr (Homeomorph.addRight c) (pt z) = pt (z + c) := rfl

theorem congr_infty (c : ℂ) :
    Homeomorph.onePointCongr (Homeomorph.addRight c) OnePoint.infty = OnePoint.infty := rfl

theorem sph_infty {t : ℝ} (hB : Good m B) (h : sph B c t = OnePoint.infty) :
    t ∈ Icc (0:ℝ) 1 ∧ B.run t = OnePoint.infty := by
  unfold sph at h
  split_ifs at h with h0 h1
  · exact absurd h (pt_ne _)
  · refine ⟨⟨(not_le.1 h0).le, h1⟩, ?_⟩
    apply (Homeomorph.onePointCongr (Homeomorph.addRight c)).injective
    rw [h, congr_infty]
  · exact absurd h (pt_ne _)

theorem sph_eq_pt {t : ℝ} (hB : Good m B) (h : sph B c t ≠ OnePoint.infty) : sph B c t = pt (ext B t + c) := by
  unfold sph at h ⊢
  split_ifs at h ⊢ with h0 h1
  · rcases h0.lt_or_eq with h' | rfl
    · simp [ext, h']
    · simp [ext, Curve.start]
  · have hr : B.run t ≠ OnePoint.infty := fun e => h (by rw [e, congr_infty])
    have he : ext B t = value (B.run t) := by
      simp only [ext, if_neg (not_lt.2 (not_le.1 h0).le), if_pos h1]
    rw [he]
    conv_lhs => rw [← pt_value hr]
    rfl
  · have a : ¬ t < 0 := by linarith [not_le.1 h0]
    simp only [ext, if_neg a, if_neg h1]

theorem ext_infty {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h : B.run t = OnePoint.infty) : ext B t = 0 := by
  simp only [ext, if_neg (not_lt.2 ht.1), if_pos ht.2, h]
  rfl

theorem continuous_sph (hB : Good m B) (c : ℂ) : Continuous (sph B c) := by
  refine continuous_if_le continuous_id continuous_const
    ((continuous_pt.comp (by fun_prop)).continuousOn) ?_ ?_
  · refine ContinuousOn.congr (f := fun t => if t ≤ 1 then
        Homeomorph.onePointCongr (Homeomorph.addRight c) (B.run t)
      else pt (value B.finish + ((t - 1 : ℝ) : ℂ) + c)) ?_ (fun t _ => rfl)
    refine (continuous_if_le continuous_id continuous_const
      (((Homeomorph.onePointCongr (Homeomorph.addRight c)).continuous.comp (continuous_run B)).continuousOn)
      ((continuous_pt.comp (by fun_prop)).continuousOn) ?_).continuousOn
    rintro t (rfl : t = 1)
    have : B.run 1 = pt (value B.finish) := (pt_value hB.finish_ne).symm
    simp only [Function.comp_apply, this, congr_pt]
    simp
  · rintro t (rfl : t = 0)
    have : B.run 0 = pt (value B.start) := (pt_value hB.start_ne).symm
    simp only [zero_le_one, if_true, this, congr_pt]
    simp

theorem injective_sph (hB : Good m B) (hc : c.re = 0) : Function.Injective (sph B c) := by
  have left : ∀ t : ℝ, t ≤ 0 → ∃ z : ℂ, sph B c t = pt z ∧ z.re = t := by
    intro t ht
    refine ⟨value B.start + t + c, by simp only [sph, if_pos ht], ?_⟩
    simp [hB.start_re, hc]
  have right : ∀ t : ℝ, 1 < t → ∃ z : ℂ, sph B c t = pt z ∧ z.re = m + (t - 1) := by
    intro t ht
    have a : ¬ t ≤ 0 := by linarith
    have b : ¬ t ≤ 1 := by linarith
    refine ⟨value B.finish + ((t - 1 : ℝ) : ℂ) + c, by simp only [sph, if_neg a, if_neg b], ?_⟩
    simp [hB.finish_re, hc]
  have mid : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ z : ℂ, sph B c t = pt z → z.re ∈ Icc 0 m := by
    intro t h0 h1 z hz
    have e : sph B c t = Homeomorph.onePointCongr (Homeomorph.addRight c) (B.run t) := by
      simp only [sph, if_neg (not_le.2 h0), if_pos h1]
    have hr : B.run t ≠ OnePoint.infty := fun h => pt_ne z (by rw [← hz, e, h, congr_infty])
    rw [e, ← pt_value hr, congr_pt] at hz
    rw [← pt_injective hz]
    simpa [hc] using hB.re_mem t ⟨h0.le, h1⟩ hr
  have midinj : ∀ s t : ℝ, 0 < s → s ≤ 1 → 0 < t → t ≤ 1 → sph B c s = sph B c t → s = t := by
    intro s t hs0 hs1 ht0 ht1 h
    simp only [sph, if_neg (not_le.2 hs0), if_pos hs1, if_neg (not_le.2 ht0), if_pos ht1] at h
    exact hB.simple ⟨hs0.le, hs1⟩ ⟨ht0.le, ht1⟩
      ((Homeomorph.onePointCongr (Homeomorph.addRight c)).injective h)
  have zero_mid : ∀ t : ℝ, 0 < t → t ≤ 1 → sph B c t ≠ sph B c 0 := by
    intro t h0 h1 h
    have e0 : sph B c 0 = Homeomorph.onePointCongr (Homeomorph.addRight c) (B.run 0) := by
      have : B.run 0 = pt (value B.start) := (pt_value hB.start_ne).symm
      simp [sph, this]
      rfl
    rw [e0] at h
    simp only [sph, if_neg (not_le.2 h0), if_pos h1] at h
    have := hB.simple ⟨h0.le, h1⟩ ⟨le_rfl, zero_le_one⟩
      ((Homeomorph.onePointCongr (Homeomorph.addRight c)).injective h)
    exact h0.ne' this
  have key : ∀ s t : ℝ, s < t → sph B c s ≠ sph B c t := by
    intro s t hst h
    rcases le_or_gt s 0 with hs | hs
    · obtain ⟨z, hz, hzr⟩ := left s hs
      rcases le_or_gt t 0 with ht | ht
      · obtain ⟨w, hw, hwr⟩ := left t ht
        have : z = w := pt_injective (by rw [← hz, ← hw, h])
        rw [this] at hzr
        linarith
      rcases le_or_gt t 1 with ht1 | ht1
      · have hr := mid t ht ht1 z (by rw [← h, hz])
        rw [hzr] at hr
        have hs0 : s = 0 := le_antisymm hs hr.1
        exact zero_mid t ht ht1 (by rw [← h, hs0])
      · obtain ⟨w, hw, hwr⟩ := right t ht1
        have : z = w := pt_injective (by rw [← hz, ← hw, h])
        rw [this] at hzr
        linarith [hB.width]
    rcases le_or_gt t 1 with ht1 | ht1
    · exact hst.ne (midinj s t hs (hst.le.trans ht1) (hs.trans hst) ht1 h)
    obtain ⟨w, hw, hwr⟩ := right t ht1
    rcases le_or_gt s 1 with hs1 | hs1
    · have hr := mid s hs hs1 w (by rw [h, hw])
      rw [hwr] at hr
      linarith [hr.2]
    · obtain ⟨z, hz, hzr⟩ := right s hs1
      have : z = w := pt_injective (by rw [← hz, ← hw, h])
      rw [this] at hzr
      linarith
  intro s t h
  rcases lt_trichotomy s t with hlt | rfl | hlt
  · exact absurd h (key s t hlt)
  · rfl
  · exact absurd h.symm (key t s hlt)

theorem tendsto_pt_re {l : Filter ℝ} {f : ℝ → ℂ} (h : Tendsto (fun t => ‖(f t).re‖) l atTop) :
    Tendsto (fun t => pt (f t)) l (𝓝 OnePoint.infty) := by
  have h' : Tendsto f l (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun t => ?_) h
    exact Complex.abs_re_le_norm (f t)
  exact OnePoint.tendsto_coe_infty.comp h'

theorem eventually_sph_notMem (hB : Good m B) (hc : c.re = 0) {K : Set Sph} (hK : IsClosed K)
    (hi : (OnePoint.infty : Sph) ∉ K) : (∀ᶠ t in atTop, sph B c t ∉ K) ∧ ∀ᶠ t in atBot, sph B c t ∉ K := by
  have hn : Kᶜ ∈ 𝓝 (OnePoint.infty : Sph) := hK.isOpen_compl.mem_nhds hi
  constructor
  · have : Tendsto (sph B c) atTop (𝓝 OnePoint.infty) := by
      have h : Tendsto (fun t : ℝ => pt (value B.finish + ((t - 1 : ℝ) : ℂ) + c)) atTop (𝓝 OnePoint.infty) := by
        refine tendsto_pt_re (tendsto_norm_atTop_atTop.comp ?_)
        have e : (fun t : ℝ => (value B.finish + ((t - 1 : ℝ) : ℂ) + c).re) = fun t => (m - 1) + t := by
          funext t; simp [hB.finish_re, hc]; ring
        rw [e]
        exact tendsto_atTop_add_const_left _ _ tendsto_id
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
      have a : ¬ t ≤ 0 := by linarith
      have b : ¬ t ≤ 1 := by linarith
      simp only [sph, if_neg a, if_neg b]
    exact this hn
  · have : Tendsto (sph B c) atBot (𝓝 OnePoint.infty) := by
      have h : Tendsto (fun t : ℝ => pt (value B.start + t + c)) atBot (𝓝 OnePoint.infty) := by
        refine tendsto_pt_re (tendsto_abs_atBot_atTop.comp ?_)
        have e : (fun t : ℝ => (value B.start + t + c).re) = fun t => t := by
          funext t; simp [hB.start_re, hc]
        rw [e]
        exact tendsto_id
      refine h.congr' ?_
      filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
      simp only [sph, if_pos ht]
    exact this hn

/-- An arc of the line that stays in the finite plane is traced over one interval of times. -/
theorem exists_interval (hB : Good m B) (hc : c.re = 0) (γ : C(unitInterval, ℂ)) (hγ : Function.Injective γ)
    (h : ∀ u, pt (γ u) ∈ range (sph B c)) :
    ∃ s u : ℝ, s < u ∧ sph B c '' Icc s u = range fun v => pt (γ v) := by
  set K : Set Sph := range fun v => pt (γ v) with hK
  have hKc : IsCompact K := isCompact_range (continuous_pt.comp γ.continuous)
  have hKi : (OnePoint.infty : Sph) ∉ K := by
    rintro ⟨v, hv⟩; exact pt_ne _ hv
  set S : Set ℝ := sph B c ⁻¹' K with hS
  have hScl : IsClosed S := hKc.isClosed.preimage (continuous_sph hB c)
  have hbd : Bornology.IsBounded S := by
    obtain ⟨h1, h2⟩ := eventually_sph_notMem hB hc hKc.isClosed hKi
    obtain ⟨a, ha⟩ := eventually_atTop.1 h1
    obtain ⟨b, hb⟩ := eventually_atBot.1 h2
    refine (Metric.isBounded_Icc b a).subset fun t ht => ⟨?_, ?_⟩
    · by_contra hc'
      exact hb t (not_le.1 hc').le ht
    · by_contra hc'
      exact ha t (not_le.1 hc').le ht
  have hSc : IsCompact S := Metric.isCompact_of_isClosed_isBounded hScl hbd
  have himg : sph B c '' S = K := by
    refine image_preimage_eq_of_subset ?_
    rintro _ ⟨v, rfl⟩; exact h v
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
  let f : S → K := fun t => ⟨sph B c t, t.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab => Subtype.ext (injective_sph hB hc (congrArg Subtype.val hab)), fun k => ?_⟩
    obtain ⟨t, ht, e⟩ : (k : Sph) ∈ sph B c '' S := by rw [himg]; exact k.2
    exact ⟨⟨t, ht⟩, Subtype.ext e⟩
  have hfc : Continuous (Equiv.ofBijective f hf) :=
    ((continuous_sph hB c).comp continuous_subtype_val).subtype_mk _
  let e := hfc.homeoOfEquivCompactToT2
  have : PreconnectedSpace K := Subtype.preconnectedSpace
    (isPreconnected_range (continuous_pt.comp γ.continuous))
  have : PreconnectedSpace S := by
    refine ⟨?_⟩
    have := isPreconnected_range e.symm.continuous
    rwa [e.symm.surjective.range_eq] at this
  have hSpre : IsPreconnected S := isPreconnected_iff_preconnectedSpace.2 this
  have hmem : ∀ v, ∃ t ∈ S, sph B c t = pt (γ v) := by
    intro v
    have : pt (γ v) ∈ sph B c '' S := by rw [himg]; exact ⟨v, rfl⟩
    exact this
  obtain ⟨t0, ht0, e0⟩ := hmem 0
  obtain ⟨t1, ht1, e1⟩ := hmem 1
  have hne : t0 ≠ t1 := by
    intro hh
    rw [hh, e1] at e0
    exact one_ne_zero (hγ (pt_injective e0))
  have hIcc : S = Icc (sInf S) (sSup S) := eq_Icc_of_connected_compact ⟨⟨t0, ht0⟩, hSpre⟩ hSc
  refine ⟨sInf S, sSup S, ?_, by rw [← hIcc, himg]⟩
  have a0 : t0 ∈ Icc (sInf S) (sSup S) := hIcc ▸ ht0
  have a1 : t1 ∈ Icc (sInf S) (sSup S) := hIcc ▸ ht1
  rcases hne.lt_or_gt with hlt | hlt
  · exact lt_of_le_of_lt a0.1 (lt_of_lt_of_le hlt a1.2)
  · exact lt_of_le_of_lt a1.1 (lt_of_lt_of_le hlt a0.2)

/-! ### Pieces -/

def pfun (B : Curve) (c : ℂ) (s u : ℝ) : ℝ → Sph := fun v => pt (ext B (s + (u - s) * v) + c)

theorem mem_uIcc_affine (s u : ℝ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : s + (u - s) * v ∈ uIcc s u := by
  rcases le_total s u with h | h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith [hv.1, hv.2]
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith [hv.1, hv.2]

theorem image_affine (s u : ℝ) : (fun v => s + (u - s) * v) '' Icc (0:ℝ) 1 = uIcc s u := by
  apply Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩; exact mem_uIcc_affine s u hv
  · intro x hx
    rcases eq_or_ne s u with h | h
    · subst h
      rw [uIcc_self, mem_singleton_iff] at hx
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hx]⟩
    have hd : u - s ≠ 0 := sub_ne_zero.2 h.symm
    have e : s + (u - s) * ((x - s) / (u - s)) = x := by field_simp; ring
    refine ⟨(x - s) / (u - s), ?_, e⟩
    rcases h.lt_or_gt with h' | h'
    · rw [uIcc_of_le h'.le] at hx
      have hp : 0 < u - s := sub_pos.2 h'
      exact ⟨div_nonneg (by linarith [hx.1]) hp.le, (div_le_one hp).2 (by linarith [hx.2])⟩
    · rw [uIcc_of_ge h'.le] at hx
      have hn : u - s < 0 := sub_neg.2 h'
      exact ⟨div_nonneg_of_nonpos (by linarith [hx.2]) hn.le, (div_le_one_of_neg hn).2 (by linarith [hx.1])⟩

/-- A piece that avoids `∞` is an injective curve. -/
theorem piece_cont (hB : Good m B) (hc : c.re = 0) {s u : ℝ} (hsu : s ≠ u)
    (h : ∀ τ ∈ uIcc s u, sph B c τ ≠ OnePoint.infty) :
    ∃ p : RawCurve, Function.Injective p ∧ Curve.ofFun (pfun B c s u) = Curve.ofRaw p ∧
      range p = sph B c '' uIcc s u ∧ ∀ v : unitInterval, p v = sph B c (s + (u - s) * v) := by
  let p : RawCurve := ⟨fun v => sph B c (s + (u - s) * v),
    (continuous_sph hB c).comp (by fun_prop)⟩
  have hp : ∀ v : unitInterval, p v = pfun B c s u v := fun v =>
    sph_eq_pt hB (h _ (mem_uIcc_affine s u v.2))
  refine ⟨p, fun a b hab => ?_, IGBlueprint.Lib.N17_2Chart.ofFun_eq hp, ?_, fun v => rfl⟩
  · have := injective_sph hB hc hab
    exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 hsu.symm) (add_left_cancel this))
  · rw [← image_affine, image_image]
    ext w
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨v, v.2, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩

/-- A piece through `∞` is not continuous. -/
theorem piece_jump (hB : Good m B) (hc : c.re = 0) {s u : ℝ} (hsu : s ≠ u) {τ : ℝ} (hτ : τ ∈ uIcc s u)
    (h : sph B c τ = OnePoint.infty) : Curve.ofFun (pfun B c s u) = junk := by
  have hno : ¬ ∃ p : RawCurve, ∀ v : unitInterval, p v = pfun B c s u v := by
    rintro ⟨p, hp⟩
    rw [← image_affine] at hτ
    obtain ⟨v0, hv0, e0⟩ := hτ
    let w : unitInterval := ⟨v0, hv0⟩
    have hG : Continuous fun v : unitInterval => sph B c (s + (u - s) * v) :=
      (continuous_sph hB c).comp (by fun_prop)
    have hd : Dense ({w}ᶜ : Set unitInterval) := dense_compl_singleton w
    have heq : (p : unitInterval → Sph) = fun v : unitInterval => sph B c (s + (u - s) * v) := by
      refine Continuous.ext_on hd p.continuous hG fun v hv => ?_
      have hne : sph B c (s + (u - s) * v) ≠ OnePoint.infty := by
        intro e
        have := injective_sph hB hc (e.trans h.symm)
        rw [← e0] at this
        exact hv (Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 hsu.symm) (add_left_cancel this)))
      rw [hp v, sph_eq_pt hB hne]; rfl
    have := congrFun heq w
    rw [hp w, show (s + (u - s) * (w:ℝ)) = τ from e0, h] at this
    exact pt_ne _ this
  unfold Curve.ofFun junk
  congr 2
  funext p
  exact propext ⟨fun hp => hno ⟨p, hp⟩, False.elim⟩

theorem ofRaw_eq_of_reparam {p q : RawCurve} (e : unitInterval ≃o unitInterval) (h : ∀ u, p u = q (e u)) :
    Curve.ofRaw p = Curve.ofRaw q := by
  refine Quot.sound (le_antisymm ?_ (IGBlueprint.Lib.CurveBorel.matchCost_nonneg p q))
  unfold matchCost
  have h0 : sSup (range fun u => sdist (p u) (q (e u))) = 0 := by
    have : (fun u => sdist (p u) (q (e u))) = fun _ => (0:ℝ) := by
      funext u; rw [h u, IGBlueprint.Lib.CurveBorel.sdist_self]
    rw [this, range_const, csSup_singleton]
  by_cases hb : BddBelow {r | ∃ e : unitInterval ≃o unitInterval, r = sSup (range fun u => sdist (p u) (q (e u)))}
  · exact csInf_le hb ⟨e, h0.symm⟩
  · rw [Real.sInf_of_not_bddBelow hb]

/-- Two injective curves with the same range agree, up to the orientation. -/
theorem ofRaw_eq_or {p q : RawCurve} (hp : Function.Injective p) (hq : Function.Injective q)
    (h : range p = range q) : Curve.ofRaw p = Curve.ofRaw q ∨
      Curve.ofRaw p = Curve.ofRaw (q.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩) := by
  have hqe : Topology.IsEmbedding q := (q.continuous.isClosedEmbedding hq).isEmbedding
  have hmem : ∀ u, ∃ v, q v = p u := fun u => by
    have : p u ∈ range q := h ▸ mem_range_self u
    exact this
  choose e he using hmem
  have hec : Continuous e := by
    rw [hqe.continuous_iff]
    have : q ∘ e = p := funext he
    rw [this]
    exact p.continuous
  have hei : Function.Injective e := fun a b hab => hp (by rw [← he a, ← he b, hab])
  have hes : Function.Surjective e := fun v => by
    obtain ⟨u, hu⟩ : q v ∈ range p := h.symm ▸ mem_range_self v
    exact ⟨u, hq (by rw [he u, hu])⟩
  rcases Continuous.strictMono_of_inj_boundedOrder' hec hei with hm | ha
  · exact Or.inl (ofRaw_eq_of_reparam (StrictMono.orderIsoOfSurjective e hm hes) fun u => (he u).symm)
  · refine Or.inr ?_
    have hm : StrictMono fun u => unitInterval.symm (e u) := fun a b hab =>
      unitInterval.strictAnti_symm (ha hab)
    refine ofRaw_eq_of_reparam (StrictMono.orderIsoOfSurjective _ hm
      (unitInterval.symm_bijective.surjective.comp hes)) fun u => ?_
    show p u = q (unitInterval.symm (unitInterval.symm (e u)))
    rw [unitInterval.symm_symm, he u]

theorem ofRaw_symm_affine (hB : Good m B) (hc : c.re = 0) {s u : ℝ} (hsu : s ≠ u)
    (h : ∀ τ ∈ uIcc s u, sph B c τ ≠ OnePoint.infty) (q : RawCurve) (hq : Function.Injective q)
    (hr : sph B c '' uIcc s u = range q) :
    Curve.ofFun (pfun B c s u) = Curve.ofRaw q ∨ Curve.ofFun (pfun B c u s) = Curve.ofRaw q := by
  obtain ⟨p, hp, hpf, hpr, hpv⟩ := piece_cont hB hc hsu h
  obtain ⟨p', hp', hpf', hpr', hpv'⟩ := piece_cont hB hc hsu.symm (by rwa [uIcc_comm])
  rcases ofRaw_eq_or hq hp (by rw [hpr, hr]) with e | e
  · exact Or.inl (by rw [hpf, e])
  · refine Or.inr (by
      rw [hpf', e]
      congr 1
      ext v
      show p' v = p (unitInterval.symm v)
      rw [hpv', hpv, unitInterval.coe_symm_eq]
      congr 1
      ring)

theorem start_ofRaw (p : RawCurve) : (Curve.ofRaw p).start = p 0 := IGBlueprint.Lib.N4_3Rep.start_ofRaw p

theorem finish_ofRaw (p : RawCurve) : (Curve.ofRaw p).finish = p 1 := IGBlueprint.Lib.N4_3Rep.finish_ofRaw p

/-! ### Common arcs -/

def Junked (G : Set ℂ) : Prop := junk.Simple ∧ ∀ z ∈ junk.trace, z ∈ pt '' G

/-- The first line also has to trace the junk curve forwards. -/
def Ahead (B : Curve) (c : ℂ) : Prop :=
  Junked (lineSet B c) ∧ ∃ s u : ℝ, s < u ∧ pt (ext B s + c) = junk.start ∧ pt (ext B u + c) = junk.finish

def Arc (F H : Set ℂ) : Prop := ∃ γ : C(unitInterval, ℂ), Function.Injective γ ∧ ∀ u, γ u ∈ F ∧ γ u ∈ H

theorem sharedAny_eq (a b : Curve) (m j1 j2 : ℝ) (i k : ℤ) :
    ((line m a).translate i).sharedAny ((line m b).translate k) ↔
      ∃ s u t v : ℝ, s < u ∧ t ≠ v ∧
        Curve.ofFun (pfun a (fullTurn * i * Complex.I) s u) =
          Curve.ofFun (pfun b (fullTurn * k * Complex.I) t v) := by
  constructor
  · rintro ⟨s, -, u, -, t, -, v, -, h1, h2, h3⟩
    exact ⟨s, u, t, v, h1, h2, h3⟩
  · rintro ⟨s, u, t, v, h1, h2, h3⟩
    exact ⟨s, trivial, u, trivial, t, trivial, v, trivial, h1, h2, h3⟩

theorem shift_re (i : ℤ) : ((fullTurn : ℂ) * i * Complex.I).re = 0 := by
  simp

theorem injective_raw_rep {d : Curve} (h : d.Simple) : Function.Injective d.rep := by
  intro a b hab
  refine Subtype.ext (h a.2 b.2 ?_)
  rw [run_projIcc d a a.2, run_projIcc d b b.2, projIcc_val, projIcc_val]
  exact hab

theorem range_rep (d : Curve) : range d.rep = d.trace := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, v.2, by rw [run_projIcc d v v.2, projIcc_val]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, by rw [run_projIcc d t ht, projIcc_of_mem zero_le_one ht]⟩

theorem arc_of_raw {p : RawCurve} (hp : Function.Injective p) (h : ∀ v, p v ≠ OnePoint.infty) :
    ∃ γ : C(unitInterval, ℂ), Function.Injective γ ∧ ∀ v, pt (γ v) = p v := by
  have hc : Continuous fun v => value (p v) := by
    have : Topology.IsEmbedding pt := OnePoint.isOpenEmbedding_coe.isEmbedding
    rw [this.continuous_iff]
    have e : pt ∘ (fun v => value (p v)) = p := funext fun v => pt_value (h v)
    rw [e]; exact p.continuous
  refine ⟨⟨_, hc⟩, fun a b hab => hp ?_, fun v => pt_value (h v)⟩
  rw [← pt_value (h a), ← pt_value (h b)]
  exact congrArg pt hab

/-- Two short arcs disjoint from two given points. -/
theorem exists_avoid (γ : C(unitInterval, ℂ)) (hγ : Function.Injective γ) (x y : ℂ) :
    ∃ δ : C(unitInterval, ℂ), Function.Injective δ ∧ (∀ v, ∃ w, δ v = γ w) ∧ ∀ v, δ v ≠ x ∧ δ v ≠ y := by
  have hsub : ∀ a : ℝ, 0 ≤ a → a + 1/10 ≤ 1 →
      ∃ δ : C(unitInterval, ℂ), Function.Injective δ ∧
        (∀ v, ∃ w : unitInterval, (w:ℝ) ∈ Icc a (a + 1/10) ∧ δ v = γ w) := by
    intro a ha ha1
    have hm : ∀ v : unitInterval, a + (v:ℝ)/10 ∈ unitInterval := fun v =>
      ⟨by linarith [v.2.1], by linarith [v.2.2]⟩
    let g : C(unitInterval, unitInterval) := ⟨fun v => ⟨a + (v:ℝ)/10, hm v⟩, by fun_prop⟩
    refine ⟨γ.comp g, hγ.comp ?_, fun v => ⟨g v, ⟨?_, ?_⟩, rfl⟩⟩
    · intro v w h
      have := congrArg (fun z : unitInterval => (z:ℝ)) h
      exact Subtype.ext (by simp [g] at this; linarith)
    · show a ≤ a + (v:ℝ)/10
      linarith [v.2.1]
    · show a + (v:ℝ)/10 ≤ a + 1/10
      linarith [v.2.2]
  have pick : ∃ a : ℝ, 0 ≤ a ∧ a + 1/10 ≤ 1 ∧
      ∀ w : unitInterval, (w:ℝ) ∈ Icc a (a + 1/10) → γ w ≠ x ∧ γ w ≠ y := by
    by_contra hc
    push Not at hc
    have bad : ∀ a : ℝ, 0 ≤ a → a + 1/10 ≤ 1 →
        ∃ w : unitInterval, (w:ℝ) ∈ Icc a (a + 1/10) ∧ (γ w = x ∨ γ w = y) := by
      intro a ha ha1
      obtain ⟨w, hw, h⟩ := hc a ha ha1
      refine ⟨w, hw, ?_⟩
      by_cases hx : γ w = x
      · exact Or.inl hx
      · exact Or.inr (h hx)
    obtain ⟨w1, h1, e1⟩ := bad 0 le_rfl (by norm_num)
    obtain ⟨w2, h2, e2⟩ := bad (2/5) (by norm_num) (by norm_num)
    obtain ⟨w3, h3, e3⟩ := bad (4/5) (by norm_num) (by norm_num)
    have n12 : γ w1 ≠ γ w2 := fun h => by
      have := hγ h; rw [this] at h1; linarith [h1.2, h2.1]
    have n13 : γ w1 ≠ γ w3 := fun h => by
      have := hγ h; rw [this] at h1; linarith [h1.2, h3.1]
    have n23 : γ w2 ≠ γ w3 := fun h => by
      have := hγ h; rw [this] at h2; linarith [h2.2, h3.1]
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3
    all_goals first
      | exact n12 (e1.trans e2.symm)
      | exact n13 (e1.trans e3.symm)
      | exact n23 (e2.trans e3.symm)
  obtain ⟨a, ha, ha1, hav⟩ := pick
  obtain ⟨δ, hδ, hw⟩ := hsub a ha ha1
  refine ⟨δ, hδ, fun v => ?_, fun v => ?_⟩
  · obtain ⟨w, _, e⟩ := hw v; exact ⟨w, e⟩
  · obtain ⟨w, h, e⟩ := hw v
    rw [e]; exact hav w h

theorem mem_sph_of_lineSet (hB : Good m B) {z : ℂ} (hz : z ∈ lineSet B c) (hne : z ≠ c) : pt z ∈ range (sph B c) := by
  obtain ⟨t, rfl⟩ := hz
  refine ⟨t, sph_eq_pt hB fun h => hne ?_⟩
  obtain ⟨ht, hr⟩ := sph_infty hB h
  simp [ext_infty ht hr]

theorem mem_lineSet_of_sph (hB : Good m B) {t : ℝ} {z : ℂ} (h : sph B c t = pt z) : z ∈ lineSet B c := by
  have hne : sph B c t ≠ OnePoint.infty := h ▸ pt_ne z
  exact ⟨t, pt_injective ((sph_eq_pt hB hne).symm.trans h)⟩

theorem infty_mem_trace (hB : Good m B) {t : ℝ} (h : sph B c t = OnePoint.infty) :
    (OnePoint.infty : Sph) ∈ B.trace := by
  obtain ⟨ht, hr⟩ := sph_infty hB h
  exact ⟨t, ht, hr⟩

theorem jump_of_mem (hB : Good m B) (c : ℂ) (h : (OnePoint.infty : Sph) ∈ B.trace) :
    ∃ τ ∈ uIcc (0:ℝ) 1, sph B c τ = OnePoint.infty := by
  obtain ⟨t, ht, e⟩ := h
  have h0 : t ≠ 0 := by
    rintro rfl; exact hB.start_ne e
  refine ⟨t, by rwa [uIcc_of_le zero_le_one], ?_⟩
  simp only [sph, if_neg (not_le.2 (lt_of_le_of_ne ht.1 h0.symm)), if_pos ht.2, e, congr_infty]

theorem sharedAny_iff {a b : Curve} (ha : Good m a) (hb : Good m b) (i k : ℤ) :
    ((line m a).translate i).sharedAny ((line m b).translate k) ↔
      ((OnePoint.infty : Sph) ∈ a.trace ∧ (OnePoint.infty : Sph) ∈ b.trace) ∨
      ((OnePoint.infty : Sph) ∈ a.trace ∧ Junked (lineSet b (fullTurn * k * Complex.I))) ∨
      ((OnePoint.infty : Sph) ∈ b.trace ∧ Ahead a (fullTurn * i * Complex.I)) ∨
      Arc (lineSet a (fullTurn * i * Complex.I)) (lineSet b (fullTurn * k * Complex.I)) := by
  rw [sharedAny_eq a b m 0 0 i k]
  set c : ℂ := fullTurn * i * Complex.I with hcdef
  set d : ℂ := fullTurn * k * Complex.I with hddef
  have hc : c.re = 0 := shift_re i
  have hd : d.re = 0 := shift_re k
  have junked : ∀ (B : Curve) (e : ℂ), Good m B → e.re = 0 → ∀ s u : ℝ, s ≠ u →
      (∀ τ ∈ uIcc s u, sph B e τ ≠ OnePoint.infty) → Curve.ofFun (pfun B e s u) = junk →
      Junked (lineSet B e) := by
    intro B e hB he s u hsu h hj
    obtain ⟨p, hp, hpf, hpr, -⟩ := piece_cont hB he hsu h
    rw [hpf] at hj
    unfold Junked
    rw [← hj]
    refine ⟨IGBlueprint.Lib.N4_5B.simple_ofRaw hp, fun z hz => ?_⟩
    rw [IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw, hpr] at hz
    obtain ⟨τ, hτ, rfl⟩ := hz
    exact ⟨_, mem_range_self τ, (sph_eq_pt hB (h τ hτ)).symm⟩
  have unjunk : ∀ (B : Curve) (e : ℂ), Good m B → e.re = 0 → (OnePoint.infty : Sph) ∉ B.trace →
      Junked (lineSet B e) → ∃ s u : ℝ, s ≠ u ∧ Curve.ofFun (pfun B e s u) = junk := by
    intro B e hB he hi ⟨hs, ht⟩
    have hfin : ∀ τ, sph B e τ ≠ OnePoint.infty := fun τ h => hi (infty_mem_trace hB h)
    have hrep := injective_raw_rep hs
    have hne : ∀ v, junk.rep v ≠ OnePoint.infty := by
      intro v h
      obtain ⟨z, _, hz⟩ := ht (junk.rep v) (range_rep junk ▸ mem_range_self v)
      exact pt_ne z (hz.trans h)
    obtain ⟨γ, hγ, hγv⟩ := arc_of_raw hrep hne
    have hmem : ∀ v, pt (γ v) ∈ range (sph B e) := by
      intro v
      obtain ⟨z, ⟨τ, hτ⟩, hz⟩ := ht (junk.rep v) (range_rep junk ▸ mem_range_self v)
      refine ⟨τ, ?_⟩
      exact (sph_eq_pt hB (hfin τ)).trans ((congrArg pt hτ).trans (hz.trans (hγv v).symm))
    obtain ⟨s, u, hsu, himg⟩ := exists_interval hB he γ hγ hmem
    have hr : sph B e '' uIcc s u = range junk.rep := by
      rw [uIcc_of_le hsu.le, himg]
      exact congrArg range (funext hγv)
    have hjr : Curve.ofRaw junk.rep = junk := IGBlueprint.Lib.N17_2Chart.ofRaw_rep junk
    rcases ofRaw_symm_affine hB he hsu.ne (fun τ _ => hfin τ) junk.rep hrep hr with h | h
    · exact ⟨s, u, hsu.ne, h.trans hjr⟩
    · exact ⟨u, s, hsu.ne', h.trans hjr⟩
  constructor
  · rintro ⟨s, u, t, v, hsu, htv, he⟩
    by_cases h1 : ∃ τ ∈ uIcc s u, sph a c τ = OnePoint.infty
    · obtain ⟨τ, hτ, e1⟩ := h1
      rw [piece_jump ha hc hsu.ne hτ e1] at he
      by_cases h2 : ∃ τ' ∈ uIcc t v, sph b d τ' = OnePoint.infty
      · obtain ⟨τ', _, e2⟩ := h2
        exact Or.inl ⟨infty_mem_trace ha e1, infty_mem_trace hb e2⟩
      · push Not at h2
        exact Or.inr (Or.inl ⟨infty_mem_trace ha e1, junked b d hb hd t v htv h2 he.symm⟩)
    push Not at h1
    by_cases h2 : ∃ τ' ∈ uIcc t v, sph b d τ' = OnePoint.infty
    · obtain ⟨τ', hτ, e2⟩ := h2
      rw [piece_jump hb hd htv hτ e2] at he
      refine Or.inr (Or.inr (Or.inl ⟨infty_mem_trace hb e2, junked a c ha hc s u hsu.ne h1 he, s, u, hsu, ?_⟩))
      obtain ⟨p, hp, hpf, -, hpv⟩ := piece_cont ha hc hsu.ne h1
      rw [hpf] at he
      rw [← he, start_ofRaw, finish_ofRaw, hpv, hpv]
      have e0 : s + (u - s) * ((0 : unitInterval) : ℝ) = s := by simp
      have e1 : s + (u - s) * ((1 : unitInterval) : ℝ) = u := by simp
      rw [e0, e1]
      exact ⟨(sph_eq_pt ha (h1 s left_mem_uIcc)).symm, (sph_eq_pt ha (h1 u right_mem_uIcc)).symm⟩
    push Not at h2
    refine Or.inr (Or.inr (Or.inr ?_))
    obtain ⟨p, hp, hpf, hpr, -⟩ := piece_cont ha hc hsu.ne h1
    obtain ⟨q, hq, hqf, hqr, -⟩ := piece_cont hb hd htv h2
    have hrange : range p = range q := by
      rw [← IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw, ← IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw,
        ← hpf, ← hqf, he]
    have hfin : ∀ w, p w ≠ OnePoint.infty := by
      intro w
      obtain ⟨τ, hτ, e⟩ : p w ∈ sph a c '' uIcc s u := hpr ▸ mem_range_self w
      exact e ▸ h1 τ hτ
    obtain ⟨γ, hγ, hγv⟩ := arc_of_raw hp hfin
    refine ⟨γ, hγ, fun w => ?_⟩
    obtain ⟨τ, hτ, e⟩ : p w ∈ sph a c '' uIcc s u := hpr ▸ mem_range_self w
    obtain ⟨τ', hτ', e'⟩ : p w ∈ sph b d '' uIcc t v := by
      rw [← hqr, ← hrange]; exact mem_range_self w
    exact ⟨mem_lineSet_of_sph ha (e.trans (hγv w).symm), mem_lineSet_of_sph hb (e'.trans (hγv w).symm)⟩
  · have both : (OnePoint.infty : Sph) ∈ a.trace → (OnePoint.infty : Sph) ∈ b.trace →
        ∃ s u t v : ℝ, s < u ∧ t ≠ v ∧ Curve.ofFun (pfun a c s u) = Curve.ofFun (pfun b d t v) := by
      intro h1 h2
      obtain ⟨τ, hτ, e1⟩ := jump_of_mem ha c h1
      obtain ⟨τ', hτ', e2⟩ := jump_of_mem hb d h2
      exact ⟨0, 1, 0, 1, zero_lt_one, zero_ne_one, by
        rw [piece_jump ha hc zero_ne_one hτ e1, piece_jump hb hd zero_ne_one hτ' e2]⟩
    rintro (⟨h1, h2⟩ | ⟨h1, hj⟩ | ⟨h2, hj⟩ | ⟨γ, hγ, hmem⟩)
    · exact both h1 h2
    · by_cases h2 : (OnePoint.infty : Sph) ∈ b.trace
      · exact both h1 h2
      obtain ⟨t, v, htv, e⟩ := unjunk b d hb hd h2 hj
      obtain ⟨τ, hτ, e1⟩ := jump_of_mem ha c h1
      exact ⟨0, 1, t, v, zero_lt_one, htv, by rw [piece_jump ha hc zero_ne_one hτ e1, e]⟩
    · by_cases h1 : (OnePoint.infty : Sph) ∈ a.trace
      · exact both h1 h2
      obtain ⟨hj, s, u, hsu, hs0, hu1⟩ := hj
      obtain ⟨τ, hτ, e2⟩ := jump_of_mem hb d h2
      obtain ⟨s', u', hsu', e⟩ := unjunk a c ha hc h1 hj
      have hfin : ∀ τ, sph a c τ ≠ OnePoint.infty := fun τ h => h1 (infty_mem_trace ha h)
      obtain ⟨p, hp, hpf, -, hpv⟩ := piece_cont ha hc hsu' (fun τ _ => hfin τ)
      have hjp : junk = Curve.ofRaw p := e.symm.trans hpf
      have a0 : sph a c s = sph a c s' := by
        rw [sph_eq_pt ha (hfin s), hs0, hjp, start_ofRaw, hpv]; simp
      have a1 : sph a c u = sph a c u' := by
        rw [sph_eq_pt ha (hfin u), hu1, hjp, finish_ofRaw, hpv]; simp
      have es := injective_sph ha hc a0
      have eu := injective_sph ha hc a1
      subst es eu
      exact ⟨s, u, 0, 1, hsu, zero_ne_one, by rw [piece_jump hb hd zero_ne_one hτ e2, e]⟩
    · obtain ⟨δ, hδ, hsub, hav⟩ := exists_avoid γ hγ c d
      have h1 : ∀ w, pt (δ w) ∈ range (sph a c) := fun w => by
        obtain ⟨x, hx⟩ := hsub w
        exact mem_sph_of_lineSet ha (hx ▸ (hmem x).1) (hav w).1
      have h2 : ∀ w, pt (δ w) ∈ range (sph b d) := fun w => by
        obtain ⟨x, hx⟩ := hsub w
        exact mem_sph_of_lineSet hb (hx ▸ (hmem x).2) (hav w).2
      obtain ⟨s, u, hsu, himg⟩ := exists_interval ha hc δ hδ h1
      obtain ⟨t, v, htv, himg'⟩ := exists_interval hb hd δ hδ h2
      have fin : ∀ (B : Curve) (e : ℂ), Good m B → e.re = 0 → ∀ s u : ℝ, s < u →
          sph B e '' Icc s u = (range fun v => pt (δ v)) →
          ∀ τ ∈ uIcc s u, sph B e τ ≠ OnePoint.infty := by
        intro B e _ _ s u hsu h τ hτ hinf
        rw [uIcc_of_le hsu.le] at hτ
        obtain ⟨w, hw⟩ : sph B e τ ∈ range fun v => pt (δ v) := h ▸ mem_image_of_mem _ hτ
        exact pt_ne _ (hw.trans hinf)
      have f1 := fin a c ha hc s u hsu himg
      have f2 := fin b d hb hd t v htv himg'
      obtain ⟨p, hp, hpf, hpr, -⟩ := piece_cont ha hc hsu.ne f1
      have hr : sph b d '' uIcc t v = range p := by
        rw [hpr, uIcc_of_le hsu.le, uIcc_of_le htv.le, himg, himg']
      rcases ofRaw_symm_affine hb hd htv.ne f2 p hp hr with h | h
      · exact ⟨s, u, t, v, hsu, htv.ne, by rw [hpf, h]⟩
      · exact ⟨s, u, v, t, hsu, htv.ne', by rw [hpf, h]⟩

/-! ### Measurability -/

section Meas

variable {Y : Type*} [MeasurableSpace Y]

theorem code_line {B : Y → Curve} (hB : Measurable B) (c : ℂ) : Code fun y => lineSet (B y) c := by
  have hs : Measurable fun y => value (B y).start :=
    measurable_value.comp (measurable_run.comp (hB.prodMk (measurable_const (a := (0:ℝ)))))
  have hf : Measurable fun y => value (B y).finish :=
    measurable_value.comp (measurable_run.comp (hB.prodMk (measurable_const (a := (1:ℝ)))))
  have hinf : MeasurableSet {y | (OnePoint.infty : Sph) ∈ (B y).trace} :=
    (hB.prodMk (measurable_const (a := (OnePoint.infty : Sph)))) IGBlueprint.Lib.N5_3.measurable_tracePoint
  have mem : ∀ y z, z ∈ lineSet (B y) c ↔
      (z - c - value (B y).start ∈ Complex.ofReal '' Iic 0) ∨
      (pt (z - c) ∈ (B y).trace ∨ ((OnePoint.infty : Sph) ∈ (B y).trace ∧ z - c = 0)) ∨
      (z - c - value (B y).finish ∈ Complex.ofReal '' Ici 0) := by
    intro y z
    have e : z ∈ lineSet (B y) c ↔ z - c ∈ range (ext (B y)) := by
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨t, by ring⟩
      · rintro ⟨t, ht⟩; exact ⟨t, by show ext (B y) t + c = z; rw [ht]; ring⟩
    rw [e, range_ext, value_image]
    have ray : ∀ (v w : ℂ) (S : Set ℝ), w ∈ (fun t : ℝ => v + (t:ℂ)) '' S ↔ w - v ∈ Complex.ofReal '' S := by
      intro v w S
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by ring⟩
      · rintro ⟨t, ht, h⟩; exact ⟨t, ht, by show v + Complex.ofReal t = w; rw [h]; ring⟩
    simp only [mem_union, ray, mem_preimage, mem_inter_iff, mem_setOf_eq, mem_singleton_iff]
  have real : ∀ S : Set ℝ, IsClosed S → MeasurableSet (Complex.ofReal '' S) := fun S hS =>
    (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap S hS).measurableSet
  refine ⟨fun y => isClosed_lineSet _ _, ?_, fun K hK => ?_⟩
  · have e : {p : Y × ℂ | p.2 ∈ lineSet (B p.1) c} =
        (fun p : Y × ℂ => p.2 - c - value (B p.1).start) ⁻¹' (Complex.ofReal '' Iic 0) ∪
        (((fun p : Y × ℂ => (B p.1, pt (p.2 - c))) ⁻¹' {z : Curve × Sph | z.2 ∈ z.1.trace} ∪
          (Prod.fst ⁻¹' {y | (OnePoint.infty : Sph) ∈ (B y).trace} ∩ (fun p : Y × ℂ => p.2 - c) ⁻¹' {0})) ∪
        (fun p : Y × ℂ => p.2 - c - value (B p.1).finish) ⁻¹' (Complex.ofReal '' Ici 0)) := by
      ext p
      exact mem p.1 p.2
    rw [e]
    have h2 : Measurable fun p : Y × ℂ => p.2 - c := measurable_snd.sub_const c
    refine MeasurableSet.union ?_ (MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_)
    · exact (h2.sub (hs.comp measurable_fst)) (real _ isClosed_Iic)
    · exact ((hB.comp measurable_fst).prodMk (continuous_pt.measurable.comp h2))
        IGBlueprint.Lib.N5_3.measurable_tracePoint
    · exact (measurable_fst hinf).inter (h2 (measurableSet_singleton 0))
    · exact (h2.sub (hf.comp measurable_fst)) (real _ isClosed_Ici)
  · set K' : Set ℂ := (fun z => z - c) '' K with hK'
    have hK'c : IsCompact K' := hK.image (by fun_prop)
    have ray : ∀ (v : ℂ) (S : Set ℝ), Disjoint K' ((fun t : ℝ => v + (t:ℂ)) '' S) ↔
        v ∉ K' - Complex.ofReal '' S := by
      intro v S
      rw [disjoint_left]
      constructor
      · rintro h ⟨k, hk, _, ⟨t, ht, rfl⟩, e⟩
        exact h hk ⟨t, ht, by
          have e' : k - (t:ℂ) = v := e
          rw [← e']; ring⟩
      · rintro h k hk ⟨t, ht, rfl⟩
        exact h ⟨_, hk, _, mem_image_of_mem _ ht, show v + (t:ℂ) - (t:ℂ) = v by ring⟩
    have hsub : ∀ S : Set ℝ, IsClosed S → IsClosed (K' - Complex.ofReal '' S) := by
      intro S hS
      have h1 : IsClosed (Complex.ofReal '' S) := Complex.isometry_ofReal.isClosedEmbedding.isClosedMap S hS
      rw [sub_eq_add_neg, add_comm]
      exact h1.neg.add_right_of_isCompact hK'c
    have e : {y | Disjoint K (lineSet (B y) c)} =
        {y | (value (B y).start) ∈ (K' - Complex.ofReal '' Iic 0)}ᶜ ∩
        (({y | Disjoint (B y).trace (pt '' K')} ∩ ({_y : Y | (0:ℂ) ∈ K'} ∩
          {y | (OnePoint.infty : Sph) ∈ (B y).trace})ᶜ) ∩
        {y | (value (B y).finish) ∈ (K' - Complex.ofReal '' Ici 0)}ᶜ) := by
      ext y
      have d1 : Disjoint K (lineSet (B y) c) ↔ Disjoint K' (range (ext (B y))) := by
        rw [disjoint_left, disjoint_left]
        constructor
        · rintro h _ ⟨k, hk, rfl⟩ ⟨t, ht⟩
          exact h hk ⟨t, by show ext (B y) t + c = k; rw [ht]; ring⟩
        · rintro h k hk ⟨t, rfl⟩
          exact h ⟨_, hk, rfl⟩ ⟨t, by ring⟩
      have d2 : Disjoint K' (value '' (B y).trace) ↔ Disjoint (B y).trace (pt '' K') ∧
          ¬ ((0:ℂ) ∈ K' ∧ (OnePoint.infty : Sph) ∈ (B y).trace) := by
        rw [disjoint_left, disjoint_left]
        constructor
        · intro h
          refine ⟨?_, fun ⟨h0, hi⟩ => h h0 ⟨_, hi, rfl⟩⟩
          rintro _ hw ⟨k, hk, rfl⟩
          exact h hk ⟨_, hw, rfl⟩
        · rintro ⟨h1, h2⟩ k hk ⟨w, hw, rfl⟩
          induction w using OnePoint.rec with
          | infty => exact h2 ⟨hk, hw⟩
          | coe z => exact h1 hw ⟨z, hk, rfl⟩
      show Disjoint K (lineSet (B y) c) ↔ _
      rw [d1, range_ext, disjoint_union_right, disjoint_union_right, ray, ray, d2]
      rfl
    rw [e]
    refine (hs (hsub _ isClosed_Iic).measurableSet).compl.inter
      ((MeasurableSet.inter ?_ ((MeasurableSet.const _).inter hinf).compl).inter
        (hf (hsub _ isClosed_Ici).measurableSet).compl)
    exact hB (IGBlueprint.Lib.N4_1.measurableSet_disjoint_trace (hK'c.image continuous_pt))

variable [StandardBorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

theorem nm_junked {G : Y → Set ℂ} (hG : Code G) : NullMeasurableSet {y | Junked (G y)} μ := by
  refine NullMeasurableSet.inter (MeasurableSet.const _).nullMeasurableSet ?_
  have e : {y | ∀ z ∈ junk.trace, z ∈ pt '' G y} = {y | ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 →
      junk.run t ≠ OnePoint.infty ∧ value (junk.run t) ∈ G y} := by
    ext y
    constructor
    · intro h t ht
      obtain ⟨z, hz, e⟩ := h _ ⟨t, ht, rfl⟩
      rw [← e]
      exact ⟨pt_ne z, hz⟩
    · rintro h _ ⟨t, ht, rfl⟩
      exact ⟨_, (h t ht).2, pt_value (h t ht).1⟩
  show NullMeasurableSet {y | ∀ z ∈ junk.trace, z ∈ pt '' G y} μ
  rw [e]
  refine nm_forall μ ?_
  have hr : Measurable fun p : Y × ℝ => junk.run p.2 :=
    measurable_run.comp ((measurable_const (a := junk)).prodMk measurable_snd)
  have hm : MeasurableSet {p : Y × ℝ | p.2 ∈ Icc (0:ℝ) 1 →
      junk.run p.2 ≠ OnePoint.infty ∧ value (junk.run p.2) ∈ G p.1} := by
    have a : MeasurableSet {p : Y × ℝ | p.2 ∈ Icc (0:ℝ) 1} := measurable_snd measurableSet_Icc
    have b : MeasurableSet {p : Y × ℝ | junk.run p.2 ≠ OnePoint.infty} :=
      (hr (measurableSet_singleton _)).compl
    have c : MeasurableSet {p : Y × ℝ | value (junk.run p.2) ∈ G p.1} :=
      (measurable_fst.prodMk (measurable_value.comp hr)) hG.mem
    exact (a.compl.union (b.inter c)).congr (by
      ext p; simp only [mem_union, mem_compl_iff, mem_inter_iff, mem_setOf_eq]; tauto)
  exact hm.compl

theorem nm_ahead {B : Y → Curve} (hB : Measurable B) (c : ℂ) : NullMeasurableSet {y | Ahead (B y) c} μ := by
  refine (nm_junked μ (code_line hB c)).inter ?_
  have hs : Measurable fun p : Y × ℝ => value (B p.1).start := measurable_value.comp
    (measurable_run.comp ((hB.comp measurable_fst).prodMk (measurable_const (a := (0:ℝ)))))
  have hf : Measurable fun p : Y × ℝ => value (B p.1).finish := measurable_value.comp
    (measurable_run.comp ((hB.comp measurable_fst).prodMk (measurable_const (a := (1:ℝ)))))
  have hr : Measurable fun p : Y × ℝ => value ((B p.1).run p.2) := measurable_value.comp
    (measurable_run.comp ((hB.comp measurable_fst).prodMk measurable_snd))
  have he : Measurable fun p : Y × ℝ => ext (B p.1) p.2 := by
    refine Measurable.ite (measurable_snd measurableSet_Iio)
      (hs.add (Complex.measurable_ofReal.comp measurable_snd)) (Measurable.ite (measurable_snd measurableSet_Iic) hr
        (hf.add (Complex.measurable_ofReal.comp (measurable_snd.sub_const 1))))
  have h : MeasurableSet {p : Y × (ℝ × ℝ) | p.2.1 < p.2.2 ∧ pt (ext (B p.1) p.2.1 + c) = junk.start ∧
      pt (ext (B p.1) p.2.2 + c) = junk.finish} := by
    have m1 : Measurable fun p : Y × (ℝ × ℝ) => pt (ext (B p.1) p.2.1 + c) := continuous_pt.measurable.comp
      ((he.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add_const c)
    have m2 : Measurable fun p : Y × (ℝ × ℝ) => pt (ext (B p.1) p.2.2 + c) := continuous_pt.measurable.comp
      ((he.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).add_const c)
    exact (measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)).inter
      ((measurableSet_eq_fun m1 measurable_const).inter (measurableSet_eq_fun m2 measurable_const))
  have e : {y | ∃ s u : ℝ, s < u ∧ pt (ext (B y) s + c) = junk.start ∧ pt (ext (B y) u + c) = junk.finish} =
      {y | ∃ z : ℝ × ℝ, (y, z) ∈ {p : Y × (ℝ × ℝ) | p.2.1 < p.2.2 ∧ pt (ext (B p.1) p.2.1 + c) = junk.start ∧
        pt (ext (B p.1) p.2.2 + c) = junk.finish}} := by
    ext y; simp
  show NullMeasurableSet {y | ∃ s u : ℝ, s < u ∧ _} μ
  rw [e]
  exact nm_exists μ h

theorem nm_arc {F H : Y → Set ℂ} (hF : Code F) (hH : Code H) : NullMeasurableSet {y | Arc (F y) (H y)} μ := by
  letI : MeasurableSpace C(unitInterval, ℂ) := borel _
  have : BorelSpace C(unitInterval, ℂ) := ⟨rfl⟩
  have hinj : MeasurableSet {γ : C(unitInterval, ℂ) | Function.Injective γ} := by
    have e : {γ : C(unitInterval, ℂ) | Function.Injective γ} = (⋃ n : ℕ,
        {γ : C(unitInterval, ℂ) | ∃ p : {p : unitInterval × unitInterval // 1 / (n + 1 : ℝ) ≤ dist p.1 p.2},
          γ p.1.1 = γ p.1.2})ᶜ := by
      ext γ
      simp only [mem_setOf_eq, mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · rintro h n ⟨p, hp⟩ e
        rw [h e, dist_self] at hp
        have : (0:ℝ) < 1 / (n + 1) := by positivity
        linarith
      · intro h a b hab
        by_contra hne
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
        exact h n ⟨(a, b), hn.le⟩ hab
    rw [e]
    refine (MeasurableSet.iUnion fun n => IsClosed.measurableSet ?_).compl
    have : CompactSpace {p : unitInterval × unitInterval // 1 / (n + 1 : ℝ) ≤ dist p.1 p.2} :=
      isCompact_iff_compactSpace.1 (isClosed_le continuous_const continuous_dist).isCompact
    have hc : IsClosed {q : C(unitInterval, ℂ) ×
        {p : unitInterval × unitInterval // 1 / (n + 1 : ℝ) ≤ dist p.1 p.2} | q.1 q.2.1.1 = q.1 q.2.1.2} :=
      isClosed_eq (continuous_eval.comp (continuous_fst.prodMk (by fun_prop)))
        (continuous_eval.comp (continuous_fst.prodMk (by fun_prop)))
    have e2 : {γ : C(unitInterval, ℂ) | ∃ p : {p : unitInterval × unitInterval // 1 / (n + 1 : ℝ) ≤ dist p.1 p.2},
        γ p.1.1 = γ p.1.2} = Prod.fst '' {q : C(unitInterval, ℂ) ×
        {p : unitInterval × unitInterval // 1 / (n + 1 : ℝ) ≤ dist p.1 p.2} | q.1 q.2.1.1 = q.1 q.2.1.2} := by
      ext γ; simp
    rw [e2]
    exact isClosedMap_fst_of_compactSpace _ hc
  have hin : ∀ G : Y → Set ℂ, Code G →
      MeasurableSet {p : Y × C(unitInterval, ℂ) | ∀ u, p.2 u ∈ G p.1} := by
    intro G hG
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense unitInterval
    have e : {p : Y × C(unitInterval, ℂ) | ∀ u, p.2 u ∈ G p.1} =
        ⋂ u ∈ D, (fun p : Y × C(unitInterval, ℂ) => (p.1, p.2 u)) ⁻¹' {q | q.2 ∈ G q.1} := by
      ext p
      simp only [mem_setOf_eq, mem_iInter, mem_preimage]
      refine ⟨fun h u _ => h u, fun h u => ?_⟩
      have hcl : IsClosed (p.2 ⁻¹' G p.1) := (hG.closed p.1).preimage p.2.continuous
      exact hcl.closure_subset_iff.2 (fun v hv => h v hv) (hDd u)
    rw [e]
    refine MeasurableSet.biInter hDc fun u _ => ?_
    exact (measurable_fst.prodMk ((continuous_eval_const u).measurable.comp measurable_snd)) hG.mem
  have e : {y | Arc (F y) (H y)} = {y | ∃ γ, (y, γ) ∈
      (Prod.snd ⁻¹' {γ : C(unitInterval, ℂ) | Function.Injective γ} ∩
        ({p : Y × C(unitInterval, ℂ) | ∀ u, p.2 u ∈ F p.1} ∩ {p | ∀ u, p.2 u ∈ H p.1}))} := by
    ext y
    exact exists_congr fun γ => and_congr_right fun _ => forall_and
  rw [e]
  exact nm_exists μ ((measurable_snd hinj).inter ((hin F hF).inter (hin H hH)))

end Meas

/-! ### The crossing pairs -/

/-- The conditions of `AnnularCut.crossing`: width `m`, start points `q`, lower force point `f`, receiver angle `θ`,
turns `off` and receivers `(lo, hi)`. -/
def Cross (m : ℝ) (q : Bool → ℂ) (f : ℝ) (θ : ℝ → ℝ) (off lo hi : Bool → ℝ) (A : DirectedPair) : Prop :=
  ((∀ s : Bool, let B := if s then A.2 else A.1
      B.Simple ∧ B.start = pt (q s) ∧ B.finish ∈ pt '' {z : ℂ | z.re = m} ∧
        B.trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m}) ∧ B.firstTime (pt '' {z : ℂ | z.re = m}) = 1 ∧
        ∀ j : ℤ, ∀ e : Bool, pt (deck j (q e)) ∉ B.openTrace) ∧
    Disjoint (A.1.trace \ {A.1.start}) (pt '' (fun y : ℝ => y * Complex.I) '' Icc (f - fullTurn) f) ∧
    (∀ j : ℤ, let C := (line m A.1).translate j
      let D := (line m A.2).translate j
      C.lower D ∧ D.lower ((line m A.1).translate (j + 1)) ∧
        ¬ C.sharedAny D ∧ ¬ D.sharedAny ((line m A.1).translate (j + 1)))) ∧
  A.1.finish ∈ {z ∈ pt '' {z : ℂ | z.re = m} | θ (value z).im - off false ∈ Ioo (lo false) (hi false)} ∧
  A.2.finish ∈ {z ∈ pt '' {z : ℂ | z.re = m} | θ (value z).im - off true ∈ Ioo (lo true) (hi true)}

theorem mem_edge (m : ℝ) (w : Sph) : w ∈ pt '' {z : ℂ | z.re = m} ↔ w ≠ OnePoint.infty ∧ (value w).re = m := by
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨pt_ne z, hz⟩
  · rintro ⟨h, hr⟩; exact ⟨value w, hr, pt_value h⟩

theorem mem_closure_strip (m : ℝ) (w : Sph) : w ∈ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m}) ↔
    0 < m ∧ (w = OnePoint.infty ∨ (value w).re ∈ Icc 0 m) := by
  have hstrip : {z : ℂ | z.re ∈ Ioo 0 m} = Complex.re ⁻¹' Ioo 0 m := rfl
  rcases le_or_gt m 0 with hm | hm
  · have : {z : ℂ | z.re ∈ Ioo 0 m} = ∅ := by
      ext z
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1, h.2]
    rw [this, image_empty, closure_empty]
    simp [hm.not_gt]
  rw [and_iff_right hm]
  have hcl : closure {z : ℂ | z.re ∈ Ioo 0 m} = Complex.re ⁻¹' Icc 0 m := by
    rw [hstrip, Complex.closure_preimage_re, closure_Ioo hm.ne]
  constructor
  · intro h
    have hsub : IsClosed ({OnePoint.infty} ∪ pt '' (Complex.re ⁻¹' Icc 0 m)) := by
      have e : ({OnePoint.infty} ∪ pt '' (Complex.re ⁻¹' Icc 0 m) : Set Sph)ᶜ =
          pt '' (Complex.re ⁻¹' Icc 0 m)ᶜ := by
        ext v
        induction v using OnePoint.rec with
        | infty =>
          simp only [mem_compl_iff, mem_union, mem_singleton_iff, true_or, not_true, false_iff]
          rintro ⟨z, _, hz⟩; exact pt_ne z hz
        | coe z =>
          have h1 : (z : Sph) ≠ OnePoint.infty := OnePoint.coe_ne_infty z
          have h2 : ∀ S : Set ℂ, (z : Sph) ∈ pt '' S ↔ z ∈ S := fun S => pt_injective.mem_set_image
          simp only [mem_compl_iff, mem_union, mem_singleton_iff, h1, false_or, h2]
      refine isOpen_compl_iff.1 ?_
      rw [e]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (isClosed_Icc.preimage Complex.continuous_re).isOpen_compl
    have : w ∈ {OnePoint.infty} ∪ pt '' (Complex.re ⁻¹' Icc 0 m) := by
      refine closure_minimal ?_ hsub h
      rintro _ ⟨z, hz, rfl⟩
      exact Or.inr ⟨z, Ioo_subset_Icc_self hz, rfl⟩
    rcases this with h | ⟨z, hz, rfl⟩
    · exact Or.inl h
    · exact Or.inr hz
  · have hinf : (OnePoint.infty : Sph) ∈ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m}) := by
      have ht : Tendsto (fun n : ℕ => pt (((m/2 : ℝ) : ℂ) + (n:ℝ) * Complex.I)) atTop (𝓝 OnePoint.infty) := by
        have h' : Tendsto (fun n : ℕ => ((m/2 : ℝ) : ℂ) + (n:ℝ) * Complex.I) atTop (coclosedCompact ℂ) := by
          rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
          refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
          refine le_trans ?_ (Complex.abs_im_le_norm _)
          simp
        exact OnePoint.tendsto_coe_infty.comp h'
      refine mem_closure_of_tendsto ht (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)
      show (((m/2 : ℝ) : ℂ) + (n:ℝ) * Complex.I).re ∈ Ioo 0 m
      simp [hm]
    rintro (rfl | h)
    · exact hinf
    by_cases hw : w = OnePoint.infty
    · exact hw ▸ hinf
    rw [← pt_value hw]
    refine image_closure_subset_closure_image continuous_pt ⟨_, ?_, rfl⟩
    rw [hcl]; exact h

theorem firstTime_eq_one (B : Curve) (E : Set Sph) :
    B.firstTime E = 1 ↔ ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → B.run t ∈ E → t = 1 := by
  have hbd : BddBelow (insert 1 {t ∈ unitInterval | B.run t ∈ E}) := by
    refine ⟨0, fun t ht => ?_⟩
    rcases ht with rfl | ht
    · exact zero_le_one
    · exact ht.1.1
  unfold Curve.firstTime
  constructor
  · intro h t ht hE
    have := csInf_le hbd (mem_insert_of_mem _ ⟨ht, hE⟩)
    rw [h] at this
    exact le_antisymm ht.2 this
  · intro h
    refine le_antisymm (csInf_le hbd (mem_insert _ _)) (le_csInf (insert_nonempty _ _) fun t ht => ?_)
    rcases ht with rfl | ⟨ht, hE⟩
    · exact le_rfl
    · exact (h t ht hE).ge

/-- **The crossing pairs are universally measurable**, jointly in Borel data. -/
theorem nm_cross {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {m f : X → ℝ} {q : X → Bool → ℂ}
    {θ : X → ℝ → ℝ} {off lo hi : X → Bool → ℝ} (hm : Measurable m) (hf : Measurable f)
    (hq : ∀ s, Measurable fun x => q x s) (hq0 : ∀ x s, (q x s).re = 0)
    (hθ : Measurable fun p : X × ℝ => θ p.1 p.2) (hoff : ∀ s, Measurable fun x => off x s)
    (hlo : ∀ s, Measurable fun x => lo x s) (hhi : ∀ s, Measurable fun x => hi x s)
    (μ : Measure (X × DirectedPair)) [IsFiniteMeasure μ] :
    NullMeasurableSet {p | Cross (m p.1) (q p.1) (f p.1) (θ p.1) (off p.1) (lo p.1) (hi p.1) p.2} μ := by
  set Y := X × DirectedPair with hY
  set B : Bool → Y → Curve := fun s p => if s then p.2.2 else p.2.1 with hBdef
  have hB : ∀ s, Measurable (B s) := by
    intro s
    cases s
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd
  have hm' : Measurable fun p : Y => m p.1 := hm.comp measurable_fst
  have hrun : ∀ s, Measurable fun z : Y × ℝ => (B s z.1).run z.2 := fun s =>
    measurable_run.comp (((hB s).comp measurable_fst).prodMk measurable_snd)
  have hend : ∀ s (t : ℝ), Measurable fun p : Y => (B s p).run t := fun s t =>
    measurable_run.comp ((hB s).prodMk (measurable_const (a := t)))
  have hsimple : ∀ s, NullMeasurableSet {p : Y | (B s p).Simple} μ := by
    intro s
    have e : {p : Y | (B s p).Simple} = {p | ∀ z : ℝ × ℝ, z.1 ∈ Icc (0:ℝ) 1 → z.2 ∈ Icc (0:ℝ) 1 →
        (B s p).run z.1 = (B s p).run z.2 → z.1 = z.2} := by
      ext p
      exact ⟨fun h z h1 h2 he => h h1 h2 he, fun h a ha b hb he => h (a, b) ha hb he⟩
    rw [e]
    refine nm_forall μ ?_
    have r1 : Measurable fun z : Y × (ℝ × ℝ) => (B s z.1).run z.2.1 :=
      (hrun s).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have r2 : Measurable fun z : Y × (ℝ × ℝ) => (B s z.1).run z.2.2 :=
      (hrun s).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have a : MeasurableSet {z : Y × (ℝ × ℝ) | z.2.1 ∈ Icc (0:ℝ) 1} :=
      (measurable_fst.comp measurable_snd) measurableSet_Icc
    have b : MeasurableSet {z : Y × (ℝ × ℝ) | z.2.2 ∈ Icc (0:ℝ) 1} :=
      (measurable_snd.comp measurable_snd) measurableSet_Icc
    have c : MeasurableSet {z : Y × (ℝ × ℝ) | (B s z.1).run z.2.1 = (B s z.1).run z.2.2} :=
      measurableSet_eq_fun r1 r2
    have d : MeasurableSet {z : Y × (ℝ × ℝ) | z.2.1 = z.2.2} :=
      measurableSet_eq_fun (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
    exact ((a.inter (b.inter c)).diff d).congr (by
      ext z; simp only [mem_diff, mem_inter_iff, mem_setOf_eq, Classical.not_imp, and_assoc] <;> exact Iff.rfl)
  have hstart : ∀ s, MeasurableSet {p : Y | (B s p).start = pt (q p.1 s)} := fun s =>
    measurableSet_eq_fun (hend s 0) (continuous_pt.measurable.comp ((hq s).comp measurable_fst))
  have hfin : ∀ s, MeasurableSet {p : Y | (B s p).finish ∈ pt '' {z : ℂ | z.re = m p.1}} := by
    intro s
    simp only [mem_edge]
    exact ((hend s 1) (measurableSet_singleton _)).compl.inter
      (measurableSet_eq_fun (Complex.measurable_re.comp (measurable_value.comp (hend s 1))) hm')
  have htr : ∀ s, NullMeasurableSet
      {p : Y | (B s p).trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 (m p.1)})} μ := by
    intro s
    have e : {p : Y | (B s p).trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 (m p.1)})} =
        {p | ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → 0 < m p.1 ∧
          ((B s p).run t = OnePoint.infty ∨ (value ((B s p).run t)).re ∈ Icc 0 (m p.1))} := by
      ext p
      simp only [← mem_closure_strip]
      exact ⟨fun h t ht => h ⟨t, ht, rfl⟩, fun h _ ⟨t, ht, e⟩ => e ▸ h t ht⟩
    rw [e]
    refine nm_forall μ ?_
    have a : MeasurableSet {z : Y × ℝ | z.2 ∈ Icc (0:ℝ) 1} := measurable_snd measurableSet_Icc
    have b : MeasurableSet {z : Y × ℝ | 0 < m z.1.1} :=
      measurableSet_lt measurable_const (hm'.comp measurable_fst)
    have c : MeasurableSet {z : Y × ℝ | (B s z.1).run z.2 = OnePoint.infty} :=
      (hrun s) (measurableSet_singleton _)
    have r : Measurable fun z : Y × ℝ => (value ((B s z.1).run z.2)).re :=
      Complex.measurable_re.comp (measurable_value.comp (hrun s))
    have d : MeasurableSet {z : Y × ℝ | (value ((B s z.1).run z.2)).re ∈ Icc 0 (m z.1.1)} :=
      (measurableSet_le measurable_const r).inter (measurableSet_le r (hm'.comp measurable_fst))
    exact (a.diff (b.inter (c.union d))).congr (by
      ext z; simp only [mem_diff, mem_inter_iff, mem_union, mem_setOf_eq, Classical.not_imp] <;> exact Iff.rfl)
  have hfirst : ∀ s, NullMeasurableSet
      {p : Y | (B s p).firstTime (pt '' {z : ℂ | z.re = m p.1}) = 1} μ := by
    intro s
    simp only [firstTime_eq_one, mem_edge]
    refine nm_forall μ ?_
    have a : MeasurableSet {z : Y × ℝ | z.2 ∈ Icc (0:ℝ) 1} := measurable_snd measurableSet_Icc
    have b : MeasurableSet {z : Y × ℝ | (B s z.1).run z.2 ≠ OnePoint.infty} :=
      ((hrun s) (measurableSet_singleton _)).compl
    have c : MeasurableSet {z : Y × ℝ | (value ((B s z.1).run z.2)).re = m z.1.1} :=
      measurableSet_eq_fun (Complex.measurable_re.comp (measurable_value.comp (hrun s)))
        (hm'.comp measurable_fst)
    have d : MeasurableSet {z : Y × ℝ | z.2 = 1} := measurable_snd (measurableSet_singleton 1)
    exact ((a.inter (b.inter c)).diff d).congr (by
      ext z; simp only [mem_diff, mem_inter_iff, mem_setOf_eq, Classical.not_imp, and_assoc] <;> exact Iff.rfl)
  have hopen : ∀ s (j : ℤ) (e : Bool), NullMeasurableSet {p : Y | pt (deck j (q p.1 e)) ∉ (B s p).openTrace} μ := by
    intro s j e
    have e' : {p : Y | pt (deck j (q p.1 e)) ∉ (B s p).openTrace} =
        {p | ∀ t : ℝ, t ∈ Ioo (0:ℝ) 1 → (B s p).run t ≠ pt (deck j (q p.1 e))} := by
      ext p
      exact ⟨fun h t ht he => h ⟨t, ht, he⟩, fun h ⟨t, ht, he⟩ => h t ht he⟩
    rw [e']
    refine nm_forall μ ?_
    have a : MeasurableSet {z : Y × ℝ | z.2 ∈ Ioo (0:ℝ) 1} := measurable_snd measurableSet_Ioo
    have hd : Measurable fun z : ℂ => deck j z := by unfold deck; fun_prop
    have c : MeasurableSet {z : Y × ℝ | (B s z.1).run z.2 = pt (deck j (q z.1.1 e))} :=
      measurableSet_eq_fun (hrun s) (continuous_pt.measurable.comp (hd.comp
        ((hq e).comp (measurable_fst.comp measurable_fst))))
    exact (a.inter c).congr (by
      ext z; simp only [mem_inter_iff, mem_setOf_eq, Classical.not_imp, not_not] <;> exact Iff.rfl)
  have hdisj : NullMeasurableSet {p : Y | Disjoint (p.2.1.trace \ {p.2.1.start})
      (pt '' (fun y : ℝ => y * Complex.I) '' Icc (f p.1 - fullTurn) (f p.1))} μ := by
    have seg : ∀ (w : Sph) (a b : ℝ), w ∈ pt '' (fun y : ℝ => y * Complex.I) '' Icc a b ↔
        w ≠ OnePoint.infty ∧ (value w).re = 0 ∧ (value w).im ∈ Icc a b := by
      intro w a b
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨pt_ne _, by simp [value_pt], by simpa [value_pt] using hy⟩
      · rintro ⟨h, hr, hi⟩
        refine ⟨value w, ⟨(value w).im, hi, ?_⟩, pt_value h⟩
        apply Complex.ext <;> simp [hr]
    have e : {p : Y | Disjoint (p.2.1.trace \ {p.2.1.start})
        (pt '' (fun y : ℝ => y * Complex.I) '' Icc (f p.1 - fullTurn) (f p.1))} =
        {p | ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → (B false p).run t ≠ (B false p).run 0 →
          ¬ ((B false p).run t ≠ OnePoint.infty ∧ (value ((B false p).run t)).re = 0 ∧
            (value ((B false p).run t)).im ∈ Icc (f p.1 - fullTurn) (f p.1))} := by
      ext p
      simp only [← seg]
      show Disjoint _ _ ↔ ∀ t : ℝ, _
      rw [disjoint_left]
      exact ⟨fun h t ht hne => h ⟨⟨t, ht, rfl⟩, hne⟩,
        fun h w ⟨⟨t, ht, e⟩, hne⟩ => e ▸ h t ht (e.symm ▸ hne)⟩
    rw [e]
    refine nm_forall μ ?_
    have a : MeasurableSet {z : Y × ℝ | z.2 ∈ Icc (0:ℝ) 1} := measurable_snd measurableSet_Icc
    have b : MeasurableSet {z : Y × ℝ | (B false z.1).run z.2 = (B false z.1).run 0} :=
      measurableSet_eq_fun (hrun false) ((hend false 0).comp measurable_fst)
    have c : MeasurableSet {z : Y × ℝ | (B false z.1).run z.2 = OnePoint.infty} :=
      (hrun false) (measurableSet_singleton _)
    have hv : Measurable fun z : Y × ℝ => value ((B false z.1).run z.2) := measurable_value.comp (hrun false)
    have d : MeasurableSet {z : Y × ℝ | (value ((B false z.1).run z.2)).re = 0} :=
      measurableSet_eq_fun (Complex.measurable_re.comp hv) measurable_const
    have hf' : Measurable fun z : Y × ℝ => f z.1.1 := hf.comp (measurable_fst.comp measurable_fst)
    have g : MeasurableSet {z : Y × ℝ | (value ((B false z.1).run z.2)).im ∈
        Icc (f z.1.1 - fullTurn) (f z.1.1)} :=
      (measurableSet_le (hf'.sub_const _) (Complex.measurable_im.comp hv)).inter
        (measurableSet_le (Complex.measurable_im.comp hv) hf')
    exact ((a.diff b).inter (c.compl.inter (d.inter g))).congr (by
      ext z; simp only [mem_diff, mem_inter_iff, mem_compl_iff, mem_setOf_eq, Classical.not_imp, not_not,
        and_assoc] <;> exact Iff.rfl)
  have hcode : ∀ s (j : ℤ), Code fun p : Y => lineSet (B s p) (fullTurn * j * Complex.I) := fun s j =>
    code_line (hB s) _
  have hrange : ∀ (a : ℝ) (C : Curve) (j : ℤ),
      range ((line a C).translate j).pos = lineSet C (fullTurn * j * Complex.I) := fun _ _ _ => rfl
  have hinf : ∀ s, MeasurableSet {p : Y | (OnePoint.infty : Sph) ∈ (B s p).trace} := fun s =>
    ((hB s).prodMk (measurable_const (a := (OnePoint.infty : Sph)))) IGBlueprint.Lib.N5_3.measurable_tracePoint
  have hshare : ∀ (s t : Bool) (i k : ℤ), NullMeasurableSet {p : Y |
      ((OnePoint.infty : Sph) ∈ (B s p).trace ∧ (OnePoint.infty : Sph) ∈ (B t p).trace) ∨
      ((OnePoint.infty : Sph) ∈ (B s p).trace ∧ Junked (lineSet (B t p) (fullTurn * k * Complex.I))) ∨
      ((OnePoint.infty : Sph) ∈ (B t p).trace ∧ Ahead (B s p) (fullTurn * i * Complex.I)) ∨
      Arc (lineSet (B s p) (fullTurn * i * Complex.I)) (lineSet (B t p) (fullTurn * k * Complex.I))} μ := by
    intro s t i k
    exact ((hinf s).inter (hinf t)).nullMeasurableSet.union
      (((hinf s).nullMeasurableSet.inter (nm_junked μ (hcode t k))).union
      (((hinf t).nullMeasurableSet.inter (nm_ahead μ (hB s) _)).union
      (nm_arc μ (hcode s i) (hcode t k))))
  have hrec : ∀ s, MeasurableSet {p : Y | (B s p).finish ∈
      {z ∈ pt '' {z : ℂ | z.re = m p.1} | θ p.1 (value z).im - off p.1 s ∈ Ioo (lo p.1 s) (hi p.1 s)}} := by
    intro s
    have hv : Measurable fun p : Y => θ p.1 (value (B s p).finish).im - off p.1 s :=
      (hθ.comp (measurable_fst.prodMk (Complex.measurable_im.comp (measurable_value.comp (hend s 1))))).sub
        ((hoff s).comp measurable_fst)
    exact (hfin s).inter ((measurableSet_lt ((hlo s).comp measurable_fst) hv).inter
      (measurableSet_lt hv ((hhi s).comp measurable_fst)))
  have hbasic : ∀ s, NullMeasurableSet {p : Y | (B s p).Simple ∧ (B s p).start = pt (q p.1 s) ∧
      (B s p).finish ∈ pt '' {z : ℂ | z.re = m p.1} ∧
      (B s p).trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 (m p.1)}) ∧
      (B s p).firstTime (pt '' {z : ℂ | z.re = m p.1}) = 1 ∧
      ∀ j : ℤ, ∀ e : Bool, pt (deck j (q p.1 e)) ∉ (B s p).openTrace} μ := by
    intro s
    refine (hsimple s).inter ((hstart s).nullMeasurableSet.inter ((hfin s).nullMeasurableSet.inter
      ((htr s).inter ((hfirst s).inter ?_))))
    exact (NullMeasurableSet.iInter fun j : ℤ => NullMeasurableSet.iInter fun e : Bool => hopen s j e).congr
      (Filter.Eventually.of_forall fun p => propext
        ⟨fun h j e => mem_iInter.1 (mem_iInter.1 h j) e,
          fun h => mem_iInter.2 fun j => mem_iInter.2 fun e => h j e⟩)
  set L : ℤ → Set Y := fun j => {p | LowerSets (lineSet (B false p) (fullTurn * j * Complex.I))
      (lineSet (B true p) (fullTurn * j * Complex.I)) ∧
    LowerSets (lineSet (B true p) (fullTurn * j * Complex.I))
      (lineSet (B false p) (fullTurn * (j + 1 : ℤ) * Complex.I))} with hL
  set S : Bool → Bool → ℤ → ℤ → Set Y := fun s t i k => {p |
      ((OnePoint.infty : Sph) ∈ (B s p).trace ∧ (OnePoint.infty : Sph) ∈ (B t p).trace) ∨
      ((OnePoint.infty : Sph) ∈ (B s p).trace ∧ Junked (lineSet (B t p) (fullTurn * k * Complex.I))) ∨
      ((OnePoint.infty : Sph) ∈ (B t p).trace ∧ Ahead (B s p) (fullTurn * i * Complex.I)) ∨
      Arc (lineSet (B s p) (fullTurn * i * Complex.I)) (lineSet (B t p) (fullTurn * k * Complex.I))} with hS
  set Basic : Set Y := {p | ∀ s : Bool, (B s p).Simple ∧ (B s p).start = pt (q p.1 s) ∧
      (B s p).finish ∈ pt '' {z : ℂ | z.re = m p.1} ∧
      (B s p).trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 (m p.1)}) ∧
      (B s p).firstTime (pt '' {z : ℂ | z.re = m p.1}) = 1 ∧
      ∀ j : ℤ, ∀ e : Bool, pt (deck j (q p.1 e)) ∉ (B s p).openTrace} with hBasic
  set R : Bool → Set Y := fun s => {p | (B s p).finish ∈
      {z ∈ pt '' {z : ℂ | z.re = m p.1} | θ p.1 (value z).im - off p.1 s ∈ Ioo (lo p.1 s) (hi p.1 s)}} with hR
  have good : ∀ p ∈ Basic, ∀ s, Good (m p.1) (B s p) := by
    intro p hp s
    obtain ⟨h1, h2, h3, h4, -, -⟩ := hp s
    rw [mem_edge] at h3
    have h2' : value (B s p).start = q p.1 s := by rw [h2]; rfl
    have hcl : ∀ t ∈ Icc (0:ℝ) 1, 0 < m p.1 ∧ ((B s p).run t = OnePoint.infty ∨
        (value ((B s p).run t)).re ∈ Icc 0 (m p.1)) := fun t ht =>
      (mem_closure_strip _ _).1 (h4 ⟨t, ht, rfl⟩)
    exact ⟨h1, h2 ▸ pt_ne _, h3.1, h2' ▸ hq0 p.1 s, h3.2, (hcl 0 ⟨le_rfl, zero_le_one⟩).1.le,
      fun t ht hne => (hcl t ht).2.resolve_left hne⟩
  have main : {p : Y | Cross (m p.1) (q p.1) (f p.1) (θ p.1) (off p.1) (lo p.1) (hi p.1) p.2} =
      (Basic ∩ ({p | Disjoint (p.2.1.trace \ {p.2.1.start})
          (pt '' (fun y : ℝ => y * Complex.I) '' Icc (f p.1 - fullTurn) (f p.1))} ∩
        ⋂ j : ℤ, L j ∩ ((S false true j j)ᶜ ∩ (S true false j (j + 1))ᶜ))) ∩ (R false ∩ R true) := by
    ext p
    have step : p ∈ Basic → ∀ j : ℤ,
        (((line (m p.1) p.2.1).translate j).lower ((line (m p.1) p.2.2).translate j) ∧
          ((line (m p.1) p.2.2).translate j).lower ((line (m p.1) p.2.1).translate (j + 1)) ∧
          ¬ ((line (m p.1) p.2.1).translate j).sharedAny ((line (m p.1) p.2.2).translate j) ∧
          ¬ ((line (m p.1) p.2.2).translate j).sharedAny ((line (m p.1) p.2.1).translate (j + 1)) ↔
        p ∈ L j ∩ ((S false true j j)ᶜ ∩ (S true false j (j + 1))ᶜ)) := by
      intro hp j
      have g0 : Good (m p.1) p.2.1 := good p hp false
      have g1 : Good (m p.1) p.2.2 := good p hp true
      rw [lower_iff, lower_iff, sharedAny_iff g0 g1, sharedAny_iff g1 g0]
      simp only [hrange]
      exact (and_assoc).symm
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
      have hb : p ∈ Basic := h1
      exact ⟨⟨hb, h2, mem_iInter.2 fun j => (step hb j).1 (h3 j)⟩, h4, h5⟩
    · rintro ⟨⟨hb, h2, h3⟩, h4, h5⟩
      exact ⟨⟨hb, h2, fun j => (step hb j).2 (mem_iInter.1 h3 j)⟩, h4, h5⟩
  rw [main]
  refine (NullMeasurableSet.inter ?_ (hdisj.inter (NullMeasurableSet.iInter fun j => ?_))).inter
    ((hrec false).nullMeasurableSet.inter (hrec true).nullMeasurableSet)
  · rw [hBasic, setOf_forall]
    exact NullMeasurableSet.iInter hbasic
  · exact ((nm_lower μ (hcode false j) (hcode true j)).inter
      (nm_lower μ (hcode true j) (hcode false (j + 1)))).inter
      ((hshare false true j j).compl.inter (hshare true false j (j + 1)).compl)

end

end IGBlueprint.Lib.N79_1Cross
