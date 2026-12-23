import IGBlueprint.Lib.N65_1FinStp

/-!
# Node 65.1: the side of the real point

`over_near`: on an interval over the trace the times are monotone, so next to each point there are earlier and later times. `side_of`: a real point of the
line, which is seen at a later time from the side `σ` in the middle of the trace, lies on the other side. The proof looks from a restart at a time `t'`
shortly before: from there the points over earlier times are real points of the side `σ`, arbitrarily close to the root, and they lie beyond every real point
of this side which the line visits.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap zip_plate trace_eta pt_zip)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_8Fin (later)
open QuantumZipper (Hbar)

variable {w : Word} {a : Stage} {σ : Side}

/-- The time function on an interval over the trace. -/
theorem over_time (h : Reg w a) {t₁ : ℝ≥0} (h0 : 0 < t₁) (hl : (t₁ : ℝ≥0∞) ≤ a.life) {l r : ℝ} (hO : Over a t₁ (Ioo l r)) :
    ∃ τ : ℝ → ℝ≥0, (∀ x ∈ Ioo l r, τ x ≤ t₁ ∧ zipMap a t₁ x = a.η (τ x)) ∧ ContinuousOn τ (Ioo l r) ∧ InjOn τ (Ioo l r) := by
  choose! τ hτ hτe using hO.into
  have hinj : InjOn a.η (Icc 0 t₁) := h.inj.mono fun s hs => (ENNReal.coe_le_coe.2 hs.2).trans hl
  refine ⟨τ, fun x hx => ⟨(hτ x hx).2, (hτe x hx).symm⟩, ?_, fun x hx y hy hxy => hO.inj hx hy (by
    show zipMap a t₁ x = zipMap a t₁ y
    rw [← hτe x hx, ← hτe y hy, hxy])⟩
  have hf : ContinuousOn (fun x : ℝ => zipMap a t₁ x) (Ioo l r) :=
    (zip_plate h h0 hl).cont.comp Complex.continuous_ofReal.continuousOn fun x _ => N59_1Fin.real_mem x
  have hemb : Topology.IsClosedEmbedding (fun s : Icc (0:ℝ≥0) t₁ => a.η s) :=
    Continuous.isClosedEmbedding (h.cont.comp continuous_subtype_val) fun s t hst => Subtype.ext (hinj s.2 t.2 hst)
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous fun x : Ioo l r => (⟨τ x, hτ x x.2⟩ : Icc (0:ℝ≥0) t₁) := by
    refine hemb.isInducing.continuous_iff.2 ?_
    exact (continuousOn_iff_continuous_domRestrict.1 hf).congr fun x => (hτe x x.2).symm
  exact continuous_subtype_val.comp h1

/-- Next to each point there are earlier and later times. -/
theorem near_times {τ : ℝ → ℝ≥0} {l r : ℝ} (hc : ContinuousOn τ (Ioo l r)) (hi : InjOn τ (Ioo l r)) {p : ℝ} (hp : p ∈ Ioo l r) {δ : ℝ} (hδ : 0 < δ) :
    (∃ y ∈ Ioo l r, |y - p| < δ ∧ τ y < τ p) ∧ ∃ y ∈ Ioo l r, |y - p| < δ ∧ τ p < τ y := by
  obtain ⟨y₁, h1, h2⟩ := exists_between (max_lt hp.1 (show p - δ < p by linarith))
  obtain ⟨y₂, h3, h4⟩ := exists_between (lt_min hp.2 (show p < p + δ by linarith))
  have m1 : y₁ ∈ Ioo l r := ⟨(le_max_left _ _).trans_lt h1, h2.trans hp.2⟩
  have m2 : y₂ ∈ Ioo l r := ⟨hp.1.trans h3, h4.trans_le (min_le_left _ _)⟩
  have d1 : |y₁ - p| < δ := by
    have := (le_max_right l (p-δ)).trans_lt h1
    rw [abs_lt]; constructor <;> linarith
  have d2 : |y₂ - p| < δ := by
    have := h4.trans_le (min_le_right r (p+δ))
    rw [abs_lt]; constructor <;> linarith
  rcases hc.strictMonoOn_of_injOn_Ioo (hp.1.trans hp.2) hi with hm | hm
  · exact ⟨⟨y₁, m1, d1, hm m1 hp h2⟩, y₂, m2, d2, hm hp m2 h3⟩
  · exact ⟨⟨y₂, m2, d2, hm hp m2 h3⟩, y₁, m1, d1, hm m1 hp h2⟩

/-- A point off the trace has one real preimage. -/
theorem real_unique {f : SphereMap} {q : Curve} (g : Geo f q) (hf : q.finish ∈ q.trace) {x x' : ℝ}
    (he : f (realPt x) = f (realPt x')) (hn : f (realPt x) ∉ q.trace) : x = x' := by
  have hne : ∀ z : ℝ, f (realPt z) ∉ q.trace → z ≠ 0 := fun z hz e => by
    subst e; exact hz (by rw [show realPt 0 = pt 0 by simp [realPt], g.tip]; exact hf)
  obtain ⟨s, hs⟩ := N42_1Fin.exists_side (hne x hn)
  obtain ⟨s', hs'⟩ := N42_1Fin.exists_side (hne x' (he ▸ hn))
  obtain ⟨y, hy, e⟩ := (g.bd s x hs).resolve_left hn
  obtain ⟨y', hy', e'⟩ := (g.bd s' x' hs').resolve_left (he ▸ hn)
  have h1 : y = y' := N7_3Fin.realPt_inj (e.symm.trans (he.trans e'))
  subst h1
  obtain rfl : s = s' := N42_1Fin.side_unique hy hy'
  have hny : realPt y ∉ q.trace := e ▸ hn
  rcases lt_trichotomy (s.sign * x) (s.sign * x') with h2 | h2 | h2
  · obtain ⟨z, h3, -, h4⟩ := g.mono s x hs x' h2 y e hny
    exact absurd (N7_3Fin.realPt_inj (e'.symm.trans h3)) (fun e => by rw [e] at h4; exact lt_irrefl _ h4)
  · exact mul_left_cancel₀ (by cases s <;> simp [Side.sign]) h2
  · obtain ⟨z, h3, -, h4⟩ := g.mono s x' hs' x h2 y e' hny
    exact absurd (N7_3Fin.realPt_inj (e.symm.trans h3)) (fun e => by rw [e] at h4; exact lt_irrefl _ h4)

/-- **The real point is on the other side.** -/
theorem side_of (h : Reg w a) {T t₁ : ℝ≥0} (hT : T < t₁) (hl : (t₁ : ℝ≥0∞) < a.life) (him : (a.η T).im = 0) {p₀ r : ℝ}
    (he₀ : zipMap a t₁ p₀ = a.η T) (hσ : p₀ ∈ σ.ray) (hr : 0 < r) (hO : Over a t₁ (Ioo (p₀-r) (p₀+r)))
    (hG : ∀ t₂ < T, ∃ t', t₂ < t' ∧ t' < T ∧ Rst a (later a w t') t' ∧ Reg (a.reword w t') (later a w t')) : ∃ x ∈ σ.opp.ray, a.η T = (x:ℝ) := by
  -- a smaller interval on the side `σ`
  have hsub : Ioo (p₀ - min r |p₀|) (p₀ + min r |p₀|) ⊆ Ioo (p₀-r) (p₀+r) :=
    Ioo_subset_Ioo (by linarith [min_le_left r |p₀|]) (by linarith [min_le_left r |p₀|])
  obtain ⟨r', hr', hrσ, hO'⟩ : ∃ r' > 0, (∀ y ∈ Ioo (p₀-r') (p₀+r'), y ∈ σ.ray) ∧ Over a t₁ (Ioo (p₀-r') (p₀+r')) := by
    refine ⟨min r |p₀|, lt_min hr (abs_pos.2 fun e => by rw [e] at hσ; simp [Side.ray] at hσ), fun y hy => ?_,
      ⟨hO.inj.mono hsub, fun x hx => hO.into x (hsub hx)⟩⟩
    have h1 : |y - p₀| < |p₀| := (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩ : |y - p₀| < min r |p₀|).trans_le (min_le_right _ _)
    have h2 : |p₀| = σ.sign * p₀ := N42_1Fin.abs_ray hσ
    have h3 : |σ.sign * (y - p₀)| < σ.sign * p₀ := by rw [abs_mul, N29_4Fin.abs_sign, one_mul, ← h2]; exact h1
    show 0 < σ.sign * y
    have := (abs_lt.1 h3).1
    linarith
  have ht0 : 0 < t₁ := pos_of_gt hT
  obtain ⟨τ, hτ, hτc, hτi⟩ := over_time h ht0 hl.le hO'
  have hp₀ : p₀ ∈ Ioo (p₀-r') (p₀+r') := by constructor <;> linarith
  have hin : ∀ {s s' : ℝ≥0}, s ≤ t₁ → s' ≤ t₁ → a.η s = a.η s' → s = s' := fun hs hs' e =>
    h.inj ((ENNReal.coe_le_coe.2 hs).trans hl.le) ((ENNReal.coe_le_coe.2 hs').trans hl.le) e
  have eT : τ p₀ = T := hin (hτ _ hp₀).1 hT.le ((hτ _ hp₀).2.symm.trans he₀)
  -- the restart shortly before `T`
  obtain ⟨⟨y₀, hy₀, -, hys⟩, -⟩ := near_times hτc hτi hp₀ hr'
  obtain ⟨t', h1, h2, R, hb⟩ := hG (τ y₀) (eT ▸ hys)
  have ht' : 0 < t' := pos_of_gt h1
  obtain ⟨p₁, hp₁, e₁⟩ : ∃ p₁ ∈ Ioo (p₀-r') (p₀+r'), τ p₁ = t' :=
    isPreconnected_Ioo.intermediate_value hy₀ hp₀ hτc ⟨h1.le, by rw [eT]; exact h2.le⟩
  set b := later a w t' with hbd
  have hu : 0 < t₁ - t' := tsub_pos_of_lt (h2.trans hT)
  have hadd : t' + (t₁ - t') = t₁ := add_tsub_cancel_of_le (h2.trans hT).le
  have hbl : ((t₁ - t' : ℝ≥0) : ℝ≥0∞) ≤ b.life := N59_1Fin.later_le R (by rw [hadd]; exact hl.le)
  have hcomp : ∀ y : ℝ, zipMap a t₁ y = zipMap a t' (zipMap b (t₁ - t') y) := fun y => by
    have := N59_1Fin.zip_comp h R hb hu hbl _ (N59_1Fin.real_mem y)
    rwa [hadd] at this
  have g := hb.geo hu hbl
  have g' := h.geo ht' ((ENNReal.coe_le_coe.2 (h2.trans hT).le).trans hl.le)
  have hbtip := fun s => N59_1Fin.later_tip R s
  have hfin' : (a.segment t').finish ∈ (a.segment t').trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hreal : ∀ z ∈ Hbar, (zipMap a t' z).im = 0 → z = ((z.re : ℝ) : ℂ) := fun z hz h0 => by
    have h3 : z.im = 0 := by
      by_contra h4
      have h5 : z ∈ QuantumZipper.H := lt_of_le_of_ne (show (0:ℝ) ≤ z.im from hz) (Ne.symm h4)
      have h6 : 0 < (zipMap a t' z).im := (zip_plate h ht' ((ENNReal.coe_le_coe.2 (h2.trans hT).le).trans hl.le)).up h5
      rw [h0] at h6; exact lt_irrefl _ h6
    exact Complex.ext (by simp) (by simp [h3])
  have hoff : ∀ s, t' < s → s ≤ t₁ → a.η s ∉ a.η '' Icc 0 t' := by
    rintro s hs hs1 ⟨s', hs', e⟩
    exact absurd (hin (hs'.2.trans (h2.trans hT).le) hs1 e ▸ hs'.2) (not_le.2 hs)
  have hbar : ∀ s, b.η s ∈ Hbar := fun s => N63_6Fin.eta_bar hb s
  -- points over later times come from the later line
  have late : ∀ y ∈ Ioo (p₀-r') (p₀+r'), t' < τ y → zipMap b (t₁ - t') y = b.η (τ y - t') := by
    intro y hy hty
    have hyt := hτ y hy
    have hsa : t' + (τ y - t') = τ y := add_tsub_cancel_of_le hty.le
    rcases g.bd σ y (hrσ y hy) with h3 | ⟨v, hv, h3⟩
    · rw [show realPt y = pt (y:ℂ) from rfl, ← pt_zip g (N59_1Fin.real_mem y)] at h3
      obtain ⟨s, hs, h4⟩ := (trace_eta hb hu).1 h3
      have h5 : τ y = t' + s := by
        refine hin hyt.1 (by rw [← hadd]; exact add_le_add_right hs.2 _) ?_
        rw [← hyt.2, hcomp, ← h4, hbtip]
      rw [h5, add_tsub_cancel_left]; exact h4.symm
    · -- a real point which is not visited
      rw [show realPt y = pt (y:ℂ) from rfl, ← pt_zip g (N59_1Fin.real_mem y)] at h3
      have h4 : zipMap b (t₁ - t') y = v := OnePoint.coe_injective h3
      have e1 : zipMap a t' v = a.η (τ y) := by rw [← h4, ← hcomp, hyt.2]
      have e2 : zipMap a t' (b.η (τ y - t')) = a.η (τ y) := by rw [hbtip, hsa]
      have ho1 := hoff _ hty hyt.1
      have him2 : (a.η (τ y)).im = 0 := by
        rcases g'.bd σ v hv with h5 | ⟨z, -, h5⟩
        · rw [show realPt v = pt (v:ℂ) from rfl, ← pt_zip g' (N59_1Fin.real_mem v), e1] at h5
          exact absurd ((trace_eta h ht').1 h5) ho1
        · rw [show realPt v = pt (v:ℂ) from rfl, ← pt_zip g' (N59_1Fin.real_mem v), e1] at h5
          rw [OnePoint.coe_injective h5, ofReal_im]
      have h6 := hreal _ (hbar (τ y - t')) (by rw [e2]; exact him2)
      rw [h4, h6]
      congr 1
      refine real_unique g' hfin' ?_ ?_
      · rw [show realPt v = pt (v:ℂ) from rfl, ← pt_zip g' (N59_1Fin.real_mem v), e1,
          show realPt (b.η (τ y - t')).re = pt (((b.η (τ y - t')).re : ℝ) : ℂ) from rfl, ← pt_zip g' (N59_1Fin.real_mem _), ← h6, e2]
      · rw [show realPt v = pt (v:ℂ) from rfl, ← pt_zip g' (N59_1Fin.real_mem v), e1]
        exact fun h5 => ho1 ((trace_eta h ht').1 h5)
  -- the point over `t'` is the root of the later line
  have hzc : ContinuousOn (fun y : ℝ => zipMap b (t₁ - t') y) (Ioo (p₀-r') (p₀+r')) :=
    (zip_plate hb hu hbl).cont.comp Complex.continuous_ofReal.continuousOn fun x _ => N59_1Fin.real_mem x
  have hnh : Ioo (p₀-r') (p₀+r') ∈ 𝓝 p₁ := isOpen_Ioo.mem_nhds hp₁
  have hz1 : ContinuousAt (fun y : ℝ => zipMap b (t₁ - t') y) p₁ := hzc.continuousAt hnh
  have hroot : zipMap b (t₁ - t') p₁ = 0 := by
    have hz2 : ContinuousAt (fun y : ℝ => b.η (τ y - t')) p₁ :=
      hb.cont.continuousAt.comp ((hτc.continuousAt hnh).sub continuousAt_const)
    by_contra hne
    have h3 : (fun y : ℝ => zipMap b (t₁ - t') y - b.η (τ y - t')) p₁ ≠ 0 := by
      show zipMap b (t₁ - t') p₁ - b.η (τ p₁ - t') ≠ 0
      rw [e₁, tsub_self, hb.gen.1.1, sub_zero]; exact hne
    have h4 := (hz1.sub hz2).eventually_ne h3
    obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff.1 h4
    obtain ⟨-, y, hy, hyd, hyt⟩ := near_times hτc hτi hp₁ hδ
    exact h5 (by rw [Real.dist_eq]; exact hyd) (sub_eq_zero.2 (late y hy (e₁ ▸ hyt)))
  -- the point over `T`
  have h3 := late p₀ hp₀ (by rw [eT]; exact h2)
  rw [eT] at h3
  have h4 : zipMap a t' (b.η (T - t')) = a.η T := by rw [hbtip, add_tsub_cancel_of_le h2.le]
  have h5 := hreal _ (hbar (T - t')) (by rw [h4]; exact him)
  set v := (b.η (T - t')).re with hvd
  have hoT := hoff T h2 hT.le
  have h6 : pt (a.η T) = a.zipChart t' (realPt v) := by
    rw [← h4, h5]; exact pt_zip g' (N59_1Fin.real_mem v)
  have hv0 : v ≠ 0 := fun e => by
    rw [e, show realPt 0 = pt 0 by simp [realPt], g'.tip] at h6
    exact hoT ((trace_eta h ht').1 (h6 ▸ hfin'))
  obtain ⟨s, hs⟩ := N42_1Fin.exists_side hv0
  obtain ⟨x, hx, h7⟩ := (g'.bd s v hs).resolve_left (by rw [← h6]; exact fun h8 => hoT ((trace_eta h ht').1 h8))
  have h8 : a.η T = (x:ℝ) := OnePoint.coe_injective (h6.trans h7)
  rcases eq_or_ne s σ with rfl | hsσ
  · exfalso
    have hv' : 0 < |v| := abs_pos.2 hv0
    have h9 := hz1.norm.eventually_lt (continuousAt_const (y := |v|)) (by rw [hroot, norm_zero]; exact hv')
    obtain ⟨δ, hδ, h10⟩ := Metric.eventually_nhds_iff.1 h9
    obtain ⟨⟨y, hy, hyd, hyt⟩, -⟩ := near_times hτc hτi hp₁ hδ
    have h11 := h10 (y := y) (by rw [Real.dist_eq]; exact hyd)
    have hnt : b.zipChart (t₁ - t') (realPt y) ∉ (b.segment (t₁ - t')).trace := fun h12 => by
      rw [show realPt y = pt (y:ℂ) from rfl, ← pt_zip g (N59_1Fin.real_mem y)] at h12
      obtain ⟨s', hs', h13⟩ := (trace_eta hb hu).1 h12
      have h14 : τ y = t' + s' := by
        refine hin (hτ y hy).1 (by rw [← hadd]; exact add_le_add_right hs'.2 _) ?_
        rw [← (hτ y hy).2, hcomp, ← h13, hbtip]
      rw [e₁, h14] at hyt
      exact absurd hyt (not_lt.2 le_self_add)
    obtain ⟨z, hz, h12⟩ := (g.bd s y (hrσ y hy)).resolve_left hnt
    have h13 := g.far s y (hrσ y hy) z h12 (h12 ▸ hnt) v hs ((trace_eta hb hu).2 ⟨T - t', ⟨zero_le, tsub_le_tsub_right hT.le _⟩, h5⟩)
    rw [show realPt y = pt (y:ℂ) from rfl, ← pt_zip g (N59_1Fin.real_mem y)] at h12
    have h14 : zipMap b (t₁ - t') y = z := OnePoint.coe_injective h12
    have h15 : ‖zipMap b (t₁ - t') y‖ < |v| := h11
    rw [h14, norm_real, Real.norm_eq_abs, N42_1Fin.abs_ray hz, N42_1Fin.abs_ray hs] at h15
    exact lt_asymm h13 h15
  · refine ⟨x, ?_, h8⟩
    have : s = σ.opp := by
      cases s <;> cases σ <;> first | rfl | exact absurd rfl hsσ
    rw [← this]; exact hx

/-- **`SideStep`.** -/
theorem sideStep : SideStep := fun _ _ _ _ _ _ _ h hG _ hT hl him he hσ hr hO => side_of h hT hl him he hσ hr hO hG

end IGBlueprint.Lib.N65_1Fin
