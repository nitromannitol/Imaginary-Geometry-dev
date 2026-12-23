import IGBlueprint.Lib.N65_1FinSid

/-!
# Node 65.1, `GeoStep`: the order of the times on a side of the line (`time_dir`)

At the time `t₁` the points of the line on the side `σ` are visited later when they are closer to the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (zipMap pt_zip zip_plate trace_eta)
open IGBlueprint.Lib.N42_1Fin (Reg Geo)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_8Fin (later)
open QuantumZipper (Hbar)

variable {w : Word} {a : Stage} {σ : Side}

/-- A continuous injective function on an interval is strictly monotone in the direction in which it grows once. -/
theorem mono_from {τ : ℝ → ℝ≥0} {l r : ℝ} (hc : ContinuousOn τ (Ioo l r)) (hi : InjOn τ (Ioo l r)) (σ : Side) {p q : ℝ}
    (hp : p ∈ Ioo l r) (hq : q ∈ Ioo l r) (hpq : σ.sign * p < σ.sign * q) (h : τ p < τ q) {x y : ℝ} (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r)
    (hxy : τ x < τ y) : σ.sign * x < σ.sign * y := by
  rcases hc.strictMonoOn_of_injOn_Ioo (hp.1.trans hp.2) hi with hm | hm
  · have h1 := (hm.lt_iff_lt hp hq).1 h
    have h2 := (hm.lt_iff_lt hx hy).1 hxy
    cases σ <;> simp only [Side.sign] at hpq ⊢ <;> linarith
  · have h1 := (hm.lt_iff_gt hp hq).1 h
    have h2 := (hm.lt_iff_gt hx hy).1 hxy
    cases σ <;> simp only [Side.sign] at hpq ⊢ <;> linarith

/-- **Points further from the tip are visited earlier.** -/
theorem time_dir (h : Reg w a) {T t₁ : ℝ≥0} (hT : T < t₁) (hl : (t₁ : ℝ≥0∞) < a.life) {p₀ r : ℝ}
    (he₀ : zipMap a t₁ p₀ = a.η T) (hσ : p₀ ∈ σ.ray) (hr : 0 < r) (hO : Over a t₁ (Ioo (p₀-r) (p₀+r)))
    (hG : ∀ t₂ < T, ∃ t', t₂ < t' ∧ t' < T ∧ Rst a (later a w t') t' ∧ Reg (a.reword w t') (later a w t'))
    {q : ℝ} (hq : q ∈ Ioo (p₀-r) (p₀+r)) (hqσ : σ.sign * p₀ < σ.sign * q) {s : ℝ≥0} (hs : s ≤ t₁) (he : zipMap a t₁ q = a.η s) : s < T := by
  by_contra hcon
  obtain ⟨τ', hτ', hτc', hτi'⟩ := over_time h (pos_of_gt hT) hl.le hO
  have hin' : ∀ {s s' : ℝ≥0}, s ≤ t₁ → s' ≤ t₁ → a.η s = a.η s' → s = s' := fun hs hs' e =>
    h.inj ((ENNReal.coe_le_coe.2 hs).trans hl.le) ((ENNReal.coe_le_coe.2 hs').trans hl.le) e
  have hp₀' : p₀ ∈ Ioo (p₀-r) (p₀+r) := by constructor <;> linarith
  have eT' : τ' p₀ = T := hin' (hτ' _ hp₀').1 hT.le ((hτ' _ hp₀').2.symm.trans he₀)
  have es : τ' q = s := hin' (hτ' _ hq).1 hs ((hτ' _ hq).2.symm.trans he)
  have hlt : τ' p₀ < τ' q := by
    refine lt_of_le_of_ne (by rw [eT', es]; exact not_lt.1 hcon) fun e => ?_
    rw [hτi' hp₀' hq e] at hqσ; exact lt_irrefl _ hqσ
  -- a smaller interval on the side `σ`
  have hsub : Ioo (p₀ - min r |p₀|) (p₀ + min r |p₀|) ⊆ Ioo (p₀-r) (p₀+r) :=
    Ioo_subset_Ioo (by linarith [min_le_left r |p₀|]) (by linarith [min_le_left r |p₀|])
  obtain ⟨r', hr', hrr, hrσ, hO'⟩ : ∃ r' > 0, Ioo (p₀-r') (p₀+r') ⊆ Ioo (p₀-r) (p₀+r) ∧ (∀ y ∈ Ioo (p₀-r') (p₀+r'), y ∈ σ.ray) ∧
      Over a t₁ (Ioo (p₀-r') (p₀+r')) := by
    refine ⟨min r |p₀|, lt_min hr (abs_pos.2 fun e => by rw [e] at hσ; simp [Side.ray] at hσ), hsub, fun y hy => ?_,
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
          rw [OnePoint.coe_injective h5, Complex.ofReal_im]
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
  -- a point visited before `t'`
  obtain ⟨⟨y, hy, -, hyt⟩, -⟩ := near_times hτc hτi hp₁ one_pos
  have hbig : ∀ z ∈ Ioo (p₀-r') (p₀+r'), z ∈ Ioo (p₀-r) (p₀+r) := fun z hz => hrr hz
  have hττ : ∀ z ∈ Ioo (p₀-r') (p₀+r'), τ' z = τ z := fun z hz =>
    hin' (hτ' _ (hbig z hz)).1 (hτ z hz).1 ((hτ' _ (hbig z hz)).2.symm.trans (hτ z hz).2)
  have hyp : σ.sign * y < σ.sign * p₁ := mono_from hτc' hτi' σ hp₀' hq hqσ hlt (hbig y hy) (hbig p₁ hp₁) (by rw [hττ y hy, hττ p₁ hp₁]; exact hyt)
  have hnt : b.zipChart (t₁ - t') (realPt y) ∉ (b.segment (t₁ - t')).trace := fun h12 => by
    rw [show realPt y = pt (y:ℂ) from rfl, ← pt_zip g (N59_1Fin.real_mem y)] at h12
    obtain ⟨s', hs', h13⟩ := (trace_eta hb hu).1 h12
    have h14 : τ y = t' + s' := by
      refine hin (hτ y hy).1 (by rw [← hadd]; exact add_le_add_right hs'.2 _) ?_
      rw [← (hτ y hy).2, hcomp, ← h13, hbtip]
    rw [e₁, h14] at hyt
    exact absurd hyt (not_lt.2 le_self_add)
  obtain ⟨z, hz, h12⟩ := (g.bd σ y (hrσ y hy)).resolve_left hnt
  obtain ⟨z', h13, h14, -⟩ := g.mono σ y (hrσ y hy) p₁ hyp z h12 (h12 ▸ hnt)
  rw [← h13, show realPt p₁ = pt (p₁:ℂ) from rfl, ← pt_zip g (N59_1Fin.real_mem p₁), hroot] at h14
  exact h14 ((trace_eta hb hu).2 ⟨0, ⟨le_rfl, zero_le⟩, hb.gen.1.1⟩)

end IGBlueprint.Lib.N65_1Fin
