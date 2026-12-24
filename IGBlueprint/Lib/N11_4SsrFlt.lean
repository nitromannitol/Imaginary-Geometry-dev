import IGBlueprint.Lib.N11_4RtwShp
import IGBlueprint.Lib.N11_4RrdOrd
import IGBlueprint.Lib.N11_4RmtCor
import IGBlueprint.Lib.N11_4AwcChd
import IGBlueprint.Lib.N1_2Chart

/-! # Node 11.4, `RimStep`, file 4: a path in the half-plane from the origin, seen from the far end

`Flt g U p τ`: `g` is the chart of the component `U` of the half-plane off the path `p`, with the pole at the pole and the tip at the origin; `p` starts at the origin and
keeps off the ray `τ.opp`.
* `tip_one`: the tip is seen once.  * `order`: along each half of the line the path is met in its own order, from the tip back.
* `first`: on each half of the line the points of the path come before the points off the path.
* `run_side`: where the path runs along the ray `τ`, it is not seen from the side `τ` of the line. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N11_4Ssr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rmt
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not pole_not half_cases)
open IGBlueprint.Lib.N11_4Rtw (zero_off pole_off)
open IGBlueprint.Lib.N11_4Awc (Low low_sub low_off low_conn)

local notation "I01" => unitInterval

structure Flt (g : SphereMap) (U : Region) (p : ℝ → Sph) (τ : Side) : Prop where
  chart : Extended g half U
  sub : U ⊆ half
  comp : IsComp (half \ p '' I01) U
  cont : ContinuousOn p I01
  inj : InjOn p I01
  cl : ∀ t ∈ I01, p t ∈ closure half
  start : p 0 = pt 0
  tip : g (pt 0) = p 1
  goal : g pole = pole
  aim : ∀ t ∈ I01, p t ≠ pole
  mid : ∀ t ∈ I01, p t ∉ realPt '' τ.opp.ray
  banks : ∀ s : Side, ∀ v ∈ s.ray, g (realPt v) ≠ pole → g (realPt v) ∈ realPt '' s.ray ∨ g (realPt v) ∈ p '' I01

theorem zero_real' : pt 0 = realPt 0 := by simp [realPt]

theorem ray_ne {s : Side} {v : ℝ} (h : v ∈ s.ray) : v ≠ 0 := by rintro rfl; rw [ray_mem, mul_zero] at h; exact lt_irrefl _ h

namespace Flt
variable {g : SphereMap} {U : Region} {p : ℝ → Sph} {τ : Side} (F : Flt g U p τ)
include F

omit F in
theorem m0 : (0 : ℝ) ∈ I01 := ⟨le_rfl, zero_le_one⟩
omit F in
theorem m1 : (1 : ℝ) ∈ I01 := ⟨zero_le_one, le_rfl⟩

theorem off {t : ℝ} (ht : t ∈ I01) : p t ∉ U := fun h => by
  obtain ⟨z, -, e⟩ := F.comp
  rw [e] at h
  exact (connectedComponentIn_subset _ _ h).2 ⟨t, ht, rfl⟩

theorem closed : IsClosed (p '' I01) := (isCompact_Icc.image_of_continuousOn F.cont).isClosed

/-- The tip is seen once. -/
theorem tip_one {v : ℝ} (h : g (realPt v) = p 1) : v = 0 := by
  have h01 : p 0 ≠ p 1 := fun e => zero_ne_one (F.inj m0 m1 e)
  have hc : IsClosed (halfᶜ ∪ p '' I01) := (OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H).isClosed_compl.union F.closed
  have hU : IsComp (halfᶜ ∪ p '' I01)ᶜ U := by
    have e : (halfᶜ ∪ p '' I01)ᶜ = half \ p '' I01 := by rw [compl_union, compl_compl]; rfl
    rw [e]; exact F.comp
  have e2 : (halfᶜ ∪ p '' I01) \ {p 1} = (halfᶜ \ {p 1}) ∪ p '' Ico 0 1 := by
    ext q
    constructor
    · rintro ⟨h1 | ⟨t, ht, rfl⟩, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 fun e => h2 (by rw [e]; rfl)⟩, rfl⟩
    · rintro (h1 | ⟨t, ht, rfl⟩)
      · exact ⟨Or.inl h1.1, h1.2⟩
      · refine ⟨Or.inr ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩, fun e => ?_⟩
        exact ht.2.ne (F.inj ⟨ht.1, ht.2.le⟩ m1 e)
  have hcon : IsPreconnected ((halfᶜ ∪ p '' I01) \ {p 1}) := by
    rw [e2]
    refine IsPreconnected.union (pt 0) ⟨zero_off, fun e => h01 (F.start.trans e)⟩ ⟨0, ⟨le_rfl, zero_lt_one⟩, F.start⟩ (IGBlueprint.Lib.N11_4Rtw.Site.line_conn (F.cl 1 m1))
      (isPreconnected_Ico.image _ (F.cont.mono Ico_subset_Icc_self))
  have h3 := N11_4.preimage_unique hc hU F.chart (p := p 1) (Or.inr ⟨1, m1, rfl⟩) hcon (real_closed v) (zero_real' ▸ real_closed 0) h F.tip
  rw [zero_real'] at h3
  exact ofReal_injective (OnePoint.coe_injective h3)

/-- The path from a seen point to the tip shuts off all points of the line between. -/
theorem cut_tail {s : Side} {a b : ℝ} (ha : a ∈ s.ray) (hb : b ∈ s.ray) (hab : |b| < |a|) {t : ℝ} (ht : t ∈ I01) (h1 : g (realPt a) = p t) {N : Set Sph}
    (hN : IsPreconnected N) (hNU : Disjoint N U) (hNt : ∀ r ∈ Icc t 1, p r ∉ N) (hbN : g (realPt b) ∈ N) (hd : pole ∈ N) : False := by
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun e => ray_ne ha (F.tip_one (h1.trans (by rw [e])))
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, t + (1 - t) * r ∈ Icc t 1 := fun r hr => ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hsub : Icc t 1 ⊆ I01 := Icc_subset_Icc_left ht.1
  set γ : ℝ → ℂ := fun r => value (p (t + (1 - t) * r)) with hγ
  have hγv : ∀ r ∈ Icc (0 : ℝ) 1, pt (γ r) = p (t + (1 - t) * r) := fun r hr => pt_value (F.aim _ (hsub (hmem r hr)))
  have hγc : ContinuousOn γ (Icc 0 1) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 ?_
    exact (F.cont.comp (by fun_prop) fun r hr => hsub (hmem r hr)).congr hγv
  have hγi : InjOn γ (Icc 0 1) := fun r hr u hu e => by
    have e1 : p (t + (1 - t) * r) = p (t + (1 - t) * u) := by rw [← hγv r hr, ← hγv u hu, e]
    have e2 := F.inj (hsub (hmem r hr)) (hsub (hmem u hu)) e1
    exact mul_left_cancel₀ (by linarith : (1 - t) ≠ 0) (by linarith)
  refine R11w.Rrd.crosscut' F.chart (fun h => pole_not (F.sub h)) (a := a) (b := b) (c := 0) ?_ hγc hγi ?_ ?_ (fun r hr h => ?_) hN hNU (fun r hr h => ?_) hbN ?_
  · rw [abs_ray ha, abs_ray hb] at hab
    rw [ray_mem] at ha hb
    cases s <;> simp only [Side.sign] at ha hb hab
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rw [hγv 0 ⟨le_rfl, zero_le_one⟩, h1, mul_zero, add_zero]
  · rw [hγv 1 ⟨zero_le_one, le_rfl⟩, mul_one, add_sub_cancel, ← zero_real', F.tip]
  · rw [hγv r hr] at h; exact F.off (hsub (hmem r hr)) h
  · rw [hγv r hr] at h; exact hNt _ (hmem r hr) h
  · rw [F.goal]; exact hd

/-- What lies below, off a part of the path. -/
theorem below_conn {S : Set ℝ} (hS : S ⊆ I01) : IsPreconnected (halfᶜ \ p '' S) := by
  refine low_conn (fun q hq => ⟨low_sub hq, ?_⟩) sdiff_subset
  rintro ⟨t, ht, rfl⟩
  exact disjoint_left.1 low_off hq (F.cl t (hS ht))

theorem below_off {A : Set Sph} : Disjoint (halfᶜ \ A) U := disjoint_left.2 fun _ h1 h2 => h1.1 (F.sub h2)

/-- **The path is met in its own order.** -/
theorem order {s : Side} {a b : ℝ} (ha : a ∈ s.ray) (hb : b ∈ s.ray) (hab : |b| < |a|) {t r : ℝ} (ht : t ∈ I01) (hr : r ∈ I01)
    (h1 : g (realPt a) = p t) (h2 : g (realPt b) = p r) : t ≤ r := by
  by_contra hlt
  have hlt : r < t := not_le.1 hlt
  have hoff : ∀ u ∈ Icc (0 : ℝ) r, p u ∉ p '' Icc t 1 := by
    rintro u hu ⟨w, hw, e⟩
    have := F.inj ⟨ht.1.trans hw.1, hw.2⟩ ⟨hu.1, hu.2.trans hr.2⟩ e
    linarith [hu.2, hw.1]
  refine F.cut_tail ha hb hab ht h1 (N := p '' Icc 0 r ∪ (halfᶜ \ p '' Icc t 1))
    (IsPreconnected.union (p 0) (mem_image_of_mem _ ⟨le_rfl, hr.1⟩) ⟨F.start ▸ zero_off, hoff 0 ⟨le_rfl, hr.1⟩⟩
      (isPreconnected_Icc.image _ (F.cont.mono (Icc_subset_Icc_right hr.2))) (F.below_conn (Icc_subset_Icc_left ht.1))) ?_ ?_ ?_ ?_
  · refine disjoint_union_left.2 ⟨disjoint_left.2 ?_, F.below_off⟩
    rintro _ ⟨u, hu, rfl⟩ h
    exact F.off ⟨hu.1, hu.2.trans hr.2⟩ h
  · rintro w hw (⟨u, hu, e⟩ | h)
    · exact hoff u hu ⟨w, hw, e.symm⟩
    · exact h.2 (mem_image_of_mem _ hw)
  · exact Or.inl ⟨r, ⟨hr.1, le_rfl⟩, h2.symm⟩
  · refine Or.inr ⟨pole_off, ?_⟩
    rintro ⟨u, hu, e⟩
    exact F.aim u ⟨ht.1.trans hu.1, hu.2⟩ e

/-- **The points of the path come first.** -/
theorem first {s : Side} {a b : ℝ} (ha : a ∈ s.ray) (hb : b ∈ s.ray) (h1 : g (realPt a) ∈ p '' I01) (h2 : g (realPt b) ∉ p '' I01) : |a| < |b| := by
  by_contra h
  have hne : |b| ≠ |a| := fun e => h2 (by
    rw [abs_ray ha, abs_ray hb] at e
    have : b = a := by
      have := congrArg (s.sign * ·) e
      simpa only [← mul_assoc, sign_sq, one_mul] using this
    rwa [this])
  obtain ⟨t, ht, e⟩ := h1
  have hs : Icc t 1 ⊆ I01 := Icc_subset_Icc_left ht.1
  refine F.cut_tail ha hb (lt_of_le_of_ne (not_lt.1 h) hne) ht e.symm (F.below_conn hs) F.below_off (fun r hr k => k.2 (mem_image_of_mem _ hr)) ⟨?_, fun k => h2 (image_mono hs k)⟩
    ⟨pole_off, ?_⟩
  · by_cases hp : g (realPt b) = pole
    · rw [hp]; exact pole_off
    · obtain ⟨x, -, e⟩ := (F.banks s b hb hp).resolve_right h2
      rw [← e]; exact real_not x
  · rintro ⟨u, hu, e⟩; exact F.aim u (hs hu) e

omit F in
/-- The reflection of the sphere in the line. -/
theorem exists_conj : ∃ κ : Sph ≃ₜ Sph, κ pole = pole ∧ ∀ z : ℂ, κ (pt z) = pt (starRingEnd ℂ z) :=
  ⟨(Complex.conjCLE.toHomeomorph).onePointCongr, rfl, fun _ => rfl⟩

omit F in
theorem ext_id : Extended id half half :=
  ⟨⟨N1_2.isRegion_half, N1_2.isRegion_half, bijOn_id _, continuousOn_id,
    fun _ _ _ => differentiableAt_id⟩, continuousOn_id⟩

/-- **The path up to a point of the line shuts off all points of the line below it.** -/
theorem shut {q c : ℝ} (hq : (0 < q ∧ q < c) ∨ (c < q ∧ q < 0)) {r : ℝ} (hr : r ∈ I01) (h1 : p r = realPt c) (hcl : realPt q ∈ closure U)
    (hne : ∀ t ∈ Icc 0 r, p t ≠ realPt q) : False := by
  obtain ⟨κ, k1, k2⟩ := exists_conj
  have hc0 : c ≠ 0 := by rcases hq with h | h <;> intro e <;> linarith [h.1, h.2]
  have r0 : 0 < r := lt_of_le_of_ne hr.1 fun e => hc0 (by
    rw [← e, F.start, zero_real'] at h1; exact (ofReal_injective (OnePoint.coe_injective h1)).symm)
  have m : ∀ t ∈ Icc (0 : ℝ) 1, r * t ∈ Icc 0 r := fun t ht => ⟨mul_nonneg hr.1 ht.1, mul_le_of_le_one_right hr.1 ht.2⟩
  have hsub : Icc 0 r ⊆ I01 := Icc_subset_Icc_right hr.2
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, pt (value (p (r * t))) = p (r * t) := fun t ht => pt_value (F.aim _ (hsub (m t ht)))
  have hv' : ∀ t ∈ Icc (0 : ℝ) 1, pt (starRingEnd ℂ (value (p (r * t)))) = κ (p (r * t)) := fun t ht => by rw [← k2, hv t ht]
  have hup : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (value (p (r * t))).im := fun t ht => by
    have := F.cl _ (hsub (m t ht))
    rw [← hv t ht] at this
    exact N9_3.im_nonneg_of_mem_closure_half this
  have hpc : pole ∈ closure U := by
    have h2 : Tendsto g (𝓝[half] pole) (𝓝 (g pole)) := (F.chart.2 pole N4_5.pole_mem_closure_half).mono_left (nhdsWithin_mono _ subset_closure)
    have : (𝓝[half] (pole : Sph)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 N4_5.pole_mem_closure_half
    rw [F.goal] at h2
    exact mem_closure_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun z hz => F.chart.1.2.2.1.mapsTo hz)
  have hN : IsPreconnected (κ '' (U ∪ {realPt q, pole})) := by
    refine IsPreconnected.image ?_ _ κ.continuous.continuousOn
    exact F.chart.1.2.1.2.isPreconnected.subset_closure subset_union_left (union_subset subset_closure (by rintro x (rfl | rfl); exacts [hcl, hpc]))
  refine R11w.Rrd.crosscut' ext_id pole_off (a := 0) (b := q) (c := c) hq (τ := fun t => starRingEnd ℂ (value (p (r * t)))) ?_ ?_ ?_ ?_ (fun t ht h => ?_) hN ?_ (fun t ht h => ?_)
    ⟨realPt q, Or.inr (Or.inl rfl), ?_⟩ ⟨pole, Or.inr (Or.inr rfl), k1⟩
  · refine continuous_conj.comp_continuousOn fun t ht => ?_
    refine ContinuousAt.comp_continuousWithinAt (g := value) (N4_5.continuousAt_value (F.aim _ (hsub (m t ht)))) ?_
    exact (F.cont.comp (f := fun t : ℝ => r * t) (by fun_prop) fun t ht => hsub (m t ht)) t ht
  · intro t ht u hu e
    have h2 : p (r * t) = p (r * u) := by rw [← hv t ht, ← hv u hu, (starRingEnd ℂ).injective e]
    exact mul_left_cancel₀ r0.ne' (F.inj (hsub (m t ht)) (hsub (m u hu)) h2)
  · show realPt 0 = _
    rw [hv' 0 ⟨le_rfl, zero_le_one⟩, mul_zero, F.start, k2, map_zero]; exact zero_real'.symm
  · show realPt c = _
    rw [hv' 1 ⟨zero_le_one, le_rfl⟩, mul_one, h1]
    show _ = κ (pt (c : ℂ))
    rw [k2, conj_ofReal]; rfl
  · have h2 := mem_half h
    rw [conj_im] at h2
    linarith [hup t ht]
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ h
    rcases hx with hx | rfl | rfl
    · obtain ⟨z, hz, rfl⟩ := F.sub hx
      rw [k2] at h
      have h2 := mem_half h
      rw [conj_im] at h2
      exact absurd (show 0 < z.im from hz) (by linarith)
    · rw [show realPt q = pt (q : ℂ) from rfl, k2, conj_ofReal] at h; exact real_not q h
    · rw [k1] at h; exact pole_off h
  · rw [hv' t ht] at h
    obtain ⟨x, hx, e⟩ := h
    rw [κ.injective e] at hx
    rcases hx with hx | hx | hx
    · exact F.off (hsub (m t ht)) hx
    · exact hne _ (m t ht) hx
    · exact F.aim _ (hsub (m t ht)) hx
  · show κ (pt (q : ℂ)) = _
    rw [k2, conj_ofReal]; rfl

/-- **A run of the path along the ray `τ` is not seen from the side `τ`.** -/
theorem run_side {v : ℝ} (hv : v ∈ τ.ray) (h : ∀ᶠ u in 𝓝 v, g (realPt u) ∈ realPt '' τ.ray ∧ g (realPt u) ∈ p '' I01) : False := by
  have hbd : ∀ᶠ t in 𝓝 v, g (realPt t) ∉ half := h.mono fun t ht hh => by obtain ⟨x, -, e⟩ := ht.1; exact real_not x (e ▸ hh)
  obtain ⟨x₀, -, e₀⟩ := h.self_of_nhds.1
  obtain ⟨ε, hε, T, -, hT, hTe, -⟩ := exists_line ext_id subset_rfl F.chart F.sub (x := v)
    (eventually_mem_nhdsWithin.mono fun z hz => F.sub (F.chart.1.2.2.1.mapsTo hz)) hbd (by rw [← e₀]; exact (OnePoint.coe_ne_infty _).symm)
  have hTe : ∀ t ∈ Ioo (v - ε) (v + ε), realPt (T t) = g (realPt t) := hTe
  obtain ⟨δ, hδ, hn⟩ := Metric.eventually_nhds_iff.1 (h.and ((ray_open τ).mem_nhds hv))
  set m := min ε δ with hm
  have m0 : 0 < m := lt_min hε hδ
  obtain ⟨u, hu, hne⟩ := fibre_no_interval F.chart F.sub (g (realPt v)) (x₀ := v + m / 2) (half_pos m0)
  have hu1 : v < u := by linarith [hu.1]
  have hu2 : u ∈ Ioo (v - ε) (v + ε) := ⟨by linarith, by linarith [hu.2, min_le_left ε δ]⟩
  have hv2 : v ∈ Ioo (v - ε) (v + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨⟨⟨x, hx, ex⟩, ⟨r₂, hr₂, e₂⟩⟩, hur⟩ := hn (y := u) (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [hu.2, min_le_right ε δ]⟩)
  obtain ⟨⟨x', hx', ex'⟩, ⟨r₁, hr₁, e₁⟩⟩ := h.self_of_nhds
  have inj : ∀ {a b : ℝ}, realPt a = realPt b → a = b := fun e => ofReal_injective (OnePoint.coe_injective e)
  have t2 : T u = x := inj ((hTe u hu2).trans ex.symm)
  have t1 : T v = x' := inj ((hTe v hv2).trans ex'.symm)
  have hlt : x' < x := lt_of_le_of_ne (t1 ▸ t2 ▸ hT hv2 hu2 hu1.le) fun e => hne (by rw [← ex, ← ex', e])
  have hcl : ∀ w : ℝ, g (realPt w) ∈ closure U := fun w => by
    have h2 : Tendsto g (𝓝[half] (realPt w)) (𝓝 (g (realPt w))) := (F.chart.2 _ (real_closed w)).mono_left (nhdsWithin_mono _ subset_closure)
    have : (𝓝[half] (realPt w)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_closed w)
    exact mem_closure_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun z hz => F.chart.1.2.2.1.mapsTo hz)
  have hrne : r₁ ≠ r₂ := fun e => hne (by rw [← e₂, ← e₁, e])
  have R1 : Side.right.sign = 1 := rfl
  have L1 : Side.left.sign = -1 := rfl
  cases τ
  · have h1 : 0 < -1 * v := hv
    have h2 : 0 < -1 * x := hx
    have h3 : 0 < -1 * u := hur
    have o := F.order hv hur (by rw [abs_ray hv, abs_ray hur, L1]; linarith) hr₁ hr₂ e₁.symm e₂.symm
    refine F.shut (q := x) (c := x') (Or.inr ⟨hlt, by linarith⟩) hr₁ (e₁.trans ex'.symm) (ex ▸ hcl u) fun t ht e => ?_
    have := F.inj ⟨ht.1, ht.2.trans hr₁.2⟩ hr₂ (e.trans (ex.trans e₂.symm))
    exact hrne (le_antisymm o (this ▸ ht.2))
  · have h1 : 0 < 1 * v := hv
    have h2 : 0 < 1 * x' := hx'
    have h3 : 0 < 1 * u := hur
    have o := F.order hur hv (by rw [abs_ray hv, abs_ray hur, R1]; linarith) hr₂ hr₁ e₂.symm e₁.symm
    refine F.shut (q := x') (c := x) (Or.inl ⟨by linarith, hlt⟩) hr₂ (e₂.trans ex.symm) (ex' ▸ hcl v) fun t ht e => ?_
    have := F.inj ⟨ht.1, ht.2.trans hr₂.2⟩ hr₁ (e.trans (ex'.trans e₁.symm))
    exact hrne (le_antisymm (this ▸ ht.2) o)

end Flt
end IGBlueprint.Lib.N11_4Ssr
