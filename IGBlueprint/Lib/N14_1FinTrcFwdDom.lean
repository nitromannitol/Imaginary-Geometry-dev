import IGBlueprint.Lib.N14_1FinTrcFwdRed
import IGBlueprint.Lib.N14_1FinTrcFwdChr
import IGBlueprint.Lib.N14_1FinTrcFwdSid
import IGBlueprint.Lib.N38_1FinRef

/-!
# The region between a curve and the wall

`Dom s X f`: `f` is a chart, from `∞` to `0`, of the region between the curve `X` (from `0` to `∞` in the closed half plane) and the ray of the side `s`.

* `Dom.fill`: a connected set in the half plane which misses `X` and meets the region is in the region. `Dom.near`: the region near a point of the ray.
* `Dom.into`, `Dom.first`: an arc which starts on the ray is in the region up to its first visit of `X`.
* `Dom.wall_order`, `Dom.crv_order`: the order of the points of the two banks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht)
open QuantumZipper (H)

local notation "I" => unitInterval

/-- The region between `X` and the ray of the side `s`, with a chart from `∞` to `0`. -/
structure Dom (s : Side) (X : Curve) (f : SphereMap) : Prop where
  chart : ∃ U, StripChart f U pole (pt 0)
  up : MapsTo f half half
  ray : bank f s.opp = s.physicalRay
  crv : bank f s = X.openTrace
  st : X.start = pt 0
  fin : X.finish = pole
  cl : X.trace ⊆ closure half
  simple : X.Simple
  off : Disjoint X.openTrace s.physicalRay

theorem ray_ne {s : Side} {x : ℝ} (h : x ∈ s.ray) : x ≠ 0 := by rintro rfl; simp [Side.ray] at h

theorem ray_pt {s : Side} {p : Sph} (h : p ∈ s.physicalRay) : p ≠ pt 0 ∧ p ≠ pole ∧ p ∉ half := by
  obtain ⟨x, hx, rfl⟩ := h
  refine ⟨fun e => ray_ne hx ?_, OnePoint.coe_ne_infty _, real_not x⟩
  exact_mod_cast OnePoint.coe_injective e

theorem ray_or (x : ℝ) (s : Side) : x = 0 ∨ x ∈ s.ray ∨ x ∈ s.opp.ray := by
  rcases lt_trichotomy x 0 with h | h | h <;> cases s <;> simp [Side.ray, Side.sign, Side.opp, h]

theorem ray_mul {s : Side} {x y : ℝ} (hx : x ∈ s.ray) (hy : y ∈ s.opp.ray) : x * y < 0 := by
  cases s <;> simp only [Side.ray, Side.sign, Side.opp, mem_ofPred_eq] at hx hy <;> nlinarith

theorem ray_disj {s : Side} {p : Sph} (h : p ∈ s.physicalRay) : p ∉ s.opp.physicalRay := by
  rintro ⟨y, hy, rfl⟩
  obtain ⟨x, hx, e⟩ := h
  have : x = y := by exact_mod_cast OnePoint.coe_injective e
  subst this
  nlinarith [ray_mul hx hy, mul_self_nonneg x]

theorem ray_eq {s : Side} {x y : ℝ} (hx : x ∈ s.ray) (hy : y ∈ s.ray) (h : |x| = |y|) : x = y := by
  rcases abs_eq_abs.1 h with h1 | h1
  · exact h1
  · cases s <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at hx hy <;> linarith

theorem trace_cases (X : Curve) {p : Sph} (hp : p ∈ X.trace) : p ∈ X.openTrace ∨ p = X.start ∨ p = X.finish := by
  obtain ⟨t, ht, rfl⟩ := hp
  rcases ht.1.lt_or_eq with h | rfl
  · rcases ht.2.lt_or_eq with h' | rfl
    · exact .inl ⟨t, ⟨h, h'⟩, rfl⟩
    · exact .inr (.inr rfl)
  · exact .inr (.inl rfl)

theorem open_sub (X : Curve) : X.openTrace ⊆ X.trace := image_mono Ioo_subset_Icc_self

namespace Dom
variable {s : Side} {X : Curve} {f : SphereMap}

theorem f0 (h : Dom s X f) : f (pt 0) = pole := h.chart.choose_spec.1.2.1

theorem f1 (h : Dom s X f) : f pole = pt 0 := h.chart.choose_spec.1.2.2

theorem ext (h : Dom s X f) : Extended f half (f '' half) := by
  obtain ⟨U, hU⟩ := h.chart
  have := (N38_1Fin.frontier_strip hU).2.2
  exact this ▸ hU.1.1

theorem cht (h : Dom s X f) : Cht f := by
  refine ⟨h.ext.2, h.chart.choose_spec.2, h.up, fun z hz => ?_⟩
  refine (h.ext.1.2.2.2.2 z ⟨z, hz, rfl⟩ fun h1 => ?_).differentiableWithinAt
  exact pole_not (h1 ▸ h.up ⟨z, hz, rfl⟩)

theorem isOpen (h : Dom s X f) : IsOpen (f '' half) := h.cht.isOpen_image

theorem closed (h : Dom s X f) : IsClosed (f '' closure half) := (isClosed_closure.isCompact.image_of_continuousOn h.cht.cont).isClosed

/-- The closed region. -/
theorem cases (h : Dom s X f) {q : Sph} (hq : q ∈ f '' closure half) : q ∈ f '' half ∨ q ∈ s.physicalRay ∨ q ∈ X.trace := by
  obtain ⟨p, hp, rfl⟩ := hq
  rcases half_cases hp with h1 | rfl | ⟨x, rfl⟩
  · exact .inl ⟨p, h1, rfl⟩
  · exact .inr (.inr (by rw [h.f1, ← h.st]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩))
  · rcases ray_or x s with rfl | h1 | h1
    · refine .inr (.inr ?_)
      rw [show realPt 0 = pt 0 by simp [realPt], h.f0, ← h.fin]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    · exact .inr (.inr (open_sub X (h.crv ▸ ⟨_, ⟨x, h1, rfl⟩, rfl⟩)))
    · exact .inr (.inl (h.ray ▸ ⟨_, ⟨x, h1, rfl⟩, rfl⟩))

theorem miss (h : Dom s X f) {q : Sph} (hq : q ∈ f '' half) : q ∉ X.trace := fun hX => by
  obtain ⟨p, hp, rfl⟩ := hq
  rcases trace_cases X hX with h1 | h1 | h1
  · rw [← h.crv] at h1
    obtain ⟨_, ⟨x, _, rfl⟩, e⟩ := h1
    exact real_not x (h.cht.inj (real_closed x) (subset_closure hp) e ▸ hp)
  · have := h.up hp
    rw [h1, h.st] at this
    exact real_not 0 (by simpa [realPt] using this)
  · have := h.up hp
    rw [h1, h.fin] at this
    exact pole_not this

theorem ray_not (h : Dom s X f) {q : Sph} (hq : q ∈ s.physicalRay) : q ∉ X.trace := fun hX => by
  rcases trace_cases X hX with h1 | h1 | h1
  · exact disjoint_left.1 h.off h1 hq
  · exact (ray_pt hq).1 (h1.trans h.st)
  · exact (ray_pt hq).2.1 (h1.trans h.fin)

/-- **A connected set off the curve which meets the region is in it.** -/
theorem fill (h : Dom s X f) {K : Set Sph} (hK : IsPreconnected K) (hh : K ⊆ half) (hX : ∀ q ∈ K, q ∉ X.trace) (hm : (K ∩ f '' half).Nonempty) :
    K ⊆ f '' half := by
  refine hK.subset_left_of_subset_union h.isOpen h.closed.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono subset_closure)) (fun q hq => ?_) hm
  by_cases hc : q ∈ f '' closure half
  · rcases h.cases hc with h1 | h1 | h1
    · exact .inl h1
    · exact absurd (hh hq) (ray_pt h1).2.2
    · exact absurd h1 (hX q hq)
  · exact .inr hc

/-- **The region near a point of the ray.** -/
theorem near (h : Dom s X f) {q : Sph} (hq : q ∈ s.physicalRay) : ∀ᶠ p in 𝓝 q, p ∈ half → p ∈ f '' half := by
  have hc : IsClosed X.trace := (isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont X)).isClosed
  obtain ⟨V, hV, hqV, hVO, hVc⟩ := half_conn q hc.isOpen_compl (h.ray_not hq)
  have h1 : q ∈ closure (f '' half) := by
    have hq' := hq
    rw [← h.ray] at hq'
    obtain ⟨_, ⟨x, _, rfl⟩, rfl⟩ := hq'
    exact h.cht.cont.image_closure ⟨_, real_closed x, rfl⟩
  obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 h1 V hV hqV
  have h2 := h.fill hVc inter_subset_right (fun p hp => hVO hp.1) ⟨p, ⟨hp, by obtain ⟨w, hw, rfl⟩ := hp'; exact h.up hw⟩, hp'⟩
  filter_upwards [hV.mem_nhds hqV] with p hp hh using h2 ⟨hp, hh⟩

/-- **An arc from the ray is in the region as long as it misses the curve.** -/
theorem into (h : Dom s X f) {β : ℝ → Sph} {t : ℝ} (hβ : ContinuousOn β I) (h0 : β 0 ∈ s.physicalRay) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hm : ∀ r ∈ Ioo 0 t, β r ∈ half) (hX : ∀ r ∈ Ioo 0 t, β r ∉ X.trace) : ∀ r ∈ Ioo 0 t, β r ∈ f '' half := by
  have hs : Ioo 0 t ⊆ I := fun r hr => ⟨hr.1.le, hr.2.le.trans ht.2⟩
  have h1 : IsPreconnected (β '' Ioo 0 t) := isPreconnected_Ioo.image _ (hβ.mono hs)
  have h2 : ((β '' Ioo 0 t) ∩ f '' half).Nonempty := by
    have h3 : Tendsto β (𝓝[Ioo 0 t] 0) (𝓝 (β 0)) := (hβ 0 ⟨le_rfl, zero_le_one⟩).mono hs
    have h4 := h3.eventually (h.near h0)
    have : (𝓝[Ioo 0 t] (0 : ℝ)).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT ht.1]; infer_instance
    obtain ⟨r, hr, hr'⟩ := (h4.and self_mem_nhdsWithin).exists
    exact ⟨β r, ⟨r, hr', rfl⟩, hr (hm r hr')⟩
  have h3 := h.fill h1 (by rintro _ ⟨r, hr, rfl⟩; exact hm r hr) (by rintro _ ⟨r, hr, rfl⟩; exact hX r hr) h2
  exact fun r hr => h3 ⟨r, hr, rfl⟩

/-- **The first visit of the curve** on an arc from one ray to the other. -/
theorem first (h : Dom s X f) {β : ℝ → Sph} (hβ : ContinuousOn β I) (h0 : β 0 ∈ s.physicalRay) (h1 : β 1 ∈ s.opp.physicalRay)
    (hm : ∀ r ∈ Ioo (0 : ℝ) 1, β r ∈ half) : ∃ t ∈ Ioc (0 : ℝ) 1, β t ∈ X.openTrace ∧ (∀ r ∈ Ico 0 t, β r ∉ X.trace) ∧
      ∀ r ∈ Ioo 0 t, β r ∈ f '' half := by
  have hc : IsClosed X.trace := (isCompact_Icc.image_of_continuousOn (N11_3Fin.run_cont X)).isClosed
  set T := I ∩ β ⁻¹' X.trace with hT
  have hTc : IsCompact T := isCompact_Icc.of_isClosed_subset (hβ.preimage_isClosed_of_isClosed isClosed_Icc hc) inter_subset_left
  have hTn : T.Nonempty := by
    by_contra hn
    have h2 : ∀ r ∈ I, β r ∉ X.trace := fun r hr hX => hn ⟨r, hr, hX⟩
    have h3 := h.into hβ h0 ⟨one_pos, le_rfl⟩ hm fun r hr => h2 r ⟨hr.1.le, hr.2.le⟩
    have h4 : β 1 ∈ f '' closure half := by
      have h5 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
      have h6 : β 1 ∈ closure (β '' Ioo 0 1) := ((hβ 1 ⟨zero_le_one, le_rfl⟩).mono Ioo_subset_Icc_self).mem_closure_image h5
      refine closure_minimal ?_ h.closed h6
      rintro _ ⟨r, hr, rfl⟩
      exact image_mono subset_closure (h3 r hr)
    rcases h.cases h4 with h5 | h5 | h5
    · obtain ⟨w, hw, e⟩ := h5
      exact (ray_pt h1).2.2 (e ▸ h.up hw)
    · exact ray_disj h5 h1
    · exact h2 1 ⟨zero_le_one, le_rfl⟩ h5
  have hmem := hTc.sInf_mem hTn
  set t := sInf T
  have hlt : ∀ r ∈ Ico 0 t, β r ∉ X.trace := fun r hr hX =>
    not_le.2 hr.2 (csInf_le hTc.bddBelow ⟨⟨hr.1, hr.2.le.trans hmem.1.2⟩, hX⟩)
  have ht0 : 0 < t := lt_of_le_of_ne hmem.1.1 fun e => h.ray_not h0 (by have := hmem.2; rw [← e] at this; exact this)
  have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0, hmem.1.2⟩
  refine ⟨t, ht, ?_, hlt, h.into hβ h0 ht (fun r hr => hm r ⟨hr.1, hr.2.trans_le ht.2⟩) fun r hr => hlt r ⟨hr.1.le, hr.2⟩⟩
  have h2 : β t ≠ pt 0 ∧ β t ≠ pole := by
    rcases ht.2.lt_or_eq with h3 | h3
    · have h4 := hm t ⟨ht0, h3⟩
      exact ⟨fun e => real_not 0 (by rw [e] at h4; simpa [realPt] using h4), fun e => pole_not (e ▸ h4)⟩
    · rw [h3]; exact ⟨(ray_pt h1).1, (ray_pt h1).2.1⟩
  rcases trace_cases X hmem.2 with h3 | h3 | h3
  · exact h3
  · exact absurd (h3.trans h.st) h2.1
  · exact absurd (h3.trans h.fin) h2.2

/-- The part of one real ray up to a point, with `0`. -/
theorem seg_conn (t : ℝ) (i : Side) : IsPreconnected (realPt '' {y : ℝ | (y = 0 ∨ y ∈ i.ray) ∧ |y| < t}) := by
  refine IsPreconnected.image ?_ _ (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
  refine OrdConnected.isPreconnected ⟨?_⟩
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ z ⟨h1, h2⟩
  have h3 := abs_lt.1 hx'
  have h4 := abs_lt.1 hy'
  refine ⟨?_, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  cases i <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at hx hy ⊢
  · rcases h2.lt_or_eq with h5 | h5
    · right; rcases hy with hy | hy <;> linarith
    · rw [h5]; exact hy
  · rcases h1.lt_or_eq with h5 | h5
    · right; rcases hx with hx | hx <;> linarith
    · rw [← h5]; exact hx

/-- **The order on the ray**: nearer to `0` in the chart is farther out in the plane. -/
theorem wall_order (h : Dom s X f) {y y₁ r b : ℝ} (hy : y ∈ s.opp.ray) (hy₁ : y₁ ∈ s.opp.ray) (hr : f (realPt y) = realPt r)
    (hb : f (realPt y₁) = realPt b) (hle : |y| ≤ |y₁|) : |b| ≤ |r| := by
  have mem : ∀ {y r : ℝ}, y ∈ s.opp.ray → f (realPt y) = realPt r → r ∈ s.ray := fun {y r} hy e => by
    have : f (realPt y) ∈ s.physicalRay := h.ray ▸ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [e] at this
    obtain ⟨r', hr', e'⟩ := this
    have : r' = r := by exact_mod_cast OnePoint.coe_injective e'
    exact this ▸ hr'
  rcases hle.lt_or_eq with hlt | he
  swap
  · rw [ray_eq hy hy₁ he, hb] at hr
    have : b = r := by exact_mod_cast OnePoint.coe_injective hr
    rw [this]
  have hA := (seg_conn |y₁| s.opp).image f (h.cht.cont.mono (by rintro _ ⟨x, _, rfl⟩; exact real_closed x))
  set A := f '' (realPt '' {y : ℝ | (y = 0 ∨ y ∈ s.opp.ray) ∧ |y| < |y₁|}) with hAd
  have o1 : IsOpen (pt '' closedBall (0 : ℂ) |b|)ᶜ :=
    (OnePoint.isClosed_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall 0 _⟩).isOpen_compl
  have o2 : IsOpen (pt '' ball (0 : ℂ) |b|) := OnePoint.isOpen_image_coe.2 isOpen_ball
  have h0 : pole ∈ A := ⟨realPt 0, ⟨0, ⟨.inl rfl, by simpa using ray_ne hy₁⟩, rfl⟩, by rw [show realPt 0 = pt 0 by simp [realPt], h.f0]⟩
  have hsub : A ⊆ (pt '' closedBall (0 : ℂ) |b|)ᶜ := by
    refine hA.subset_left_of_subset_union o1 o2 (disjoint_compl_left.mono_right (image_mono ball_subset_closedBall)) ?_
      ⟨pole, h0, fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw⟩
    rintro _ ⟨_, ⟨x, ⟨hx, hx'⟩, rfl⟩, rfl⟩
    rcases hx with rfl | hx
    · left; rw [show realPt 0 = pt 0 by simp [realPt], h.f0]; exact fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw
    · have h2 : f (realPt x) ∈ s.physicalRay := h.ray ▸ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨r', hr', e⟩ := h2
      rw [← e]
      have hne : |r'| ≠ |b| := fun e1 => by
        have e2 := ray_eq hr' (mem hy₁ hb) e1
        rw [e2, ← hb] at e
        have e3 := h.cht.inj (real_closed _) (real_closed _) e
        have : y₁ = x := by exact_mod_cast OnePoint.coe_injective e3
        rw [this] at hx'; exact lt_irrefl _ hx'
      rcases hne.lt_or_gt with h3 | h3
      · exact .inr ⟨r', by simpa using h3, rfl⟩
      · left
        rintro ⟨w, hw, e1⟩
        have : w = (r' : ℂ) := OnePoint.coe_injective e1
        rw [this, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hw
        linarith
  have h1 : realPt r ∈ A := ⟨_, ⟨y, ⟨.inr hy, hlt⟩, rfl⟩, hr⟩
  by_contra h2
  exact hsub h1 ⟨r, by simpa using (not_le.1 h2).le, rfl⟩

/-- **The order on the curve**: nearer to `0` in the chart is later on the curve. -/
theorem crv_order (h : Dom s X f) {y y₀ t₀ : ℝ} (hy : y ∈ s.ray) (hy₀ : y₀ ∈ s.ray) (ht : t₀ ∈ I) (hb : f (realPt y₀) = X.run t₀)
    (hle : |y| ≤ |y₀|) : f (realPt y) ∈ X.run '' Icc t₀ 1 := by
  rcases hle.lt_or_eq with hlt | he
  swap
  · rw [ray_eq hy hy₀ he, hb]; exact ⟨t₀, ⟨le_rfl, ht.2⟩, rfl⟩
  have hA := (seg_conn |y₀| s).image f (h.cht.cont.mono (by rintro _ ⟨x, _, rfl⟩; exact real_closed x))
  set A := f '' (realPt '' {y : ℝ | (y = 0 ∨ y ∈ s.ray) ∧ |y| < |y₀|}) with hAd
  have c1 : IsClosed (X.run '' Icc 0 t₀) := (isCompact_Icc.image_of_continuousOn ((N11_3Fin.run_cont X).mono (Icc_subset_Icc_right ht.2))).isClosed
  have c2 : IsClosed (X.run '' Icc t₀ 1) := (isCompact_Icc.image_of_continuousOn ((N11_3Fin.run_cont X).mono (Icc_subset_Icc_left ht.1))).isClosed
  have h0 : pole ∈ A := ⟨realPt 0, ⟨0, ⟨.inl rfl, by simpa using ray_ne hy₀⟩, rfl⟩, by rw [show realPt 0 = pt 0 by simp [realPt], h.f0]⟩
  have hAX : A ⊆ X.trace := by
    rintro _ ⟨_, ⟨x, ⟨hx, _⟩, rfl⟩, rfl⟩
    rcases hx with rfl | hx
    · rw [show realPt 0 = pt 0 by simp [realPt], h.f0, ← h.fin]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    · exact open_sub X (h.crv ▸ ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
  have hn : ∀ q ∈ A, q ≠ X.run t₀ := by
    rintro _ ⟨_, ⟨x, ⟨_, hx⟩, rfl⟩, rfl⟩ e
    rw [← hb] at e
    have e3 := h.cht.inj (real_closed _) (real_closed _) e
    have : x = y₀ := by exact_mod_cast OnePoint.coe_injective e3
    rw [this] at hx; exact lt_irrefl _ hx
  have h1 := isPreconnected_iff_subset_of_disjoint.1 hA _ _ c1.isOpen_compl c2.isOpen_compl (fun q hq => by
      by_contra h2
      simp only [mem_union, mem_compl_iff, not_or, not_not] at h2
      obtain ⟨⟨a, ha, e⟩, ⟨b, hb', e'⟩⟩ := h2
      have h3 := h.simple ⟨ha.1, ha.2.trans ht.2⟩ ⟨ht.1.trans hb'.1, hb'.2⟩ (e.trans e'.symm)
      have : a = t₀ := le_antisymm ha.2 (h3 ▸ hb'.1)
      exact hn q hq (by rw [← e, this]))
    (eq_empty_of_forall_notMem fun q ⟨hq, h2, h3⟩ => by
      obtain ⟨t, ht', rfl⟩ := hAX hq
      rcases le_total t t₀ with h4 | h4
      · exact h2 ⟨t, ⟨ht'.1, h4⟩, rfl⟩
      · exact h3 ⟨t, ⟨h4, ht'.2⟩, rfl⟩)
  rcases h1 with h1 | h1
  swap
  · exact absurd ⟨1, ⟨ht.2, le_rfl⟩, h.fin⟩ (h1 h0)
  have hyA : f (realPt y) ∈ A := ⟨_, ⟨y, ⟨.inr hy, hlt⟩, rfl⟩, rfl⟩
  obtain ⟨t, ht', e⟩ := hAX hyA
  refine ⟨t, ⟨le_of_not_ge fun h4 => h1 hyA ⟨t, ⟨ht'.1, h4⟩, e⟩, ht'.2⟩, e⟩

end Dom
end IGBlueprint.Lib.N14_1FinTrcFwd
