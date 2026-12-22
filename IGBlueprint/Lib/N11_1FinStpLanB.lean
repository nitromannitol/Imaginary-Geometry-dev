import IGBlueprint.Lib.N11_1FinStpBase
import IGBlueprint.Lib.N11_1FinStpHit

/-! # Node 11.1, `Landing`: the weights at the landing point and the second curve

* `below`, `above`: before the landing the curve meets the real line only on the near side of the landing point.
* `sum_right_eq`, `sum_left_eq`: the two words have the same sum of weights up to the landing point.
* `other`: the second curve reaches the same landing point at a finite time `σ`, not after its lifetime. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_1FinStpLan

open IGBlueprint IGBlueprint.Lib.N11_1FinDefs IGBlueprint.Lib.N11_1FinStpDefs IGBlueprint.Lib.N11_1FinOne
open IGBlueprint.Lib.N11_1FinStpBase

variable {k : ℝ} {s : Twin} {t : Bool} {a b : Stage} {x : ℝ}

theorem real_of (h : s.Ok k) {q : ℝ} (hq : (q : ℂ) ∈ s.E t '' (first s).dom) : ∃ y ∈ (first s).G, s.b t y = q := by
  obtain ⟨z, hz, hzq⟩ := hq
  rcases dom_cases hz with h0 | ⟨y, hy, rfl⟩
  · have := E_im_pos (t := t) h h0
    rw [hzq, ofReal_im] at this
    exact absurd this (lt_irrefl _)
  · exact ⟨y, hy, ofReal_injective ((E_real (s := s) (t := t) y).symm.trans hzq)⟩

theorem b_pos (h : s.Ok k) (hx : x ∈ s.G) (h0 : 0 < x) : 0 < s.b t x := by
  have := h.mono t h.zero hx h0
  rwa [h.base t] at this

theorem b_neg (h : s.Ok k) (hx : x ∈ s.G) (h0 : x < 0) : s.b t x < 0 := by
  have := h.mono t hx h.zero h0
  rwa [h.base t] at this

theorem below (h : s.Ok k) (hx : x ∈ s.G) (hx' : x ∉ (first s).G) (h0 : 0 < x) {q : ℝ}
    (hq : (q : ℂ) ∈ s.E t '' (first s).dom) : q < s.b t x := by
  obtain ⟨y, hy, rfl⟩ := real_of h hq
  refine h.mono t (first_sub hy) hx (not_le.1 fun hh => hx' ?_)
  exact first_ord.out (first_ok h).zero hy ⟨h0.le, hh⟩

theorem above (h : s.Ok k) (hx : x ∈ s.G) (hx' : x ∉ (first s).G) (h0 : x < 0) {q : ℝ}
    (hq : (q : ℂ) ∈ s.E t '' (first s).dom) : s.b t x < q := by
  obtain ⟨y, hy, rfl⟩ := real_of h hq
  refine h.mono t hx (first_sub hy) (not_le.1 fun hh => hx' ?_)
  exact first_ord.out hy (first_ok h).zero ⟨hh, h0.le⟩

/-! ### The weights up to a genuine boundary point -/

theorem contB (h : s.Ok k) (hx : x ∈ s.G) : ContinuousAt (s.b t) x := by
  have h1 : ContinuousOn (fun y : ℝ => (s.E t (y : ℂ)).re) s.G :=
    Complex.continuous_re.comp_continuousOn ((contE (t := t) h).comp Complex.continuous_ofReal.continuousOn
      fun y hy => Or.inr ⟨y, hy, rfl⟩)
  have h2 := h1.continuousAt (h.op.mem_nhds hx)
  simpa only [E_real, ofReal_re] using h2

theorem ev_right (h : s.Ok k) (hx : x ∈ s.G) {n : ℕ} (m : Fin n → ℝ) :
    ∀ᶠ y in 𝓝[>] x, ∀ j, m j ≤ s.b t y ↔ m j ≤ s.b t x := by
  refine eventually_all.2 fun j => ?_
  rcases le_or_gt (m j) (s.b t x) with hj | hj
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h.op.mem_nhds hx)] with y hy hyG
    exact ⟨fun _ => hj, fun _ => hj.trans (h.mono t hx hyG hy).le⟩
  · filter_upwards [nhdsWithin_le_nhds ((contB (t := t) h hx).eventually_lt_const hj)] with y hy
    exact ⟨fun hh => absurd hh (not_le.2 hy), fun hh => absurd hh (not_le.2 hj)⟩

theorem ev_left (h : s.Ok k) (hx : x ∈ s.G) {n : ℕ} (m : Fin n → ℝ) :
    ∀ᶠ y in 𝓝[<] x, ∀ j, s.b t y < m j ↔ s.b t x ≤ m j := by
  refine eventually_all.2 fun j => ?_
  rcases le_or_gt (s.b t x) (m j) with hj | hj
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h.op.mem_nhds hx)] with y hy hyG
    exact ⟨fun _ => hj, fun _ => (h.mono t hyG hx hy).trans_le hj⟩
  · filter_upwards [nhdsWithin_le_nhds ((contB (t := t) h hx).eventually_const_lt hj)] with y hy
    exact ⟨fun hh => absurd hh (not_lt.2 hy.le), fun hh => absurd hh (not_le.2 hj)⟩

theorem fac_pos (hk : ordinary k) : 0 < Real.pi / Real.sqrt k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)

theorem sum_right_eq (hk : ordinary k) (h : s.Ok k) (hx : x ∈ s.G) (h0 : 0 < x) :
    ∑ j ∈ Finset.univ.filter (fun j => (s.w false).xR j ≤ s.b false x), (s.w false).ρR j =
      ∑ j ∈ Finset.univ.filter (fun j => (s.w true).xR j ≤ s.b true x), (s.w true).ρR j := by
  have hh : ∀ᶠ y in 𝓝[>] x, (s.w false).heights k (s.b false y) = (s.w true).heights k (s.b true y) :=
    nhdsWithin_mono x (fun y (hy : x < y) => hy.ne') (h.heights x hx)
  have hG : ∀ᶠ y in 𝓝[>] x, y ∈ s.G := nhdsWithin_le_nhds (h.op.mem_nhds hx)
  obtain ⟨y, h1, h2, h3, h4, h5⟩ := (hh.and (hG.and
    ((ev_right (t := false) h hx (s.w false).xR).and ((ev_right (t := true) h hx (s.w true).xR).and
      self_mem_nhdsWithin)))).exists
  have h6 : ∀ t, ¬ s.b t y < 0 := fun t => (b_pos h h2 (h0.trans h5)).le.not_gt
  unfold Word.heights InteractingSLE.forceBoundaryData at h1
  rw [ite_eq_right (h6 false), ite_eq_right (h6 true)] at h1
  have h7 := add_left_cancel (mul_left_cancel₀ (fac_pos hk).ne' h1)
  rwa [Finset.filter_congr fun j _ => h3 j, Finset.filter_congr fun j _ => h4 j] at h7

theorem sum_left_eq (hk : ordinary k) (h : s.Ok k) (hx : x ∈ s.G) (h0 : x < 0) :
    ∑ j ∈ Finset.univ.filter (fun j => s.b false x ≤ (s.w false).xL j), (s.w false).ρL j =
      ∑ j ∈ Finset.univ.filter (fun j => s.b true x ≤ (s.w true).xL j), (s.w true).ρL j := by
  have hh : ∀ᶠ y in 𝓝[<] x, (s.w false).heights k (s.b false y) = (s.w true).heights k (s.b true y) :=
    nhdsWithin_mono x (fun y (hy : y < x) => hy.ne) (h.heights x hx)
  have hG : ∀ᶠ y in 𝓝[<] x, y ∈ s.G := nhdsWithin_le_nhds (h.op.mem_nhds hx)
  obtain ⟨y, h1, h2, h3, h4, h5⟩ := (hh.and (hG.and
    ((ev_left (t := false) h hx (s.w false).xL).and ((ev_left (t := true) h hx (s.w true).xL).and
      self_mem_nhdsWithin)))).exists
  have h6 : ∀ t, s.b t y < 0 := fun t => b_neg h h2 ((show y < x from h5).trans h0)
  unfold Word.heights InteractingSLE.forceBoundaryData at h1
  rw [ite_eq_left (h6 false), ite_eq_left (h6 true)] at h1
  have h7 := add_left_cancel (mul_left_cancel₀ (neg_ne_zero.2 (fac_pos hk).ne') h1)
  rwa [Finset.filter_congr fun j _ => h3 j, Finset.filter_congr fun j _ => h4 j] at h7

/-! ### The second curve -/

theorem other {w w' : Word} (h : s.Ok k) (ha : Nice k w a) (hb : Nice k w' b) (h1 : Covers (first s) false a b)
    {τ : ℝ≥0} (hl : Lands s false a τ x) (ht : a.track τ ⊆ s.E false '' s.dom) :
    ∃ σ : ℝ≥0, 0 < σ ∧ (σ : ℝ≥0∞) ≤ b.life ∧ b.η σ = ((s.b true x : ℝ) : ℂ) ∧
      (∀ v < σ, b.η v ∈ s.E true '' (first s).dom) ∧
      ∀ z ∈ s.dom, s.E false z ∈ a.track τ ↔ s.E true z ∈ b.track σ := by
  have hx : (x : ℂ) ∈ s.dom := Or.inr ⟨x, hl.mem, rfl⟩
  have fol := follows_of_covers (first_ok h) ha hb h1
  have hal : ∀ {u}, u ≤ τ → (u : ℝ≥0∞) < a.life := fun hu => (ENNReal.coe_le_coe.2 hu).trans_lt hl.lt
  have htr : ∀ {S}, S < τ → a.track S ⊆ s.E false '' (first s).dom := by
    rintro S hS _ ⟨u, hu, rfl⟩
    exact hl.before u (hu.2.trans_lt hS)
  -- the common coordinate
  have hy : ∀ u ≤ τ, ∃ y ∈ s.dom, s.E false y = a.η u := fun u hu => ht ⟨u, ⟨zero_le, hu⟩, rfl⟩
  choose! y hyd hye using hy
  have hyτ : y τ = x := injE (t := false) h (hyd τ le_rfl) hx ((hye τ le_rfl).trans (hl.hit.trans (E_real x).symm))
  have hyf : ∀ u < τ, y u ∈ (first s).dom := fun u hu => by
    obtain ⟨z, hz, hze⟩ := hl.before u hu
    rwa [← injE (t := false) h (first_dom hz) (hyd u hu.le) (hze.trans (hye u hu.le).symm)]
  have hyc : ContinuousOn y (Icc 0 τ) := by
    obtain ⟨K, hK, hKd, hKt⟩ := exists_compact h (isCompact_Icc.image ha.cont) ht
    refine cont_lift hK ((contE (t := false) h).mono hKd) ((injE h).mono hKd) (fun u hu => ?_)
      (ha.cont.continuousOn.congr fun u hu => hye u hu.2)
    obtain ⟨z, hz, hze⟩ := hKt ⟨u, hu, rfl⟩
    rwa [← injE (t := false) h (hKd hz) (hyd u hu.2) (hze.trans (hye u hu.2).symm)]
  -- the clock
  have hφ : ∀ u < τ, ∃ v : ℝ≥0, (v : ℝ≥0∞) < b.life ∧ b.η v = s.E true (y u) := fun u hu => by
    obtain ⟨φ, -, -, -, h4, h5⟩ := fol u (hal hu.le) (htr hu)
    obtain ⟨z, hz, h6, h7⟩ := h5 u le_rfl
    refine ⟨φ u, h4, ?_⟩
    rw [← injE (t := false) h (first_dom hz) (hyd u hu.le) (h6.trans (hye u hu.le).symm)]
    exact h7.symm
  choose! φ hφl hφe using hφ
  have key : ∀ S < τ, φ 0 = 0 ∧ StrictMonoOn φ (Icc 0 S) ∧ ContinuousOn φ (Icc 0 S) := fun S hS => by
    obtain ⟨ψ, h2, h3, h4, h5, h6⟩ := fol S (hal hS.le) (htr hS)
    have e : ∀ u ∈ Icc 0 S, φ u = ψ u := fun u hu => by
      obtain ⟨z, hz, h7, h8⟩ := h6 u hu.2
      have hu' := hu.2.trans_lt hS
      rw [injE (t := false) h (first_dom hz) (hyd u hu'.le) (h7.trans (hye u hu'.le).symm)] at h8
      refine hb.inj (hφl u hu') ?_ ((hφe u hu').trans h8)
      exact (ENNReal.coe_le_coe.2 (h3.monotoneOn hu ⟨zero_le, le_rfl⟩ hu.2)).trans_lt h5
    exact ⟨(e 0 ⟨le_rfl, zero_le⟩).trans h2, h3.congr fun u hu => (e u hu).symm, h4.congr e⟩
  have hφ0 : φ 0 = 0 := (key 0 hl.pos).1
  have hm : ∀ {u v}, u < v → v < τ → φ u < φ v := fun huv hv =>
    (key _ hv).2.1 ⟨zero_le, huv.le⟩ ⟨zero_le, le_rfl⟩ huv
  have hmo : MonotoneOn φ (Iio τ) := fun u _ v hv huv => by
    rcases huv.lt_or_eq with hh | rfl
    · exact (hm hh hv).le
    · exact le_rfl
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hl.pos⟩
  have hlim : Tendsto (fun u => b.η (φ u)) (𝓝[<] τ) (𝓝 (s.E true x)) := by
    have h2 : ContinuousWithinAt (fun u => s.E true (y u)) (Icc 0 τ) τ :=
      ((contE (t := true) h).comp hyc fun u hu => hyd u hu.2) τ ⟨zero_le, le_rfl⟩
    have h3 : Tendsto (fun u => s.E true (y u)) (𝓝[<] τ) (𝓝 (s.E true (y τ))) :=
      h2.mono fun u hu => ⟨zero_le, (show u < τ from hu).le⟩
    rw [hyτ] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu using (hφe u hu).symm
  have hub : b.life ≠ ⊤ → b.life.toNNReal ∈ upperBounds (φ '' Iio τ) := by
    rintro hne _ ⟨u, hu, rfl⟩
    exact ENNReal.le_toNNReal_of_coe_le (hφl u hu).le hne
  have hbd : BddAbove (φ '' Iio τ) := by
    by_contra hn
    have hlife : b.life = ⊤ := by_contra fun hne => hn ⟨_, hub hne⟩
    have h2 : Tendsto φ (𝓝[<] τ) atTop := by
      refine tendsto_atTop.2 fun M => ?_
      obtain ⟨_, ⟨u, hu, rfl⟩, hM⟩ := not_bddAbove_iff.1 hn M
      filter_upwards [Ioo_mem_nhdsLT hu] with v hv
      exact hM.le.trans (hm hv.1 hv.2).le
    have h3 := (N2_8Transfer.tendsto_norm_of_pole (hb.generated.2.2.2 hlife)).comp h2
    exact not_tendsto_atTop_of_tendsto_nhds hlim.norm h3
  have hne : (φ '' Iio τ).Nonempty := ⟨_, 0, hl.pos, rfl⟩
  set σ := sSup (φ '' Iio τ) with hσ
  have hσl : Tendsto φ (𝓝[<] τ) (𝓝 σ) := hmo.tendsto_nhdsLT hbd
  have hlt : ∀ u < τ, φ u < σ := fun u hu => by
    obtain ⟨v, huv, hv⟩ := exists_between hu
    exact (hm huv hv).trans_le (le_csSup hbd ⟨v, hv, rfl⟩)
  have hsur : ∀ v < σ, ∃ u < τ, φ u = v := fun v hv => by
    obtain ⟨_, ⟨u, hu, rfl⟩, hvu⟩ := exists_lt_of_lt_csSup hne hv
    obtain ⟨r, hr, hrv⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ u) (key u hu).2.2
      ⟨by rw [hφ0]; exact zero_le, hvu.le⟩
    exact ⟨r, hr.2.trans_lt hu, hrv⟩
  have hσe : b.η σ = s.E true x := tendsto_nhds_unique ((hb.cont.tendsto σ).comp hσl) hlim
  refine ⟨σ, ?_, ?_, hσe.trans (E_real x), fun v hv => ?_, fun z hz => ⟨?_, ?_⟩⟩
  · exact lt_of_le_of_lt zero_le (hlt 0 hl.pos)
  · rcases eq_or_ne b.life ⊤ with e | e
    · rw [e]; exact le_top
    · exact (ENNReal.coe_le_coe.2 (csSup_le hne (hub e))).trans (ENNReal.coe_toNNReal e).le
  · obtain ⟨u, hu, rfl⟩ := hsur v hv
    exact ⟨y u, hyf u hu, (hφe u hu).symm⟩
  · rintro ⟨u, hu, hue⟩
    have e : z = y u := injE (t := false) h hz (hyd u hu.2) (hue.symm.trans (hye u hu.2).symm)
    subst e
    rcases hu.2.lt_or_eq with hu' | rfl
    · exact ⟨φ u, ⟨zero_le, (hlt u hu').le⟩, hφe u hu'⟩
    · rw [hyτ]
      exact ⟨σ, ⟨zero_le, le_rfl⟩, hσe⟩
  · rintro ⟨v, hv, hve⟩
    rcases hv.2.lt_or_eq with hv' | rfl
    · obtain ⟨u, hu, rfl⟩ := hsur v hv'
      rw [injE (t := true) h hz (hyd u hu.le) (hve.symm.trans (hφe u hu)), hye u hu.le]
      exact ⟨u, ⟨zero_le, hu.le⟩, rfl⟩
    · rw [injE (t := true) h hz hx (hve.symm.trans hσe), E_real, ← hl.hit]
      exact ⟨τ, ⟨zero_le, le_rfl⟩, rfl⟩

end IGBlueprint.Lib.N11_1FinStpLan
