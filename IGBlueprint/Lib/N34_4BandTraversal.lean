import IGBlueprint.Lib.N34_4BandDense
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N4_6ChartCode
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N2_3Obs
import IGBlueprint.Lib.N42_1ChartRead
import IGBlueprint.Lib.N24_2_StopObs
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.CurveBorel

/-!
# Node 34.4, the traversal of a room from its chart and the order of its seeds

In a room of the right side, the block of the contour is read from the window of the room and the
order in which the contour visits a countable dense set of points: the area of the points visited
between two seeds is the time between them. The traversal is the lift of the block through the
chart. `bandTraversal` is the piece `traversal_of_order` of the reading of the disk; the frozen
facts 32.2 and 32.3 enter as written out hypotheses.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib.N34_3

namespace Trav

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

local instance : BorelSpace Sph := ⟨rfl⟩

/-! ### Curves -/

/-- The clock of a nonconstant path is positive. -/
theorem clock_pos_ne {p : RawCurve} {a b : unitInterval} (h : p a ≠ p b) :
    0 < Curve.clock p 1 := by
  rcases (N4_3Rep.clock_nonneg p 1).lt_or_eq with h' | h'
  · exact h'
  have key : ∀ c : unitInterval, p 0 = p c := fun c => by
    refine N4_3Rep.eq_of_clock_eq p (a := 0) (b := c) unitInterval.nonneg' ?_
    have h1 : Curve.clock p c ≤ Curve.clock p 1 := N4_3Rep.clock_mono p unitInterval.le_one'
    have h2 := N4_3Rep.clock_nonneg p c
    rw [N4_3Rep.clock_zero]
    linarith
  exact absurd ((key a).symm.trans (key b)) h

/-- A path is constant where its normalized clock is. -/
theorem const_of_Phi_eq {p : RawCurve} (hL : 0 < Curve.clock p 1) {a b : unitInterval}
    (h : N4_3Rep.Phi p a = N4_3Rep.Phi p b) {m : unitInterval} (ha : a ≤ m) (hb : m ≤ b) :
    p m = p a := by
  refine (N4_3Rep.eq_of_Phi_eq p hL ?_).symm
  exact le_antisymm (N4_3Rep.Phi_mono p ha) ((N4_3Rep.Phi_mono p hb).trans h.symm.le)

/-- A reparametrization by a normalized clock does not change the curve. -/
theorem ofRaw_comp_Phi (r p : RawCurve) (hL : 0 < Curve.clock p 1) :
    Curve.ofRaw (r.comp ⟨N4_3Rep.Phi p, N4_3Rep.Phi_continuous p⟩) = Curve.ofRaw r :=
  Quot.sound (N5_2.matchCost_comp_zero r (N4_3Rep.Phi_continuous p) (N4_3Rep.Phi_mono p)
    (N4_3Rep.Phi_zero p hL) (N4_3Rep.Phi_one p hL))

/-- **Lifting a curve.** If the image of the curve `t` under `f` is the curve of `g` and the fibres
of `f` on `K` are countable, then `t` has a parametrization which lies over `g` exactly. -/
theorem lift_curve {K : Set Sph} (f : C(K, Sph)) (t g : RawCurve) (htK : ∀ u, t u ∈ K)
    (hfib : ∀ v, {y : K | f y = v}.Countable)
    (he : Curve.ofRaw (f.comp ⟨fun u => ⟨t u, htK u⟩, t.continuous.subtype_mk htK⟩) =
      Curve.ofRaw g)
    (hg : ∃ a b, g a ≠ g b) :
    ∃ β : C(unitInterval, K), (∀ u, f (β u) = g u) ∧
      Curve.ofRaw ⟨fun u => (β u : Sph), continuous_subtype_val.comp β.continuous⟩ =
        Curve.ofRaw t := by
  set tK : C(unitInterval, K) := ⟨fun u => ⟨t u, htK u⟩, t.continuous.subtype_mk htK⟩ with htKd
  set p : RawCurve := f.comp tK with hp
  have htr : range p = range g := by
    rw [← N15_3G1Cut.trace_ofRaw, ← N15_3G1Cut.trace_ofRaw, he]
  have hpne : ∃ a b, p a ≠ p b := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a, b, hab⟩ := hg
    obtain ⟨a', ha'⟩ : g a ∈ range p := htr ▸ mem_range_self a
    obtain ⟨b', hb'⟩ : g b ∈ range p := htr ▸ mem_range_self b
    exact hab (ha'.symm.trans ((hcon a' b').trans hb'))
  obtain ⟨a1, b1, h1⟩ := hpne
  obtain ⟨a2, b2, h2⟩ := hg
  have hLp : 0 < Curve.clock p 1 := clock_pos_ne h1
  have hLg : 0 < Curve.clock g 1 := clock_pos_ne h2
  -- the lift is constant on the fibres of the clock of its image
  have hconst : ∀ a b : unitInterval, N4_3Rep.Phi p a = N4_3Rep.Phi p b → tK a = tK b := by
    intro a b hab
    wlog hle : a ≤ b generalizing a b
    · exact (this b a hab.symm (le_of_not_ge hle)).symm
    have hsub : tK '' Icc a b ⊆ {y : K | f y = p a} := by
      rintro _ ⟨m, hm, rfl⟩
      exact const_of_Phi_eq hLp hab hm.1 hm.2
    have hpre : IsPreconnected (tK '' Icc a b) :=
      isPreconnected_Icc.image _ tK.continuous.continuousOn
    exact ((hfib (p a)).mono hsub).isTotallyDisconnected _ Subset.rfl hpre
      (mem_image_of_mem _ (left_mem_Icc.2 hle)) (mem_image_of_mem _ (right_mem_Icc.2 hle))
  set σ := Function.surjInv (N4_3Rep.Phi_surj p hLp) with hσd
  have hσ : ∀ x, N4_3Rep.Phi p (σ x) = x := Function.surjInv_eq (N4_3Rep.Phi_surj p hLp)
  have hq : IsQuotientMap (N4_3Rep.Phi p) :=
    (N4_3Rep.Phi_continuous p).isClosedMap.isQuotientMap (N4_3Rep.Phi_continuous p)
      (N4_3Rep.Phi_surj p hLp)
  have hcomp : (tK ∘ σ) ∘ N4_3Rep.Phi p = tK := funext fun a => hconst _ _ (hσ _)
  have hβ' : Continuous (tK ∘ σ) := by
    rw [hq.continuous_iff, hcomp]
    exact tK.continuous
  set β' : C(unitInterval, K) := ⟨tK ∘ σ, hβ'⟩ with hβ'd
  set E := Curve.ofRaw g with hE
  have hEp : ∀ a, E.rep (N4_3Rep.Phi p a) = p a := fun a => by
    rw [← he]
    exact N1_1.rep_ofRaw_Phi hLp a
  have hEg : ∀ a, E.rep (N4_3Rep.Phi g a) = g a := fun a => N1_1.rep_ofRaw_Phi hLg a
  refine ⟨β'.comp ⟨N4_3Rep.Phi g, N4_3Rep.Phi_continuous g⟩, fun u => ?_, ?_⟩
  · change f (tK (σ (N4_3Rep.Phi g u))) = g u
    change p (σ (N4_3Rep.Phi g u)) = g u
    rw [← hEp, hσ, hEg]
  · set r : RawCurve := ⟨fun u => (β' u : Sph), continuous_subtype_val.comp β'.continuous⟩ with hr
    have h3 : Curve.ofRaw (r.comp ⟨N4_3Rep.Phi p, N4_3Rep.Phi_continuous p⟩) = Curve.ofRaw r :=
      ofRaw_comp_Phi r p hLp
    have h4 : r.comp ⟨N4_3Rep.Phi p, N4_3Rep.Phi_continuous p⟩ = t := by
      ext1 a
      change ((tK (σ (N4_3Rep.Phi p a))) : Sph) = t a
      rw [hconst _ _ (hσ (N4_3Rep.Phi p a))]
      rfl
    rw [h4] at h3
    rw [h3]
    exact ofRaw_comp_Phi r g hLg

/-! ### The contour in a room -/

/-- The contour time of the parameter `u` of the right half. -/
def clk (z0 u : ℝ) : ℝ := z0 + u/(1-u)

theorem clk_lt {z0 u v : ℝ} (hu : u < 1) (hv : v < 1) : clk z0 u < clk z0 v ↔ u < v := by
  unfold clk
  rw [add_lt_add_iff_left, div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

theorem clk_le {z0 u v : ℝ} (hu : u < 1) (hv : v < 1) : clk z0 u ≤ clk z0 v ↔ u ≤ v := by
  rw [← not_lt, ← not_lt, clk_lt hv hu]

theorem clk_continuousOn (z0 : ℝ) : ContinuousOn (clk z0) (Iio 1) := by
  refine continuousOn_const.add (continuousOn_id.div (continuousOn_const.sub continuousOn_id)
    fun u hu => ?_)
  exact (sub_pos.2 (show u < 1 from hu)).ne'

/-- The parameter of a later time. -/
theorem clk_surj {z0 t : ℝ} (ht : z0 ≤ t) :
    ∃ u : unitInterval, (u : ℝ) < 1 ∧ clk z0 u = t := by
  have h1 : (0:ℝ) < 1 + (t-z0) := by linarith
  have h2 : (t-z0)/(1+(t-z0)) < 1 := (div_lt_one h1).2 (by linarith)
  refine ⟨⟨(t-z0)/(1+(t-z0)), div_nonneg (by linarith) h1.le, h2.le⟩, h2, ?_⟩
  unfold clk
  have h3 : 1 - (t-z0)/(1+(t-z0)) = 1/(1+(t-z0)) := by
    rw [eq_div_iff h1.ne', sub_mul, one_mul, div_mul_cancel₀ _ h1.ne']
    ring
  change z0 + (t-z0)/(1+(t-z0))/(1 - (t-z0)/(1+(t-z0))) = t
  rw [h3]
  field_simp
  ring

/-- The first visit of a point. -/
theorem through_spec {c : Contour} (hc : c.atArea) (w : ℂ) :
    c.η (c.through w) = w ∧ ∀ s, (∀ t, c.η t = w → s < t) → s < c.through w := by
  have hcont : Continuous c.η := hc.1.1
  have hcl : IsClosed (c.η ⁻¹' {w}) := isClosed_singleton.preimage hcont
  have hne : (c.η ⁻¹' {w}).Nonempty := hc.2.1 w
  -- the preimage is bounded below since the path goes to infinity
  have hbdd : BddBelow (c.η ⁻¹' {w}) := by
    have h := hc.1.2.1
    have h1 : ∀ᶠ t in atBot, (pt ∘ c.η) t ∈ ({pt w}ᶜ : Set Sph) :=
      h.eventually (isOpen_compl_singleton.mem_nhds (OnePoint.infty_ne_coe w))
    obtain ⟨a, ha⟩ := eventually_atBot.1 h1
    refine ⟨a, fun t ht => le_of_not_gt fun hta => ha t hta.le ?_⟩
    change pt (c.η t) = pt w
    exact congrArg pt ht
  have hmem := hcl.csInf_mem hne hbdd
  refine ⟨hmem, fun s hs => ?_⟩
  exact hs _ hmem

theorem through_le {c : Contour} (hc : c.atArea) {w : ℂ} {t : ℝ} (ht : c.η t = w) :
    c.through w ≤ t := by
  have hbdd : BddBelow (c.η ⁻¹' {w}) := by
    have h := hc.1.2.1
    have h1 : ∀ᶠ t in atBot, (pt ∘ c.η) t ∈ ({pt w}ᶜ : Set Sph) :=
      h.eventually (isOpen_compl_singleton.mem_nhds (OnePoint.infty_ne_coe w))
    obtain ⟨a, ha⟩ := eventually_atBot.1 h1
    refine ⟨a, fun t ht => le_of_not_gt fun hta => ha t hta.le ?_⟩
    change pt (c.η t) = pt w
    exact congrArg pt ht
  exact csInf_le hbdd ht

/-- A dyadic seed lies in every nonempty open set. -/
theorem seed_dense {q : ℕ → ℂ} (hq : range q = dyadicSeeds ⊤) {O : Set ℂ} (hO : IsOpen O)
    (hne : O.Nonempty) : ∃ m, q m ∈ O := by
  obtain ⟨w, hw⟩ := hne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO w hw
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2/r) (one_lt_two (α := ℝ))
  have h2 : (0:ℝ) < 2^j := by positivity
  set a : ℤ := ⌊w.re * 2^j⌋ with ha
  set b : ℤ := ⌊w.im * 2^j⌋ with hb
  set v : ℂ := ((a:ℂ) + b*Complex.I)/2^j with hv
  have hmem : v ∈ dyadicSeeds ⊤ := ⟨mem_univ _, j, a, b, rfl⟩
  have hvc : v = ((a/2^j : ℝ) : ℂ) + ((b/2^j : ℝ) : ℂ) * Complex.I := by
    rw [hv]; push_cast; ring
  have hre : v.re = a/2^j := by rw [hvc]; simp [Complex.div_ofNat_re, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_pow, ← Complex.ofReal_div]
  have him : v.im = b/2^j := by rw [hvc]; simp [Complex.div_ofNat_im, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_pow, ← Complex.ofReal_div]
  have key : ∀ x : ℝ, |(⌊x * 2^j⌋ : ℝ)/2^j - x| ≤ 1/2^j := by
    intro x
    have h3 := Int.floor_le (x * 2^j)
    have h4 := Int.lt_floor_add_one (x * 2^j)
    have h5 : (⌊x * 2^j⌋ : ℝ)/2^j - x = ((⌊x * 2^j⌋ : ℝ) - x*2^j)/2^j := by field_simp
    rw [h5, abs_div, abs_of_pos h2]
    refine (div_le_div_iff_of_pos_right h2).2 (abs_le.2 ⟨by linarith, by linarith⟩)
  have hd : ‖v - w‖ < r := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re, Complex.sub_im, hre, him]
    have h6 : 2/2^j < r := by
      rw [div_lt_iff₀ h2]
      have := (div_lt_iff₀ hr).1 hj
      linarith
    refine lt_of_le_of_lt (add_le_add (key w.re) (key w.im)) ?_
    rw [← add_div]
    norm_num
    exact h6
  obtain ⟨m, hm⟩ : v ∈ range q := hq ▸ hmem
  refine ⟨m, hm ▸ hsub ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact hd

/-- The image of a closed set of times under the contour is closed. -/
theorem isClosed_image {c : Contour} (hc : c.atArea) {S : Set ℝ} (hS : IsClosed S) :
    IsClosed (c.η '' S) := by
  have hcont : Continuous c.η := hc.1.1
  have hco : ∀ {l : Filter ℝ}, Tendsto (pt ∘ c.η) l (𝓝 pole) →
      Tendsto c.η l (cocompact ℂ) := by
    intro l hl
    rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap_iff.2 hl
  have h : IsProperMap c.η := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨hcont, ?_⟩
    rw [cocompact_eq_atBot_atTop]
    exact (hco hc.1.2.1).sup (hco hc.1.2.2)
  exact h.isClosedMap S hS

/-- A time interval spent in an open set contains the first visit of a seed. -/
theorem seed_time {c : Contour} (hc : c.atArea) {q : ℕ → ℂ} (hq : range q = dyadicSeeds ⊤)
    {W : Set ℂ} (hW : IsOpen W) {s1 s2 : ℝ} (h12 : s1 < s2) (h : ∀ t ∈ Ioo s1 s2, c.η t ∈ W) :
    ∃ m, q m ∈ W ∧ c.through (q m) ∈ Ioo s1 s2 := by
  set K1 := c.η '' Iic s1 with hK1
  set K2 := c.η '' Ici s2 with hK2
  have hn1 : volume (c.interval s1 s2 ∩ K1) = 0 := by
    have hsub : c.interval s1 s2 ∩ K1 ⊆ ⋃ n : ℕ, c.interval (s1-n) s1 ∩ c.interval s1 s2 := by
      rintro x ⟨hx, t, ht, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (s1 - t)
      exact mem_iUnion.2 ⟨n, ⟨t, ⟨by linarith, ht⟩, rfl⟩, hx⟩
    refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    exact volume_past_future hc (by linarith) h12.le
  have hn2 : volume (c.interval s1 s2 ∩ K2) = 0 := by
    have hsub : c.interval s1 s2 ∩ K2 ⊆ ⋃ n : ℕ, c.interval s1 s2 ∩ c.interval s2 (s2+n) := by
      rintro x ⟨hx, t, ht, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (t - s2)
      exact mem_iUnion.2 ⟨n, hx, ⟨t, ⟨ht, by linarith⟩, rfl⟩⟩
    refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    exact volume_past_future hc h12.le (by linarith)
  have hpos : (c.interval s1 s2 \ (K1 ∪ K2)).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    have hsub : c.interval s1 s2 ⊆ (c.interval s1 s2 ∩ K1) ∪ (c.interval s1 s2 ∩ K2) := by
      intro x hx
      rw [← inter_union_distrib_left]
      exact ⟨hx, diff_eq_empty.1 he hx⟩
    have h0 := measure_mono_null hsub (measure_union_null hn1 hn2)
    rw [hc.2.2 s1 s2 h12.le, ENNReal.ofReal_eq_zero] at h0
    linarith
  obtain ⟨_, ⟨t, ht, rfl⟩, hy⟩ := hpos
  have hts : t ∈ Ioo s1 s2 := by
    refine ⟨lt_of_le_of_ne ht.1 fun e => ?_, lt_of_le_of_ne ht.2 fun e => ?_⟩
    · exact hy (Or.inl ⟨t, e.ge, rfl⟩)
    · exact hy (Or.inr ⟨t, e.ge, rfl⟩)
  have hO : IsOpen (W ∩ (K1 ∪ K2)ᶜ) :=
    hW.inter ((isClosed_image hc isClosed_Iic).union (isClosed_image hc isClosed_Ici)).isOpen_compl
  obtain ⟨m, hm⟩ := seed_dense hq hO ⟨c.η t, h t hts, hy⟩
  have hpre : ∀ t', c.η t' = q m → t' ∈ Ioo s1 s2 := by
    intro t' ht'
    refine ⟨lt_of_not_ge fun hle => ?_, lt_of_not_ge fun hle => ?_⟩
    · exact hm.2 (Or.inl ⟨t', hle, ht'⟩)
    · exact hm.2 (Or.inr ⟨t', hle, ht'⟩)
  exact ⟨m, hm.1, hpre _ (through_spec hc (q m)).1⟩

/-- **The contour in a room of the right side.** The times of the room fill a compact interval
densely, the block of the contour is the contour on that interval, every point of the room is first
visited in it, and the contour reaches the points of the room in the order of their first
visits. -/
theorem room_times {c : Contour} (hc : c.atArea) (z : ℂ) (A B : Curve)
    (hcb : c.commonBoundary z A B) (l : Lens) (W : Set ℂ) (hW : IsOpen W) (hWne : W.Nonempty)
    (hsub : W ⊆ points (c.openSide z .right)) (hbdd : pole ∉ closure (pt '' W))
    (hwin : onSphere (l.window z) = pt '' W) (hob : l.orderedBlock z (c.side z .right)) :
    ∃ t0 t1 : ℝ, t0 < t1 ∧
      (∀ w ∈ W, c.η (c.through w) = w ∧ c.through w ∈ Icc t0 t1) ∧
      (∀ t ∈ Icc t0 t1, t ∈ closure {s | s ∈ Ioo t0 t1 ∧ c.η s ∈ W}) ∧
      (∀ w ∈ W, ∀ w' ∈ W, ((c.side z .right).firstTime {pt w} <
        (c.side z .right).firstTime {pt w'} ↔ c.through w < c.through w')) ∧
      ∃ g : RawCurve, (∀ s : unitInterval, g s = pt (c.η (t0 + (t1-t0)*s))) ∧
        l.block z (c.side z .right) = Curve.ofRaw g := by
  set z0 := c.through z with hz0
  have hcont : Continuous c.η := hc.1.1
  have hsr : ContinuousOn (sideRun c z 1) unitInterval :=
    continuousOn_sideRun hc.1 z (Or.inl rfl)
  set p : RawCurve := ⟨fun u => sideRun c z 1 u, hsr.restrict⟩ with hp
  have ha : c.side z .right = Curve.ofRaw p := by
    have h1 : c.side z .right = Curve.ofFun (sideRun c z 1) := rfl
    rw [h1]
    exact N1_2.ofFun_eq_ofRaw fun _ => rfl
  have hp1 : ∀ u : unitInterval, (u:ℝ) < 1 → p u = pt (c.η (clk z0 u)) := by
    intro u hu
    change sideRun c z 1 u = _
    unfold sideRun
    rw [if_pos hu, one_mul]
    rfl
  have hp2 : ∀ u : unitInterval, ¬ (u:ℝ) < 1 → p u = pole := by
    intro u hu
    change sideRun c z 1 u = _
    exact if_neg hu
  have h01 : p 0 ≠ p 1 := by
    rw [hp1 0 (by norm_num), hp2 1 (by simp)]
    exact OnePoint.coe_ne_infty _
  have hL : 0 < Curve.clock p 1 := clock_pos_ne h01
  -- the normalized clock is an order isomorphism
  have hinj : Function.Injective (N4_3Rep.Phi p) := by
    intro a b hab
    wlog hle : a ≤ b generalizing a b
    · exact (this hab.symm (le_of_not_ge hle)).symm
    by_contra hne
    have hlt : (a:ℝ) < b := lt_of_le_of_ne hle fun e => hne (Subtype.ext e)
    set m : ℝ := ((a:ℝ)+b)/2 with hm
    have hm1 : m < 1 := by rw [hm]; linarith [b.2.2]
    have ha1 : (a:ℝ) < 1 := by linarith [b.2.2]
    have ham : (a:ℝ) < m := by rw [hm]; linarith
    have hmb : m ≤ b := by rw [hm]; linarith
    have hτ : clk z0 a < clk z0 m := (clk_lt ha1 hm1).2 ham
    have hsubη : c.interval (clk z0 a) (clk z0 m) ⊆ {c.η (clk z0 a)} := by
      rintro _ ⟨t, ht, rfl⟩
      have hz : z0 ≤ clk z0 a := le_add_of_nonneg_right (div_nonneg a.2.1 (by linarith))
      obtain ⟨u, hu1, rfl⟩ := clk_surj (z0 := z0) (t := t) (hz.trans ht.1)
      have h1 : (a:ℝ) ≤ u := (clk_le ha1 hu1).1 ht.1
      have h2 : (u:ℝ) ≤ m := (clk_le hu1 hm1).1 ht.2
      have h3 := const_of_Phi_eq hL hab (m := u) h1 (show (u:ℝ) ≤ b from h2.trans hmb)
      rw [hp1 u hu1, hp1 a ha1] at h3
      exact OnePoint.coe_injective h3
    have h0 := measure_mono_null hsubη (measure_singleton (μ := volume) _)
    rw [hc.2.2 _ _ hτ.le, ENNReal.ofReal_eq_zero] at h0
    linarith
  have hmono : StrictMono (N4_3Rep.Phi p) := (N4_3Rep.Phi_mono p).strictMono_of_injective hinj
  set e : unitInterval ≃o unitInterval :=
    hmono.orderIsoOfSurjective _ (N4_3Rep.Phi_surj p hL) with he
  have hrun : ∀ u : unitInterval, (c.side z .right).run (e u) = p u := by
    intro u
    rw [ha]
    exact N15_1.run_ofRaw_Phi hL u
  -- the visits of the room
  set U : Set unitInterval := {u | p u ∈ pt '' W} with hU
  have hUo : IsOpen U :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ hW).preimage p.continuous
  have hUiff : ∀ u : unitInterval, u ∈ U ↔ (u:ℝ) < 1 ∧ c.η (clk z0 u) ∈ W := by
    intro u
    by_cases hu : (u:ℝ) < 1
    · change p u ∈ pt '' W ↔ _
      rw [hp1 u hu]
      exact ⟨fun h => ⟨hu, OnePoint.coe_injective.mem_set_image.1 h⟩,
        fun h => mem_image_of_mem _ h.2⟩
    · change p u ∈ pt '' W ↔ _
      rw [hp2 u hu]
      constructor
      · rintro ⟨x, -, hx⟩
        exact absurd hx (OnePoint.coe_ne_infty _)
      · exact fun h => absurd h.1 hu
  have hhits : l.hits z (c.side z .right) = Subtype.val '' (e '' U) := by
    ext s
    constructor
    · rintro ⟨hs, h⟩
      rw [hwin] at h
      refine ⟨⟨s, hs⟩, ⟨e.symm ⟨s, hs⟩, ?_, e.apply_symm_apply _⟩, rfl⟩
      change p (e.symm ⟨s, hs⟩) ∈ pt '' W
      rw [← hrun, e.apply_symm_apply]
      exact h
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨(e u).2, ?_⟩
      rw [hwin, hrun]
      exact hu
  obtain ⟨hne, hcl, htrace, -⟩ := hob
  set s0 := sInf (l.hits z (c.side z .right)) with hs0
  set s1 := sSup (l.hits z (c.side z .right)) with hs1
  have hsubI : l.hits z (c.side z .right) ⊆ unitInterval := fun s hs => hs.1
  have hbb : BddBelow (l.hits z (c.side z .right)) := ⟨0, fun s hs => hs.1.1⟩
  have hba : BddAbove (l.hits z (c.side z .right)) := ⟨1, fun s hs => hs.1.2⟩
  have h00 : 0 ≤ s0 := le_csInf hne fun s hs => hs.1.1
  have h11 : s1 ≤ 1 := csSup_le hne fun s hs => hs.1.2
  have h01' : s0 ≤ s1 := (csInf_le hbb hne.some_mem).trans (le_csSup hba hne.some_mem)
  set S0 : unitInterval := ⟨s0, h00, h01'.trans h11⟩ with hS0
  set S1 : unitInterval := ⟨s1, h00.trans h01', h11⟩ with hS1
  set u0 := e.symm S0 with hu0
  set u1 := e.symm S1 with hu1
  have hUsub : ∀ u ∈ U, u0 ≤ u ∧ u ≤ u1 := by
    intro u hu
    have hm : ((e u : unitInterval) : ℝ) ∈ l.hits z (c.side z .right) := by
      rw [hhits]
      exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have h1 : S0 ≤ e u := csInf_le hbb hm
    have h2 : e u ≤ S1 := le_csSup hba hm
    exact ⟨e.symm_apply_le.2 h1, e.le_symm_apply.2 h2⟩
  have hUne : U.Nonempty := by
    obtain ⟨s, hs⟩ := hne
    rw [hhits] at hs
    obtain ⟨_, ⟨u, hu, rfl⟩, -⟩ := hs
    exact ⟨u, hu⟩
  have hUcl : ∀ u : unitInterval, u0 ≤ u → u ≤ u1 → u ∈ closure U := by
    intro u h1 h2
    have h3 : ((e u : unitInterval) : ℝ) ∈ closure (l.hits z (c.side z .right)) := by
      rw [hcl]
      exact ⟨e.symm_apply_le.1 h1, e.le_symm_apply.1 h2⟩
    rw [hhits] at h3
    have h4 : e u ∈ closure (e '' U) := closure_subtype.2 h3
    have h5 : e '' U = e.toHomeomorph '' U := rfl
    rw [h5, ← e.toHomeomorph.image_closure] at h4
    obtain ⟨u', hu', h6⟩ := h4
    exact e.injective h6 ▸ hu'
  -- the block
  set r : RawCurve := ⟨fun s => p (e.symm ⟨s0 + (s1-s0)*s, by
      have := s.2.1
      have := s.2.2
      constructor <;> nlinarith⟩), by
    refine p.continuous.comp (e.symm.toHomeomorph.continuous.comp (Continuous.subtype_mk ?_ _))
    exact continuous_const.add (continuous_const.mul continuous_subtype_val)⟩ with hr
  have hblock : l.block z (c.side z .right) = Curve.ofRaw r := by
    change Curve.ofFun (fun s => (c.side z .right).run (s0 + (s1-s0)*s)) = _
    refine (N1_2.ofFun_eq_ofRaw fun s => ?_)
    have hm : s0 + (s1-s0)*(s:ℝ) ∈ unitInterval := by
      have := s.2.1
      have := s.2.2
      constructor <;> nlinarith
    have h := hrun (e.symm ⟨_, hm⟩)
    rw [e.apply_symm_apply] at h
    exact h.symm
  -- the last visit comes before the end
  have hrtr : range r = closure (pt '' W) := by
    rw [← N15_3G1Cut.trace_ofRaw, ← hblock, htrace, hwin]
  have hr1 : r 1 = p u1 := by
    change p (e.symm _) = p (e.symm S1)
    congr 2
    exact Subtype.ext (show s0 + (s1-s0)*1 = s1 by ring)
  have hu1lt : (u1:ℝ) < 1 := by
    by_contra h
    refine hbdd ?_
    rw [← hrtr]
    exact ⟨1, hr1.trans (hp2 u1 h)⟩
  have hu01 : u0 < u1 := by
    obtain ⟨u, hu⟩ := hUne
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hUo u hu
    have hu1' : (u:ℝ) < 1 := ((hUiff u).1 hu).1
    set m := min ε (1 - (u:ℝ)) with hm
    have hm0 : 0 < m := lt_min hε (by linarith)
    have hmε : m ≤ ε := min_le_left _ _
    have hm1 : m ≤ 1 - (u:ℝ) := min_le_right _ _
    set v : unitInterval := ⟨(u:ℝ) + m/2, by linarith [u.2.1], by linarith⟩ with hv
    have hvU : v ∈ U := by
      refine hb ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |(u:ℝ) + m/2 - u| < ε
      rw [abs_of_nonneg (by linarith)]
      linarith
    have huv : u < v := by
      change (u:ℝ) < (u:ℝ) + m/2
      linarith
    exact (hUsub u hu).1.trans_lt (huv.trans_le (hUsub v hvU).2)
  have hu0lt : (u0:ℝ) < 1 := lt_trans (show (u0:ℝ) < u1 from hu01) hu1lt
  set t0 := clk z0 u0 with ht0
  set t1 := clk z0 u1 with ht1
  have ht01 : t0 < t1 := (clk_lt hu0lt hu1lt).2 hu01
  have hz0t : z0 ≤ t0 := le_add_of_nonneg_right (div_nonneg u0.2.1 (by linarith))
  -- the open set of times of the room
  have hHsub : ∀ t, z0 < t → c.η t ∈ W → t ∈ Icc t0 t1 := by
    intro t ht htW
    obtain ⟨u, hu1', hut⟩ := clk_surj (z0 := z0) ht.le
    have huU : u ∈ U := (hUiff u).2 ⟨hu1', hut ▸ htW⟩
    rw [← hut]
    exact ⟨(clk_le hu0lt hu1').2 (hUsub u huU).1, (clk_le hu1' hu1lt).2 (hUsub u huU).2⟩
  set H : Set ℝ := {t | z0 < t ∧ c.η t ∈ W} with hH
  have hHo : IsOpen H := isOpen_Ioi.inter (hW.preimage hcont)
  have hHI : H ⊆ Ioo t0 t1 := by
    have h : H ⊆ Icc t0 t1 := fun t ht => hHsub t ht.1 ht.2
    have := interior_maximal h hHo
    rwa [interior_Icc] at this
  have hUH : ∀ u ∈ U, clk z0 u ∈ closure H := by
    intro u hu
    have hu1' : (u:ℝ) < 1 := ((hUiff u).1 hu).1
    have h1 : (u:ℝ) ∈ closure ((Subtype.val '' U) ∩ Ioi 0) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hUo u hu
      set m := min (min δ ε) (1 - (u:ℝ)) with hm
      have hm0 : 0 < m := lt_min (lt_min hδ hε) (by linarith)
      have hmδ : m ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
      have hmε : m ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
      have hm1 : m ≤ 1 - (u:ℝ) := min_le_right _ _
      set v : unitInterval := ⟨(u:ℝ) + m/2, by linarith [u.2.1], by linarith⟩ with hv
      have hvU : v ∈ U := by
        refine hb ?_
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        change |(u:ℝ) + m/2 - u| < δ
        rw [abs_of_nonneg (by linarith)]
        linarith
      refine ⟨v, ⟨⟨v, hvU, rfl⟩, ?_⟩, ?_⟩
      · change 0 < (u:ℝ) + m/2
        linarith [u.2.1]
      · rw [Real.dist_eq]
        change |(u:ℝ) - ((u:ℝ) + m/2)| < ε
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
    have h2 : ContinuousWithinAt (clk z0) ((Subtype.val '' U) ∩ Ioi 0) u :=
      ((clk_continuousOn z0).continuousAt (Iio_mem_nhds hu1')).continuousWithinAt
    refine closure_mono ?_ (h2.mem_closure_image h1)
    rintro _ ⟨_, ⟨⟨v, hv, rfl⟩, hv0⟩, rfl⟩
    have hv1 : (v:ℝ) < 1 := ((hUiff v).1 hv).1
    refine ⟨?_, ((hUiff v).1 hv).2⟩
    have hv0' : (0:ℝ) < v := hv0
    exact lt_add_of_pos_right _ (div_pos hv0' (by linarith))
  have hHd : ∀ t ∈ Icc t0 t1, t ∈ closure H := by
    intro t ht
    obtain ⟨u, hu1', hut⟩ := clk_surj (z0 := z0) (hz0t.trans ht.1)
    have h1 : u0 ≤ u := (clk_le hu0lt hu1').1 (hut.symm ▸ ht.1)
    have h2 : u ≤ u1 := (clk_le hu1' hu1lt).1 (hut.symm ▸ ht.2)
    have h3 := hUcl u h1 h2
    have h4 : ContinuousWithinAt (fun v : unitInterval => clk z0 v) U u := by
      have h5 : ContinuousAt (clk z0) (u:ℝ) :=
        (clk_continuousOn z0).continuousAt (Iio_mem_nhds hu1')
      exact (h5.comp continuous_subtype_val.continuousAt).continuousWithinAt
    have h6 := h4.mem_closure_image h3
    have h7 : (fun v : unitInterval => clk z0 v) '' U ⊆ closure H := by
      rintro _ ⟨v, hv, rfl⟩
      exact hUH v hv
    have h8 := closure_minimal h7 isClosed_closure h6
    exact hut ▸ h8
  -- the points of the room
  have hpts : ∀ w ∈ W, c.η (c.through w) = w ∧ z0 < c.through w := by
    intro w hw
    have hint : w ∈ interior (c.side z .right).finiteTrace := hsub hw
    have hopen : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap
    have hR : pt w ∈ (c.side z .right).trace :=
      show w ∈ (c.side z .right).finiteTrace from interior_subset hint
    have hint' : pt w ∈ interior (c.side z .right).trace := by
      refine interior_maximal ?_ (hopen _ isOpen_interior) (mem_image_of_mem _ hint)
      rintro _ ⟨x, hx, rfl⟩
      exact show x ∈ (c.side z .right).finiteTrace from interior_subset hx
    have hL' : pt w ∉ (c.side z .left).trace := by
      intro hL'
      have hS : pt w ∈ frontier (c.side z .right).trace := by
        rw [hcb.2.1 .right, ← hcb.2.2]
        exact ⟨hL', hR⟩
      exact hS.2 hint'
    have hlate : ∀ t, c.η t = w → z0 < t := by
      intro t ht
      by_contra h
      refine hL' ?_
      rw [side_trace hc.1 z .left, ← ht]
      exact mem_sideRun_left c z (le_of_not_gt h)
    exact ⟨(through_spec hc w).1, (through_spec hc w).2 z0 hlate⟩
  have hfirst : ∀ w ∈ W, ∃ u : unitInterval, (u:ℝ) < 1 ∧ clk z0 u = c.through w ∧
      (c.side z .right).firstTime {pt w} = e u := by
    intro w hw
    obtain ⟨h1, h2⟩ := hpts w hw
    obtain ⟨u, hu1', hut⟩ := clk_surj (z0 := z0) h2.le
    refine ⟨u, hu1', hut, ?_⟩
    have hmem : ((e u : unitInterval) : ℝ) ∈
        insert 1 {t ∈ unitInterval | (c.side z .right).run t ∈ ({pt w} : Set Sph)} := by
      refine Or.inr ⟨(e u).2, ?_⟩
      rw [hrun, hp1 u hu1', hut, h1]
      rfl
    have hlow : ∀ s ∈ insert (1:ℝ)
        {t ∈ unitInterval | (c.side z .right).run t ∈ ({pt w} : Set Sph)},
        ((e u : unitInterval) : ℝ) ≤ s := by
      rintro s (rfl | ⟨hs, h⟩)
      · exact (e u).2.2
      set v := e.symm ⟨s, hs⟩ with hv
      have hev : e v = ⟨s, hs⟩ := e.apply_symm_apply _
      have hpv : p v = pt w := by
        rw [← hrun, hev]
        exact h
      have hv1 : (v:ℝ) < 1 := by
        by_contra hv1
        rw [hp2 v hv1] at hpv
        exact OnePoint.infty_ne_coe _ hpv
      rw [hp1 v hv1] at hpv
      have h3 : c.through w ≤ clk z0 v := through_le hc (OnePoint.coe_injective hpv)
      rw [← hut] at h3
      have h4 : u ≤ v := (clk_le hu1' hv1).1 h3
      have h5 : e u ≤ e v := e.monotone h4
      rw [hev] at h5
      exact h5
    exact le_antisymm (csInf_le ⟨_, hlow⟩ hmem) (le_csInf ⟨_, hmem⟩ hlow)
  refine ⟨t0, t1, ht01, fun w hw => ?_, fun t ht => ?_, fun w hw w' hw' => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hpts w hw
    exact ⟨h1, hHsub _ h2 (h1.symm ▸ hw)⟩
  · refine closure_mono (fun s hs => ?_) (hHd t ht)
    exact ⟨hHI hs, hs.2⟩
  · obtain ⟨u, hu1', hut, hf⟩ := hfirst w hw
    obtain ⟨u', hu1'', hut', hf'⟩ := hfirst w' hw'
    rw [hf, hf', ← hut, ← hut', clk_lt hu1' hu1'']
    exact e.lt_iff_lt
  -- the block is the contour on the interval of times
  set g : RawCurve := ⟨fun s => pt (c.η (t0 + (t1-t0)*s)),
    OnePoint.continuous_coe.comp (hcont.comp (continuous_const.add
      (continuous_const.mul continuous_subtype_val)))⟩ with hg
  refine ⟨g, fun s => rfl, hblock.trans ?_⟩
  have hlin : ∀ s : unitInterval, s0 + (s1-s0)*(s:ℝ) ∈ unitInterval := by
    intro s
    have := s.2.1
    have := s.2.2
    constructor <;> nlinarith
  set v : unitInterval → unitInterval := fun s => e.symm ⟨_, hlin s⟩ with hv
  have hvc : Continuous v := e.symm.toHomeomorph.continuous.comp
    ((continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _)
  have hvm : Monotone v := fun a b h => e.symm.monotone (by
    change s0 + (s1-s0)*(a:ℝ) ≤ s0 + (s1-s0)*(b:ℝ)
    have : (a:ℝ) ≤ b := h
    nlinarith)
  have hv0 : v 0 = u0 := by
    refine congrArg e.symm (Subtype.ext ?_)
    change s0 + (s1-s0)*0 = s0
    ring
  have hv1 : v 1 = u1 := by
    refine congrArg e.symm (Subtype.ext ?_)
    change s0 + (s1-s0)*1 = s1
    ring
  have hvr : ∀ s, u0 ≤ v s ∧ v s ≤ u1 := fun s =>
    ⟨hv0 ▸ hvm (show (0 : unitInterval) ≤ s from unitInterval.nonneg'),
      hv1 ▸ hvm (show s ≤ (1 : unitInterval) from unitInterval.le_one')⟩
  have hvlt : ∀ s, (v s : ℝ) < 1 := fun s => lt_of_le_of_lt (hvr s).2 hu1lt
  have hφm : ∀ s, (clk z0 (v s) - t0)/(t1-t0) ∈ unitInterval := by
    intro s
    have h1 : t0 ≤ clk z0 (v s) := (clk_le hu0lt (hvlt s)).2 (hvr s).1
    have h2 : clk z0 (v s) ≤ t1 := (clk_le (hvlt s) hu1lt).2 (hvr s).2
    have h3 : 0 < t1 - t0 := by linarith
    exact ⟨div_nonneg (by linarith) h3.le, (div_le_one h3).2 (by linarith)⟩
  set φ : unitInterval → unitInterval := fun s => ⟨_, hφm s⟩ with hφ
  have hφc : Continuous φ := by
    refine Continuous.subtype_mk (Continuous.div_const (Continuous.sub ?_ continuous_const) _) _
    exact (clk_continuousOn z0).comp_continuous (continuous_subtype_val.comp hvc) hvlt
  have hφmono : Monotone φ := by
    intro a b h
    have h1 : clk z0 (v a) ≤ clk z0 (v b) := (clk_le (hvlt a) (hvlt b)).2 (hvm h)
    exact div_le_div_of_nonneg_right (sub_le_sub_right h1 _) (by linarith)
  have hφ0 : φ 0 = 0 := by
    refine Subtype.ext ?_
    change (clk z0 (v 0) - t0)/(t1-t0) = 0
    rw [hv0, ← ht0, sub_self, zero_div]
  have hφ1 : φ 1 = 1 := by
    refine Subtype.ext ?_
    change (clk z0 (v 1) - t0)/(t1-t0) = 1
    rw [hv1, ← ht1]
    exact div_self (by linarith : t1 - t0 ≠ 0)
  have hrg : r = g.comp ⟨φ, hφc⟩ := by
    ext1 s
    change p (v s) = pt (c.η (t0 + (t1-t0)*((clk z0 (v s) - t0)/(t1-t0))))
    have h3 : t1 - t0 ≠ 0 := by linarith
    rw [hp1 _ (hvlt s), mul_div_cancel₀ _ h3]
    congr 2
    ring
  rw [hrg]
  exact Quot.sound (N5_2.matchCost_comp_zero g hφc hφmono hφ0 hφ1)

/-! ### The decoder -/

/-- The data of the decoder: the chart code of the room and the order of the seeds. -/
abbrev Data := (Window × SphereMap × ℝ) × (ℕ → ℕ → Bool)

/-- The window of the room of a chart code. -/
def wcode (z : ℂ) (b : Window × SphereMap × ℝ) : Window :=
  win ((fun p => p + z) '' (Complex.exp '' points b.1))

theorem mem_wcode (z p : ℂ) (b : Window × SphereMap × ℝ) :
    p ∈ points (wcode z b) ↔ p - z ≠ 0 ∧
      ∃ k : ℤ, Complex.log (p-z) + k*(2*π*Complex.I) ∈ points b.1 := by
  have ho : IsOpen ((fun p => p + z) '' (Complex.exp '' points b.1)) :=
    (Homeomorph.addRight z).isOpenMap _ (Complex.isOpenMap_exp _ b.1.isOpen)
  have h : points (wcode z b) = (fun p => p + z) '' (Complex.exp '' points b.1) := ho.interior_eq
  rw [h, image_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h1 : Complex.exp u + z - z = Complex.exp u := by ring
    rw [h1]
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (Complex.exp_log (Complex.exp_ne_zero u))
    refine ⟨-k, ?_⟩
    have h2 : Complex.log (Complex.exp u) + ((-k : ℤ):ℂ)*(2*π*Complex.I) = u := by
      rw [hk]; push_cast; ring
    rwa [h2]
  · rintro ⟨h0, k, hk⟩
    refine ⟨_, hk, ?_⟩
    change Complex.exp (Complex.log (p-z) + k*(2*π*Complex.I)) + z = p
    rw [Complex.exp_add, Complex.exp_log h0, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      sub_add_cancel]

theorem measurableSet_pair_window : MeasurableSet {x : Window × ℂ | x.2 ∈ points x.1} := by
  let c := TopologicalSpace.denseSeq ℂ
  let ρ : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have h : {x : Window × ℂ | x.2 ∈ points x.1} = ⋃ (j : ℕ) (n : ℕ),
      {x | Metric.ball (c j) (ρ n) ⊆ points x.1} ∩ {x | x.2 ∈ Metric.ball (c j) (ρ n)} := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 x.1.isOpen _ hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hr)
      obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt x.2
        (show (0:ℝ) < ρ n by positivity)
      refine ⟨j, n, (Metric.ball_subset_ball' ?_).trans hb, hj⟩
      change dist x.2 (c j) < ρ n at hj
      rw [dist_comm] at hj
      change ρ n < r/2 at hn
      linarith
    · rintro ⟨j, n, h1, h2⟩
      exact h1 h2
  rw [h]
  refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun n => MeasurableSet.inter ?_ ?_
  · exact measurable_fst (N2_3.measurableSet_window_sub Metric.isOpen_ball)
  · exact measurable_snd Metric.isOpen_ball.measurableSet

theorem measurableSet_wcode (z : ℂ) {X : Type} [MeasurableSpace X]
    {b : X → Window × SphereMap × ℝ} (hb : Measurable b) {p : X → ℂ} (hp : Measurable p) :
    MeasurableSet {x | p x ∈ points (wcode z (b x))} := by
  have h : {x | p x ∈ points (wcode z (b x))} = {x | p x - z ≠ 0} ∩
      ⋃ k : ℤ, (fun x => ((b x).1, Complex.log (p x - z) + k*(2*π*Complex.I))) ⁻¹'
        {y : Window × ℂ | y.2 ∈ points y.1} := by
    ext x
    simp only [mem_setOf_eq, mem_inter_iff, mem_iUnion, mem_preimage, mem_wcode]
  rw [h]
  refine MeasurableSet.inter ?_ (MeasurableSet.iUnion fun k => ?_)
  · exact (hp.sub_const z) (measurableSet_singleton (0:ℂ)).compl
  · exact ((measurable_fst.comp hb).prodMk
      ((Complex.measurable_log.comp (hp.sub_const z)).add_const _)) measurableSet_pair_window

/-- The least index with a measurable property is measurable. -/
theorem measurable_least {X : Type} [MeasurableSpace X] {Q : X → ℕ → Prop}
    (hQ : ∀ n, MeasurableSet {x | Q x n}) : Measurable fun x => sInf {n | Q x n} := by
  refine measurable_to_countable' fun n => ?_
  have h : (fun x => sInf {n | Q x n}) ⁻¹' {n} =
      ({x | Q x n} ∩ ⋂ m, ⋂ (_ : m < n), {x | Q x m}ᶜ) ∪
        ({_x : X | n = 0} ∩ ⋂ m, {x | Q x m}ᶜ) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_setOf_eq,
      mem_iInter, mem_compl_iff]
    constructor
    · intro h
      by_cases hne : {n | Q x n}.Nonempty
      · left
        refine ⟨h ▸ Nat.sInf_mem hne, fun m hm hQm => ?_⟩
        exact Nat.notMem_of_lt_sInf (h.symm ▸ hm) hQm
      · right
        rw [not_nonempty_iff_eq_empty] at hne
        refine ⟨by rw [← h, hne, Nat.sInf_empty], fun m hm => ?_⟩
        exact eq_empty_iff_forall_notMem.1 hne m hm
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine le_antisymm (Nat.sInf_le h1) (le_of_not_gt fun h => ?_)
        exact h2 _ h (Nat.sInf_mem (s := {n | Q x n}) ⟨n, h1⟩)
      · have : {n | Q x n} = ∅ := eq_empty_iff_forall_notMem.2 h2
        rw [this, Nat.sInf_empty, h1]
  rw [h]
  refine MeasurableSet.union (MeasurableSet.inter (hQ n) ?_)
    (MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.iInter fun m => (hQ m).compl))
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (hQ m).compl

theorem measurable_index {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {G : ℕ → X → Y} (hG : ∀ n, Measurable (G n)) {n : X → ℕ} (hn : Measurable n) :
    Measurable fun x => G (n x) x := by
  have h : Measurable fun p : ℕ × X => G p.1 p.2 := measurable_from_prod_countable_right hG
  exact h.comp (hn.prodMk measurable_id)

section Decoder

variable (z : ℂ) (q : ℕ → ℂ)

/-- The seed `m` is in the room. -/
def inRoom (d : Data) (m : ℕ) : Prop := q m ∈ points (wcode z d.1)

/-- The first seed of the room. -/
def base (d : Data) : ℕ := sInf {m | inRoom z q d m}

/-- The area visited between two seeds. -/
def area (d : Data) (i j : ℕ) : ℝ :=
  (volume (closure (q '' {k | inRoom z q d k ∧ d.2 i k = true ∧ d.2 k j = true}))).toReal

/-- The time from the first seed to the seed `m`. -/
def tm (d : Data) (m : ℕ) : ℝ :=
  if inRoom z q d m then area z q d (base z q d) m - area z q d m (base z q d) else 0

def lo (d : Data) : ℝ := ⨅ m, tm z q d m
def hi (d : Data) : ℝ := ⨆ m, tm z q d m

/-- The contour of the room, read from the data. -/
def path (d : Data) (s : ℝ) : ℂ :=
  limUnder atTop fun n : ℕ => q (sInf {m | inRoom z q d m ∧
    |tm z q d m - (lo z q d + (hi z q d - lo z q d)*s)| < 1/((n:ℝ)+1)})

theorem meas_inRoom (m : ℕ) : MeasurableSet {d : Data | inRoom z q d m} :=
  measurableSet_wcode z measurable_fst measurable_const

theorem meas_base : Measurable (base z q) := measurable_least (meas_inRoom z q)

theorem meas_area (i j : ℕ) : Measurable fun d : Data => area z q d i j := by
  have hbool : ∀ i j : ℕ, MeasurableSet {d : Data | d.2 i j = true} := fun i j => by
    have h : Measurable fun d : Data => d.2 i j :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
    exact h (measurableSet_singleton true)
  let S : Data → Set ℕ := fun d => {k | inRoom z q d k ∧ d.2 i k = true ∧ d.2 k j = true}
  have hS : ∀ k, MeasurableSet {d | k ∈ S d} := fun k =>
    (meas_inRoom z q k).inter ((hbool i k).inter (hbool k j))
  have hset : MeasurableSet {x : Data × ℂ | x.2 ∈ closure (q '' S x.1)} := by
    have h : {x : Data × ℂ | x.2 ∈ closure (q '' S x.1)} =
        ⋂ n : ℕ, ⋃ k : ℕ, {x | k ∈ S x.1} ∩ {x | dist x.2 (q k) < 1/((n:ℝ)+1)} := by
      ext x
      simp only [mem_setOf_eq, mem_iInter, mem_iUnion, mem_inter_iff]
      rw [Metric.mem_closure_iff]
      constructor
      · intro h n
        obtain ⟨_, ⟨k, hk, rfl⟩, hd⟩ := h (1/((n:ℝ)+1)) (by positivity)
        exact ⟨k, hk, hd⟩
      · intro h ε hε
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        obtain ⟨k, hk, hd⟩ := h n
        exact ⟨q k, mem_image_of_mem _ hk, hd.trans hn⟩
    rw [h]
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => MeasurableSet.inter ?_ ?_
    · exact measurable_fst (hS k)
    · exact measurableSet_lt (measurable_snd.dist measurable_const) measurable_const
  exact (measurable_measure_prodMk_left (ν := volume) hset).ennreal_toReal

theorem meas_tm (m : ℕ) : Measurable fun d : Data => tm z q d m := by
  refine Measurable.ite (meas_inRoom z q m) (Measurable.sub ?_ ?_) measurable_const
  · exact measurable_index (G := fun i (d : Data) => area z q d i m)
      (fun i => meas_area z q i m) (meas_base z q)
  · exact measurable_index (G := fun i (d : Data) => area z q d m i)
      (fun i => meas_area z q m i) (meas_base z q)

theorem meas_path : Measurable fun x : Data × ℝ => path z q x.1 x.2 := by
  have hlo : Measurable (lo z q) := Measurable.iInf (meas_tm z q)
  have hhi : Measurable (hi z q) := Measurable.iSup (meas_tm z q)
  have ht : Measurable fun x : Data × ℝ => lo z q x.1 + (hi z q x.1 - lo z q x.1)*x.2 :=
    (hlo.comp measurable_fst).add
      (((hhi.comp measurable_fst).sub (hlo.comp measurable_fst)).mul measurable_snd)
  have h : ∀ n : ℕ, Measurable fun x : Data × ℝ => q (sInf {m | inRoom z q x.1 m ∧
      |tm z q x.1 m - (lo z q x.1 + (hi z q x.1 - lo z q x.1)*x.2)| < 1/((n:ℝ)+1)}) := by
    intro n
    refine (measurable_from_nat (f := q)).comp (measurable_least fun m => ?_)
    refine MeasurableSet.inter (measurable_fst (meas_inRoom z q m)) ?_
    exact measurableSet_lt
      (continuous_abs.measurable.comp (((meas_tm z q m).comp measurable_fst).sub ht))
      measurable_const
  have h' := (StronglyMeasurable.limUnder (l := atTop) fun n => (h n).stronglyMeasurable).measurable
  exact h'

attribute [local irreducible] path in
set_option maxHeartbeats 400000 in
/-- The chart of the data is continuous on the closed half plane and lifts the contour of the
data: there is a measurable curve reading this lift. -/
theorem decoder : ∃ Dec : Data → Curve, Measurable Dec ∧
    ∀ (d : Data) (f : C(N42_1ChartRead.K, Sph)) (β : C(unitInterval, N42_1ChartRead.K)),
      (∀ y : N42_1ChartRead.K, f y = translate z (expPacked (d.1.2.1 y))) →
      (∀ s : unitInterval, f (β s) = pt (path z q d s)) →
      (∀ s : unitInterval, path z q d s ∈ points (wcode z d.1) →
        ∀ y : N42_1ChartRead.K, f y = f (β s) → y = β s) →
      (∀ s : unitInterval, s ∈ closure {r : unitInterval | path z q d r ∈ points (wcode z d.1)}) →
      Dec d = Curve.ofRaw ⟨fun u => (β u : Sph),
        continuous_subtype_val.comp β.continuous⟩ := by
  haveI : Nonempty Sph := ⟨pole⟩
  haveI : Nonempty N42_1ChartRead.K :=
    ⟨⟨pt 0, frontier_subset_closure (show pt 0 ∈ frontier half from by
      refine ⟨?_, ?_⟩
      · have h : Tendsto (fun n : ℕ => pt ((1/((n:ℝ)+1) : ℝ) * Complex.I)) atTop (𝓝 (pt 0)) := by
          refine (OnePoint.continuous_coe.tendsto (0:ℂ)).comp ?_
          have h1 := (Complex.continuous_ofReal.tendsto 0).comp
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          simpa using h1.mul_const Complex.I
        refine mem_closure_of_tendsto h (Eventually.of_forall fun n => mem_image_of_mem _ ?_)
        change 0 < (((1/((n:ℝ)+1) : ℝ) : ℂ) * Complex.I).im
        rw [Complex.mul_I_im, Complex.ofReal_re]
        positivity
      · intro h
        obtain ⟨x, hx, e⟩ := interior_subset h
        have : x = 0 := OnePoint.coe_injective e
        subst this
        exact lt_irrefl (0:ℝ) (show (0:ℝ) < (0:ℂ).im from hx))⟩⟩
  haveI : CompactSpace N42_1ChartRead.K :=
    isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hF : ∀ y : N42_1ChartRead.K,
      Measurable fun d : Data => translate z (expPacked (d.1.2.1 y)) := by
    intro y
    have hun : Measurable unpack := by
      have hinj : Function.Injective packed := Function.LeftInverse.injective unpack_packed
      have he : MeasurableEmbedding packed := continuous_packed.measurableEmbedding hinj
      have h : unpack = Function.extend packed id (fun _ => Classical.epsilon fun _ : ℂ => False) := by
        funext x
        by_cases hx : ∃ z, packed z = x
        · obtain ⟨z, rfl⟩ := hx
          rw [hinj.extend_apply, unpack_packed]
          rfl
        · rw [Function.extend_apply' _ _ _ hx]
          unfold unpack
          congr 1
          funext z
          exact propext ⟨fun h => hx ⟨z, h⟩, False.elim⟩
      rw [h]
      exact he.measurable_extend measurable_id measurable_const
    have hexp : Measurable expPacked := by
      unfold expPacked
      refine Measurable.ite (measurableSet_singleton _) measurable_const
        (Measurable.ite (measurableSet_singleton _) measurable_const ?_)
      exact OnePoint.continuous_coe.measurable.comp (Complex.measurable_exp.comp hun)
    exact (N5_2.continuous_translate z).measurable.comp (hexp.comp
      ((measurable_pi_apply (y:Sph)).comp (measurable_fst.comp (measurable_snd.comp
        measurable_fst))))
  obtain ⟨G, hG, hGe⟩ := N4_6ChartCode.exists_continuous_code
    (F := fun (d : Data) (y : N42_1ChartRead.K) => translate z (expPacked (d.1.2.1 y))) hF
  let cK := TopologicalSpace.denseSeq N42_1ChartRead.K
  let ρ : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  -- the preimage of a point under the chart
  let fib : Data × Sph → N42_1ChartRead.K := fun x =>
    limUnder atTop fun n => cK (sInf {k | dist (G x.1 (cK k)) x.2 < ρ n})
  have hfib : Measurable fib := by
    have h : ∀ n : ℕ, Measurable fun x : Data × Sph =>
        cK (sInf {k | dist (G x.1 (cK k)) x.2 < ρ n}) := by
      intro n
      refine (measurable_from_nat (f := cK)).comp (measurable_least fun k => ?_)
      exact measurableSet_lt
        (((ContinuousMap.measurable_eval (cK k)).comp (hG.comp measurable_fst)).dist measurable_snd)
        measurable_const
    exact (StronglyMeasurable.limUnder (l := atTop) fun n => (h n).stronglyMeasurable).measurable
  let rI := TopologicalSpace.denseSeq unitInterval
  let lift1 : Data × unitInterval → N42_1ChartRead.K := fun x =>
    fib (x.1, pt (path z q x.1 x.2))
  have hlift1 : Measurable lift1 := by
    have h1 : Measurable fun x : Data × unitInterval => path z q x.1 (x.2 : ℝ) := by
      have h0 : Measurable fun x : Data × unitInterval => ((x.1, (x.2 : ℝ)) : Data × ℝ) :=
        measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
      exact (meas_path z q).comp h0
    have h2 : Measurable fun x : Data × unitInterval =>
        ((x.1, pt (path z q x.1 x.2)) : Data × Sph) :=
      measurable_fst.prodMk (OnePoint.continuous_coe.measurable.comp h1)
    exact hfib.comp h2
  let good : Data → ℕ → Prop := fun d j => path z q d (rI j) ∈ points (wcode z d.1)
  have hgood : ∀ j, MeasurableSet {d | good d j} := by
    intro j
    have h0 : Measurable fun d : Data => ((d, (rI j : ℝ)) : Data × ℝ) :=
      measurable_id.prodMk measurable_const
    have h1 : Measurable fun d : Data => path z q d (rI j : ℝ) := by
      exact (meas_path z q).comp h0
    exact measurableSet_wcode z measurable_fst h1
  let lift : Data → unitInterval → N42_1ChartRead.K := fun d s =>
    limUnder atTop fun n => lift1 (d, rI (sInf {j | dist (rI j) s < ρ n ∧ good d j}))
  have hlift : ∀ s, Measurable fun d => lift d s := by
    intro s
    have h : ∀ n : ℕ, Measurable fun d =>
        lift1 (d, rI (sInf {j | dist (rI j) s < ρ n ∧ good d j})) := by
      intro n
      refine measurable_index (G := fun j d => lift1 (d, rI j))
        (fun j => hlift1.comp (measurable_id.prodMk measurable_const))
        (measurable_least fun j => ?_)
      exact (MeasurableSet.const (dist (rI j) s < ρ n)).inter (hgood j)
    exact (StronglyMeasurable.limUnder (l := atTop) fun n => (h n).stronglyMeasurable).measurable
  obtain ⟨G2, hG2, hG2e⟩ := N4_6ChartCode.exists_continuous_code
    (F := fun (d : Data) (s : unitInterval) => (lift d s : Sph))
    (fun s => measurable_subtype_coe.comp (hlift s))
  refine ⟨fun d => Curve.ofRaw (G2 d), CurveBorel.continuous_ofRaw.measurable.comp hG2,
    fun d f β hf hfβ huniq hdense => ?_⟩
  have hGf : G d = f := by
    have hc : Continuous fun y : N42_1ChartRead.K => translate z (expPacked (d.1.2.1 y)) :=
      f.continuous.congr hf
    refine ContinuousMap.ext fun y => ?_
    rw [hGe d hc y, hf]
  have hρ : Tendsto ρ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- the preimage over a time of the room
  have h1 : ∀ s : unitInterval, path z q d s ∈ points (wcode z d.1) → lift1 (d, s) = β s := by
    intro s hs
    set v := pt (path z q d s) with hv
    have hne : ∀ n, {k | dist (G d (cK k)) v < ρ n}.Nonempty := by
      intro n
      have ho : IsOpen {y : N42_1ChartRead.K | dist (f y) v < ρ n} :=
        isOpen_lt (f.continuous.dist continuous_const) continuous_const
      obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq N42_1ChartRead.K).exists_mem_open ho
        ⟨β s, by
          change dist (f (β s)) v < ρ n
          rw [hfβ, dist_self]
          exact Nat.one_div_pos_of_nat⟩
      exact ⟨k, by rw [mem_setOf_eq, hGf]; exact hk⟩
    have hlim : Tendsto (fun n => cK (sInf {k | dist (G d (cK k)) v < ρ n})) atTop (𝓝 (β s)) := by
      refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt
        (Eventually.of_forall fun _ => mem_univ _) fun y _ hy => ?_
      refine huniq s hs y ?_
      have h2 : Tendsto (fun n => f (cK (sInf {k | dist (G d (cK k)) v < ρ n}))) atTop (𝓝 v) := by
        refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hρ)
        rw [← hGf]
        exact le_of_lt (Nat.sInf_mem (hne n))
      have h4 : MapClusterPt (f y) atTop
          (fun n => f (cK (sInf {k | dist (G d (cK k)) v < ρ n}))) :=
        hy.continuousAt_comp f.continuous.continuousAt
      rw [hfβ]
      exact eq_of_nhds_neBot (h4.clusterPt.neBot.mono (inf_le_inf_left _ h2))
    exact hlim.limUnder_eq
  have h2 : ∀ s, lift d s = β s := by
    intro s
    have hne : ∀ n, {j | dist (rI j) s < ρ n ∧ good d j}.Nonempty := by
      intro n
      have ho : IsOpen {r : unitInterval | path z q d r ∈ points (wcode z d.1)} := by
        have h3 : {r : unitInterval | path z q d r ∈ points (wcode z d.1)} =
            (fun r => f (β r)) ⁻¹' (pt '' points (wcode z d.1)) := by
          ext r
          simp only [mem_setOf_eq, mem_preimage, hfβ]
          exact (OnePoint.coe_injective.mem_set_image).symm
        rw [h3]
        exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ (wcode z d.1).isOpen).preimage
          (f.continuous.comp β.continuous)
      have h4 : ({r : unitInterval | path z q d r ∈ points (wcode z d.1)} ∩
          Metric.ball s (ρ n)).Nonempty := by
        obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 (hdense s) (ρ n) Nat.one_div_pos_of_nat
        exact ⟨y, hy, by rwa [Metric.mem_ball, dist_comm]⟩
      obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq unitInterval).exists_mem_open
        (ho.inter Metric.isOpen_ball) h4
      exact ⟨j, hj.2, hj.1⟩
    have hlim : Tendsto (fun n => lift1 (d, rI (sInf {j | dist (rI j) s < ρ n ∧ good d j}))) atTop
        (𝓝 (β s)) := by
      have h3 : Tendsto (fun n => rI (sInf {j | dist (rI j) s < ρ n ∧ good d j})) atTop (𝓝 s) := by
        refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hρ)
        exact (Nat.sInf_mem (hne n)).1.le
      refine ((β.continuous.tendsto s).comp h3).congr fun n => ?_
      exact (h1 _ (Nat.sInf_mem (hne n)).2).symm
    exact hlim.limUnder_eq
  have hcont : Continuous fun s => (lift d s : Sph) :=
    (continuous_subtype_val.comp β.continuous).congr fun s => by rw [h2]; rfl
  refine congrArg Curve.ofRaw (ContinuousMap.ext fun s => ?_)
  rw [hG2e d hcont s, h2]
  rfl

end Decoder

end Trav

/-! ### The piece -/

open Trav in
/-- **The traversal of a room is read from its chart and the order of its seeds**, for one sample:
the decoder does not depend on the sample. -/
theorem traversal_decoder (z : ℂ) (q : ℕ → ℂ) (hq : range q = dyadicSeeds ⊤) :
    ∃ Dec : (Window × SphereMap × ℝ) × (ℕ → ℕ → Bool) → Curve, Measurable Dec ∧
      ∀ (c : Contour) (k : ℝ) (d : Walls) (A B : Curve) (w : ℂ),
        c.atArea → c.commonBoundary z A B → c.onDisks k d z .right →
        w ∈ points (c.openSide z .right) →
        let l := diskAt k d .right (w - z)
        Dec (l.chartCode, fun i j => decide (q i ∈ points (l.window z) ∧
          q j ∈ points (l.window z) ∧ c.through (q i) < c.through (q j))) =
          l.traversalOf z (c.side z .right) := by
  obtain ⟨Dec, hDec, hDspec⟩ := decoder z q
  refine ⟨Dec, hDec, fun c k d A B w hc hcb hon hw => ?_⟩
  intro l
  obtain ⟨hbij, hcomp, hall⟩ := hon
  set V := points (c.openSide z .right) with hV
  -- the disk of the point
  have hex : ∃ l : Lens, l.atWalls k d .right ∧ l.scaled ∧ w - z ∈ l.physical := by
    obtain ⟨l', h1, h2, h3⟩ := hcomp (connectedComponentIn V w) ⟨w, hw, rfl⟩
    refine ⟨l', h1, h2, ?_⟩
    have h4 : w ∈ points (l'.window z) := h3 ▸ mem_connectedComponentIn hw
    obtain ⟨x, hx, hxw⟩ := interior_subset
      (show w ∈ interior ((fun x => x + z) '' l'.physical) from h4)
    have h5 : x = w - z := by rw [← hxw]; ring
    exact h5 ▸ hx
  have hl : l.atWalls k d .right ∧ l.scaled ∧ w - z ∈ l.physical :=
    Classical.epsilon_spec hex
  obtain ⟨hdomc, hchart, hVW, hob⟩ := hall l hl.1
  have hval : l.valid := hl.1.1.1
  set G := (incidentPair k d .right).1.gapRegion (incidentPair k d .right).2 with hG
  have hdomG : points l.dom ⊆ G := by
    obtain ⟨x, -, hx⟩ := hl.1.1.2.1
    rw [hx]
    exact connectedComponentIn_subset _ _
  -- the window
  set W : Set ℂ := (fun x => x + z) '' l.physical with hWd
  have hWo : IsOpen W :=
    (Homeomorph.addRight z).isOpenMap _ (Complex.isOpenMap_exp _ l.dom.isOpen)
  have hwin : points (l.window z) = W := hWo.interior_eq
  have hwinS : onSphere (l.window z) = pt '' W := by rw [onSphere, hwin]
  have hwc' : wcode z l.chartCode = l.window z := rfl
  have hWne : W.Nonempty := ⟨w, w - z, hl.2.2, sub_add_cancel _ _⟩
  have hWV : W ⊆ V := by
    obtain ⟨x, -, hx⟩ := hVW
    rw [← hwin, hx]
    exact connectedComponentIn_subset _ _
  have hbdd : pole ∉ closure (pt '' W) := by
    have hK : IsCompact ((fun u => pt (Complex.exp u + z)) '' closure (points l.dom)) :=
      hdomc.image (OnePoint.continuous_coe.comp (Complex.continuous_exp.add continuous_const))
    have hsubK : pt '' W ⊆ (fun u => pt (Complex.exp u + z)) '' closure (points l.dom) := by
      rintro _ ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
      exact ⟨u, subset_closure hu, rfl⟩
    intro h
    obtain ⟨u, -, hu⟩ := closure_minimal hsubK hK.isClosed h
    exact OnePoint.coe_ne_infty _ hu
  obtain ⟨t0, t1, ht01, hpts, hdense, hord, g, hg, hblock⟩ :=
    room_times hc z A B hcb l W hWo hWne hWV hbdd hwinS hob
  -- the data
  set D : Data := (l.chartCode, fun i j => decide (q i ∈ points (l.window z) ∧
    q j ∈ points (l.window z) ∧ c.through (q i) < c.through (q j))) with hD
  have hroom : ∀ m, inRoom z q D m ↔ q m ∈ W := by
    intro m
    change q m ∈ points (wcode z l.chartCode) ↔ _
    rw [hwc', hwin]
  have hD2 : ∀ i j, D.2 i j = true ↔ q i ∈ W ∧ q j ∈ W ∧ c.through (q i) < c.through (q j) := by
    intro i j
    change decide _ = true ↔ _
    rw [decide_eq_true_iff, hwin]
  -- every time interval in the room holds a seed
  have hseed : ∀ t ∈ Icc t0 t1, ∀ ε > 0, ∃ m, q m ∈ W ∧ |c.through (q m) - t| < ε := by
    intro t ht ε hε
    obtain ⟨s, hs, hd⟩ := Metric.mem_closure_iff.1 (hdense t ht) (ε/2) (half_pos hε)
    have hHo : IsOpen ({s | s ∈ Ioo t0 t1} ∩ c.η ⁻¹' W) := isOpen_Ioo.inter (hWo.preimage hc.1.1)
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hHo s hs
    set m := min r (ε/2) with hm
    have hm0 : 0 < m := lt_min hr (half_pos hε)
    obtain ⟨n, hn, hnt⟩ := seed_time hc hq hWo (s1 := s - m) (s2 := s + m) (by linarith)
      fun x hx => (hb (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have := min_le_left r (ε/2)
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).2
    refine ⟨n, hn, ?_⟩
    have h1 : |c.through (q n) - s| < ε/2 := by
      have := min_le_right r (ε/2)
      rw [abs_lt]
      exact ⟨by linarith [hnt.1], by linarith [hnt.2]⟩
    rw [Real.dist_eq] at hd
    have h2 := abs_sub_le (c.through (q n)) s t
    rw [abs_sub_comm s t] at h2
    linarith
  have hbase : q (base z q D) ∈ W := by
    obtain ⟨m, hm, -⟩ := hseed t0 (left_mem_Icc.2 ht01.le) 1 one_pos
    exact (hroom _).1 (Nat.sInf_mem (s := {m | inRoom z q D m}) ⟨m, (hroom m).2 hm⟩)
  set tb := c.through (q (base z q D)) with htb
  -- the area between two seeds is the time between them
  have harea : ∀ i j, q i ∈ W → q j ∈ W →
      area z q D i j = max (c.through (q j) - c.through (q i)) 0 := by
    intro i j hi hj
    set ti := c.through (q i) with hti
    set tj := c.through (q j) with htj
    set S : Set ℕ := {k | inRoom z q D k ∧ D.2 i k = true ∧ D.2 k j = true} with hS
    have hmemS : ∀ k, k ∈ S ↔ q k ∈ W ∧ ti < c.through (q k) ∧ c.through (q k) < tj := by
      intro k
      change (inRoom z q D k ∧ D.2 i k = true ∧ D.2 k j = true) ↔ _
      rw [hroom, hD2, hD2]
      exact ⟨fun h => ⟨h.1, h.2.1.2.2, h.2.2.2.2⟩, fun h => ⟨h.1, ⟨hi, h.1, h.2.1⟩,
        ⟨h.1, hj, h.2.2⟩⟩⟩
    change (volume (closure (q '' S))).toReal = _
    by_cases hij : ti < tj
    · have heq : closure (q '' S) = c.interval ti tj := by
        refine Subset.antisymm (closure_minimal ?_
          (isClosed_image hc isClosed_Icc)) ?_
        · rintro _ ⟨k, hk, rfl⟩
          obtain ⟨h1, h2, h3⟩ := (hmemS k).1 hk
          exact ⟨_, ⟨h2.le, h3.le⟩, (hpts _ h1).1⟩
        rintro _ ⟨t, ht, rfl⟩
        have htI : Icc ti tj ⊆ Icc t0 t1 := Icc_subset_Icc (hpts _ hi).2.1 (hpts _ hj).2.2
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 (hc.1.1.continuousAt (x := t)) ε hε
        -- a time of the room strictly between, close to `t`
        obtain ⟨s, hsI, hsd⟩ : ∃ s ∈ Ioo ti tj, |s - t| < δ/2 := by
          have h1 : t ∈ closure (Ioo ti tj) := by
            rw [closure_Ioo hij.ne]
            exact ht
          obtain ⟨s, hs, hd⟩ := Metric.mem_closure_iff.1 h1 (δ/2) (half_pos hδ)
          exact ⟨s, hs, by rwa [dist_comm, Real.dist_eq] at hd⟩
        set ρ := min (δ/2) (min (s - ti) (tj - s)) with hρ
        have hρ0 : 0 < ρ := lt_min (half_pos hδ) (lt_min (by linarith [hsI.1]) (by linarith [hsI.2]))
        have hρ1 : ρ ≤ δ/2 := min_le_left _ _
        have hρ2 : ρ ≤ s - ti := (min_le_right _ _).trans (min_le_left _ _)
        have hρ3 : ρ ≤ tj - s := (min_le_right _ _).trans (min_le_right _ _)
        obtain ⟨m, hm, hmt⟩ := hseed s (htI (Ioo_subset_Icc_self hsI)) ρ hρ0
        rw [abs_lt] at hmt
        refine ⟨q m, ⟨m, (hmemS m).2 ⟨hm, by linarith, by linarith⟩, rfl⟩, ?_⟩
        rw [dist_comm, ← (hpts _ hm).1]
        refine hδε ?_
        rw [Real.dist_eq]
        rw [abs_lt] at hsd ⊢
        constructor <;> linarith
      rw [heq, hc.2.2 ti tj hij.le, ENNReal.toReal_ofReal (by linarith),
        max_eq_left (by linarith)]
    · have hemp : S = ∅ := by
        refine eq_empty_iff_forall_notMem.2 fun k hk => ?_
        obtain ⟨-, h2, h3⟩ := (hmemS k).1 hk
        exact hij (h2.trans h3)
      rw [hemp, image_empty, closure_empty, measure_empty, ENNReal.toReal_zero,
        max_eq_right (by linarith [not_lt.1 hij])]
  have htm : ∀ m, q m ∈ W → tm z q D m = c.through (q m) - tb := by
    intro m hm
    unfold tm
    rw [if_pos ((hroom m).2 hm), harea _ _ hbase hm, harea _ _ hm hbase]
    rw [← htb]
    rcases le_total (c.through (q m)) tb with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have htbI : tb ∈ Icc t0 t1 := (hpts _ hbase).2
  have htmI : ∀ m, tm z q D m ∈ Icc (t0 - tb) (t1 - tb) := by
    intro m
    by_cases hm : q m ∈ W
    · rw [htm m hm]
      exact ⟨by linarith [(hpts _ hm).2.1], by linarith [(hpts _ hm).2.2]⟩
    · unfold tm
      rw [if_neg (fun h => hm ((hroom m).1 h))]
      exact ⟨by linarith [htbI.1], by linarith [htbI.2]⟩
  have hlo : lo z q D = t0 - tb := by
    have hb : BddBelow (range (tm z q D)) := ⟨t0 - tb, by rintro _ ⟨m, rfl⟩; exact (htmI m).1⟩
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (le_ciInf fun m => (htmI m).1)
    obtain ⟨m, hm, hmt⟩ := hseed t0 (left_mem_Icc.2 ht01.le) ε hε
    refine lt_of_le_of_lt (ciInf_le hb m) ?_
    rw [htm m hm]
    linarith [(abs_lt.1 hmt).2]
  have hhi : hi z q D = t1 - tb := by
    have hb : BddAbove (range (tm z q D)) := ⟨t1 - tb, by rintro _ ⟨m, rfl⟩; exact (htmI m).2⟩
    refine le_antisymm (ciSup_le fun m => (htmI m).2) (le_of_forall_pos_lt_add fun ε hε => ?_)
    obtain ⟨m, hm, hmt⟩ := hseed t1 (right_mem_Icc.2 ht01.le) ε hε
    refine lt_of_lt_of_le ?_ (add_le_add_left (le_ciSup hb m) ε)
    rw [htm m hm]
    linarith [(abs_lt.1 hmt).1]
  have hpath : ∀ s : unitInterval, path z q D s = c.η (t0 + (t1-t0)*s) := by
    intro s
    set t := t0 + (t1-t0)*(s:ℝ) with ht
    have htI : t ∈ Icc t0 t1 := by
      have := s.2.1
      have := s.2.2
      constructor <;> nlinarith
    have htarget : lo z q D + (hi z q D - lo z q D)*s = t - tb := by
      rw [hlo, hhi, ht]; ring
    set ρ : ℕ → ℝ := fun n => 1/((n:ℝ)+1) with hρ
    set S : ℕ → Set ℕ := fun n => {m | inRoom z q D m ∧
      |tm z q D m - (lo z q D + (hi z q D - lo z q D)*s)| < ρ n} with hS
    have hne : ∀ n, (S n).Nonempty := by
      intro n
      obtain ⟨m, hm, hmt⟩ := hseed t htI (ρ n) Nat.one_div_pos_of_nat
      refine ⟨m, (hroom m).2 hm, ?_⟩
      rw [htm m hm, htarget]
      have : c.through (q m) - tb - (t - tb) = c.through (q m) - t := by ring
      rwa [this]
    have hlim : Tendsto (fun n => q (sInf (S n))) atTop (𝓝 (c.η t)) := by
      have h1 : Tendsto (fun n => c.through (q (sInf (S n)))) atTop (𝓝 t) := by
        refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        have h2 := Nat.sInf_mem (hne n)
        have hW' := (hroom _).1 h2.1
        have h3 := h2.2
        rw [htm _ hW', htarget] at h3
        have : c.through (q (sInf (S n))) - tb - (t - tb) = c.through (q (sInf (S n))) - t := by
          ring
        rw [this] at h3
        rw [Real.dist_eq]
        exact h3.le
      refine ((hc.1.1.tendsto t).comp h1).congr fun n => ?_
      exact (hpts _ ((hroom _).1 (Nat.sInf_mem (hne n)).1)).1
    exact hlim.limUnder_eq
  -- the chart
  have hcf : ContinuousOn (l.chartAt z) (closure half) := hchart.1.2
  set f : C(N42_1ChartRead.K, Sph) :=
    ⟨fun y => l.chartAt z y, hcf.restrict⟩ with hf
  have hfD : ∀ y : N42_1ChartRead.K, f y = translate z (expPacked (D.1.2.1 y)) := by
    intro y
    have h : D.1.2.1 y = l.chart y := if_pos y.2
    rw [h]
    rfl
  obtain ⟨hunif, hmaps, hccont, hcbij, -⟩ := hval
  have htr : ∀ u : ℂ, translate z (pt u) = pt (u + z) := fun _ => rfl
  have hfy : ∀ (y : N42_1ChartRead.K) (u : ℂ), l.chart y = packed u →
      f y = pt (Complex.exp u + z) := by
    intro y u h
    change translate z (expPacked (l.chart y)) = _
    rw [h, expPacked_packed_gap, htr]
  have hroomK : closure l.room ⊆ packed '' closure (points l.dom) := by
    refine closure_minimal (image_mono subset_closure) ?_
    exact (hdomc.image continuous_packed).isClosed
  have hyc : ∀ y : N42_1ChartRead.K, ∃ u ∈ closure (points l.dom), l.chart y = packed u := by
    intro y
    obtain ⟨u, hu, h⟩ := hroomK (hcbij.mapsTo y.2)
    exact ⟨u, hu, h.symm⟩
  have hexpinj : ∀ u ∈ points l.dom, ∀ u' ∈ points l.dom, Complex.exp u = Complex.exp u' →
      u = u' := by
    intro u hu u' hu' h
    exact hbij.injOn (hdomG hu) (hdomG hu') (congrArg (· + z) h)
  -- a preimage of a point of the room is in the open half plane
  have hhalf : ∀ y : N42_1ChartRead.K, ∀ b ∈ W, f y = pt b →
      ∃ u ∈ points l.dom, l.chart y = packed u ∧ (y:Sph) ∈ half := by
    intro y b hb hy
    obtain ⟨u, hu, hyu⟩ := hyc y
    obtain ⟨_, ⟨u', hu', rfl⟩, rfl⟩ := hb
    rw [hfy y u hyu] at hy
    have hexp : Complex.exp u = Complex.exp u' := add_right_cancel (OnePoint.coe_injective hy)
    have huu : u ∈ points l.dom := by
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp.symm
      set v : ℂ := n*(2*π*Complex.I) with hv
      have ho : IsOpen ((fun x => x + v) ⁻¹' points l.dom) :=
        l.dom.isOpen.preimage (continuous_id.add continuous_const)
      have hmem : u ∈ (fun x => x + v) ⁻¹' points l.dom := by
        change u + v ∈ points l.dom
        rw [← hn]
        exact hu'
      obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 hu _ ho hmem
      have h1 : x + v = x := hexpinj _ hx1 _ hx2 (by
        rw [Complex.exp_add, hv, Complex.exp_int_mul_two_pi_mul_I, mul_one])
      have h2 : v = 0 := by simpa using h1
      have h3 : u' = u := by rw [hn, h2, add_zero]
      exact h3 ▸ hu'
    obtain ⟨y', hy', h'⟩ := hunif.2.2.1.surjOn (mem_image_of_mem pt huu)
    have h4 : l.chart y' = packed u := by
      obtain ⟨u'', hu'', h5⟩ := hmaps hy'
      have h6 : pt (unpack (l.chart y')) = pt u := h'
      rw [← h5, unpack_packed] at h6
      rw [← h5, OnePoint.coe_injective h6]
    have h7 : (y:Sph) = y' := hcbij.injOn y.2 (subset_closure hy') (hyu.trans h4.symm)
    exact ⟨u, huu, hyu, h7 ▸ hy'⟩
  have huniq : ∀ (y y' : N42_1ChartRead.K), ∀ b ∈ W, f y = pt b → f y' = pt b → y = y' := by
    intro y y' b hb hy hy'
    obtain ⟨u, hu, h1, -⟩ := hhalf y b hb hy
    obtain ⟨u', hu', h2, -⟩ := hhalf y' b hb hy'
    rw [hfy y u h1] at hy
    rw [hfy y' u' h2] at hy'
    have h3 : Complex.exp u = Complex.exp u' :=
      add_right_cancel (OnePoint.coe_injective (hy.trans hy'.symm))
    refine Subtype.ext (hcbij.injOn y.2 y'.2 ?_)
    rw [h1, h2, hexpinj u hu u' hu' h3]
  -- the fibres of the chart are countable
  have hfibc : ∀ v, {y : N42_1ChartRead.K | f y = v}.Countable := by
    intro v
    rcases {y : N42_1ChartRead.K | f y = v}.eq_empty_or_nonempty with h | ⟨y0, hy0⟩
    · rw [h]
      exact countable_empty
    obtain ⟨u0, hu0, h0⟩ := hyc y0
    have hsubf : {y : N42_1ChartRead.K | f y = v} ⊆ ⋃ n : ℤ,
        {y | l.chart y = packed (u0 + n*(2*π*Complex.I))} := by
      intro y hy
      obtain ⟨u, hu, h⟩ := hyc y
      have h1 : pt (Complex.exp u + z) = pt (Complex.exp u0 + z) := by
        rw [← hfy y u h, ← hfy y0 u0 h0]
        exact hy.trans (Eq.symm hy0)
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
        (add_right_cancel (OnePoint.coe_injective h1))
      exact mem_iUnion.2 ⟨n, h.trans (congrArg packed hn)⟩
    refine (countable_iUnion fun n => ?_).mono hsubf
    refine Set.Subsingleton.countable fun y hy y' hy' => ?_
    exact Subtype.ext (hcbij.injOn y.2 y'.2 (hy.trans hy'.symm))
  -- the traversal lies over the contour of the room
  set T := l.traversalOf z (c.side z .right) with hT
  have hTs : l.inCoordinates z (c.side z .right) T := by
    have hob' : l.orderedBlock z (c.side z .right) := hob
    exact Classical.epsilon_spec (hob'.2.2.2.exists)
  have hTK : ∀ u, T.rep u ∈ closure half := by
    intro u
    rw [← hTs.2.2.1]
    exact ⟨u, u.2, N1_2.run_eq_rep T u⟩
  have hTg : Curve.ofRaw (f.comp ⟨fun u => ⟨T.rep u, hTK u⟩,
      T.rep.continuous.subtype_mk hTK⟩) = Curve.ofRaw g := by
    rw [← hblock, ← hTs.2.2.2]
    symm
    refine N1_2.ofFun_eq_ofRaw fun u => ?_
    change l.chartAt z (T.rep u) = l.chartAt z (T.run u)
    rw [N1_2.run_eq_rep]
  have hgne : ∃ a b, g a ≠ g b := by
    obtain ⟨m, hm, hmt⟩ := hseed t0 (left_mem_Icc.2 ht01.le) ((t1-t0)/2) (by linarith)
    obtain ⟨n, hn, hnt⟩ := hseed t1 (right_mem_Icc.2 ht01.le) ((t1-t0)/2) (by linarith)
    have hmn : q m ≠ q n := by
      intro h
      rw [h] at hmt
      linarith [(abs_lt.1 hmt).2, (abs_lt.1 hnt).1]
    have hpar : ∀ w ∈ W, ∃ a : unitInterval, g a = pt w := by
      intro w hw
      have h1 := (hpts w hw).2
      have h2 : 0 < t1 - t0 := by linarith
      refine ⟨⟨(c.through w - t0)/(t1-t0), div_nonneg (by linarith [h1.1]) h2.le,
        (div_le_one h2).2 (by linarith [h1.2])⟩, ?_⟩
      rw [hg]
      change pt (c.η (t0 + (t1-t0)*((c.through w - t0)/(t1-t0)))) = _
      rw [mul_div_cancel₀ _ h2.ne', add_sub_cancel, (hpts w hw).1]
    obtain ⟨a, ha⟩ := hpar _ hm
    obtain ⟨b, hb⟩ := hpar _ hn
    exact ⟨a, b, fun h => hmn (OnePoint.coe_injective (ha.symm.trans (h.trans hb)))⟩
  obtain ⟨β, hfβ, hβT⟩ := lift_curve f T.rep g hTK hfibc hTg hgne
  have hfβ' : ∀ s : unitInterval, f (β s) = pt (path z q D s) := fun s => by
    rw [hfβ, hg, hpath]
  have hmemW : ∀ p, p ∈ points (wcode z D.1) ↔ p ∈ W := by
    intro p
    change p ∈ points (wcode z l.chartCode) ↔ _
    rw [hwc', hwin]
  have h := hDspec D f β hfD hfβ' (fun s hs y hy => by
    refine huniq y (β s) _ ((hmemW _).1 hs) (hy.trans (hfβ' s)) (hfβ' s)) (fun s => ?_)
  · rw [h, hβT]
    exact N17_2Chart.ofRaw_rep T
  -- the times of the room are dense
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h2 : 0 < t1 - t0 := by linarith
  set t := t0 + (t1-t0)*(s:ℝ) with ht
  have htI : t ∈ Icc t0 t1 := by
    have := s.2.1
    have := s.2.2
    constructor <;> nlinarith
  obtain ⟨x, hx, hxd⟩ := Metric.mem_closure_iff.1 (hdense t htI) ((t1-t0)*ε)
    (mul_pos h2 hε)
  set r : unitInterval := ⟨(x - t0)/(t1-t0), div_nonneg (by linarith [hx.1.1]) h2.le,
    (div_le_one h2).2 (by linarith [hx.1.2])⟩ with hr
  have hrx : t0 + (t1-t0)*(r:ℝ) = x := by
    change t0 + (t1-t0)*((x - t0)/(t1-t0)) = x
    rw [mul_div_cancel₀ _ h2.ne', add_sub_cancel]
  refine ⟨r, ?_, ?_⟩
  · refine (hmemW _).2 ?_
    rw [hpath, hrx]
    exact hx.2
  · rw [Subtype.dist_eq, Real.dist_eq]
    rw [Real.dist_eq] at hxd
    have h3 : (s:ℝ) - r = (t - x)/(t1-t0) := by
      rw [eq_div_iff h2.ne', ← hrx, ht]; ring
    rw [h3, abs_div, abs_of_pos h2, div_lt_iff₀ h2, mul_comm]
    exact hxd

variable {Ω : Type} [MeasurableSpace Ω]

/-- The order of the seeds of a room, read from the chart code and the side of the contour. -/
def orderRead (z : ℂ) (q : ℕ → ℂ) (x : (Window × SphereMap × ℝ) × Curve) (i j : ℕ) : Bool :=
  decide (q i ∈ points (Trav.wcode z x.1) ∧ q j ∈ points (Trav.wcode z x.1) ∧
    x.2.firstTime {pt (q i)} < x.2.firstTime {pt (q j)})

theorem measurable_orderRead (z : ℂ) (q : ℕ → ℂ) : Measurable (orderRead z q) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  refine measurable_to_bool ?_
  have hset : (fun x => orderRead z q x i j) ⁻¹' {true} =
      {x | q i ∈ points (Trav.wcode z x.1)} ∩ ({x | q j ∈ points (Trav.wcode z x.1)} ∩
        {x | x.2.firstTime {pt (q i)} < x.2.firstTime {pt (q j)}}) := by
    ext x
    simp only [orderRead, mem_preimage, mem_singleton_iff, decide_eq_true_iff, mem_inter_iff,
      mem_setOf_eq]
  rw [hset]
  have hft : ∀ n, Measurable fun x : (Window × SphereMap × ℝ) × Curve =>
      x.2.firstTime {pt (q n)} := by
    intro n
    have h2 : Measurable fun x : (Window × SphereMap × ℝ) × Curve =>
        ((x.2, pt (q n)) : Curve × Sph) := measurable_snd.prodMk measurable_const
    have h3 := N14_1.measurable_firstTime_point.comp h2
    exact h3
  exact (Trav.measurableSet_wcode z measurable_fst measurable_const).inter
    ((Trav.measurableSet_wcode z measurable_fst measurable_const).inter
      (measurableSet_lt (hft i) (hft j)))

/-- Under the event of the room, the side of the contour is measurable and the order of the seeds
is read from the chart code and the side. -/
theorem order_ae (k : ℝ) (P : Measure Ω) (z w : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h32_2 : ∀ (k : ℝ), flowing k →
      ContourVersion k (planeContour k) ∧ ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered)
    (h32_3 : ∀ {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω)
      (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray), flowing k →
      IsProbabilityMeasure P →
      ordinarySample P (.plane (period k)) k z (π/2) h L →
      ordinarySample P (.plane (period k)) k z (-π/2) h R →
      let H₀ := reduceField (period k) ∘ h
      let c := planeContour k ∘ H₀
      let Z := fun x => ((L x).ground,(L x).companion (R x))
      let H₁ := fun x => (L x).groundField (.flow k 0 0) (h x)
      (∀ᵐ x ∂P, (c x).commonBoundary z (planeBranch z (L x)) (planeBranch z (R x))) ∧
      Recovers P (fun x => (c x).side z .left)
        (fun x => (planeBranch z (L x), planeBranch z (R x))) ∧
      Recovers P H₀ c ∧ Recovers P c H₀ ∧ wallSplit P Z H₁ c z)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hdisks : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e)
    (q : ℕ → ℂ) :
    AEMeasurable (fun x => (ordinaryContour k (h x)).side z .right) P ∧
    ∀ᵐ x ∂(P.restrict {x | w ∈ points ((ordinaryContour k (h x)).openSide z .right)}),
      (fun i j => decide
          (q i ∈ points ((diskAt k (wallData L R x) .right (w - z)).window z) ∧
            q j ∈ points ((diskAt k (wallData L R x) .right (w - z)).window z) ∧
            (ordinaryContour k (h x)).through (q i) < (ordinaryContour k (h x)).through (q j)))
        = orderRead z q ((diskAt k (wallData L R x) .right (w - z)).chartCode,
            (ordinaryContour k (h x)).side z .right) := by
  have hflow : flowing k := ⟨by linarith, hu⟩
  have harea := ae_atArea k hflow P z h L (π/2) h32_2 hl
  obtain ⟨hcb, -, -, -, hwall⟩ := h32_3 k P z h L R hflow hp hl hr
  set J := P.restrict {x | w ∈ points ((ordinaryContour k (h x)).openSide z .right)} with hJ
  have hJP : J ≤ P := Measure.restrict_le_self
  have haeJ : ∀ {Q : Ω → Prop}, (∀ᵐ x ∂P, Q x) → ∀ᵐ x ∂J, Q x := fun hQ => ae_mono hJP hQ
  obtain ⟨hZ, fV, hfV, hfVe⟩ := hwall.1 .right
  obtain ⟨M, -, -, hside⟩ := hwall.2
  obtain ⟨⟨hm, fa, hfa, hfae⟩, -⟩ := hside .right
  -- the side and its open set are measurable
  have hVm : AEMeasurable (fun x => (ordinaryContour k (h x)).openSide z .right) P :=
    (hfV.comp_aemeasurable hZ).congr hfVe
  have ham : AEMeasurable (fun x => (ordinaryContour k (h x)).side z .right) P :=
    (hfa.comp_aemeasurable hm).congr hfae
  have hJw : ∀ᵐ x ∂J, w ∈ points ((ordinaryContour k (h x)).openSide z .right) := by
    refine ae_restrict_mem₀ ?_
    exact hVm.nullMeasurableSet_preimage (measurableSet_mem_window w)
  refine ⟨ham, ?_⟩
  filter_upwards [haeJ harea, haeJ hcb, haeJ hdisks, hJw] with x h1 h2 h3 h4
  set c := ordinaryContour k (h x) with hc
  set l := diskAt k (wallData L R x) .right (w - z) with hld
  obtain ⟨hbij, hcomp, hall⟩ := h3 .right
  have hex : ∃ l : Lens, l.atWalls k (wallData L R x) .right ∧ l.scaled ∧ w - z ∈ l.physical := by
    obtain ⟨l', h5, h6, h7⟩ := hcomp (connectedComponentIn
      (points (c.openSide z .right)) w) ⟨w, h4, rfl⟩
    refine ⟨l', h5, h6, ?_⟩
    have h8 : w ∈ points (l'.window z) := h7 ▸ mem_connectedComponentIn h4
    obtain ⟨y, hy, hyw⟩ := interior_subset
      (show w ∈ interior ((fun x => x + z) '' l'.physical) from h8)
    have h9 : y = w - z := by rw [← hyw]; ring
    exact h9 ▸ hy
  have hl' : l.atWalls k (wallData L R x) .right ∧ l.scaled ∧ w - z ∈ l.physical :=
    Classical.epsilon_spec hex
  obtain ⟨hdomc, -, hVW, hob⟩ := hall l hl'.1
  set W : Set ℂ := (fun x => x + z) '' l.physical with hWd
  have hWo : IsOpen W :=
    (Homeomorph.addRight z).isOpenMap _ (Complex.isOpenMap_exp _ l.dom.isOpen)
  have hwin : points (l.window z) = W := hWo.interior_eq
  have hWV : W ⊆ points (c.openSide z .right) := by
    obtain ⟨y, -, hy⟩ := hVW
    rw [← hwin, hy]
    exact connectedComponentIn_subset _ _
  have hbdd : pole ∉ closure (pt '' W) := by
    have hK : IsCompact ((fun u => pt (Complex.exp u + z)) '' closure (points l.dom)) :=
      hdomc.image (OnePoint.continuous_coe.comp (Complex.continuous_exp.add continuous_const))
    have hsubK : pt '' W ⊆ (fun u => pt (Complex.exp u + z)) '' closure (points l.dom) := by
      rintro _ ⟨_, ⟨_, ⟨u, hu', rfl⟩, rfl⟩, rfl⟩
      exact ⟨u, subset_closure hu', rfl⟩
    intro hpole
    obtain ⟨u, -, hu'⟩ := closure_minimal hsubK hK.isClosed hpole
    exact OnePoint.coe_ne_infty _ hu'
  obtain ⟨-, -, -, -, -, hord, -⟩ := Trav.room_times h1 z _ _ h2 l W hWo
    ⟨w, w - z, hl'.2.2, sub_add_cancel _ _⟩ hWV hbdd (by rw [onSphere, hwin]) hob
  have hwc : Trav.wcode z l.chartCode = l.window z := rfl
  funext i j
  refine decide_eq_decide.2 ?_
  change _ ↔ q i ∈ points (Trav.wcode z l.chartCode) ∧ q j ∈ points (Trav.wcode z l.chartCode) ∧ _
  rw [hwc]
  refine and_congr_right fun hi => and_congr_right fun hj => ?_
  rw [hwin] at hi hj
  exact (hord _ hi _ hj).symm

/-- **The traversal of the room of `w` is recovered from its chart code and the order in which the
contour visits the dyadic seeds of the room.** -/
theorem bandTraversal (k : ℝ) (P : Measure Ω) (z w : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h32_2 : ∀ (k : ℝ), flowing k →
      ContourVersion k (planeContour k) ∧ ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered)
    (h32_3 : ∀ {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω)
      (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray), flowing k →
      IsProbabilityMeasure P →
      ordinarySample P (.plane (period k)) k z (π/2) h L →
      ordinarySample P (.plane (period k)) k z (-π/2) h R →
      let H₀ := reduceField (period k) ∘ h
      let c := planeContour k ∘ H₀
      let Z := fun x => ((L x).ground,(L x).companion (R x))
      let H₁ := fun x => (L x).groundField (.flow k 0 0) (h x)
      (∀ᵐ x ∂P, (c x).commonBoundary z (planeBranch z (L x)) (planeBranch z (R x))) ∧
      Recovers P (fun x => (c x).side z .left)
        (fun x => (planeBranch z (L x), planeBranch z (R x))) ∧
      Recovers P H₀ c ∧ Recovers P c H₀ ∧ wallSplit P Z H₁ c z)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hdisks : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e)
    (hcode : Recovers
      (P.restrict {x | w ∈ points ((ordinaryContour k (h x)).openSide z .right)})
      (wallData L R) (fun x => (diskAt k (wallData L R x) .right (w - z)).chartCode))
    (q : ℕ → ℂ) (hq : range q = dyadicSeeds ⊤) :
    Recovers (P.restrict {x | w ∈ points ((ordinaryContour k (h x)).openSide z .right)})
      (fun x => ((diskAt k (wallData L R x) .right (w - z)).chartCode,
        fun i j => decide
          (q i ∈ points ((diskAt k (wallData L R x) .right (w - z)).window z) ∧
            q j ∈ points ((diskAt k (wallData L R x) .right (w - z)).window z) ∧
            (ordinaryContour k (h x)).through (q i) < (ordinaryContour k (h x)).through (q j))))
      (fun x => (diskAt k (wallData L R x) .right (w - z)).traversalOf z
        ((ordinaryContour k (h x)).side z .right)) := by
  obtain ⟨ham, hae⟩ := order_ae k P z w h L R h32_2 h32_3 hk hu hp hl hr hdisks q
  have hflow : flowing k := ⟨by linarith, hu⟩
  have harea := ae_atArea k hflow P z h L (π/2) h32_2 hl
  obtain ⟨hcb, -, -, -, hwall⟩ := h32_3 k P z h L R hflow hp hl hr
  set J := P.restrict {x | w ∈ points ((ordinaryContour k (h x)).openSide z .right)} with hJ
  have hJP : J ≤ P := Measure.restrict_le_self
  have haeJ : ∀ {Q : Ω → Prop}, (∀ᵐ x ∂P, Q x) → ∀ᵐ x ∂J, Q x := fun hQ => ae_mono hJP hQ
  obtain ⟨hZ, fV, hfV, hfVe⟩ := hwall.1 .right
  have hVm : AEMeasurable (fun x => (ordinaryContour k (h x)).openSide z .right) P :=
    (hfV.comp_aemeasurable hZ).congr hfVe
  have hJw : ∀ᵐ x ∂J, w ∈ points ((ordinaryContour k (h x)).openSide z .right) := by
    refine ae_restrict_mem₀ ?_
    exact hVm.nullMeasurableSet_preimage (measurableSet_mem_window w)
  obtain ⟨Dec, hDec, hspec⟩ := traversal_decoder z q hq
  obtain ⟨hdm, fB, hfB, hfBe⟩ := hcode
  have hBm : AEMeasurable (fun x => (diskAt k (wallData L R x) .right (w - z)).chartCode) J :=
    (hfB.comp_aemeasurable hdm).congr hfBe
  refine ⟨hBm.prodMk (((measurable_orderRead z q).comp_aemeasurable
    (hBm.prodMk (ham.mono_measure hJP))).congr (hae.mono fun x hx => hx.symm)), Dec, hDec, ?_⟩
  filter_upwards [haeJ harea, haeJ hcb, haeJ hdisks, hJw] with x h1 h2 h3 h4
  exact hspec _ k _ _ _ w h1 h2 (h3 .right) h4

end IGBlueprint.Lib.N34_4
