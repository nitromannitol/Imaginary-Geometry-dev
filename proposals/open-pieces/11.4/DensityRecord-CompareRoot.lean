import IGBlueprint.Lib.N9_4CutLower
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N7_4SinglePassCore
import IGBlueprint.Lib.N7_4SideFieldLaw
import IGBlueprint.Lib.N6_6
import IGBlueprint.Lib.N9_8D
import IGBlueprint.Lib.N11_3FinGeo
import IGBlueprint.Lib.N11_3FinMkv
import IGBlueprint.Lib.N10_7Launch
import IGBlueprint.Lib.KoebeScaling
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N77_3FinPull
import IGBlueprint.Lib.N6_5Dilate
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.S11Factor
import IGBlueprint.Lib.N11_4Models
import IGBlueprint.Lib.N11_4CardM
import IGBlueprint.Lib.N11_4CardMRestore
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N13_4FinWeak

/-! 11.4, `CompareStmt` of RootCheck from three pieces (igx-s2, 23 Dec), Q = team/c6 2b8c2395.
"Comparison with the middle reference" of lem:stripfactor. Uniform in `k`: no piece mentions the walk ranges.
`Π = p.reference k` (the protected chord, no walks), `B` / `B'` = `mTest .. out false / true`, `R = C.middle L D out`.

 `protected_longer`  `Π(B ∩ R⁻¹S) ≤ M·Π(B' ∩ R⁻¹S)`. DEPARTURE comparison at `w` and ARRIVAL comparison at the
                     terminal `v` (c6's shared file), two-sided mass bounds only, with 11.3 (end boxes; lower mass
                     with room from the longer tube). No middle comparison (one stroke), no locality, no `clearW`.
 `density_record`    the density is within `M` of a measurable positive function of the record. Deterministic:
                     completions of one record differ outside a half-annulus containing all marks; `sideD ≥ 1`
                     has bounded differences (signed avoid law), `sideRatio` stays away from 1.
 `redraw_record`     null record sets of `Π|B` are null for the redraw: departure for the redraw chord
                     (adjacent weights in `betweenChart`), then qualitative separating-Gaussian up to the terminal
                     cut on a countable exhaustion by tubes. No uniform bound.
Proved here: measurability of the record (`centralRecordRead`), `B' ⊆ B`, finiteness of the weight, the
disintegration and both clauses. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

section
open MeasureTheory Set Filter Topology
open scoped ENNReal Real
noncomputable section

/-! ### Helpers for `density_record`

The record `y` of a completion `x` misses only points far inside or far outside all marks, so the distance from
a mark to `y` and to `x` differ by a factor at most two; the side derivative is comparable to
`|x_i|` divided by that distance. -/

namespace IGBlueprint.Root11_4Dens
open IGBlueprint QuantumZipper.CA Metric Complex
open scoped ComplexConjugate

local notation "I" => unitInterval
local notation "QH" => QuantumZipper.H

/-- **The side derivative of a chord is comparable to the mark divided by its distance to the chord.** -/
theorem sideD_dist {c : Curve} {s : Side} (hs : c.Simple) (hc : halfChord c) (hopen : c.openTrace ⊆ half)
    {x : ℝ} (hx : x ∈ s.ray) :
    0 < infDist (x : ℂ) c.finiteTrace ∧ infDist (x : ℂ) c.finiteTrace ≤ |x| ∧
      |x| ≤ 4 * infDist (x : ℂ) c.finiteTrace * sideD c x ∧
      infDist (x : ℂ) c.finiteTrace * sideD c x ≤ 4 * |x| := by
  have hσ : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
  have hft : ∀ z ∈ c.finiteTrace, z = 0 ∨ 0 < z.im := by
    rintro z ⟨t, ht, he⟩
    rcases ht.1.eq_or_lt with h0 | h0
    · left
      rw [← h0] at he
      have : pt (0 : ℂ) = pt z := hc.1.symm.trans he
      exact (OnePoint.coe_injective this).symm
    rcases ht.2.eq_or_lt with h1 | h1
    · rw [h1] at he
      have : pole = pt z := hc.2.1.symm.trans he
      exact absurd this.symm (OnePoint.coe_ne_infty z)
    right
    obtain ⟨w, hw, hwe⟩ := hopen ⟨t, ⟨h0, h1⟩, rfl⟩
    have : w = z := OnePoint.coe_injective (hwe.trans he)
    exact this ▸ hw
  have h0ft : (0 : ℂ) ∈ c.finiteTrace := ⟨0, ⟨le_rfl, zero_le_one⟩, hc.1⟩
  have htc : IsClosed c.trace := (isCompact_Icc.image_of_continuousOn (Lib.N1_2.continuousOn_run c)).isClosed
  have hftc : IsClosed c.finiteTrace := htc.preimage OnePoint.continuous_coe
  have hfree : Disjoint c.realTrace s.ray := by
    refine disjoint_left.2 fun y hy hr => ?_
    have h1 : (y : ℂ) ∈ c.finiteTrace := hy
    have hr' : 0 < s.sign * y := hr
    rcases hft _ h1 with h | h
    · rw [ofReal_eq_zero] at h
      rw [h, mul_zero] at hr'
      exact lt_irrefl _ hr'
    · simp at h
  have hdisj : Disjoint c.trace s.physicalRay := by
    refine disjoint_left.2 fun p hp hr => ?_
    obtain ⟨y, hy, rfl⟩ := hr
    exact disjoint_left.1 hfree (show y ∈ c.realTrace from hp) hy
  have hx0 : x ≠ 0 := by
    intro h0
    have : 0 < s.sign * x := hx
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  have hxnot : (x : ℂ) ∉ c.finiteTrace := by
    intro h
    rcases hft _ h with h | h
    · exact hx0 (ofReal_eq_zero.1 h)
    · simp at h
  have hδ0 : 0 < infDist (x : ℂ) c.finiteTrace := (hftc.notMem_iff_infDist_pos ⟨0, h0ft⟩).1 hxnot
  have hδx : infDist (x : ℂ) c.finiteTrace ≤ |x| := by
    refine (infDist_le_dist_of_mem h0ft).trans_eq ?_
    rw [dist_zero_right, norm_real, Real.norm_eq_abs]
  obtain ⟨-, hq, hqs, -, -, hent, hext, hbase, -⟩ := Lib.N7_4.incident_side_of_free hs hc hfree
  have hD := Lib.N7_2Pocket.sideD_eq_single hs hc hdisj hx
  set q := incident c s.sign with hqdef
  set F := localCoord q.chart with hF
  have hi : InjOn q.chart (closure half) := hq.2.2.2.2.1.2
  have hU := hq.2.2.2.2.1.1.1.1
  have h00 : q.chart (pt 0) = pt 0 := hent
  have hpole : q.chart pole = pole := hext
  have h0cl : pt (0 : ℂ) ∈ closure half :=
    Lib.N9_4.pt_mem_closure_half.2 (show (0 : ℝ) ≤ (0 : ℂ).im by simp)
  have hQHo : IsOpen QH := isOpen_lt continuous_const continuous_im
  have hpcl : pole ∈ closure half := by
    have h1 : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_abs_atTop_atTop.congr fun t => ?_
      simp
    have this : Tendsto (fun t : ℝ => pt (t * Complex.I)) atTop (𝓝 pole) :=
      OnePoint.tendsto_coe_infty.comp (by rwa [coclosedCompact_eq_cocompact])
    exact mem_closure_of_tendsto this (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact Lib.N9_4.pt_half_iff.2 (show 0 < ((t : ℂ) * Complex.I).im by simpa using ht))
  have hne : ∀ z : ℂ, 0 ≤ z.im → q.chart (pt z) ≠ pole := by
    intro z hz h
    have := hi (Lib.N9_4.pt_mem_closure_half.2 hz) hpcl (h.trans hpole.symm)
    exact OnePoint.coe_ne_infty _ this
  have hptF : ∀ z : ℂ, 0 ≤ z.im → q.chart (pt z) = pt (F z) := by
    intro z hz
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 (hne z hz)
    have : F z = a := by
      show value (q.chart (pt z)) = a
      rw [← ha]; rfl
    rw [this]; exact ha.symm
  have hFdom : ∀ z : ℂ, 0 < z.im → F z ∈ points q.dom := by
    intro z hz
    have hm : q.chart (pt z) ∈ onSphere q.dom := by
      rw [← Lib.N9_8.image_half hq]; exact ⟨pt z, Lib.N9_4.pt_half_iff.2 hz, rfl⟩
    obtain ⟨w, hw, he⟩ := hm
    have : F z = w := by
      show value (q.chart (pt z)) = w
      rw [← he]; rfl
    exact this ▸ hw
  have hFup : ∀ z : ℂ, 0 < z.im → 0 < (F z).im := fun z hz =>
    (Lib.N9_8.dom_subset hq (hFdom z hz)).1
  have hFd : DifferentiableOn ℂ F QH := by
    intro w hw
    have hw' : 0 < w.im := hw
    exact (hU.2.2.2.2 w (Lib.N9_4.pt_half_iff.2 hw') (hne w hw'.le)).differentiableWithinAt
  obtain ⟨hat, -, hinv, -⟩ := Lib.N7_4.atReal_realInv_props hq hqs hbase hent hext
  have hFray : ∀ u ∈ s.ray, F u = (q.atReal u : ℂ) := by
    intro u hu
    show value (q.chart (pt u)) = _
    rw [show pt (u : ℂ) = realPt u from rfl, (hat u hu).2]; rfl
  set u := q.realInv x with hu
  have hus : u ∈ s.ray := (hinv x hx).1
  have hFu : F u = x := by rw [hFray u hus, (hinv x hx).2]
  have hRBC : ∀ t ∈ s.ray, InteractingSLE.R16.IsRealBoundaryConformal F t |t| := fun t ht =>
    Lib.N6_6.base_conformal hq (hqs.symm ▸ ht)
  have habs : ∀ t ∈ s.ray, 0 < |t| := by
    intro t ht
    refine abs_pos.2 fun h0 => ?_
    have : 0 < s.sign * t := ht
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  set G := schwarzReflect F with hG
  have hu0 : (0 : ℝ) < |u| := habs u hus
  have hub : (u : ℂ) ∈ ball (u : ℂ) |u| := mem_ball_self hu0
  have hGF : ∀ z : ℂ, 0 ≤ z.im → G z = F z := fun z hz => by
    rw [hG]; unfold schwarzReflect; rw [ite_eq_left_iff.2 fun h => absurd hz h]
  have hGL : ∀ z : ℂ, z.im < 0 → G z = conj (F (conj z)) := fun z hz => by
    rw [hG]; unfold schwarzReflect; rw [ite_eq_right_iff.2 fun h => absurd h (not_le.2 hz)]
  have hpos := (hRBC u hus).deriv_schwarzReflect_pos hub
  set a : ℝ := (deriv G u).re with ha
  have ha0 : 0 < a := hpos.2
  have hderG : deriv G u = (a : ℂ) := Complex.ext rfl (by rw [ofReal_im]; exact hpos.1)
  have hGu : G u = x := by rw [hGF _ (by simp), hFu]
  have hGat : HasDerivAt G (deriv G u) (u : ℂ) :=
    ((hRBC u hus).differentiableOn_schwarzReflect.differentiableAt (isOpen_ball.mem_nhds hub)).hasDerivAt
  have hxb : realPt x ∈ q.base := hbase ▸ ⟨x, hx, rfl⟩
  obtain ⟨d, -, hder⟩ := Lib.N6_6.realInv_hasDerivAt hq hxb
  have hrayo : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have had : a * d = 1 := by
    have h1 : HasDerivAt (fun t : ℝ => (G t).re) a u := hGat.real_of_complex
    have h2 := h1.comp x hder
    have h3 : (fun y => (G (q.realInv y : ℂ)).re) =ᶠ[𝓝 x] fun y => y := by
      filter_upwards [hrayo.mem_nhds hx] with y hy
      rw [hGF _ (by simp), hFray _ (hinv y hy).1, (hinv y hy).2, ofReal_re]
    exact h2.unique ((hasDerivAt_id x).congr_of_eventuallyEq h3)
  have hsD : sideD c x * (a * |u|) = |x| := by
    have hd : d = a⁻¹ := eq_inv_of_mul_eq_one_right had
    have hu1 : u ≠ 0 := by
      intro h
      have h' : 0 < s.sign * u := hus
      rw [h, mul_zero] at h'
      exact lt_irrefl _ h'
    rw [hD, hder.deriv, ← hu, hd, abs_div, abs_mul, abs_inv, abs_of_pos ha0]
    field_simp [abs_ne_zero.2 hu1]
  -- the slit plane of this side
  set Ω : Set ℂ := {z | z.im ≠ 0 ∨ 0 < s.sign * z.re} with hΩ
  have hΩo : IsOpen Ω := (isOpen_ne_fun continuous_im continuous_const).union
    (isOpen_lt continuous_const (continuous_const.mul continuous_re))
  have hreal : ∀ z ∈ Ω, z.im = 0 → z.re ∈ s.ray ∧ z = (z.re : ℂ) := fun z hz h0 =>
    ⟨hz.resolve_left (not_not.2 h0), Complex.ext rfl (by simp [h0])⟩
  have hGsign : ∀ z ∈ Ω, (0 ≤ z.im → 0 ≤ (G z).im) ∧ (z.im < 0 → (G z).im < 0) := by
    intro z hz
    constructor
    · intro h
      rw [hGF z h]
      rcases h.eq_or_lt with h0 | h0
      · obtain ⟨hr, he⟩ := hreal z hz h0.symm
        rw [he, hFray _ hr, ofReal_im]
      · exact (hFup z h0).le
    · intro h
      rw [hGL z h, conj_im]
      have := hFup (conj z) (by rw [conj_im]; linarith)
      linarith
  have hchartinj : ∀ z w : ℂ, 0 ≤ z.im → 0 ≤ w.im → F z = F w → z = w := by
    intro z w hz hw h
    have h1 : q.chart (pt z) = q.chart (pt w) := by rw [hptF z hz, hptF w hw, h]
    exact OnePoint.coe_injective (hi (Lib.N9_4.pt_mem_closure_half.2 hz) (Lib.N9_4.pt_mem_closure_half.2 hw) h1)
  have hGinj : InjOn G Ω := by
    intro z hz w hw h
    rcases le_or_gt 0 z.im with h1 | h1 <;> rcases le_or_gt 0 w.im with h2 | h2
    · rw [hGF z h1, hGF w h2] at h
      exact hchartinj z w h1 h2 h
    · have := (hGsign z hz).1 h1
      rw [h] at this
      exact absurd this (not_le.2 ((hGsign w hw).2 h2))
    · have := (hGsign w hw).1 h2
      rw [← h] at this
      exact absurd this (not_le.2 ((hGsign z hz).2 h1))
    · rw [hGL z h1, hGL w h2] at h
      have h' := hchartinj (conj z) (conj w) (by rw [conj_im]; linarith) (by rw [conj_im]; linarith)
        ((starRingEnd ℂ).injective h)
      exact (starRingEnd ℂ).injective h'
  have hball : ball (u : ℂ) |u| ⊆ Ω := by
    intro z hz
    by_cases h0 : z.im = 0
    · right
      have h1 : |z.re - u| < |u| := by
        have h2 := (abs_re_le_norm (z - u)).trans_lt (mem_ball_iff_norm.1 hz)
        rwa [sub_re, ofReal_re] at h2
      have h3 := abs_lt.1 h1
      have h4 : 0 < s.sign * u := hus
      rcases hσ with h | h <;> rw [h] at h4 ⊢
      · rw [abs_of_pos (by linarith : 0 < u)] at h3
        linarith [h3.1]
      · rw [abs_of_neg (by linarith : u < 0)] at h3
        linarith [h3.2]
    · exact Or.inl h0
  have h0Ω : (0 : ℂ) ∉ Ω := by
    rintro (h | h)
    · exact h (by simp)
    · simp at h
  -- the distance is at least `a|u|/4`
  have hlow : a * |u| ≤ 4 * infDist (x : ℂ) c.finiteTrace := by
    have hsub := Lib.KoebeScaling.ball_subset_image_quarter_disk hu0
      (hRBC u hus).differentiableOn_schwarzReflect (hGinj.mono hball)
    rw [← hG, hGu, hderG, norm_real, Real.norm_of_nonneg ha0.le] at hsub
    by_contra hcon
    push Not at hcon
    have hlt : infDist (x : ℂ) c.finiteTrace < |u| * a / 4 := by rw [mul_comm |u|]; linarith
    obtain ⟨w, hw, hwd⟩ := (infDist_lt_iff ⟨0, h0ft⟩).1 hlt
    obtain ⟨z, hz, hzw⟩ := hsub (mem_ball'.2 hwd)
    have hzΩ := hball hz
    have hz0 : z ≠ 0 := fun h => h0Ω (h ▸ hzΩ)
    rcases hft w hw with h | h
    · subst h
      rcases le_or_gt 0 z.im with h1 | h1
      · rw [hGF z h1] at hzw
        have h2 : q.chart (pt z) = q.chart (pt 0) := by rw [hptF z h1, hzw, h00]
        exact hz0 (OnePoint.coe_injective (hi (Lib.N9_4.pt_mem_closure_half.2 h1) h0cl h2))
      · have := (hGsign z hzΩ).2 h1
        rw [hzw, zero_im] at this
        exact lt_irrefl _ this
    · rcases le_or_gt 0 z.im with h1 | h1
      · rcases h1.eq_or_lt with h2 | h2
        · obtain ⟨hr, he⟩ := hreal z hzΩ h2.symm
          rw [← hzw, hGF z h1, he, hFray _ hr, ofReal_im] at h
          exact lt_irrefl _ h
        · rw [← hzw, hGF z h1] at hw
          exact (Lib.N9_8.dom_subset hq (hFdom z h2)).2 hw
      · have := (hGsign z hzΩ).2 h1
        rw [hzw] at this
        exact lt_irrefl _ (this.trans h)
  -- the disk of radius the distance is in the image of the slit plane
  have hGat' : ∀ z ∈ Ω, DifferentiableAt ℂ G z := by
    intro z hz
    rcases lt_trichotomy z.im 0 with h | h | h
    · have hc' : 0 < (conj z).im := by rw [conj_im]; linarith
      have h1 : DifferentiableAt ℂ (conj ∘ F ∘ conj) (conj (conj z)) :=
        (hFd.differentiableAt (hQHo.mem_nhds hc')).conj_conj
      rw [conj_conj] at h1
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds h] with w hw
      exact hGL w hw
    · obtain ⟨hr, he⟩ := hreal z hz h
      rw [he]
      exact (hRBC _ hr).differentiableOn_schwarzReflect.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self (habs _ hr)))
    · refine (hFd.differentiableAt (hQHo.mem_nhds h)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds h] with w hw
      exact hGF w (le_of_lt hw)
  have hGdΩ : DifferentiableOn ℂ G Ω := fun z hz => (hGat' z hz).differentiableWithinAt
  set δ := infDist (x : ℂ) c.finiteTrace with hδ
  have hnotft : ∀ w ∈ ball (x : ℂ) δ, w ∉ c.finiteTrace := by
    intro w hw h
    have h1 : δ ≤ dist (x : ℂ) w := infDist_le_dist_of_mem h
    exact absurd (mem_ball'.1 hw) (not_lt.2 h1)
  have hup : ∀ w ∈ ball (x : ℂ) δ, 0 < w.im → ∃ z ∈ Ω, 0 < z.im ∧ G z = w := by
    set B : Set ℂ := ball (x : ℂ) δ ∩ QH with hB
    have hBsub : B ⊆ IGBlueprint.H \ c.finiteTrace := fun w hw => ⟨hw.2, hnotft w hw.1⟩
    have hBc : IsPreconnected B := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hseed : ∃ w0 ∈ B, w0 ∈ points q.dom := by
      have h1 := Lib.N9_4.dom_near_ray hq hqs hbase hent hext hx
      have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (x : ℂ) + ε * Complex.I ∈ ball (x : ℂ) δ ∧
          ((x : ℂ) + ε * Complex.I ∈ QH → (x : ℂ) + ε * Complex.I ∈ points q.dom) := by
        have h3 : Tendsto (fun ε : ℝ => (x : ℂ) + ε * Complex.I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
          have h4 : Continuous fun ε : ℝ => (x : ℂ) + ε * Complex.I :=
            continuous_const.add (continuous_ofReal.mul continuous_const)
          have h5 := h4.tendsto 0
          simp only [ofReal_zero, zero_mul, add_zero] at h5
          exact h5.mono_left nhdsWithin_le_nhds
        exact h3.eventually ((isOpen_ball.eventually_mem (mem_ball_self hδ0)).and h1)
      obtain ⟨ε, ⟨h3, h4⟩, hε⟩ := (h2.and self_mem_nhdsWithin).exists
      have h5 : (x : ℂ) + ε * Complex.I ∈ QH := by
        show 0 < ((x : ℂ) + ε * Complex.I).im
        simpa using hε
      exact ⟨_, ⟨h3, h5⟩, h4 h5⟩
    obtain ⟨w0, hw0B, hw0⟩ := hseed
    obtain ⟨b, -, hb⟩ := hq.2.2.2.1
    have h1 := hBc.subset_connectedComponentIn hw0B hBsub
    have h2 : points q.dom = connectedComponentIn (IGBlueprint.H \ c.finiteTrace) w0 := by
      rw [hb] at hw0 ⊢
      exact connectedComponentIn_eq hw0
    intro w hw hwi
    have hm : pt w ∈ onSphere q.dom := ⟨w, h2 ▸ h1 ⟨hw, hwi⟩, rfl⟩
    rw [← Lib.N9_8.image_half hq] at hm
    obtain ⟨p, ⟨z, hz, rfl⟩, he⟩ := hm
    have hz' : 0 < z.im := hz
    refine ⟨z, Or.inl hz'.ne', hz', ?_⟩
    rw [hGF z hz'.le]
    show value (q.chart (pt z)) = w
    rw [he]; rfl
  have hsurj : ∀ w ∈ ball (x : ℂ) δ, ∃ z ∈ Ω, G z = w := by
    intro w hw
    rcases lt_trichotomy w.im 0 with h | h | h
    · have hw' : conj w ∈ ball (x : ℂ) δ := conj_mem_ball_ofReal hw
      obtain ⟨z, -, hz0, hz⟩ := hup _ hw' (by rw [conj_im]; linarith)
      have hcz : (conj z).im < 0 := by rw [conj_im]; linarith
      refine ⟨conj z, Or.inl hcz.ne, ?_⟩
      rw [hGL _ hcz, conj_conj, ← hGF z hz0.le, hz, conj_conj]
    · have he : w = (w.re : ℂ) := Complex.ext rfl (by simp [h])
      have hwr : w.re ∈ s.ray := by
        have h1 : |w.re - x| < |x| := by
          have h2 := (abs_re_le_norm (w - x)).trans_lt (mem_ball_iff_norm.1 hw)
          rw [sub_re, ofReal_re] at h2
          exact h2.trans_le hδx
        have h3 := abs_lt.1 h1
        have h4 : 0 < s.sign * x := hx
        show 0 < s.sign * w.re
        rcases hσ with h' | h' <;> rw [h'] at h4 ⊢
        · rw [abs_of_pos (by linarith : 0 < x)] at h3
          linarith [h3.1]
        · rw [abs_of_neg (by linarith : x < 0)] at h3
          linarith [h3.2]
      set z := q.realInv w.re with hz
      have hzr : z ∈ s.ray := (hinv _ hwr).1
      refine ⟨(z : ℂ), Or.inr (by rw [ofReal_re]; exact hzr), ?_⟩
      rw [hGF _ (by simp), hFray z hzr, (hinv _ hwr).2, ← he]
    · obtain ⟨z, hz, -, he⟩ := hup w hw h
      exact ⟨z, hz, he⟩
  have hhigh : δ ≤ 4 * (a * |u|) := by
    set K := Function.invFunOn G Ω with hK
    have hKm : ∀ w ∈ ball (x : ℂ) δ, K w ∈ Ω ∧ G (K w) = w := fun w hw =>
      ⟨Function.invFunOn_mem (hsurj w hw), Function.invFunOn_eq (hsurj w hw)⟩
    have hKG : LeftInvOn K G Ω := hGinj.leftInvOn_invFunOn
    have hKd : ∀ w ∈ ball (x : ℂ) δ, HasDerivAt K (deriv G (K w))⁻¹ w := by
      intro w hw
      obtain ⟨hz, hGz⟩ := hKm w hw
      have hne' : deriv G (K w) ≠ 0 := deriv_ne_zero_of_injOn hΩo hGdΩ hGinj hz
      have hstr : HasStrictDerivAt G (deriv G (K w)) (K w) :=
        (hGdΩ.analyticAt (hΩo.mem_nhds hz)).hasStrictDerivAt
      have hmap := hstr.map_nhds_eq hne'
      rw [hGz] at hmap
      have hcont : ContinuousAt K w := by
        intro V hV
        have h1 : G '' (V ∩ Ω) ∈ 𝓝 w := by
          rw [← hmap]
          exact image_mem_map (Filter.inter_mem hV (hΩo.mem_nhds hz))
        refine mem_map.2 (Filter.mem_of_superset h1 ?_)
        rintro _ ⟨z', ⟨hz'V, hz'Ω⟩, rfl⟩
        show K (G z') ∈ V
        rw [hKG hz'Ω]; exact hz'V
      refine HasDerivAt.of_local_left_inverse hcont (hGat' _ hz).hasDerivAt hne' ?_
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy
      exact (hKm y hy).2
    have hKdiff : DifferentiableOn ℂ K (ball (x : ℂ) δ) := fun w hw =>
      (hKd w hw).differentiableAt.differentiableWithinAt
    have hKinj : InjOn K (ball (x : ℂ) δ) := fun v hv w hw h => by
      rw [← (hKm v hv).2, ← (hKm w hw).2, h]
    have hKx : K x = u := by rw [← hGu]; exact hKG (hball hub)
    have hsub := Lib.KoebeScaling.ball_subset_image_quarter_disk hδ0 hKdiff hKinj
    rw [(hKd _ (mem_ball_self hδ0)).deriv, hKx, hderG, norm_inv, norm_real,
      Real.norm_of_nonneg ha0.le] at hsub
    have h0 : (0 : ℂ) ∉ ball (u : ℂ) (δ * a⁻¹ / 4) := by
      intro h
      obtain ⟨w, hw, he⟩ := hsub h
      exact h0Ω (he ▸ (hKm w hw).1)
    rw [mem_ball, dist_zero_left, norm_real, Real.norm_eq_abs, not_lt] at h0
    calc δ = δ * a⁻¹ / 4 * (4 * a) := by field_simp
      _ ≤ |u| * (4 * a) := by gcongr
      _ = 4 * (a * |u|) := by ring
  have hau : 0 < a * |u| := mul_pos ha0 hu0
  have hS : 0 ≤ sideD c x := by
    unfold sideD; exact abs_nonneg _
  refine ⟨hδ0, hδx, ?_, ?_⟩
  · calc |x| = sideD c x * (a * |u|) := hsD.symm
      _ ≤ sideD c x * (4 * δ) := by gcongr
      _ = 4 * δ * sideD c x := by ring
  · calc δ * sideD c x ≤ 4 * (a * |u|) * sideD c x := by gcongr
      _ = 4 * (sideD c x * (a * |u|)) := by ring
      _ = 4 * |x| := by rw [hsD]

/-- The cut of one end, computed on a path: the last visit of the gate, and the observed piece in the chart. -/
theorem cut_core {F : ℝ → Sph} (hF : ContinuousOn F I) (hFh : MapsTo F I (closure half)) {g g' : Sph → Sph}
    (hg : Continuous g) (h1 : ∀ p, g' (g p) = p) (h2 : ∀ p, g (g' p) = p)
    {B : EndBox} (hB : B.valid) (hp : B.passes ((Lib.N11_3Fin.seg F 0 1).map g)) :
    ∃ σ ∈ I, ((Lib.N11_3Fin.seg F 0 1).rev.after ((Lib.N11_3Fin.seg F 0 1).rev.through (g' '' B.v))).rev
        = Lib.N11_3Fin.seg F 0 σ ∧
      (B.toV ((Lib.N11_3Fin.seg F 0 1).map g)).trace = g '' (F '' Icc 0 σ) := by
  have I0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hv : IsClosed B.v := Lib.N11_3Fin.v_closed hB
  have hF' : ContinuousOn (g ∘ F) I := hg.comp_continuousOn hF
  have ha : (Lib.N11_3Fin.seg F 0 1).map g = Lib.N11_3Fin.seg (g ∘ F) 0 1 :=
    Lib.N11_3Fin.seg_map hF I0 I1 hFh hg.continuousOn
  rw [ha] at hp ⊢
  set G := g ∘ F with hG
  obtain ⟨T, hT, -, -, t3⟩ := Lib.N11_3Fin.seg_through hF' I0 I1 (Lib.N11_3Fin.w_closed hB)
  simp only [sub_zero, one_mul, zero_add] at t3
  have hW : B.toW (Lib.N11_3Fin.seg G 0 1) = Lib.N11_3Fin.seg G 0 T := by unfold EndBox.toW; exact t3
  have hWr : (B.toW (Lib.N11_3Fin.seg G 0 1)).rev = Lib.N11_3Fin.seg G T 0 := by
    rw [hW, Lib.N11_3Fin.seg_rev hF' I0 hT]
  obtain ⟨y, hy, u1, -, u3⟩ := Lib.N11_3Fin.seg_through hF' hT I0 hv
  set σ := T + (0 - T) * y with hσ
  have hσT : σ ≤ T := by nlinarith [hT.1, hy.1]
  have hσ0 : 0 ≤ σ := by nlinarith [hT.1, hy.2]
  have hσI : σ ∈ I := ⟨hσ0, hσT.trans hT.2⟩
  have hC : B.crossing (Lib.N11_3Fin.seg G 0 1) = Lib.N11_3Fin.seg G σ T := by
    unfold EndBox.crossing; rw [hWr, u3, Lib.N11_3Fin.seg_rev hF' hT hσI]
  have hV : B.toV (Lib.N11_3Fin.seg G 0 1) = Lib.N11_3Fin.seg G 0 σ := by
    unfold EndBox.toV
    rw [hWr, hC, Lib.N11_3Fin.seg_rev hF' hσI hT, Lib.N11_3Fin.seg_after hF' hT I0 hy,
      Lib.N11_3Fin.seg_rev hF' hσI I0]
  have hfW : B.fromW (Lib.N11_3Fin.seg G 0 1) = Lib.N11_3Fin.seg G T 1 := by
    unfold EndBox.fromW
    rw [hW]
    have := Lib.N11_3Fin.seg_after hF' I0 I1 hT
    simpa using this
  have hσv : G σ ∈ B.v := by
    have h := hp.2.1.2.1
    rw [hC, (Lib.N11_3Fin.seg_ends hF' hσI hT).1] at h
    exact h
  have hafter : ∀ s ∈ I, σ < s → G s ∉ B.v := by
    intro s hs h3 h4
    rcases le_or_gt s T with h5 | h5
    · have hT0 : 0 < T := by
        rcases hT.1.eq_or_lt with h | h
        · rw [← h] at h5; linarith
        · exact h
      have e : s = T + (0 - T) * ((T - s) / T) := by field_simp; ring
      refine u1 ((T - s) / T) ⟨div_nonneg (sub_nonneg.2 h5) hT0.le, (div_le_one hT0).2 (by linarith [hs.1])⟩
        (by rw [div_lt_iff₀ hT0]; nlinarith) ?_
      rwa [← e]
    · have h6 := hp.2.2.2
      rw [hfW, Lib.N11_3Fin.seg_trace hF' hT I1] at h6
      exact disjoint_left.1 h6 ⟨s, by rw [uIcc_of_le hT.2]; exact ⟨h5.le, hs.2⟩, rfl⟩ h4
  refine ⟨σ, hσI, ?_, ?_⟩
  · have hgate : IsClosed (g' '' B.v) := by
      rw [image_eq_preimage_of_inverse h2 h1]
      exact hv.preimage hg
    have hx : 1 - σ ∈ I := ⟨by linarith [hσI.2], by linarith [hσI.1]⟩
    have e : (1 : ℝ) + (0 - 1) * (1 - σ) = σ := by ring
    have ht : (Lib.N11_3Fin.seg F 1 0).through (g' '' B.v) = Lib.N11_3Fin.seg F 1 σ := by
      have := Lib.N11_3Fin.seg_through_eq hF I1 I0 hgate hx (fun z hz hzx h => ?_) ?_
      · rwa [e] at this
      · rw [image_eq_preimage_of_inverse h2 h1] at h
        refine hafter (1 + (0 - 1) * z) ⟨by linarith [hz.2], by linarith [hz.1]⟩ (by linarith) h
      · rw [e]
        exact ⟨G σ, hσv, h1 _⟩
    have haf : (Lib.N11_3Fin.seg F 1 0).after (Lib.N11_3Fin.seg F 1 σ) = Lib.N11_3Fin.seg F σ 0 := by
      have := Lib.N11_3Fin.seg_after hF I1 I0 hx
      rwa [e] at this
    rw [Lib.N11_3Fin.seg_rev hF I0 I1, ht, haf, Lib.N11_3Fin.seg_rev hF hσI I0]
  · rw [hV, Lib.N11_3Fin.seg_trace hF' I0 hσI, uIcc_of_le hσI.1, hG, image_comp]

theorem dilation_cancel {a b : ℝ} (h : a * b = 1) (p : Sph) : dilation a (dilation b p) = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt ((a : ℂ) * ((b : ℂ) * z)) = pt z
    rw [← mul_assoc, ← ofReal_mul, h, ofReal_one, one_mul]

/-- A finite point near an end, read in the chart at height `d`. -/
theorem near_norm (e : End) {d L : ℝ} {z : ℂ} (hz : z ≠ 0)
    (h : dilation (Real.exp (-(e.sign * d))) (pt z) ∈ e.near (-L)) :
    ‖z‖ < Real.exp (L - d) ∨ Real.exp (d - L) < ‖z‖ := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h' : low L (e.turn (pt (((Real.exp (-(e.sign * d)) : ℝ) : ℂ) * z))) := by
    have h0 := h
    change low (- -L) _ at h0
    rwa [neg_neg] at h0
  set r := Real.exp (-(e.sign * d)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hw : (r : ℂ) * z ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hr0.ne') hz
  have hn : ‖(r : ℂ) * z‖ = r * ‖z‖ := by rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
  have hlog : Real.log (r * ‖z‖) = -(e.sign * d) + Real.log ‖z‖ := by
    rw [Real.log_mul hr0.ne' hz'.ne', hr, Real.log_exp]
  cases e with
  | bottom =>
    left
    have h2 : low L (pt ((r : ℂ) * z)) := h'
    rcases h2 with h2 | ⟨-, h2⟩
    · exact absurd (OnePoint.coe_injective h2) hw
    · change Real.log ‖(r : ℂ) * z‖ < L at h2
      rw [hn, hlog] at h2
      simp only [End.sign] at h2
      exact (Real.log_lt_iff_lt_exp hz').1 (by linarith)
  | top =>
    right
    have h2 : low L (exchange (pt ((r : ℂ) * z))) := h'
    rw [Lib.N17_2Raw.exchange_pt hw] at h2
    rcases h2 with h2 | ⟨-, h2⟩
    · have h3 := OnePoint.coe_injective h2
      exact absurd h3 (mul_ne_zero (ofReal_ne_zero.2 (by norm_num)) (inv_ne_zero hw))
    · change Real.log ‖((-1 : ℝ) : ℂ) * ((r : ℂ) * z)⁻¹‖ < L at h2
      rw [norm_mul, norm_real, norm_inv, hn, norm_neg, norm_one, one_mul, Real.log_inv, hlog] at h2
      simp only [End.sign] at h2
      exact (Real.lt_log_iff_exp_lt hz').1 (by linarith)

/-- **A completion differs from its record only near the two ends.** -/
theorem record_near {A : Scheme} {p : Profile} {L D : ℝ} (hA : ∀ e, (A e).valid p e L) (C : Copy A)
    (out : Bool) (hL : 0 ≤ L) {x : Curve} (hx : x ∈ C.mTest L D out false) :
    (C.middle L D out x).trace ⊆ x.trace ∧
      ∀ z ∈ x.finiteTrace, z ≠ 0 → z ∉ (C.middle L D out x).finiteTrace →
        ‖z‖ < Real.exp (L - D) ∨ Real.exp (D - L) < ‖z‖ := by
  have I0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨⟨hc, hs, -⟩, hfit⟩ := hx
  have hrun : ContinuousOn x.run I := Lib.N1_2.continuousOn_run x
  have hcl : MapsTo x.run I (closure half) := fun t ht => hc.2.2 ⟨t, ht, rfl⟩
  -- one end, for the path `F` which reads `x` outwards from that end
  have one : ∀ (e : End) (F : ℝ → Sph), ContinuousOn F I → MapsTo F I (closure half) →
      e.outward x = Lib.N11_3Fin.seg F 0 1 →
      ∃ σ ∈ I, x.cutTo e ((C.label out e).gate e (C.height L D out e)) = Lib.N11_3Fin.seg F 0 σ ∧
        ∀ t ∈ Icc (0:ℝ) σ, ∀ z : ℂ, z ≠ 0 → F t = pt z →
          ‖z‖ < Real.exp (L - D) ∨ Real.exp (D - L) < ‖z‖ := by
    intro e F hF hFh hout
    have v := (hA e).1 (if out then C.j e else C.i e)
    set B := C.label out e with hBdef
    set d := C.height L D out e with hd
    have hdD : D ≤ d := by
      rw [hd]
      unfold Copy.height
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL)
    set g := dilation (Real.exp (-(e.sign * d))) with hg
    set g' := dilation (Real.exp (e.sign * d)) with hg'
    have hgc : Continuous g := Lib.N17_2Rev.continuous_dilation (Real.exp_pos _)
    have h1 : ∀ q, g' (g q) = q := fun q =>
      dilation_cancel (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]) q
    have h2 : ∀ q, g (g' q) = q := fun q =>
      dilation_cancel (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]) q
    set x' := x.map g with hx'
    have hc' : halfChord x' := Lib.N6_5.halfChord_map_dilation hc (Real.exp_pos _)
    have hs' : x'.Simple := Lib.N6_5.simple_map_dilation hs (Real.exp_pos _)
    have huses : B.uses e false x' := hfit e
    have hout' : e.outward x' = (e.outward x).map g := by
      cases e
      · rfl
      · show (x.map g).rev = x.rev.map g
        exact Lib.N77_3Fin.Sup.map_rev hgc.continuousOn
    have hpass : B.B.passes ((Lib.N11_3Fin.seg F 0 1).map g) := by
      rw [← hout, ← hout']
      exact huses.1
    obtain ⟨σ, hσ, hcut, htr⟩ := cut_core hF hFh hgc h1 h2 v.1 hpass
    have hm0 : (B.B.toV ((Lib.N11_3Fin.seg F 0 1).map g)).trace ⊆ e.near (-L) := by
      rw [← hout, ← hout']
      exact (v.2.2.2.2.2.1 x' hc' hs' huses).1
    have hm : g '' (F '' Icc 0 σ) ⊆ e.near (-L) := htr.symm.trans_subset hm0
    refine ⟨σ, hσ, ?_, fun t ht z hz hFt => ?_⟩
    · unfold Curve.cutTo
      show ((e.outward x).rev.after ((e.outward x).rev.through (g' '' B.B.v))).rev = _
      rw [hout]
      exact hcut
    · have h3 : g (F t) ∈ e.near (-L) := hm ⟨F t, ⟨t, ht, rfl⟩, rfl⟩
      rw [hFt] at h3
      rcases near_norm e hz h3 with h | h
      · exact Or.inl (h.trans_le (Real.exp_le_exp.2 (by linarith)))
      · exact Or.inr (lt_of_le_of_lt (Real.exp_le_exp.2 (by linarith)) h)
  set Fr : ℝ → Sph := fun t => x.run (1 + (0 - 1) * t) with hFr
  have hmid : ∀ t ∈ I, 1 + (0 - 1) * t ∈ I := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hFrc : ContinuousOn Fr I :=
    hrun.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hmid
  have hFrh : MapsTo Fr I (closure half) := fun t ht => hcl (hmid t ht)
  obtain ⟨σ, hσ, hb, hbn⟩ := one .bottom x.run hrun hcl (show x = _ from Lib.N11_3Fin.seg_run x)
  obtain ⟨τ, hτ, ht, htn⟩ := one .top Fr hFrc hFrh
    (show x.rev = _ from (Lib.N11_3Fin.seg_all Fr).symm)
  set τ2 := 1 + (0 - 1) * τ with hτ2
  have hτ2I : τ2 ∈ I := hmid τ hτ
  have hfirst : ∀ s ∈ I, x.firstTime {x.run s} = s := by
    intro s hsI
    have h1 : {t ∈ I | x.run t ∈ ({x.run s} : Set Sph)} = {s} := by
      ext t
      constructor
      · rintro ⟨ht, he⟩
        exact hs ht hsI he
      · rintro rfl
        exact ⟨hsI, rfl⟩
    unfold Curve.firstTime
    rw [h1, csInf_pair]
    exact min_eq_right hsI.2
  have hy : C.middle L D out x = Lib.N11_3Fin.seg x.run σ τ2 := by
    have e1 : (x.cutTo .bottom (C.mCut L D out .bottom)).finish = x.run σ := by
      change (x.cutTo .bottom ((C.label out .bottom).gate .bottom (C.height L D out .bottom))).finish = _
      rw [hb, (Lib.N11_3Fin.seg_ends hrun I0 hσ).2]
    have e2 : (x.cutTo .top (C.mCut L D out .top)).finish = x.run τ2 := by
      change (x.cutTo .top ((C.label out .top).gate .top (C.height L D out .top))).finish = _
      rw [ht, (Lib.N11_3Fin.seg_ends hFrc I0 hτ).2]
    show x.between (x.cutTo .bottom (C.mCut L D out .bottom)).finish
      (x.cutTo .top (C.mCut L D out .top)).finish = _
    rw [e1, e2]
    unfold Curve.between
    rw [hfirst σ hσ, hfirst τ2 hτ2I]
    rfl
  have hytr : (C.middle L D out x).trace = x.run '' uIcc σ τ2 := by
    rw [hy, Lib.N11_3Fin.seg_trace hrun hσ hτ2I]
  refine ⟨?_, fun z hz hz0 hzy => ?_⟩
  · rw [hytr]
    exact image_mono (uIcc_subset_Icc hσ hτ2I)
  obtain ⟨t, ht', he⟩ := hz
  rcases le_or_gt t σ with h | h
  · exact hbn t ⟨ht'.1, h⟩ z hz0 he
  rcases le_or_gt τ2 t with h' | h'
  · have h3 : 1 - t ∈ Icc (0:ℝ) τ := ⟨by linarith [ht'.2], by rw [hτ2] at h'; linarith⟩
    refine htn (1 - t) h3 z hz0 ?_
    show x.run (1 + (0 - 1) * (1 - t)) = pt z
    rw [show (1 : ℝ) + (0 - 1) * (1 - t) = t by ring]
    exact he
  · refine absurd ?_ hzy
    show pt z ∈ (C.middle L D out x).trace
    rw [hytr]
    exact ⟨t, mem_uIcc_of_le h.le h'.le, he⟩

/-! #### Comparability with a constant -/

def Cmp (K a b : ℝ) : Prop := 1 ≤ K ∧ 0 < a ∧ 0 < b ∧ a ≤ K * b ∧ b ≤ K * a

theorem Cmp.one : Cmp 1 1 1 := ⟨le_rfl, one_pos, one_pos, by simp, by simp⟩

theorem Cmp.mul {K K' a a' b b' : ℝ} (h : Cmp K a b) (h' : Cmp K' a' b') : Cmp (K * K') (a * a') (b * b') := by
  obtain ⟨k, pa, pb, u, v⟩ := h
  obtain ⟨k', pa', pb', u', v'⟩ := h'
  refine ⟨one_le_mul_of_one_le_of_one_le k k', mul_pos pa pa', mul_pos pb pb', ?_, ?_⟩
  · rw [mul_mul_mul_comm]
    exact mul_le_mul u u' pa'.le (mul_nonneg (zero_le_one.trans k) pb.le)
  · rw [mul_mul_mul_comm]
    exact mul_le_mul v v' pb'.le (mul_nonneg (zero_le_one.trans k) pa.le)

theorem Cmp.prod {ι : Type*} (s : Finset ι) {K a b : ι → ℝ} (h : ∀ i ∈ s, Cmp (K i) (a i) (b i)) :
    Cmp (∏ i ∈ s, K i) (∏ i ∈ s, a i) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Cmp.one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Cmp.rpow {K a b : ℝ} (h : Cmp K a b) (e : ℝ) : Cmp (K ^ |e|) (a ^ e) (b ^ e) := by
  obtain ⟨k, pa, pb, u, v⟩ := h
  have k0 : 0 < K := zero_lt_one.trans_le k
  have main : ∀ a b : ℝ, 0 < a → 0 < b → a ≤ K * b → b ≤ K * a → a ^ e ≤ K ^ |e| * b ^ e := by
    intro a b pa pb u v
    rcases le_or_gt 0 e with he | he
    · rw [abs_of_nonneg he, ← Real.mul_rpow k0.le pb.le]
      exact Real.rpow_le_rpow pa.le u he
    · have h1 : b / K ≤ a := by rwa [div_le_iff₀' k0]
      refine (Real.rpow_le_rpow_of_nonpos (div_pos pb k0) h1 he.le).trans_eq ?_
      rw [abs_of_neg he, Real.div_rpow pb.le k0.le, Real.rpow_neg k0.le, div_eq_inv_mul]
  exact ⟨Real.one_le_rpow k (abs_nonneg _), Real.rpow_pos_of_pos pa _, Real.rpow_pos_of_pos pb _,
    main a b pa pb u v, main b a pb pa v u⟩

end IGBlueprint.Root11_4Dens

end
end

namespace IGBlueprint.Root11_4Compare
open IGBlueprint IGBlueprint.Lib.N11_4

def Admissible (p : Profile) (L : ℝ) (A : Scheme) : Prop :=
  (∀ e, (A e).valid p e L) ∧ ∀ e, Modelled (A e) p e L

def CompareStmt : Prop :=
  N11_1W → N11_3W →
  ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none →
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible p L A →
      ∃ (M D₀ : ℝ), 0 < M ∧ 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) →
          C.compare p k L D M

/-! ### Pieces -/

theorem protected_longer (h1 : N11_1W) (h3 : N11_3W) (k : ℝ) (hk : ordinary k) (p : Profile)
    (hp : p.valid) (hw : p.one = none) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible p L A →
      ∃ M D₀ : ℝ, 0 < M ∧ 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
          ∀ S : Set Curve, MeasurableSet S →
            p.reference k (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) ≤
              ENNReal.ofReal M * p.reference k (C.mTest L D out true ∩ C.middle L D out ⁻¹' S) := by
  sorry

theorem density_record (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible p L A →
      ∃ M D₀ : ℝ, 0 < M ∧ 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
          ∃ g : Curve → ℝ≥0∞, Measurable g ∧ (∀ X, g X ≠ 0 ∧ g X ≠ ⊤) ∧
            ∀ᵐ x ∂p.reference k, x ∈ C.mTest L D out false →
              ENNReal.ofReal (p.density k x) ≤ ENNReal.ofReal M * g (C.middle L D out x) ∧
              g (C.middle L D out x) ≤ ENNReal.ofReal M * ENNReal.ofReal (p.density k x) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL A hA
  classical
  have hreq : ∀ s, p.required s := fun s => Or.inl hw
  have hpos : ∀ s (i : (p.wall s).Idx), 0 < (p.wall s).pos i := fun s i => (hp.1 s).2 i
  set X : ∀ s : Side, (p.wall s).Idx → ℝ := fun s i => s.sign * (p.wall s).pos i with hX
  set h : ∀ s : Side, (p.wall s).Idx → ℝ := fun s i =>
    hExponent k ((p.wall s).diff i) - hExponent k ((p.wall s).protectedDiff i) with hh
  set ee : ∀ s : Side, (p.wall s).Idx → (p.wall s).Idx → ℝ := fun s i j =>
    ((p.wall s).diff i * (p.wall s).diff j - (p.wall s).protectedDiff i * (p.wall s).protectedDiff j)
      / (2*k) with hee
  set K : Side → ℝ := fun s => (∏ i, (8 : ℝ) ^ |h s i|) *
    ∏ i, ∏ j, if i < j then ((1 - (p.wall s).pos i / (p.wall s).pos j)⁻¹) ^ |ee s i j| else 1 with hK
  have habs : ∀ s i, |X s i| = (p.wall s).pos i := by
    intro s i
    have h1 : |s.sign| = 1 := by cases s <;> simp [Side.sign]
    rw [hX]; simp only
    rw [abs_mul, h1, one_mul, abs_of_pos (hpos s i)]
  have hray : ∀ s i, X s i ∈ s.ray := by
    intro s i
    show 0 < s.sign * (s.sign * (p.wall s).pos i)
    have h1 : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
    rw [← mul_assoc, h1, one_mul]
    exact hpos s i
  have hq : ∀ s (i j : (p.wall s).Idx), i < j →
      0 < 1 - (p.wall s).pos i / (p.wall s).pos j ∧ 1 - (p.wall s).pos i / (p.wall s).pos j ≤ 1 := by
    intro s i j hij
    have h1 : (p.wall s).pos i < (p.wall s).pos j := (hp.1 s).1 hij
    have h2 : (p.wall s).pos i / (p.wall s).pos j < 1 := (div_lt_one (hpos s j)).2 h1
    have h3 : 0 ≤ (p.wall s).pos i / (p.wall s).pos j := (div_pos (hpos s i) (hpos s j)).le
    exact ⟨by linarith, by linarith⟩
  have hK1 : ∀ s, 1 ≤ K s := by
    intro s
    have P : ∀ (f : (p.wall s).Idx → ℝ), (∀ i, 1 ≤ f i) → 1 ≤ ∏ i, f i := fun f hf =>
      Finset.prod_induction f (fun t => 1 ≤ t) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
        fun i _ => hf i
    refine one_le_mul_of_one_le_of_one_le
      (P _ fun i => Real.one_le_rpow (by norm_num) (abs_nonneg _)) (P _ fun i => P _ fun j => ?_)
    split_ifs with hij
    · exact Real.one_le_rpow ((one_le_inv₀ (hq s i j hij).1).2 (hq s i j hij).2) (abs_nonneg _)
    · exact le_rfl
  refine ⟨K .left * K .right, 40*L+1,
    mul_pos (zero_lt_one.trans_le (hK1 _)) (zero_lt_one.trans_le (hK1 _)), by linarith, ?_⟩
  intro C _ D hD hcl out
  -- the distance from a mark to the record, and the side factors read on the record
  set δ : ∀ s : Side, (p.wall s).Idx → Curve → ℝ := fun s i y =>
    Metric.infDist (X s i : ℂ) (insert 0 y.finiteTrace) with hδ
  set r : ∀ s : Side, (p.wall s).Idx → Curve → ℝ := fun s i y =>
    if 0 < δ s i y then (p.wall s).pos i / δ s i y else 1 with hr
  set Qy : Side → Curve → ℝ := fun s y => ∏ i, r s i y ^ h s i with hQ
  have hr0 : ∀ s i y, 0 < r s i y := by
    intro s i y
    simp only [hr]
    split_ifs with h0
    · exact div_pos (hpos s i) h0
    · exact one_pos
  have hQ0 : ∀ s y, 0 < Qy s y := fun s y =>
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hr0 s i y) _
  have hδm : ∀ s i, Measurable (δ s i) := by
    intro s i
    refine measurable_of_Iio fun a => ?_
    have e : δ s i ⁻¹' Iio a = if dist (X s i : ℂ) 0 < a then univ else
        {y : Curve | ¬ Disjoint y.trace (pt '' Metric.ball (X s i : ℂ) a)} := by
      ext y
      have h1 : y ∈ δ s i ⁻¹' Iio a ↔ ∃ z ∈ insert (0:ℂ) y.finiteTrace, dist (X s i : ℂ) z < a :=
        Metric.infDist_lt_iff (insert_nonempty _ _)
      rw [h1]
      split_ifs with h0
      · exact iff_of_true ⟨0, mem_insert _ _, h0⟩ (mem_univ _)
      · constructor
        · rintro ⟨z, hz, hzd⟩
          rcases mem_insert_iff.1 hz with rfl | hz
          · exact absurd hzd h0
          exact not_disjoint_iff.2 ⟨pt z, hz, z, Metric.mem_ball'.2 hzd, rfl⟩
        · intro hnd
          obtain ⟨q, hq1, z, hz, rfl⟩ := not_disjoint_iff.1 hnd
          exact ⟨z, mem_insert_of_mem _ hq1, Metric.mem_ball'.1 hz⟩
    rw [e]
    split_ifs
    · exact MeasurableSet.univ
    · exact Lib.N10_7.measurableSet_trace_meets (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball)
  have hrm : ∀ s i, Measurable (r s i) := fun s i =>
    Measurable.ite (measurableSet_lt measurable_const (hδm s i))
      (measurable_const.div (hδm s i)) measurable_const
  have hQm : ∀ s, Measurable (Qy s) := fun s =>
    Finset.measurable_prod _ fun i _ => (hrm s i).pow_const (h s i)
  refine ⟨fun y => ENNReal.ofReal (Qy .left y * Qy .right y),
    ENNReal.measurable_ofReal.comp ((hQm .left).mul (hQm .right)),
    fun y => ⟨(ENNReal.ofReal_pos.2 (mul_pos (hQ0 _ _) (hQ0 _ _))).ne', ENNReal.ofReal_ne_top⟩,
    Filter.Eventually.of_forall fun x hx => ?_⟩
  obtain ⟨hytr, hnear⟩ := Root11_4Dens.record_near hA.1 C out (zero_le_one.trans hL) hx
  obtain ⟨⟨hc, hs, hopen⟩, -⟩ := hx
  set y := C.middle L D out x with hydef
  have hftsub : insert (0:ℂ) y.finiteTrace ⊆ x.finiteTrace :=
    insert_subset ⟨0, ⟨le_rfl, zero_le_one⟩, hc.1⟩ fun z hz => hytr hz
  -- the two distances are comparable
  have hδδ : ∀ s i, Metric.infDist (X s i : ℂ) x.finiteTrace ≤ δ s i y ∧
      δ s i y ≤ 2 * Metric.infDist (X s i : ℂ) x.finiteTrace := by
    intro s i
    refine ⟨Metric.infDist_le_infDist_of_subset hftsub (insert_nonempty _ _), ?_⟩
    have h1 : δ s i y / 2 ≤ Metric.infDist (X s i : ℂ) x.finiteTrace := by
      refine (Metric.le_infDist ⟨0, hftsub (mem_insert _ _)⟩).2 fun z hz => ?_
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
      have hnX : ‖(X s i : ℂ)‖ = (p.wall s).pos i := by
        rw [Complex.norm_real, Real.norm_eq_abs, habs]
      have hδP : δ s i y ≤ (p.wall s).pos i := by
        refine (Metric.infDist_le_dist_of_mem (mem_insert _ _)).trans_eq ?_
        rw [dist_zero_right, hnX]
      by_cases hzy : z ∈ insert (0:ℂ) y.finiteTrace
      · have h2 : δ s i y ≤ dist (X s i : ℂ) z := Metric.infDist_le_dist_of_mem hzy
        have h3 : 0 ≤ dist (X s i : ℂ) z := dist_nonneg
        linarith
      have hz0 : z ≠ 0 := fun h0 => hzy (h0 ▸ mem_insert _ _)
      have hlog := abs_lt.1 (hcl.2 s i)
      have hP := hpos s i
      have h39 : (2 : ℝ) ≤ Real.exp (39 * L) := by
        have := Real.add_one_le_exp (39 * L)
        linarith
      rcases hnear z hz hz0 (fun h0 => hzy (mem_insert_of_mem _ h0)) with h2 | h2
      · have h3 : Real.exp (L - D) * 2 ≤ (p.wall s).pos i := by
          calc Real.exp (L - D) * 2 ≤ Real.exp (L - D) * Real.exp (39 * L) := by gcongr
            _ = Real.exp (40 * L - D) := by rw [← Real.exp_add]; ring_nf
            _ ≤ Real.exp (Real.log ((p.wall s).pos i)) := Real.exp_le_exp.2 (by linarith [hlog.1])
            _ = (p.wall s).pos i := Real.exp_log hP
        have h4 : ‖(X s i : ℂ)‖ - ‖z‖ ≤ dist (X s i : ℂ) z := by
          rw [dist_eq_norm]; exact norm_sub_norm_le _ _
        rw [hnX] at h4
        linarith
      · have h3 : (p.wall s).pos i * 2 ≤ Real.exp (D - L) := by
          calc (p.wall s).pos i * 2 ≤ Real.exp (D - 40 * L) * Real.exp (39 * L) := by
                refine mul_le_mul ?_ h39 zero_le_two (Real.exp_pos _).le
                calc (p.wall s).pos i = Real.exp (Real.log ((p.wall s).pos i)) := (Real.exp_log hP).symm
                  _ ≤ _ := Real.exp_le_exp.2 hlog.2.le
            _ = Real.exp (D - L) := by rw [← Real.exp_add]; ring_nf
        have h4 : ‖z‖ - ‖(X s i : ℂ)‖ ≤ dist (X s i : ℂ) z := by
          rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le _ _
        rw [hnX] at h4
        linarith
    linarith
  -- one side
  have side : ∀ s, Root11_4Dens.Cmp (K s) (p.factor k s x) (Qy s y) := by
    intro s
    have hf : p.factor k s x = (∏ i, sideD x (X s i) ^ h s i) *
        ∏ i, ∏ j, if i < j then (1 - sideRatio x (X s i) (X s j)) ^ ee s i j else 1 := by
      unfold Profile.factor
      exact ite_eq_left (hreq s)
    have h1 : Root11_4Dens.Cmp (∏ i, (8 : ℝ) ^ |h s i|) (∏ i, sideD x (X s i) ^ h s i) (Qy s y) := by
      refine Root11_4Dens.Cmp.prod _ fun i _ => Root11_4Dens.Cmp.rpow ?_ _
      obtain ⟨hd0, -, hlo, hhi⟩ := Root11_4Dens.sideD_dist hs hc hopen (hray s i)
      rw [habs] at hlo hhi
      obtain ⟨hle, hge⟩ := hδδ s i
      have hP := hpos s i
      set δx := Metric.infDist (X s i : ℂ) x.finiteTrace with hδx
      set σ := sideD x (X s i) with hσ
      have hδy : 0 < δ s i y := hd0.trans_le hle
      have hσ0 : 0 < σ := by
        by_contra h0
        have h2 : 4 * δx * σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 h0)
        linarith
      have hry : r s i y = (p.wall s).pos i / δ s i y := by
        simp only [hr]
        exact ite_eq_left hδy
      refine ⟨by norm_num, hσ0, hr0 s i y, ?_, ?_⟩
      · rw [hry, ← mul_div_assoc, le_div_iff₀ hδy]
        calc σ * δ s i y ≤ σ * (2 * δx) := by gcongr
          _ = 2 * (δx * σ) := by ring
          _ ≤ 8 * (p.wall s).pos i := by linarith
      · rw [hry, div_le_iff₀ hδy]
        calc (p.wall s).pos i ≤ 4 * δx * σ := hlo
          _ ≤ 4 * δ s i y * σ := by gcongr
          _ ≤ 8 * σ * δ s i y := by nlinarith [mul_pos hδy hσ0]
    have h2 : Root11_4Dens.Cmp
        (∏ i, ∏ j, if i < j then ((1 - (p.wall s).pos i / (p.wall s).pos j)⁻¹) ^ |ee s i j| else 1)
        (∏ i, ∏ j, if i < j then (1 - sideRatio x (X s i) (X s j)) ^ ee s i j else 1)
        (∏ i : (p.wall s).Idx, ∏ j : (p.wall s).Idx, (1 : ℝ)) := by
      refine Root11_4Dens.Cmp.prod _ fun i _ => Root11_4Dens.Cmp.prod _ fun j _ => ?_
      by_cases hij : i < j
      · rw [ite_eq_left hij, ite_eq_left hij]
        have hfree : Disjoint x.realTrace s.ray ∧ Disjoint x.trace s.physicalRay := by
          have h3 : Disjoint x.realTrace s.ray := by
            refine disjoint_left.2 fun t ht htr => ?_
            have h4 : pt (t : ℂ) ∈ x.trace := ht
            obtain ⟨τ, hτ, he⟩ := h4
            have ht0 : t ≠ 0 := by
              intro h0
              have : 0 < s.sign * t := htr
              rw [h0, mul_zero] at this
              exact lt_irrefl _ this
            rcases hτ.1.eq_or_lt with h5 | h5
            · rw [← h5] at he
              have : pt (0 : ℂ) = pt (t : ℂ) := hc.1.symm.trans he
              exact ht0 (Complex.ofReal_eq_zero.1 (OnePoint.coe_injective this).symm)
            rcases hτ.2.eq_or_lt with h6 | h6
            · rw [h6] at he
              have : pole = pt (t : ℂ) := hc.2.1.symm.trans he
              exact OnePoint.coe_ne_infty _ this.symm
            obtain ⟨w, hw1, hwe⟩ := hopen ⟨τ, ⟨h5, h6⟩, rfl⟩
            have : w = (t : ℂ) := OnePoint.coe_injective (hwe.trans he)
            have hw2 : 0 < w.im := hw1
            rw [this, Complex.ofReal_im] at hw2
            exact lt_irrefl _ hw2
          refine ⟨h3, disjoint_left.2 fun q hq1 hq2 => ?_⟩
          obtain ⟨t, ht, rfl⟩ := hq2
          exact disjoint_left.1 h3 (show t ∈ x.realTrace from hq1) ht
        have hlt : |X s i| < |X s j| := by
          rw [habs, habs]; exact (hp.1 s).1 hij
        have h3 := Lib.N9_4.sideRatio_le_div hs hc hfree.1 hfree.2 (hray s i) (hray s j) hlt
        rw [habs, habs] at h3
        have h4 : 0 ≤ sideRatio x (X s i) (X s j) := by unfold sideRatio; exact abs_nonneg _
        obtain ⟨hq0, hq1⟩ := hq s i j hij
        set q := (p.wall s).pos i / (p.wall s).pos j with hqq
        set ρ := sideRatio x (X s i) (X s j) with hρ
        have h5 : 1 ≤ (1 - q)⁻¹ := (one_le_inv₀ hq0).2 hq1
        have h6 : Root11_4Dens.Cmp (1 - q)⁻¹ (1 - ρ) 1 := by
          refine ⟨h5, by linarith, one_pos, by linarith, ?_⟩
          rw [inv_mul_eq_div, le_div_iff₀ hq0]
          linarith
        have h7 := h6.rpow (ee s i j)
        rwa [Real.one_rpow] at h7
      · rw [ite_eq_right hij, ite_eq_right hij]
        exact Root11_4Dens.Cmp.one
    have h3 := h1.mul h2
    simp only [Finset.prod_const_one, mul_one] at h3
    rw [hf]
    exact h3
  obtain ⟨hM, hfp, hQp, hu, hl⟩ := (side .left).mul (side .right)
  have hM0 : 0 ≤ K .left * K .right := zero_le_one.trans hM
  constructor
  · rw [← ENNReal.ofReal_mul hM0]
    exact ENNReal.ofReal_le_ofReal hu
  · rw [← ENNReal.ofReal_mul hM0]
    exact ENNReal.ofReal_le_ofReal hl


theorem redraw_record (h1 : N11_1W) (h3 : N11_3W) (k : ℝ) (hk : ordinary k) (p : Profile)
    (hp : p.valid) (hw : p.one = none) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible p L A →
      ∃ D₀ : ℝ, 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
          ∀ w ∈ C.wTest p L D, ∀ S : Set Curve, MeasurableSet S →
            p.reference k (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) = 0 →
            p.redraw k (shields w) (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) = 0 := by
  sorry

/-! ### The derivation -/

section
variable {A : Scheme} {p : Profile} {k L D : ℝ}

theorem longer_sub (hA : ∀ e, (A e).valid p e L) (C : Copy A) (out : Bool) :
    C.mTest L D out true ⊆ C.mTest L D out false := by
  intro x hx
  refine ⟨hx.1, fun e => ?_⟩
  have v := (hA e).1 (if out then C.j e else C.i e)
  exact (v.2.2.2.2.2.2 rfl).2.2.2 _ (hx.2 e)

/-- The record, read measurably. -/
def read (C : Copy A) (L D : ℝ) (out : Bool) : Curve → Curve :=
  Lib.N14_1.centralRecordRead (C.mCut L D out)

theorem read_meas (hA : ∀ e, (A e).valid p e L) (C : Copy A) (out : Bool) :
    Measurable (read C L D out) := by
  refine Lib.N14_1.measurable_centralRecordRead _ fun e => ?_
  have v := (hA e).1 (if out then C.j e else C.i e)
  exact gate_closed v.1 e _

theorem read_eq (C : Copy A) (out : Bool) {x : Curve} (hx : x ∈ C.mTest L D out false) :
    C.middle L D out x = read C L D out x := by
  have hs : x.Simple := hx.1.2.1
  unfold read Lib.N14_1.centralRecordRead
  rw [Lib.N14_1.cutToRead_eq .bottom _ hs, Lib.N14_1.cutToRead_eq .top _ hs]
  rfl

theorem inter_read (C : Copy A) (out : Bool) {E : Set Curve} (hE : E ⊆ C.mTest L D out false)
    (S : Set Curve) : E ∩ C.middle L D out ⁻¹' S = E ∩ read C L D out ⁻¹' S := by
  ext x
  refine and_congr_right fun hx => ?_
  simp only [mem_preimage, read_eq C out (hE hx)]

theorem Q_apply {E : Set Curve} (hE : MeasurableSet E) :
    p.Q k E = (p.weighted k univ)⁻¹ * ∫⁻ x in E, ENNReal.ofReal (p.density k x) ∂p.reference k := by
  unfold Profile.Q normalize
  rw [Measure.smul_apply, smul_eq_mul]
  congr 1
  exact withDensity_apply _ hE

instance Q_finite : IsFiniteMeasure (p.Q k) := by
  refine ⟨lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩
  unfold Profile.Q normalize
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_le_one _

/-- One position `out`: the two clauses from the three facts. -/
theorem one_out (hA : ∀ e, (A e).valid p e L) (C : Copy A) (out : Bool) (hZ : p.weighted k univ ≠ ⊤)
    {M1 M2 : ℝ} (h1 : 0 < M1) (h2 : 0 < M2)
    (longer : ∀ S : Set Curve, MeasurableSet S →
      p.reference k (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) ≤
        ENNReal.ofReal M1 * p.reference k (C.mTest L D out true ∩ C.middle L D out ⁻¹' S))
    {g : Curve → ℝ≥0∞} (hg : Measurable g) (g0 : ∀ X, g X ≠ 0 ∧ g X ≠ ⊤)
    (dens : ∀ᵐ x ∂p.reference k, x ∈ C.mTest L D out false →
      ENNReal.ofReal (p.density k x) ≤ ENNReal.ofReal M2 * g (C.middle L D out x) ∧
      g (C.middle L D out x) ≤ ENNReal.ofReal M2 * ENNReal.ofReal (p.density k x))
    {M : ℝ} (hM : M2 * M1 * M2 ≤ M) (M0 : 0 < M) :
    let broad := C.mTest L D out false
    let recd := C.middle L D out
    let μ := (p.Q k).restrict broad
    Conditional μ recd id (fun _ ν => 1/M ≤ ν.real (C.mTest L D out true)) ∧
    ∀ w ∈ C.wTest p L D,
      (∀ S : Set Curve, MeasurableSet S →
        p.reference k (broad ∩ recd ⁻¹' S) = 0 → p.redraw k (shields w) (broad ∩ recd ⁻¹' S) = 0) →
      ((p.redraw k (shields w)).restrict broad).map recd ≪ μ.map recd := by
  intro B recd μ
  set B' := C.mTest L D out true with hB'
  set R := read C L D out with hR
  set ref := p.reference k with href
  set T : Curve → ℝ≥0∞ := fun x => ENNReal.ofReal (p.density k x) with hT
  have Bm : MeasurableSet B := measurableSet_mTest hA C out false
  have B'm : MeasurableSet B' := measurableSet_mTest hA C out true
  have Rm : Measurable R := read_meas hA C out
  have sub : B' ⊆ B := longer_sub hA C out
  have eqB : EqOn recd R B := fun x hx => read_eq C out hx
  have aeB : ∀ ν : Measure Curve, recd =ᵐ[ν.restrict B] R := fun ν =>
    (ae_restrict_mem Bm).mono fun x hx => eqB hx
  -- the density on a set of the record
  have up : ∀ E : Set Curve, MeasurableSet E → E ⊆ B → ∀ S : Set Curve, MeasurableSet S →
      ∫⁻ x in E ∩ R ⁻¹' S, T x ∂ref ≤ ENNReal.ofReal M2 * ∫⁻ x in E ∩ R ⁻¹' S, g (R x) ∂ref ∧
      ∫⁻ x in E ∩ R ⁻¹' S, g (R x) ∂ref ≤ ENNReal.ofReal M2 * ∫⁻ x in E ∩ R ⁻¹' S, T x ∂ref := by
    intro E Em hE S Sm
    have ae : ∀ᵐ x ∂ref.restrict (E ∩ R ⁻¹' S),
        T x ≤ ENNReal.ofReal M2 * g (R x) ∧ g (R x) ≤ ENNReal.ofReal M2 * T x := by
      filter_upwards [ae_restrict_mem (Em.inter (Rm Sm)), ae_restrict_of_ae dens] with x hx h
      have := h (hE hx.1)
      rwa [show C.middle L D out x = R x from eqB (hE hx.1)] at this
    constructor
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono_ae (ae.mono fun _ h => h.1)
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono_ae (ae.mono fun _ h => h.2)
  have pull : ∀ E : Set Curve, ∀ S : Set Curve, MeasurableSet S →
      ∫⁻ x in E ∩ R ⁻¹' S, g (R x) ∂ref = ∫⁻ y in S, g y ∂(ref.restrict E).map R := by
    intro E S Sm
    rw [setLIntegral_map Sm hg Rm, Measure.restrict_restrict (Rm Sm), inter_comm]
  have maps : (ref.restrict B).map R ≤ ENNReal.ofReal M1 • (ref.restrict B').map R := by
    refine Measure.le_iff.2 fun S Sm => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply Rm Sm, Measure.map_apply Rm Sm,
      Measure.restrict_apply (Rm Sm), Measure.restrict_apply (Rm Sm), inter_comm, inter_comm (R ⁻¹' S),
      ← inter_read C out subset_rfl, ← inter_read C out sub]
    exact longer S Sm
  have cmp : ∀ S : Set Curve, MeasurableSet S →
      ∫⁻ x in B ∩ R ⁻¹' S, T x ∂ref ≤
        ENNReal.ofReal M * ∫⁻ x in B' ∩ R ⁻¹' S, T x ∂ref := by
    intro S Sm
    have step : ∫⁻ x in B ∩ R ⁻¹' S, g (R x) ∂ref ≤
        ENNReal.ofReal M1 * ∫⁻ x in B' ∩ R ⁻¹' S, g (R x) ∂ref := by
      rw [pull B S Sm, pull B' S Sm]
      refine (lintegral_mono' (Measure.restrict_mono subset_rfl maps) le_rfl).trans_eq ?_
      rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    calc ∫⁻ x in B ∩ R ⁻¹' S, T x ∂ref
        ≤ ENNReal.ofReal M2 * ∫⁻ x in B ∩ R ⁻¹' S, g (R x) ∂ref := (up B Bm subset_rfl S Sm).1
      _ ≤ ENNReal.ofReal M2 * (ENNReal.ofReal M1 *
          (ENNReal.ofReal M2 * ∫⁻ x in B' ∩ R ⁻¹' S, T x ∂ref)) := by
        gcongr
        exact step.trans (by gcongr; exact (up B' B'm sub S Sm).2)
      _ = ENNReal.ofReal (M2 * M1 * M2) * ∫⁻ x in B' ∩ R ⁻¹' S, T x ∂ref := by
        rw [ENNReal.ofReal_mul (mul_nonneg h2.le h1.le), ENNReal.ofReal_mul h2.le]
        ring
      _ ≤ _ := by gcongr
  have μapp : ∀ E : Set Curve, MeasurableSet E →
      μ E = (p.weighted k univ)⁻¹ * ∫⁻ x in B ∩ E, T x ∂ref := by
    intro E Em
    show (p.Q k).restrict B E = _
    rw [Measure.restrict_apply Em, Q_apply (Em.inter Bm), inter_comm]
  have maeq : recd =ᵐ[μ] R := aeB _
  constructor
  · set κ := condDistrib (id : Curve → Curve) R μ with hκ
    have Rae : AEMeasurable R μ := Rm.aemeasurable
    have joint : ∀ X Y : Set Curve, MeasurableSet X → MeasurableSet Y →
        μ (R ⁻¹' X ∩ Y) = ∫⁻ a in X, κ a Y ∂μ.map R := by
      intro X Y Xm Ym
      have h := compProd_map_condDistrib (μ := μ) (X := R) (Y := (id : Curve → Curve)) Rm.aemeasurable aemeasurable_id
      have h' := congrArg (fun ν : Measure (Curve × Curve) => ν (X ×ˢ Y)) h
      rw [Measure.compProd_apply_prod Xm Ym, Measure.map_apply (Rm.prodMk measurable_id) (Xm.prod Ym)] at h'
      rw [← hκ] at h'
      exact h'.symm
    refine ⟨κ, ⟨Rae.congr maeq.symm, aemeasurable_id, ?_, ?_, fun X Y Xm Ym => ?_⟩, ?_⟩
    · rw [Measure.map_congr maeq]
      exact κ.measurable.aemeasurable
    · exact Eventually.of_forall fun a => inferInstance
    · have e1 : {ω | recd ω ∈ X ∧ id ω ∈ Y} =ᵐ[μ] (R ⁻¹' X ∩ Y : Set Curve) := by
        filter_upwards [maeq] with ω h
        show (recd ω ∈ X ∧ ω ∈ Y) = (R ω ∈ X ∧ ω ∈ Y)
        rw [h]
      have e2 : (recd ⁻¹' X : Set Curve) =ᵐ[μ] (R ⁻¹' X : Set Curve) := by
        filter_upwards [maeq] with ω h
        show (recd ω ∈ X) = (R ω ∈ X)
        rw [h]
      rw [measure_congr e1, joint X Y Xm Ym, setLIntegral_map Xm (κ.measurable_coe Ym) Rm,
        setLIntegral_congr e2]
      exact lintegral_congr_ae (ae_restrict_of_ae (maeq.mono fun ω h => by
        show κ (R ω) Y = κ (recd ω) Y
        rw [h]))
    · rw [Measure.map_congr maeq]
      have low : (fun _ => (1 : ℝ≥0∞)) ≤ᵐ[μ.map R] fun a => ENNReal.ofReal M * κ a B' := by
        refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun S Sm _ => ?_
        rw [setLIntegral_one, Measure.map_apply Rm Sm,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← joint S B' Sm B'm,
          μapp _ (Rm Sm), μapp _ ((Rm Sm).inter B'm),
          show B ∩ (R ⁻¹' S ∩ B') = B' ∩ R ⁻¹' S by
            rw [inter_comm (R ⁻¹' S), ← inter_assoc, inter_eq_right.2 sub],
          mul_left_comm]
        gcongr
        exact cmp S Sm
      filter_upwards [low] with a ha
      have fin : κ a B' ≠ ⊤ := measure_ne_top _ _
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) ha
      rw [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal M0.le] at h
      rw [div_le_iff₀ M0, mul_comm]
      exact h
  · intro w _ red
    rw [Measure.map_congr (aeB _), Measure.map_congr maeq]
    refine Measure.AbsolutelyContinuous.mk fun S Sm h => ?_
    rw [Measure.map_apply Rm Sm, μapp _ (Rm Sm), mul_eq_zero] at h
    have c0 : (p.weighted k univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hZ
    have z : ∫⁻ x in B ∩ R ⁻¹' S, g (R x) ∂ref = 0 := by
      refine le_antisymm ((up B Bm subset_rfl S Sm).2.trans ?_) zero_le
      rw [h.resolve_left c0, mul_zero]
    have null : ref (B ∩ R ⁻¹' S) = 0 := by
      replace z := (setLIntegral_eq_zero_iff (Bm.inter (Rm Sm)) (hg.comp Rm)).1 z
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 z)
      exact fun imp => (g0 (R x)).1 (imp hx)
    rw [Measure.map_apply Rm Sm, Measure.restrict_apply (Rm Sm), inter_comm,
      ← inter_read C out subset_rfl]
    refine red S Sm ?_
    rwa [inter_read C out subset_rfl]

end

theorem compare_stmt : CompareStmt := by
  intro h1 h3 k hk p hp hw
  filter_upwards [protected_longer h1 h3 k hk p hp hw, density_record k hk p hp hw,
    redraw_record h1 h3 k hk p hp hw] with L hl hd hr
  intro A hA
  obtain ⟨M1, D1, m1, d1, f1⟩ := hl A hA
  obtain ⟨M2, D2, m2, d2, f2⟩ := hd A hA
  obtain ⟨D3, d3, f3⟩ := hr A hA
  have M0 : 0 < M2 * M1 * M2 := mul_pos (mul_pos m2 m1) m2
  refine ⟨M2 * M1 * M2, max D1 (max D2 D3), M0, d1.trans_le (le_max_left _ _),
    fun C hC D hD hc out => ?_⟩
  have e1 : D1 ≤ D := (le_max_left _ _).trans hD
  have e2 : D2 ≤ D := ((le_max_left _ _).trans (le_max_right _ _)).trans hD
  have e3 : D3 ≤ D := ((le_max_right _ _).trans (le_max_right _ _)).trans hD
  obtain ⟨g, hg, g0, dens⟩ := f2 C hC D e2 hc out
  have hZ : p.weighted k univ ≠ ⊤ := (Lib.N13_4Fin.weight_fin hk hp hw).ne
  have main := one_out hA.1 C out hZ m1 m2 (f1 C hC D e1 hc out) hg g0 dens le_rfl M0
  exact ⟨main.1, fun w hwT => main.2 w hwT (f3 C hC D e3 hc out w hwT)⟩

end IGBlueprint.Root11_4Compare

#print axioms IGBlueprint.Root11_4Compare.compare_stmt

#print axioms IGBlueprint.Root11_4Compare.density_record
