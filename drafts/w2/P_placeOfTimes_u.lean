import IGBlueprint.Lib.N77_1FinHeld
import IGBlueprint.Lib.N40_4FinPrt
import IGBlueprint.Lib.N77_0Dil
import IGBlueprint.Lib.N29_2D
import IGBlueprint.Lib.N29_7Branches
import IGBlueprint.RayFamilies
import IGBlueprint.Lib.N29_7FinScale
import IGBlueprint.Lib.N29_5Crosses
import IGBlueprint.Lib.N29_5PinOrder
import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N29_2AngleNormalize
import IGBlueprint.Lib.N15_1Cover
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N27_5BankRay

/-! Seeds next to their own lines at the good times (78.1). The words of 78.1 carry their own copies of
the definitions of `S77OrderedData` (identical text), so they cannot be imported together with the lemmas on lines used
here: the definitions are copied word for word from the root. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! ### Two lenses of one pair of lines with a common point, seed at height one

`mem_openTrace_between` to `chart_eq`, `liftMap_diff` among them, are copied word for word from
`LensHeight.lean` (where they are private), and `same_chart` follows its `unique_height_one`; the cell
hypothesis there is replaced by `same_ends`, proved from the gap cell of `N40_4FinPrt`. -/

namespace IGBlueprint.LensSame

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N29_7Fin

private lemma mem_openTrace_between {A : Curve} {x y z : Sph} (h : A.precedes x y)
    (hz : z ∈ (A.between x y).trace) (hx : z ≠ x) (hy : z ≠ y) :
    z ∈ (A.between x y).openTrace := by
  obtain ⟨u, hu, rfl⟩ := hz
  have h0 : (A.between x y).run 0 = x := by
    have h1 : (A.between x y).start = A.run (A.firstTime {x}) := Lib.N1_1J.part_start _ _ _
    exact h1.trans (N17_2Step.firstTime_spec h.1).2
  have h1 : (A.between x y).run 1 = y := by
    have h2 : (A.between x y).finish = A.run (A.firstTime {y}) := Lib.N1_1J.part_finish _ _ _
    exact h2.trans (N17_2Step.firstTime_spec h.2.1).2
  refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, rfl⟩
  · rintro rfl
    exact hx h0
  · rintro rfl
    exact hy h1

private lemma chart_image_half {l : Lens} (hl : l.valid) : l.chart '' half = l.room := by
  obtain ⟨hunif, hmaps, -, -, -⟩ := hl
  apply Subset.antisymm hmaps.image_subset
  rintro q ⟨w, hw, rfl⟩
  obtain ⟨z, hz, h⟩ := hunif.2.2.1.surjOn (show pt w ∈ onSphere l.dom from mem_image_of_mem _ hw)
  refine ⟨z, hz, ?_⟩
  obtain ⟨w', hw', h'⟩ := hmaps hz
  have h2 : unpack (l.chart z) = w := OnePoint.coe_injective h
  rw [← h', unpack_packed] at h2
  rw [← h', h2]

private lemma pt_zero_closure_half : pt 0 ∈ closure half := by
  simpa [realPt] using N9_8.realPt_mem_closure_half 0

private lemma pole_closure_half : pole ∈ closure half := by
  have h1 : Tendsto (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have : (fun n : ℕ => ‖(((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I‖) = fun n : ℕ => (n : ℝ) + 1 := by
      funext n
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [this]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ => pt ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I)) atTop (𝓝 pole) := by
    refine OnePoint.tendsto_coe_infty.comp ?_
    rwa [coclosedCompact_eq_cocompact]
  refine mem_closure_of_tendsto h2 (Eventually.of_forall fun n => mem_image_of_mem _ ?_)
  show 0 < ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I).im
  simp
  positivity

private lemma pt_zero_not_half : pt 0 ∉ half := by
  rintro ⟨z, hz, h⟩
  have h1 : z = 0 := OnePoint.coe_injective h
  have h2 : 0 < z.im := hz
  rw [h1] at h2
  simp at h2

private lemma pole_not_half : pole ∉ half := OnePoint.infty_notMem_image_coe

private lemma liftMap_diff {l : Lens} (hl : l.valid) :
    DifferentiableOn ℂ l.liftMap H ∧ InjOn l.liftMap H ∧ MapsTo l.liftMap H (points l.dom) ∧
      SurjOn l.liftMap H (points l.dom) := by
  obtain ⟨⟨-, -, hb, -, hdf⟩, -, -, -, -⟩ := hl
  have hm : ∀ z ∈ H, pt z ∈ half := fun z hz => mem_image_of_mem _ hz
  refine ⟨fun z hz => ?_, ?_, ?_, ?_⟩
  · exact (hdf z (hm z hz) (OnePoint.coe_ne_infty _)).differentiableWithinAt
  · intro z hz w hw h
    have : (pt ∘ unpack ∘ l.chart) (pt z) = (pt ∘ unpack ∘ l.chart) (pt w) := congrArg pt h
    exact OnePoint.coe_injective (hb.injOn (hm z hz) (hm w hw) this)
  · intro z hz
    obtain ⟨u, hu, e⟩ := hb.mapsTo (hm z hz)
    exact (OnePoint.coe_injective e : u = l.liftMap z) ▸ hu
  · intro w hw
    obtain ⟨q, ⟨z, hz, rfl⟩, e⟩ := hb.surjOn (show pt w ∈ onSphere l.dom from mem_image_of_mem _ hw)
    exact ⟨z, hz, OnePoint.coe_injective e⟩

private lemma chart_eq {l j : Lens} (hl : l.valid) (hj : j.valid)
    (hdom : points l.dom = points j.dom) (h0 : l.entry = j.entry) (h1 : l.exit = j.exit)
    (hR : bank l.chart .right = bank j.chart .right)
    (hL : bank l.chart .left = bank j.chart .left)
    {wl wj : ℂ} (hwl : wl ∈ H) (hwj : wj ∈ H) (hnl : ‖wl‖ = 1) (hnj : ‖wj‖ = 1)
    (hw : l.liftMap wl = j.liftMap wj) : EqOn l.chart j.chart (closure half) := by
  have hroom : l.room = j.room := by
    change packed '' points l.dom = packed '' points j.dom
    rw [hdom]
  have hlb := hl.2.2.2.1
  have hjb := hj.2.2.2.1
  have hlc := hl.2.2.1
  have hjc := hj.2.2.1
  set G : SphereMap := InverseOn j.chart (closure half) ∘ l.chart with hG
  have hGs : ∀ q ∈ closure half, G q ∈ closure half ∧ j.chart (G q) = l.chart q := by
    intro q hq
    have h : l.chart q ∈ j.chart '' closure half := by
      rw [hjb.image_eq, ← hroom]
      exact hlb.mapsTo hq
    exact Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ j.chart x = l.chart q) h
  have hGu : ∀ q ∈ closure half, ∀ t ∈ closure half, j.chart t = l.chart q → G q = t :=
    fun q hq t ht e => hjb.injOn (hGs q hq).1 ht ((hGs q hq).2.trans e.symm)
  have hGh : ∀ q ∈ half, G q ∈ half := by
    intro q hq
    have h : l.chart q ∈ j.chart '' half := by
      rw [chart_image_half hj, ← hroom, ← chart_image_half hl]
      exact mem_image_of_mem _ hq
    obtain ⟨t, ht, e⟩ := h
    rw [hGu q (subset_closure hq) t (subset_closure ht) e]
    exact ht
  have hGbij : BijOn G half half := by
    refine ⟨hGh, fun q hq t ht e => ?_, fun t ht => ?_⟩
    · have h : l.chart q = l.chart t := by
        rw [← (hGs q (subset_closure hq)).2, ← (hGs t (subset_closure ht)).2, e]
      exact hlb.injOn (subset_closure hq) (subset_closure ht) h
    · have h : j.chart t ∈ l.chart '' half := by
        rw [chart_image_half hl, hroom, ← chart_image_half hj]
        exact mem_image_of_mem _ ht
      obtain ⟨q, hq, e⟩ := h
      exact ⟨q, hq, hGu q (subset_closure hq) t (subset_closure ht) e.symm⟩
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hinv : ContinuousOn (InverseOn j.chart (closure half)) (j.chart '' closure half) := by
    have hu : ∀ y ∈ j.chart '' closure half,
        InverseOn j.chart (closure half) y ∈ closure half ∧
          j.chart (InverseOn j.chart (closure half) y) = y := fun y hy =>
      Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ j.chart x = y) hy
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨j.chart '' (t ∩ closure half),
      ((hK.inter_left ht).image_of_continuousOn (hjc.mono inter_subset_right)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy1, hy2⟩
      exact ⟨⟨_, ⟨hy1, (hu y hy2).1⟩, (hu y hy2).2⟩, hy2⟩
    · rintro ⟨⟨q, ⟨hqt, hq⟩, rfl⟩, hy2⟩
      refine ⟨?_, hy2⟩
      have e : InverseOn j.chart (closure half) (j.chart q) = q :=
        hjb.injOn (hu _ hy2).1 hq (hu _ hy2).2
      show InverseOn j.chart (closure half) (j.chart q) ∈ t
      rw [e]
      exact hqt
  have hGc : ContinuousOn G (closure half) := by
    refine hinv.comp hlc fun q hq => ?_
    rw [hjb.image_eq, ← hroom]
    exact hlb.mapsTo hq
  -- the map of the upper half plane
  set g : ℂ → ℂ := value ∘ G ∘ pt with hg
  have hm : ∀ z ∈ H, pt z ∈ half := fun z hz => mem_image_of_mem _ hz
  have hgH : ∀ z ∈ H, g z ∈ H ∧ G (pt z) = pt (g z) := by
    intro z hz
    obtain ⟨u, hu, e⟩ := hGh _ (hm z hz)
    have : g z = u := by
      change value (G (pt z)) = u
      rw [← e]
      rfl
    exact ⟨this ▸ hu, this ▸ e.symm⟩
  have hjg : ∀ z ∈ H, j.liftMap (g z) = l.liftMap z := by
    intro z hz
    change unpack (j.chart (pt (g z))) = unpack (l.chart (pt z))
    rw [← (hgH z hz).2, (hGs _ (subset_closure (hm z hz))).2]
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hgc : ContinuousOn g H := by
    intro z hz
    have h1 : ContinuousAt G (pt z) := by
      have ho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
      exact (hGc.mono subset_closure).continuousAt (ho.mem_nhds (hm z hz))
    have h2 : ContinuousAt (fun w => G (pt w)) z :=
      h1.comp (f := pt) OnePoint.continuous_coe.continuousAt
    have h3 : ContinuousAt value (G (pt z)) := by
      rw [(hgH z hz).2]
      refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
      exact continuousAt_id
    exact (h3.comp (f := fun w => G (pt w)) h2).continuousWithinAt
  obtain ⟨hld, -, hlm, -⟩ := liftMap_diff hl
  obtain ⟨hjd, hji, -, -⟩ := liftMap_diff hj
  have hgd : ∀ z ∈ H, DifferentiableAt ℂ g z := by
    intro z hz
    have hgz := (hgH z hz).1
    have hder : deriv j.liftMap (g z) ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn hHo hjd hji hgz
    have hjs : HasStrictDerivAt j.liftMap (deriv j.liftMap (g z)) (g z) :=
      (hjd.analyticAt (hHo.mem_nhds hgz)).hasStrictDerivAt
    set k := hjs.localInverse j.liftMap _ (g z) hder with hk
    have hka : ∀ᶠ w in 𝓝 (g z), k (j.liftMap w) = w :=
      (hjs.hasStrictFDerivAt_equiv hder).eventually_left_inverse
    have hkd : HasStrictDerivAt k (deriv j.liftMap (g z))⁻¹ (j.liftMap (g z)) :=
      hjs.to_localInverse hder
    have hev : g =ᶠ[𝓝 z] k ∘ l.liftMap := by
      have hc : ContinuousAt g z := hgc.continuousAt (hHo.mem_nhds hz)
      filter_upwards [hc.eventually hka, hHo.mem_nhds hz] with w hw hwH
      change g w = k (l.liftMap w)
      rw [← hjg w hwH, hw]
    have hlz : DifferentiableAt ℂ l.liftMap z := hld.differentiableAt (hHo.mem_nhds hz)
    have hkz : DifferentiableAt ℂ k (l.liftMap z) := hjg z hz ▸ hkd.hasDerivAt.differentiableAt
    exact (hkz.comp z hlz).congr_of_eventuallyEq hev
  -- the marked points
  have hG1pos : ∀ t : ℝ, 0 < t → ∃ s : ℝ, 0 < s ∧ G (realPt t) = realPt s := by
    intro t ht
    have h : l.chart (realPt t) ∈ bank j.chart .right := by
      rw [← hR]
      exact ⟨_, ⟨t, show 0 < 1 * t by simpa using ht, rfl⟩, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := h
    have hs' : 0 < 1 * s := hs
    exact ⟨s, by simpa using hs',
      hGu _ (N9_8.realPt_mem_closure_half t) _ (N9_8.realPt_mem_closure_half s) e⟩
  have hG1neg : ∀ t : ℝ, t < 0 → ∃ s : ℝ, s < 0 ∧ G (realPt t) = realPt s := by
    intro t ht
    have h : l.chart (realPt t) ∈ bank j.chart .left := by
      rw [← hL]
      exact ⟨_, ⟨t, show 0 < -1 * t by linarith, rfl⟩, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := h
    have hs' : 0 < -1 * s := hs
    exact ⟨s, by linarith,
      hGu _ (N9_8.realPt_mem_closure_half t) _ (N9_8.realPt_mem_closure_half s) e⟩
  have hGzero : G (pt 0) = pt 0 :=
    hGu _ pt_zero_closure_half _ pt_zero_closure_half h0.symm
  have hGpole : G pole = pole := hGu _ pole_closure_half _ pole_closure_half h1.symm
  obtain ⟨a, ha, hGa⟩ := hG1pos 1 one_pos
  -- compare with the dilation
  have hdil : Extended (dilation a) half half := by
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hc : Continuous (dilation a) := by
      have : dilation a = (Homeomorph.mulLeft₀ (a : ℂ) haC).onePointCongr := by
        funext q
        induction q using OnePoint.rec <;> rfl
      rw [this]
      exact (Homeomorph.mulLeft₀ (a : ℂ) haC).onePointCongr.continuous
    have hmap : ∀ {b : ℝ}, 0 < b → MapsTo (dilation b) half half := by
      rintro b hb _ ⟨z, hz, rfl⟩
      refine ⟨(b : ℂ) * z, ?_, rfl⟩
      show 0 < ((b : ℂ) * z).im
      rw [Complex.im_ofReal_mul]
      exact mul_pos hb hz
    have hho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
    have hconn : IsConnected half :=
      (show IsConnected H from
        ⟨⟨Complex.I, show 0 < Complex.I.im by simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩).image pt
        OnePoint.continuous_coe.continuousOn
    have hreg : IsRegion half := ⟨hho, hconn⟩
    have hbij : BijOn (dilation a) half half := by
      refine ⟨hmap ha, ?_, ?_⟩
      · rintro _ ⟨z, -, rfl⟩ _ ⟨w, -, rfl⟩ h
        have h' : (a : ℂ) * z = (a : ℂ) * w := OnePoint.coe_injective h
        rw [mul_left_cancel₀ haC h']
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨pt ((a⁻¹ : ℝ) * z), ?_, ?_⟩
        · exact hmap (inv_pos.2 ha) (mem_image_of_mem _ hz)
        · show pt ((a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z)) = pt z
          rw [Complex.ofReal_inv, mul_inv_cancel_left₀ haC]
    refine ⟨⟨hreg, hreg, hbij, hc.continuousOn, fun z _ _ => ?_⟩, hc.continuousOn⟩
    have : localCoord (dilation a) = fun w => (a : ℂ) * w := rfl
    rw [this]
    exact differentiableAt_id.const_mul _
  have hGext : Extended G half half := by
    have hho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
    have hreg : IsRegion half := hdil.1.1
    refine ⟨⟨hreg, hreg, hGbij, hGc.mono subset_closure, fun z hz _ => ?_⟩, hGc⟩
    have hzH : z ∈ H := by
      obtain ⟨u, hu, e⟩ := hz
      exact (OnePoint.coe_injective e : u = z) ▸ hu
    exact hgd z hzH
  have hdi : InjOn (dilation a) (closure half) := by
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    intro q _ t _ h
    induction q using OnePoint.rec <;> induction t using OnePoint.rec
    · rfl
    · exact absurd h.symm (OnePoint.coe_ne_infty _)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · have h' := OnePoint.coe_injective h
      rw [mul_left_cancel₀ haC h']
  have hGdil : EqOn G (dilation a) (closure half) := by
    have hdr : ∀ t : ℝ, dilation a (realPt t) = realPt (a * t) := by
      intro t
      show pt ((a : ℂ) * (t : ℂ)) = pt ((a * t : ℝ) : ℂ)
      push_cast
      rfl
    refine N6_6.eqOn_of_signs (σ := 1) (T := pt '' ((fun t : ℝ => (t : ℂ)) '' Iic 0)) (by norm_num)
      hGext hdil hdi (fun u hu hp => pole_not_half (hp ▸ hu)) ?_ ?_ ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨s, hs, e⟩ := hG1pos t (by simpa using ht)
      rw [e]
      rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
      have h' : (u : ℂ) = (s : ℂ) := OnePoint.coe_injective h
      have : u = s := by exact_mod_cast h'
      exact absurd (show u ≤ 0 from hu) (not_le.2 (this ▸ hs))
    · intro t ht
      obtain ⟨s, hs, e⟩ := hG1neg t (by simpa using ht)
      rw [e]
      exact ⟨_, ⟨s, hs.le, rfl⟩, rfl⟩
    · intro t ht
      rw [hdr]
      rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
      have h' : (u : ℂ) = ((a * t : ℝ) : ℂ) := OnePoint.coe_injective h
      have e : u = a * t := by exact_mod_cast h'
      have : 0 < a * t := mul_pos ha (by simpa using ht)
      exact absurd (show u ≤ 0 from hu) (not_le.2 (e ▸ this))
    · intro t ht
      rw [hdr]
      have : a * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)
      exact ⟨_, ⟨a * t, this, rfl⟩, rfl⟩
    · refine ⟨_, ⟨0, le_refl (0 : ℝ), rfl⟩, ?_⟩
      show pt ((0 : ℝ) : ℂ) = pt ((a : ℂ) * 0)
      simp
    · rw [hGa, hdr, mul_one]
  have ha1 : a = 1 := by
    have hz : g wl = wj := by
      apply hji (hgH wl hwl).1 hwj
      rw [hjg wl hwl, hw]
    have h : G (pt wl) = dilation a (pt wl) := hGdil (subset_closure (hm wl hwl))
    have h' : pt (g wl) = pt ((a : ℂ) * wl) := (hgH wl hwl).2.symm.trans h
    have h'' : wj = (a : ℂ) * wl := hz ▸ OnePoint.coe_injective h'
    have := congrArg (fun z : ℂ => ‖z‖) h''
    simp only [norm_mul, hnl, hnj, Complex.norm_real, mul_one] at this
    rw [Real.norm_of_nonneg ha.le] at this
    exact this.symm
  intro q hq
  have h := hGdil hq
  have e : dilation a q = q := by
    rw [ha1]
    induction q using OnePoint.rec
    · rfl
    · show pt (((1 : ℝ) : ℂ) * _) = pt _
      simp
  rw [← (hGs q hq).2, h, e]

section Ends

open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Cell
open InteractingSLE.WangWu (jordanIn jordanOut)

variable {a c : Passage}

/-- A common point of the two walls in the closed room of an incident lens is its entry or its exit. -/
private lemma wall_point (ha : ProperLine a.pos) (hC : ProperLine c.pos) (hac : Below a.pos c.pos)
    {l : Lens} (hl : l.incident a c) {p : Sph} (hp : p ∈ closure l.room)
    (hpa : p ∈ a.packedLine.trace) (hpc : p ∈ c.packedLine.trace) : p = l.entry ∨ p = l.exit := by
  obtain ⟨s₀, s₁, t₀, t₁, h, hen, hex, hroom⟩ := IGBlueprint.Lib.N40_4Fin.cell_of_incident ha hC hac hl
  have hcl : closure l.room = pt '' closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) := by
    rw [hroom, closure_pt_image (InteractingSLE.WangWu.isBounded_jordanIn (h.jordan ha hC))]
  obtain ⟨s, hs, rfl⟩ := packed_point ha hpa
  obtain ⟨t, ht, he⟩ := packed_point hC hpc
  have he : lineArc a.pos s = lineArc c.pos t := OnePoint.coe_injective he
  rw [hcl] at hp
  obtain ⟨w, hw, hwe⟩ := hp
  have hwe : w = lineArc a.pos s := OnePoint.coe_injective hwe
  rw [hwe] at hw
  have hsI := h.mem_times ha ha hC (Below.refl _) hac h.s0I h.s1I h.slt rfl rfl hs hw
  rw [hen, hex]
  rcases hsI.1.eq_or_lt with h1 | h1
  · exact Or.inl (by rw [← h1])
  rcases hsI.2.eq_or_lt with h2 | h2
  · exact Or.inr (by rw [h2])
  · exact absurd he (h.free s ⟨h1, h2⟩ t ht)

private lemma same_ends (ha : ProperLine a.pos) (hC : ProperLine c.pos) (hac : Below a.pos c.pos)
    {l j : Lens} (hl : l.incident a c) (hj : j.incident a c) (hdom : points l.dom = points j.dom) :
    l.entry = j.entry ∧ l.exit = j.exit ∧ bank l.chart .right = bank j.chart .right ∧
      bank l.chart .left = bank j.chart .left := by
  have hroom : l.room = j.room := by
    change packed '' points l.dom = packed '' points j.dom
    rw [hdom]
  have hkj : ∀ q ∈ closure half, j.chart q ∈ closure l.room := by
    intro q hq
    rw [hroom]
    exact hj.1.2.2.2.1.mapsTo hq
  have hne : l.entry ≠ l.exit := fun h => by
    have := hl.1.2.2.2.1.injOn pt_zero_closure_half pole_closure_half h
    exact OnePoint.coe_ne_infty _ this
  have hne' : j.entry ≠ j.exit := fun h => by
    have := hj.1.2.2.2.1.injOn pt_zero_closure_half pole_closure_half h
    exact OnePoint.coe_ne_infty _ this
  have hl' := hl
  have hj' := hj
  obtain ⟨-, -, hpa, -, hR, hL⟩ := hl'
  obtain ⟨-, -, qa, qc, qR, qL⟩ := hj'
  have hent : j.entry = l.entry ∨ j.entry = l.exit :=
    wall_point ha hC hac hl (hkj _ pt_zero_closure_half) qa.1 qc.1
  have hext : j.exit = l.entry ∨ j.exit = l.exit :=
    wall_point ha hC hac hl (hkj _ pole_closure_half) qa.2.1 qc.2.1
  have h01 : l.entry = j.entry ∧ l.exit = j.exit := by
    rcases hent with h1 | h1 <;> rcases hext with h2 | h2
    · exact absurd (h1.trans h2.symm) hne'
    · exact ⟨h1.symm, h2.symm⟩
    · rw [h1, h2] at qa
      have e : a.packedLine.firstTime {l.entry} = a.packedLine.firstTime {l.exit} :=
        le_antisymm hpa.2.2 qa.2.2
      have := congrArg a.packedLine.run e
      rw [(N17_2Step.firstTime_spec hpa.1).2, (N17_2Step.firstTime_spec hpa.2.1).2] at this
      exact absurd this hne
    · exact absurd (h1.trans h2.symm) hne'
  refine ⟨h01.1, h01.2, ?_, ?_⟩
  · rw [← hR, ← qR, h01.1, h01.2]
  · rw [← hL, ← qL, h01.1, h01.2]

end Ends

theorem same_chart {a c : Passage}
    (ha : IGBlueprint.Lib.N29_1.ProperLine a.pos) (hC : IGBlueprint.Lib.N29_1.ProperLine c.pos)
    (hac : IGBlueprint.Lib.N29_5Fin.Below a.pos c.pos)
    {l m : Lens} (hl : l.incident a c) (hm : m.incident a c) {L : ℂ}
    (hLl : L ∈ points l.dom) (hLm : L ∈ points m.dom)
    {u v : ℂ} (hu : u ∈ H) (hv : v ∈ H) (hu1 : u.im = 1) (hv1 : v.im = 1)
    (hlu : l.liftMap u = L) (hmv : m.liftMap v = L) :
    points l.dom = points m.dom ∧ EqOn l.chart m.chart (closure half) ∧
      EqOn l.liftMap m.liftMap (closure H) ∧ u = v := by
  have hdom : points l.dom = points m.dom := by
    obtain ⟨w1, -, h1⟩ := hl.2.1
    obtain ⟨w2, -, h2⟩ := hm.2.1
    rw [h1] at hLl
    rw [h2] at hLm
    rw [h1, h2, connectedComponentIn_eq hLl, connectedComponentIn_eq hLm]
  have hn : ∀ z ∈ H, 0 < ‖z‖ ∧ (((‖z‖⁻¹ : ℝ) : ℂ) * z) ∈ H ∧ ‖((‖z‖⁻¹ : ℝ) : ℂ) * z‖ = 1 ∧
      ((‖z‖ : ℝ) : ℂ) * (((‖z‖⁻¹ : ℝ) : ℂ) * z) = z := by
    intro z hz
    have hz' : 0 < z.im := hz
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz'; simp at hz'
    have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
    refine ⟨hr, ?_, ?_, ?_⟩
    · show 0 < (((‖z‖⁻¹ : ℝ) : ℂ) * z).im
      rw [Complex.im_ofReal_mul]; positivity
    · rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
    · rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
  obtain ⟨hr, hu', hun, hue⟩ := hn u hu
  obtain ⟨hs, hv', hvn, hve⟩ := hn v hv
  set r := ‖u‖ with hrd
  set s := ‖v‖ with hsd
  have hl' := incident_dil hr hl
  have hm' := incident_dil hs hm
  obtain ⟨e0, e1, eR, eL⟩ := same_ends ha hC hac hl' hm' hdom
  have hch : EqOn (dil l r).chart (dil m s).chart (closure half) := by
    refine chart_eq hl'.1 hm'.1 hdom e0 e1 eR eL hu' hv' hun hvn ?_
    rw [liftMap_dil, liftMap_dil, hue, hve, hlu, hmv]
  have hlift : ∀ z ∈ closure H, l.liftMap ((r : ℂ) * z) = m.liftMap ((s : ℂ) * z) := by
    intro z hz
    have h : pt z ∈ closure half :=
      image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
    have e := congrArg unpack (hch h)
    rw [← liftMap_dil, ← liftMap_dil]
    exact e
  have hsz : (s : ℂ) * (((r⁻¹ : ℝ) : ℂ) * u) = v := by
    refine (liftMap_diff hm.1).2.1 ?_ hv ?_
    · show 0 < ((s : ℂ) * (((r⁻¹ : ℝ) : ℂ) * u)).im
      have : 0 < (((r⁻¹ : ℝ) : ℂ) * u).im := hu'
      rw [Complex.im_ofReal_mul]; positivity
    · rw [← hlift _ (subset_closure hu'), hue, hlu, hmv]
  have hrs : r = s := by
    have h := congrArg Complex.im hsz
    rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul, hu1, hv1, mul_one] at h
    have h2 := congrArg (· * r) h
    simp only [one_mul] at h2
    rw [mul_assoc, inv_mul_cancel₀ hr.ne', mul_one] at h2
    exact h2.symm
  have hsurj : ∀ z : ℂ, z ∈ closure H → (((r⁻¹ : ℝ) : ℂ) * z) ∈ closure H ∧ (r : ℂ) * (((r⁻¹ : ℝ) : ℂ) * z) = z := by
    intro z hz
    refine ⟨mem_clH.2 ?_, ?_⟩
    · have := mem_clH.1 hz
      rw [Complex.im_ofReal_mul]; positivity
    · rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
  have hL : EqOn l.liftMap m.liftMap (closure H) := by
    intro z hz
    obtain ⟨hw, he⟩ := hsurj z hz
    have h := hlift _ hw
    rwa [← hrs, he] at h
  refine ⟨hdom, ?_, hL, ?_⟩
  · intro q hq
    have h1 : dilation r (dilation r⁻¹ q) = q := PocketExist.dilation_inv hr q
    have h2 := hch (PocketExist.mapsTo_dil_closure (inv_pos.2 hr) hq)
    change l.chart (dilation r (dilation r⁻¹ q)) = m.chart (dilation s (dilation r⁻¹ q)) at h2
    rwa [← hrs, h1] at h2
  · rw [← hsz, ← hrs, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]

end IGBlueprint.LensSame

namespace IGBlueprint.E3

/-- Seeds, spot radii, lens type, log branch and receiver arc, for the two colours. `false` is the colour of `x.1`. -/
abbrev Exp := (Bool → ℚ × ℚ) × (Bool → ℚ) × (Bool → Bool) × (Bool → ℤ) × (Bool → ℚ × ℚ)

namespace Exp

def seed (e : Exp) (j : Bool) : ℂ := ((e.1 j).1 : ℝ) + ((e.1 j).2 : ℝ) * Complex.I
def radius (e : Exp) (j : Bool) : ℝ := (e.2.1 j : ℝ)
/-- `true`: the lens between the first path and the second; `false`: between the second and the next copy of the first. -/
def side (e : Exp) (j : Bool) : Bool := e.2.2.1 j
def logSeed (e : Exp) (j : Bool) : ℂ := Complex.log (e.seed j) + (e.2.2.2.1 j : ℝ) * (fullTurn : ℝ) * Complex.I
def arc (e : Exp) (j : Bool) : Set ℝ := Ioo ((e.2.2.2.2 j).1 : ℝ) ((e.2.2.2.2 j).2 : ℝ)

end Exp

def pr (x : DirectedPair) (j : Bool) : Curve := if j then x.2 else x.1

def liftA (x : DirectedPair) : Passage := heldLift x.1
def liftB (x : DirectedPair) : Passage := relativeLift (liftA x) x.2

def lensProp (e : Exp) (x : DirectedPair) (j : Bool) (l : Lens) : Prop :=
  (if e.side j then l.incident (liftA x) (liftB x) else l.incident (liftB x) ((liftA x).translate 1)) ∧
    (∃ u ∈ H, u.im = 1 ∧ l.liftMap u = e.logSeed j) ∧ e.logSeed j ∈ points l.dom

def lensOf (e : Exp) (x : DirectedPair) (j : Bool) : Lens := Classical.epsilon (lensProp e x j)

/-- The seed in the chart of its lens. -/
def chartSeed (e : Exp) (x : DirectedPair) (j : Bool) : ℂ :=
  Classical.epsilon fun u => u ∈ H ∧ (lensOf e x j).liftMap u = e.logSeed j

/-- Positive real half line of the chart for the lines `(first, side true)` and `(second, side false)`. -/
def landsAt (e : Exp) (x : DirectedPair) (j : Bool) (γ : Ray) (y : ℝ) : Prop :=
  (if e.side j ≠ j then 0 < y else y < 0) ∧ Ray.lands hWin (chartSeed e x j) γ (realPt y)

/-- The auxiliary in the sphere, from its seed to the point where it meets its line. -/
def auxPath (e : Exp) (x : DirectedPair) (j : Bool) (γ : Ray) : Curve :=
  (Ray.limitPath hWin (chartSeed e x j) γ).map (atInfinity (lensOf e x j).project)

/-- Open rational time intervals on the two paths: at any times in them the point is visited once, and no piece before
such a time meets a piece from such a time on, of the same path or of the other one. -/
def goodTimes (x : DirectedPair) (I : Bool → ℚ × ℚ) : Prop :=
  (∀ j, (0 : ℝ) < (I j).1 ∧ ((I j).1 : ℝ) < (I j).2 ∧ ((I j).2 : ℝ) < 1) ∧
  ∀ a : Bool → ℝ, (∀ j, a j ∈ Ioo ((I j).1 : ℝ) (I j).2) → ∀ j : Bool,
    (pr x j).times ((pr x j).run (a j)) = {a j} ∧
    ∀ i : Bool, Disjoint ((pr x j).run '' Ico 0 (a j)) ((pr x i).run '' Icc (a i) 1)

/-- The index `e` sits at the good times `I`: two different lenses, two disjoint disks, and in each chart a route from the
seed to a good point of the own line, inside the disk. The receiver arcs of `e` are not used. -/
def place (e : Exp) (x : DirectedPair) (I : Bool → ℚ × ℚ) : Prop :=
  e.side false ≠ e.side true ∧
  Disjoint (points (win (Metric.ball (e.seed false) (e.radius false))))
    (points (win (Metric.ball (e.seed true) (e.radius true)))) ∧
  ∀ j : Bool, (∃ l, lensProp e x j l) ∧ (∃ u ∈ H, (lensOf e x j).liftMap u = e.logSeed j) ∧
    e.seed j ≠ 0 ∧ e.seed j ∈ points (win (Metric.ball (e.seed j) (e.radius j))) ∧
    ∃ y : ℝ, (if e.side j ≠ j then 0 < y else y < 0) ∧
      (∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2, pt ((lensOf e x j).project (y : ℂ)) = (pr x j).run a) ∧
      ∃ c : ℝ → ℂ, Continuous c ∧ c 0 = chartSeed e x j ∧ c 1 = (y : ℂ) ∧ (∀ t ∈ Ico (0 : ℝ) 1, c t ∈ H) ∧
        ∀ t ∈ unitInterval, (lensOf e x j).project (c t) ∈ Metric.ball (e.seed j) (e.radius j)

/-- One ray does what the route promises. -/
def rayGood (e : Exp) (x : DirectedPair) (I : Bool → ℚ × ℚ) (j : Bool) (γ : Ray) : Prop :=
  ∃ y : ℝ, landsAt e x j γ y ∧
    (∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2, pt ((lensOf e x j).project (y : ℂ)) = (pr x j).run a) ∧
    (auxPath e x j γ).finish = pt ((lensOf e x j).project (y : ℂ)) ∧
    (∃ σ ∈ Ioo (0:ℝ) 1, InjOn (auxPath e x j γ).run (Icc σ 1) ∧
      Disjoint ((auxPath e x j γ).run '' Ico 0 σ) ((auxPath e x j γ).run '' Icc σ 1)) ∧ (auxPath e x j γ).start = pt (e.seed j) ∧
    (auxPath e x j γ).openTrace ⊆ onSphere (win (Metric.ball (e.seed j) (e.radius j))) ∧
    Disjoint ((auxPath e x j γ).trace \ {(auxPath e x j γ).finish}) (x.1.trace ∪ x.2.trace)

/-- The chart seed sits next to its own line: its distance to the vertex is at least three heights, the real
points within one height of its foot lie on the own line at the good times, and the half disk of radius `5/2`
heights about the foot stays in the disk of the seed. -/
def placeNear (e : Exp) (x : DirectedPair) (I : Bool → ℚ × ℚ) : Prop :=
  e.side false ≠ e.side true ∧
  Disjoint (points (win (Metric.ball (e.seed false) (e.radius false))))
    (points (win (Metric.ball (e.seed true) (e.radius true)))) ∧
  ∀ j : Bool, (∃ l, lensProp e x j l) ∧ (∃ u ∈ H, (lensOf e x j).liftMap u = e.logSeed j) ∧
    e.seed j ≠ 0 ∧ e.seed j ∈ points (win (Metric.ball (e.seed j) (e.radius j))) ∧
    let u := chartSeed e x j
    3 * u.im < |u.re| ∧ (if e.side j ≠ j then 0 < u.re else u.re < 0) ∧
    (∀ y : ℝ, |y - u.re| < u.im → ∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2,
      pt ((lensOf e x j).project (y : ℂ)) = (pr x j).run a) ∧
    ∀ z : ℂ, ‖z - (u.re : ℂ)‖ ≤ 5 / 2 * u.im → 0 ≤ z.im →
      (lensOf e x j).project z ∈ Metric.ball (e.seed j) (e.radius j)

/-- The ray from `u` lands within one height of the foot of `u`, stays in the half disk of radius `5/2` heights
until then, and after some time it is simple and does not return. -/
def nearRay (u : ℂ) (γ : Ray) : Prop :=
  ∃ y : ℝ, |y - u.re| < u.im ∧ Ray.lands hWin u γ (realPt y) ∧
    let α := Ray.limitPath hWin u γ
    α.start = pt u ∧ α.finish = pt (y : ℂ) ∧
      α.openTrace ⊆ pt '' (H ∩ Metric.ball (u.re : ℂ) (5 / 2 * u.im)) ∧
      ∃ σ ∈ Ioo (0:ℝ) 1, InjOn α.run (Icc σ 1) ∧ Disjoint (α.run '' Ico 0 σ) (α.run '' Icc σ 1)
/-- H(u), word for word as in the words of 78.1. -/
def SingleTips (P : Measure DirectedPair) (u : ℝ) : Prop :=
  ∀ᵐ x ∂P, ∀ r : ℚ, singleTip x.1 (u + r) ∧ singleTip (invertedReverse x.1) (u + r)

variable (p : PairParameters) (P : Measure DirectedPair)

/-! ### The route from a seed to the lower wall of its lens -/

local notation "PL" => IGBlueprint.Lib.N29_1.ProperLine
local notation "Bel" => IGBlueprint.Lib.N29_5Fin.Below
local notation "upS" => IGBlueprint.Lib.N29_1.upSet
local notation "dnS" => IGBlueprint.Lib.N29_1.downSet
local notation "cexp" => Complex.exp

private def rat2 (s : ℚ × ℚ) : ℂ := ((s.1 : ℝ) : ℂ) + ((s.2 : ℝ) : ℂ) * Complex.I

private theorem rat2_dense : DenseRange rat2 := by
  have h1 : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have h2 := (Complex.equivRealProdCLM.symm.surjective.denseRange).comp h1
    Complex.equivRealProdCLM.symm.continuous
  have e : rat2 = Complex.equivRealProdCLM.symm ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ) := by
    funext s
    apply Complex.ext <;> simp [rat2]
  rw [e]; exact h2

private theorem route {a c : Passage} (ha : PL a.pos) (hC : PL c.pos) (hac : Bel a.pos c.pos)
    (hcd : Bel c.pos (deck 1 ∘ a.pos)) (t₀ : ℝ) (ht₀ : a.pos t₀ ∉ range c.pos) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (s : ℚ × ℚ) (q₀ : ℂ), cexp q₀ = rat2 s ∧ dist (cexp q₀) (cexp (a.pos t₀)) < δ ∧
      (∃ l : Lens, l.incident a c ∧ l.scaled ∧ q₀ ∈ points l.dom) ∧
      ∀ l : Lens, l.incident a c → q₀ ∈ points l.dom →
        (∃ u ∈ H, l.liftMap u = q₀) ∧ ∀ u ∈ H, l.liftMap u = q₀ →
          ∃ y : ℝ, 0 < y ∧
            (∃ t, l.project (y : ℂ) = cexp (a.pos t) ∧ dist (cexp (a.pos t)) (cexp (a.pos t₀)) < δ) ∧
            ∃ γ : ℝ → ℂ, Continuous γ ∧ γ 0 = u ∧ γ 1 = (y : ℂ) ∧ (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ H) ∧
              ∀ t ∈ unitInterval, dist (l.project (γ t)) (cexp (a.pos t₀)) < δ := by
  set p := a.pos t₀ with hp
  obtain ⟨hUa, hDa, hdisa, hcova, -⟩ := ha.sides
  obtain ⟨hUc, hDc, hdisc, hcovc, -⟩ := hC.sides
  have hpa : p ∈ range a.pos := ⟨t₀, rfl⟩
  have hpd : p ∈ dnS c.pos := by
    have h1 : p ∈ closure (dnS c.pos) := closure_mono hac.1 (ha.subset_closure_sides hpa).2
    have h2 : p ∈ upS c.pos ∪ dnS c.pos := by rw [hcovc]; exact ht₀
    rcases h2 with h2 | h2
    · exact absurd h1 (Set.disjoint_left.1 hC.disjoint_closure_down h2)
    · exact h2
  have hev : ∀ᶠ w in 𝓝 p, w ∈ dnS c.pos ∧ dist (cexp w) (cexp p) < δ :=
    Filter.Eventually.and (hDc.mem_nhds hpd) (Metric.tendsto_nhds.1 (Complex.continuous_exp.tendsto p) δ hδ)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hOne : (Metric.ball p ρ ∩ upS a.pos).Nonempty := by
    obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 (ha.subset_closure_sides hpa).1 ρ hρ
    exact ⟨w, by rwa [Metric.mem_ball, dist_comm], hw⟩
  obtain ⟨s, q₀, hq₀, hs⟩ := rat2_dense.exists_mem_open
    (Complex.isOpenMap_exp _ (Metric.isOpen_ball.inter hUa)) (hOne.image _)
  have hgap : q₀ ∈ a.gapRegion c := ⟨hq₀.2, (hball q₀ hq₀.1).1⟩
  refine ⟨s, q₀, hs, (hball q₀ hq₀.1).2, ?_, ?_⟩
  · obtain ⟨l, hl, hdom⟩ := IGBlueprint.Lib.N40_4Fin.exists_incident ha hC hac hcd hgap
    obtain ⟨κ, hκ, hsc⟩ := IGBlueprint.Lib.N29_7.exists_scale hl.1
    refine ⟨IGBlueprint.Lib.N29_7.rescaled l κ 0,
      IGBlueprint.Lib.N29_7.incident_rescaled hl hκ 0 (by simp), hsc 0, ?_⟩
    show q₀ ∈ points l.dom
    rw [hdom]; exact mem_connectedComponentIn hgap
  intro l hl hq
  obtain ⟨hu, hmaps, hcont, hbij, -⟩ := hl.1
  have hU : points l.dom = connectedComponentIn (a.gapRegion c) q₀ := by
    obtain ⟨z, -, hz⟩ := hl.2.1
    rw [hz] at hq ⊢
    exact connectedComponentIn_eq hq
  have hsurj : ∀ w ∈ points l.dom, ∃ v ∈ half, l.chart v = packed w := by
    intro w hw
    obtain ⟨v, hv, hvw⟩ := hu.2.2.1.surjOn (show pt w ∈ onSphere l.dom from ⟨w, hw, rfl⟩)
    obtain ⟨w', hw', e⟩ := hmaps hv
    have h1 : unpack (l.chart v) = w := OnePoint.coe_injective hvw
    rw [← e, IGBlueprint.Lib.N29_5.unpack_packed] at h1
    exact ⟨v, hv, by rw [← e, h1]⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨v, ⟨u, huH, rfl⟩, hv⟩ := hsurj q₀ hq
    refine ⟨u, huH, ?_⟩
    show unpack (l.chart (pt u)) = q₀
    rw [hv, IGBlueprint.Lib.N29_5.unpack_packed]
  intro u huH hlift
  have hu0 : l.chart (pt u) = packed q₀ := by
    obtain ⟨w, -, e⟩ := hmaps (show pt u ∈ half from ⟨u, huH, rfl⟩)
    have h1 : unpack (l.chart (pt u)) = q₀ := hlift
    rw [← e, IGBlueprint.Lib.N29_5.unpack_packed] at h1
    rw [← e, h1]
  -- the segment from the seed to the chosen point of the wall, up to its first contact
  set g : ℝ → ℂ := fun τ => q₀ + (τ : ℂ) * (p - q₀) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hg0 : g 0 = q₀ := by simp [hg]
  have hg1 : g 1 = p := by simp [hg]
  have hgb : ∀ τ ∈ Icc (0 : ℝ) 1, g τ ∈ Metric.ball p ρ := by
    intro τ hτ
    have h1 : g τ - p = ((1 - τ : ℝ) : ℂ) * (q₀ - p) := by simp only [hg]; push_cast; ring
    have h2 : ‖q₀ - p‖ < ρ := by
      have := hq₀.1
      rwa [Metric.mem_ball, dist_eq_norm] at this
    rw [Metric.mem_ball, dist_eq_norm, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hτ.2])]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hτ.1])) h2
  have hrc : IsClosed (range a.pos) := by
    have e : range a.pos = (upS a.pos ∪ dnS a.pos)ᶜ := by rw [hcova, compl_compl]
    rw [e]; exact (hUa.union hDa).isClosed_compl
  set T : Set ℝ := Icc 0 1 ∩ g ⁻¹' range a.pos with hT
  have hTc : IsClosed T := isClosed_Icc.inter (hrc.preimage hgc)
  have hTne : T.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, show g 1 ∈ range a.pos by rw [hg1]; exact hpa⟩
  have hTb : BddBelow T := ⟨0, fun τ h => h.1.1⟩
  set τs := sInf T with hτs
  have hmem : τs ∈ T := hTc.csInf_mem hTne hTb
  have hq₀a : q₀ ∉ range a.pos := by
    have h1 : q₀ ∈ (range a.pos)ᶜ := by rw [← hcova]; exact Or.inl hq₀.2
    exact h1
  have hτ0 : 0 < τs := by
    refine lt_of_le_of_ne hmem.1.1 fun h => hq₀a ?_
    have h1 : g τs ∈ range a.pos := hmem.2
    rwa [← h, hg0] at h1
  have hτ1 : τs ≤ 1 := hmem.1.2
  have hIco : ∀ τ ∈ Ico 0 τs, τ ∈ Icc (0 : ℝ) 1 := fun τ h => ⟨h.1, h.2.le.trans hτ1⟩
  have hoff : g '' Ico 0 τs ⊆ (range a.pos)ᶜ := by
    rintro _ ⟨τ, hτ, rfl⟩ h
    exact absurd (csInf_le hTb ⟨hIco τ hτ, h⟩) (not_le.2 hτ.2)
  have hpre : IsPreconnected (g '' Ico 0 τs) := isPreconnected_Ico.image _ hgc.continuousOn
  have h0m : q₀ ∈ g '' Ico 0 τs := ⟨0, ⟨le_rfl, hτ0⟩, hg0⟩
  have hup : g '' Ico 0 τs ⊆ upS a.pos :=
    hpre.subset_left_of_subset_union hUa hDa hdisa (by rw [hcova]; exact hoff) ⟨q₀, h0m, hq₀.2⟩
  have hsubU : g '' Ico 0 τs ⊆ points l.dom := by
    rw [hU]
    refine hpre.subset_connectedComponentIn h0m fun w hw => ⟨hup hw, ?_⟩
    obtain ⟨τ, hτ, rfl⟩ := hw
    exact (hball _ (hgb τ (hIco τ hτ))).1
  set p' := g τs with hp'
  have hp'a : p' ∈ range a.pos := hmem.2
  have hp'b := hgb τs hmem.1
  have hp'c : p' ∉ range c.pos := by
    intro h
    have h1 : p' ∈ (range c.pos)ᶜ := by rw [← hcovc]; exact Or.inr (hball _ hp'b).1
    exact h1 h
  have hpk : Continuous packed := by
    have h1 : Continuous IGBlueprint.Lib.N29_5Fin.pk := by
      have := IGBlueprint.Lib.N29_5.continuous_squeeze
      unfold IGBlueprint.Lib.N29_5Fin.pk
      fun_prop
    exact OnePoint.continuous_coe.comp h1
  have hpinj : Function.Injective packed := fun x y h => by
    rw [← IGBlueprint.Lib.N29_5.unpack_packed x, h, IGBlueprint.Lib.N29_5.unpack_packed]
  have hclo : ∀ τ ∈ Icc (0 : ℝ) τs, packed (g τ) ∈ closure l.room := by
    intro τ hτ
    have h1 : MapsTo (fun τ => packed (g τ)) (Ico 0 τs) l.room := fun σ hσ =>
      ⟨g σ, hsubU ⟨σ, hσ, rfl⟩, rfl⟩
    exact h1.closure (hpk.comp hgc) (by rw [closure_Ico hτ0.ne]; exact hτ)
  have : CompactSpace (closure half) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hec : Continuous (hbij.equiv l.chart) := hcont.mapsToRestrict hbij.mapsTo
  set E := hec.homeoOfEquivCompactToT2 with hE
  set σ : Icc (0 : ℝ) τs → closure half := fun τ => E.symm ⟨packed (g τ), hclo τ τ.2⟩ with hσ
  have hσc : Continuous σ := by
    refine E.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    exact hpk.comp (hgc.comp continuous_subtype_val)
  have hσs : ∀ τ, l.chart (σ τ).1 = packed (g τ.1) := fun τ =>
    congrArg Subtype.val (E.apply_symm_apply ⟨packed (g τ), hclo τ τ.2⟩)
  have hin : ∀ τ : Icc (0 : ℝ) τs, τ.1 < τs → (σ τ).1 ∈ half := by
    intro τ hτ
    obtain ⟨v, hv, hvw⟩ := hsurj (g τ) (hsubU ⟨τ, ⟨τ.2.1, hτ⟩, rfl⟩)
    have h1 : (σ τ).1 = v := hbij.injOn (σ τ).2 (subset_closure hv) (by rw [hσs, hvw])
    rw [h1]; exact hv
  obtain ⟨s₀, s₁, t₀', t₁, hcell, hen, hex, -⟩ := IGBlueprint.Lib.N40_4Fin.cell_of_incident ha hC hac hl
  have ht0I : t₀' ∈ Icc (0 : ℝ) 1 := ⟨hcell.t0, hcell.tlt.le.trans hcell.t1⟩
  have ht1I : t₁ ∈ Icc (0 : ℝ) 1 := ⟨hcell.t0.trans hcell.tlt.le, hcell.t1⟩
  have hnot : packed p' ∉ pt '' (IGBlueprint.Lib.N29_5Fin.lineArc c.pos '' Icc 0 1) := by
    rintro ⟨w, ⟨r, hr, rfl⟩, h⟩
    have h' : IGBlueprint.Lib.N29_5Fin.lineArc c.pos r = IGBlueprint.Lib.N29_5Fin.pk p' :=
      OnePoint.coe_injective h
    have hd := IGBlueprint.Lib.N29_5Fin.pk_mem p'
    rw [← h'] at hd
    rcases IGBlueprint.Lib.N29_5Fin.Icc_cases hr with rfl | rfl | hr'
    · rw [IGBlueprint.Lib.N29_5Fin.lineArc_zero] at hd
      simp [IGBlueprint.Lib.N29_5Fin.Diam] at hd
    · rw [IGBlueprint.Lib.N29_5Fin.lineArc_one] at hd
      simp [IGBlueprint.Lib.N29_5Fin.Diam] at hd
    · rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid hr'] at h
      exact hp'c ⟨_, hpinj (show packed _ = packed p' from h)⟩
  set τe : Icc (0 : ℝ) τs := ⟨τs, hτ0.le, le_rfl⟩ with hτe
  set v := (σ τe).1 with hv
  have hcv : l.chart v = packed p' := hσs τe
  have hvpole : v ≠ pole := by
    intro h
    refine hnot ⟨_, ⟨t₁, ht1I, rfl⟩, ?_⟩
    rw [← hcv, h, ← hcell.closing]
    exact hex.symm
  have hv0 : v ≠ pt 0 := by
    intro h
    refine hnot ⟨_, ⟨t₀', ht0I, rfl⟩, ?_⟩
    rw [← hcv, h, ← hcell.opening]
    exact hen.symm
  have hvhalf : v ∉ half := by
    intro h
    obtain ⟨w, hw, e⟩ := hmaps h
    rw [hcv] at e
    rw [hpinj e] at hw
    rw [hU] at hw
    have h1 : p' ∈ a.gapRegion c := connectedComponentIn_subset _ _ hw
    have h2 : p' ∈ (range a.pos)ᶜ := by rw [← hcova]; exact Or.inl h1.1
    exact h2 hp'a
  have hpt : ∀ z : Sph, z ≠ pole → pt (value z) = z := by
    intro z hz
    induction z using OnePoint.rec with
    | infty => exact absurd rfl hz
    | coe w => rfl
  set y₀ := value v with hy₀
  have hy₀v : pt y₀ = v := hpt v hvpole
  have hy₀c : y₀ ∈ closure H := by
    have h1 := OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image (X := ℂ) H
    rw [h1]
    show pt y₀ ∈ closure half
    rw [hy₀v]; exact (σ τe).2
  have hy₀im : y₀.im = 0 := by
    have h1 : closure H ⊆ {z : ℂ | 0 ≤ z.im} :=
      closure_minimal (fun z (hz : 0 < z.im) => hz.le) (isClosed_le continuous_const Complex.continuous_im)
    refine le_antisymm (not_lt.1 fun h => hvhalf ?_) (h1 hy₀c)
    exact ⟨y₀, h, hy₀v⟩
  set y := y₀.re with hy
  have hyy : (y : ℂ) = y₀ := Complex.ext (by simp [hy]) (by simp [hy₀im])
  have hypos : 0 < y := by
    rcases lt_trichotomy y 0 with h | h | h
    · exfalso
      have h1 : l.chart v ∈ bank l.chart Side.left := by
        refine ⟨v, ⟨y, ?_, ?_⟩, rfl⟩
        · show 0 < Side.sign Side.left * y
          simp only [Side.sign]; linarith
        · show pt (y : ℂ) = v
          rw [hyy, hy₀v]
      rw [← hl.2.2.2.2.2, hen, hex, hcell.opening, hcell.closing,
        (IGBlueprint.Lib.N29_5Fin.between_eq hC ht0I ht1I hcell.tlt).2, hcv] at h1
      exact hnot (image_mono (image_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc ht0I.1 ht1I.2))) h1)
    · exfalso
      apply hv0
      rw [← hy₀v, ← hyy, h]; simp
    · exact h
  have hne : ∀ τ : Icc (0 : ℝ) τs, (σ τ).1 ≠ pole := by
    intro τ
    rcases lt_or_eq_of_le τ.2.2 with h | h
    · obtain ⟨w, -, e⟩ := hin τ h
      rw [← e]; exact OnePoint.coe_ne_infty w
    · have e : τ = τe := Subtype.ext h
      rw [e]; exact hvpole
  have hproj : ∀ (z : ℂ) (τ : Icc (0 : ℝ) τs), pt z = (σ τ).1 → l.project z = cexp (g τ) := by
    intro z τ h
    show cexp (unpack (l.chart (pt z))) = cexp (g τ)
    rw [h, hσs, IGBlueprint.Lib.N29_5.unpack_packed]
  set γ : ℝ → ℂ := fun t => value (σ (projIcc 0 τs hτ0.le (t * τs))).1 with hγ
  have hγp : ∀ t, pt (γ t) = (σ (projIcc 0 τs hτ0.le (t * τs))).1 := fun t => hpt _ (hne _)
  have hγc : Continuous γ := by
    refine (OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff).2 ?_
    have e : (fun z : ℂ => (pt z : Sph)) ∘ γ = fun t => (σ (projIcc 0 τs hτ0.le (t * τs))).1 :=
      funext hγp
    show Continuous ((fun z : ℂ => (pt z : Sph)) ∘ γ)
    rw [e]
    exact continuous_subtype_val.comp (hσc.comp (continuous_projIcc.comp (by fun_prop)))
  have hmul : ∀ t ∈ unitInterval, (projIcc 0 τs hτ0.le (t * τs)).1 = t * τs := by
    intro t ht
    rw [projIcc_of_mem hτ0.le ⟨mul_nonneg ht.1 hτ0.le, mul_le_of_le_one_left hτ0.le ht.2⟩]
  refine ⟨y, hypos, ?_, γ, hγc, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hp'a
    refine ⟨t, ?_, ?_⟩
    · rw [ht]
      exact hproj _ τe (by rw [hyy]; exact hy₀v)
    · rw [ht]; exact (hball _ hp'b).2
  · apply OnePoint.coe_injective
    show pt (γ 0) = pt u
    rw [hγp]
    refine hbij.injOn (σ _).2 (subset_closure ⟨u, huH, rfl⟩) ?_
    rw [hσs, hmul 0 ⟨le_rfl, zero_le_one⟩, zero_mul, hg0, hu0]
  · apply OnePoint.coe_injective
    show pt (γ 1) = pt (y : ℂ)
    have e : projIcc 0 τs hτ0.le (1 * τs) = τe :=
      Subtype.ext (by rw [hmul 1 ⟨zero_le_one, le_rfl⟩, one_mul])
    rw [hγp, e, hyy, hy₀v]
  · intro t ht
    have h1 : (projIcc 0 τs hτ0.le (t * τs)).1 < τs := by
      rw [hmul t ⟨ht.1, ht.2.le⟩]; exact mul_lt_of_lt_one_left hτ0 ht.2
    obtain ⟨w, hw, e⟩ := hin _ h1
    rw [← hγp] at e
    rw [← OnePoint.coe_injective e]; exact hw
  · intro t ht
    rw [hproj (γ t) _ (hγp t), hmul t ht]
    exact (hball _ (hgb _ ⟨mul_nonneg ht.1 hτ0.le,
      (mul_le_of_le_one_left hτ0.le ht.2).trans hτ1⟩)).2

/-! ### The chart of a lens -/

private theorem closure_H : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0

/-- The chart of a lens between the walls `a` and `c`: interior in the gap, the two half lines on the walls,
continuity up to the walls, injectivity inside. -/
theorem lens_walls {l : Lens} {a c : Passage} (ha : PL a.pos) (hC : PL c.pos) (hac : Bel a.pos c.pos)
    (hl : l.incident a c) :
    (∀ z ∈ H, l.liftMap z ∈ upS a.pos ∩ dnS c.pos) ∧
    (∀ y : ℝ, 0 < y → ∃ t, l.liftMap y = a.pos t) ∧ (∀ y : ℝ, y < 0 → ∃ t, l.liftMap y = c.pos t) ∧
    ContinuousOn l.liftMap {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} ∧ InjOn l.liftMap H := by
  obtain ⟨hu, hmaps, hcont, hbij, -⟩ := hl.1
  have hH : ∀ z ∈ H, l.chart (pt z) = packed (l.liftMap z) ∧ l.liftMap z ∈ points l.dom := by
    intro z hz
    obtain ⟨w, hw, e⟩ := hmaps (show pt z ∈ half from ⟨z, hz, rfl⟩)
    have h1 : l.liftMap z = w := by
      show unpack (l.chart (pt z)) = w
      rw [← e, IGBlueprint.Lib.N29_5.unpack_packed]
    rw [h1]; exact ⟨e.symm, hw⟩
  have hgap : ∀ w ∈ points l.dom, w ∈ a.gapRegion c := by
    intro w hw
    obtain ⟨z, -, hz⟩ := hl.2.1
    rw [hz] at hw
    exact connectedComponentIn_subset _ _ hw
  obtain ⟨s₀, s₁, t₀, t₁, hcell, hen, hex, -⟩ := IGBlueprint.Lib.N40_4Fin.cell_of_incident ha hC hac hl
  have hs0I : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hcell.s0, hcell.slt.le.trans hcell.s1⟩
  have hs1I : s₁ ∈ Icc (0 : ℝ) 1 := ⟨hcell.s0.trans hcell.slt.le, hcell.s1⟩
  have ht0I : t₀ ∈ Icc (0 : ℝ) 1 := ⟨hcell.t0, hcell.tlt.le.trans hcell.t1⟩
  have ht1I : t₁ ∈ Icc (0 : ℝ) 1 := ⟨hcell.t0.trans hcell.tlt.le, hcell.t1⟩
  have wall : ∀ (w : Passage) (hw : PL w.pos) (r₀ r₁ : ℝ), r₀ ∈ Icc (0 : ℝ) 1 → r₁ ∈ Icc (0 : ℝ) 1 → r₀ < r₁ →
      ∀ v ∈ (w.packedLine.between (pt (IGBlueprint.Lib.N29_5Fin.lineArc w.pos r₀))
        (pt (IGBlueprint.Lib.N29_5Fin.lineArc w.pos r₁))).openTrace, ∃ t, v = packed (w.pos t) := by
    intro w hw r₀ r₁ h0 h1 h01 v hv
    rw [(IGBlueprint.Lib.N29_5Fin.between_eq hw h0 h1 h01).2] at hv
    obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hv
    have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨h0.1.trans_lt hr.1, hr.2.trans_le h1.2⟩
    rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid hr']
    exact ⟨_, rfl⟩
  have hR : ∀ y : ℝ, 0 < y → ∃ t, l.chart (pt (y : ℂ)) = packed (a.pos t) := by
    intro y hy
    have h1 : l.chart (pt (y : ℂ)) ∈ bank l.chart Side.right :=
      ⟨pt (y : ℂ), ⟨y, show 0 < Side.sign Side.right * y by simpa [Side.sign] using hy, rfl⟩, rfl⟩
    rw [← hl.2.2.2.2.1, hen, hex] at h1
    exact wall a ha s₀ s₁ hs0I hs1I hcell.slt _ h1
  have hL : ∀ y : ℝ, y < 0 → ∃ t, l.chart (pt (y : ℂ)) = packed (c.pos t) := by
    intro y hy
    have h1 : l.chart (pt (y : ℂ)) ∈ bank l.chart Side.left :=
      ⟨pt (y : ℂ), ⟨y, show 0 < Side.sign Side.left * y by simp only [Side.sign]; linarith, rfl⟩, rfl⟩
    rw [← hl.2.2.2.2.2, hen, hex, hcell.opening, hcell.closing] at h1
    exact wall c hC t₀ t₁ ht0I ht1I hcell.tlt _ h1
  have lift_of : ∀ (z v : ℂ), l.chart (pt z) = packed v → l.liftMap z = v := fun z v h => by
    show unpack (l.chart (pt z)) = v
    rw [h, IGBlueprint.Lib.N29_5.unpack_packed]
  have hpk : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0}, l.chart (pt z) = packed (l.liftMap z) := by
    rintro z ⟨h0, hne⟩
    rcases h0.lt_or_eq with h | h
    · exact (hH z h).1
    · have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h])
      have hre : z.re ≠ 0 := fun hr => hne (by rw [e, hr, Complex.ofReal_zero])
      rcases lt_or_gt_of_ne hre with hr | hr
      · obtain ⟨t, ht⟩ := hL _ hr
        rw [← e] at ht
        rw [lift_of _ _ ht]; exact ht
      · obtain ⟨t, ht⟩ := hR _ hr
        rw [← e] at ht
        rw [lift_of _ _ ht]; exact ht
  refine ⟨fun z hz => hgap _ (hH z hz).2, fun y hy => ?_, fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hR y hy; exact ⟨t, lift_of _ _ ht⟩
  · obtain ⟨t, ht⟩ := hL y hy; exact ⟨t, lift_of _ _ ht⟩
  · have hmt : MapsTo (fun z : ℂ => (pt z : Sph)) {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} (closure half) := by
      intro z hz
      have h1 : z ∈ closure H := by rw [closure_H]; exact hz.1
      exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h1)
    have hg : ContinuousOn (fun z : ℂ => l.chart (pt z)) {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} :=
      hcont.comp OnePoint.continuous_coe.continuousOn hmt
    have hv : ContinuousOn (fun z : ℂ => value (l.chart (pt z))) {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
      intro z hz
      have h1 : ContinuousAt value (l.chart (pt z)) := by
        rw [hpk z hz, IGBlueprint.Lib.N29_5.packed_eq]
        exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 continuousAt_id
      exact ContinuousAt.comp_continuousWithinAt (f := fun w : ℂ => l.chart (pt w)) h1 (hg z hz)
    have hinv : ContinuousOn IGBlueprint.Lib.N29_5.diaInv IGBlueprint.Lib.N29_5.diamond := by
      have h1 : ContinuousOn (fun w : ℂ => IGBlueprint.Lib.N29_5.unsq w.re) IGBlueprint.Lib.N29_5.diamond :=
        IGBlueprint.Lib.N29_5.continuousOn_unsq.comp Complex.continuous_re.continuousOn
          fun w hw => abs_lt.1 (IGBlueprint.Lib.N29_5.diamond_re hw)
      have h2 : ContinuousOn (fun w : ℂ => w.im / (1 - |w.re|)) IGBlueprint.Lib.N29_5.diamond :=
        Complex.continuous_im.continuousOn.div
          (continuousOn_const.sub Complex.continuous_re.abs.continuousOn)
          fun w hw => (sub_pos.2 (IGBlueprint.Lib.N29_5.diamond_re hw)).ne'
      have h3 : ContinuousOn (fun w : ℂ => IGBlueprint.Lib.N29_5.unsq (w.im / (1 - |w.re|)))
          IGBlueprint.Lib.N29_5.diamond :=
        IGBlueprint.Lib.N29_5.continuousOn_unsq.comp h2
          fun w hw => abs_lt.1 (IGBlueprint.Lib.N29_5.diamond_ratio hw)
      have h4 : ContinuousOn (fun w : ℂ => (IGBlueprint.Lib.N29_5.unsq w.re : ℂ) +
          (IGBlueprint.Lib.N29_5.unsq (w.im / (1 - |w.re|)) : ℂ) * Complex.I) IGBlueprint.Lib.N29_5.diamond :=
        (Complex.continuous_ofReal.comp_continuousOn h1).add
          ((Complex.continuous_ofReal.comp_continuousOn h3).mul continuousOn_const)
      refine h4.congr fun w _ => ?_
      apply Complex.ext <;> simp [IGBlueprint.Lib.N29_5.diaInv]
    have hval : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0},
        value (l.chart (pt z)) = IGBlueprint.Lib.N29_5.dia (l.liftMap z) := fun z hz => by
      rw [hpk z hz, IGBlueprint.Lib.N29_5.packed_eq]; rfl
    refine (hinv.comp hv fun z hz => ?_).congr fun z hz => ?_
    · show value (l.chart (pt z)) ∈ _
      rw [hval z hz]; exact IGBlueprint.Lib.N29_5.dia_mem _
    · show _ = IGBlueprint.Lib.N29_5.diaInv (value (l.chart (pt z)))
      rw [hval z hz, IGBlueprint.Lib.N29_5.diaInv_dia]
  · intro z hz w hw h
    have h1 : l.chart (pt z) = l.chart (pt w) := by rw [(hH z hz).1, (hH w hw).1, h]
    have h2 := hbij.injOn (subset_closure (show pt z ∈ half from ⟨z, hz, rfl⟩))
      (subset_closure (show pt w ∈ half from ⟨w, hw, rfl⟩)) h1
    exact OnePoint.coe_injective h2


/-- The chart of a lens is open. -/
private theorem lens_open {l : Lens} {a c : Passage} (hl : l.incident a c) {G : Set ℂ} (hG : IsOpen G)
    (hGH : G ⊆ H) : IsOpen (l.liftMap '' G) := by
  obtain ⟨-, hmaps, hcont, hbij, -⟩ := hl.1
  have : CompactSpace (closure half) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hec : Continuous (hbij.equiv l.chart) := hcont.mapsToRestrict hbij.mapsTo
  set E := hec.homeoOfEquivCompactToT2 with hE
  set V : Set (closure half) := Subtype.val ⁻¹' (pt '' G) with hV
  have hVo : IsOpen V := (OnePoint.isOpenEmbedding_coe.isOpenMap G hG).preimage continuous_subtype_val
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 (E.isOpenMap V hVo)
  have hpk : Continuous packed := by
    have h1 : Continuous IGBlueprint.Lib.N29_5Fin.pk := by
      have := IGBlueprint.Lib.N29_5.continuous_squeeze
      unfold IGBlueprint.Lib.N29_5Fin.pk
      fun_prop
    exact OnePoint.continuous_coe.comp h1
  have hH : ∀ z ∈ H, l.chart (pt z) = packed (l.liftMap z) ∧ l.liftMap z ∈ points l.dom := by
    intro z hz
    obtain ⟨w, hw, e⟩ := hmaps (show pt z ∈ half from ⟨z, hz, rfl⟩)
    have h1 : l.liftMap z = w := by
      show unpack (l.chart (pt z)) = w
      rw [← e, IGBlueprint.Lib.N29_5.unpack_packed]
    rw [h1]; exact ⟨e.symm, hw⟩
  have key : l.liftMap '' G = points l.dom ∩ packed ⁻¹' O := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(hH z (hGH hz)).2, ?_⟩
      set v : closure half := ⟨pt z, subset_closure ⟨z, hGH hz, rfl⟩⟩ with hv
      have h1 : E v ∈ E '' V := mem_image_of_mem _ (show pt z ∈ pt '' G from mem_image_of_mem _ hz)
      rw [← hOV] at h1
      show packed (l.liftMap z) ∈ O
      rw [← (hH z (hGH hz)).1]
      exact h1
    · rintro ⟨hw, hwO⟩
      have hr : packed w ∈ closure l.room := subset_closure ⟨w, hw, rfl⟩
      have h1 : (⟨packed w, hr⟩ : closure l.room) ∈ E '' V := by rw [← hOV]; exact hwO
      obtain ⟨v, ⟨z, hz, hzv⟩, hEv⟩ := h1
      refine ⟨z, hz, ?_⟩
      have h2 : l.chart (pt z) = packed w := by
        rw [hzv]; exact congrArg Subtype.val hEv
      show unpack (l.chart (pt z)) = w
      rw [h2, IGBlueprint.Lib.N29_5.unpack_packed]
  rw [key]
  exact l.dom.isOpen.inter (hO.preimage hpk)

/-- Two components of the same region that share a point of the second share all of it. -/
private theorem same_comp {F U V : Set ℂ} (hU : IsComp F U) (hV : IsComp F V) {v w : ℂ} (hv : v ∈ V)
    (hwV : w ∈ V) (hwU : w ∈ U) : v ∈ U := by
  obtain ⟨z₀, -, rfl⟩ := hV
  obtain ⟨z₁, -, rfl⟩ := hU
  rw [connectedComponentIn_eq hwU]
  rw [connectedComponentIn_eq hwV] at hv
  exact hv

/-! ### The times of a lifted line -/

private theorem lift_times {a : Passage} {X : Curve} (h : a.lifts X) :
    (∀ t, ∃ s ∈ Icc (0 : ℝ) 1, X.run s = pt (cexp (a.pos t))) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∃ t, X.run s = pt (cexp (a.pos t))) := by
  have e : X = Curve.ofFun (IGBlueprint.Lib.N77_0.proj a.pos) := by
    rw [← h.2, IGBlueprint.Lib.N77_0.map_expPacked h.1]
  obtain ⟨ψ, hψ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked (IGBlueprint.Lib.N77_0.continuousOn_proj h.1)
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, X.run (ψ u) = IGBlueprint.Lib.N77_0.proj a.pos u := fun u hu => by
    rw [e]; exact hψ.run u hu
  refine ⟨fun t => ?_, fun s hs => ?_⟩
  · have hu := Ioo_subset_Icc_self (IGBlueprint.Lib.N29_5.logistic_mem t)
    refine ⟨_, hψ.maps hu, ?_⟩
    rw [hrun _ hu, IGBlueprint.Lib.N77_0.proj_mem _ (IGBlueprint.Lib.N29_5.logistic_mem t),
      IGBlueprint.Lib.N29_5.logit_logistic]
  · obtain ⟨u, hu, hus⟩ := hψ.surj (Ioo_subset_Icc_self hs)
    have h0 : u ≠ 0 := by
      intro h0
      rw [h0, hψ.toClk.zero] at hus
      exact hs.1.ne hus
    have h1 : u ≠ 1 := by
      intro h1
      rw [h1, hψ.toClk.one] at hus
      exact hs.2.ne' hus
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hu.1 (Ne.symm h0), lt_of_le_of_ne hu.2 h1⟩
    exact ⟨_, by rw [← hus, hrun u hu, IGBlueprint.Lib.N77_0.proj_mem _ hu']⟩

/-- A point visited once, inside an open time interval: the nearby points of the curve are visited inside it. -/
private theorem near_time {X : Curve} {m l r : ℝ} (hm : m ∈ Ioo l r) {z : ℂ}
    (ht : X.times (X.run m) = {m}) (hz : X.run m = pt z) :
    ∃ δ > 0, ∀ w : ℂ, dist w z < δ → ∀ s ∈ Icc (0 : ℝ) 1, X.run s = pt w → s ∈ Ioo l r := by
  set K := X.run '' (unitInterval \ Ioo l r) with hK
  have hKc : IsClosed K := ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn
    ((IGBlueprint.Lib.N1_2.continuousOn_run X).mono sdiff_subset)).isClosed
  have hzK : z ∈ (fun w : ℂ => (pt w : Sph)) ⁻¹' Kᶜ := by
    rintro ⟨s, hs, hsz⟩
    have h1 : s ∈ X.times (X.run m) := ⟨hs.1, hsz.trans hz.symm⟩
    rw [ht, mem_singleton_iff] at h1
    exact hs.2 (h1 ▸ hm)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hKc.isOpen_compl.preimage OnePoint.continuous_coe) z hzK
  refine ⟨δ, hδ, fun w hw s hs hsw => ?_⟩
  by_contra hcon
  exact hb hw ⟨s, ⟨hs, hcon⟩, hsw⟩

theorem place_of_times (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∀ᵐ x ∂P, ∀ I, goodTimes x I → ∃ e : Exp, placeNear e x I := by
  filter_upwards [IGBlueprint.Lib.N77_1Fin.lifts_ordered p P hP] with x hord I hI
  change orderedLifts (liftA x) (liftB x) x at hord
  obtain ⟨hA, hB, hi⟩ := hord
  have e0 : ∀ a : Passage, a.translate 0 = a := fun a => by
    have h : ∀ t, deck 0 (a.pos t) = a.pos t := fun t => by simp [deck]
    cases a
    simp only [Passage.translate, Function.comp_def, h]
  have h0 := hi 0
  have h1 := hi 1
  dsimp only at h0 h1
  rw [e0, e0, zero_add] at h0
  have lAB : Bel (liftA x).pos (liftB x).pos := ⟨h0.1.1, h0.1.2.1⟩
  have lBC : Bel (liftB x).pos (deck 1 ∘ (liftA x).pos) := ⟨h0.2.1.1, h0.2.1.2.1⟩
  have lCD : Bel (deck 1 ∘ (liftA x).pos) (deck 1 ∘ (liftB x).pos) := ⟨h1.1.1, h1.1.2.1⟩
  have hPA : PL (liftA x).pos := IGBlueprint.Lib.N29_5.properLine_of_line hA.1
  have hPB : PL (liftB x).pos := IGBlueprint.Lib.N29_5.properLine_of_line hB.1
  have hPC : PL ((liftA x).translate 1).pos := IGBlueprint.Lib.N29_2.properLine_deck hPA 1
  -- the good times
  set m : Bool → ℝ := fun j => (((I j).1 : ℝ) + ((I j).2 : ℝ)) / 2 with hm
  have hmI : ∀ j, m j ∈ Ioo ((I j).1 : ℝ) (I j).2 := fun j => by
    have := (hI.1 j).2.1
    constructor <;> simp only [hm] <;> linarith
  have hm01 : ∀ j, m j ∈ Ioo (0 : ℝ) 1 := fun j =>
    ⟨(hI.1 j).1.trans (hmI j).1, (hmI j).2.trans (hI.1 j).2.2⟩
  have hgt := hI.2 m hmI
  have hoff : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (pr x (!j)).run s ≠ (pr x j).run (m j) := by
    intro j s hs heq
    rcases lt_or_ge s (m (!j)) with h | h
    · exact Set.disjoint_left.1 ((hgt (!j)).2 j) ⟨s, ⟨hs.1, h⟩, heq⟩
        ⟨m j, ⟨le_rfl, (hm01 j).2.le⟩, rfl⟩
    · set b := (m j + ((I j).2 : ℝ)) / 2 with hb
      have hb1 : m j < b := by have := (hmI j).2; simp only [hb]; linarith
      have hb2 : b < ((I j).2 : ℝ) := by have := (hmI j).2; simp only [hb]; linarith
      have hjj : (!j) ≠ j := by cases j <;> decide
      have h2 := (hI.2 (Function.update m j b) (fun k => by
        by_cases hk : k = j
        · subst hk; rw [Function.update_self]; exact ⟨(hmI k).1.trans hb1, hb2⟩
        · rw [Function.update_of_ne hk]; exact hmI k) j).2 (!j)
      rw [Function.update_self, Function.update_of_ne hjj] at h2
      exact Set.disjoint_left.1 h2 ⟨m j, ⟨(hm01 j).1.le, hb1⟩, rfl⟩ ⟨s, ⟨h, hs.2⟩, heq⟩
  have LA := lift_times hA
  have LB := lift_times hB
  obtain ⟨τA, hτA⟩ := LA.2 (m false) (hm01 false)
  obtain ⟨τB, hτB⟩ := LB.2 (m true) (hm01 true)
  set z : Bool → ℂ := fun j => bif j then cexp ((liftB x).pos τB) else cexp ((liftA x).pos τA) with hz
  have hrz : ∀ j, (pr x j).run (m j) = pt (z j) := by
    intro j; cases j
    · exact hτA
    · exact hτB
  have hpA : (liftA x).pos τA ∉ range (liftB x).pos := by
    rintro ⟨s, hs⟩
    obtain ⟨r, hr, h⟩ := LB.1 s
    refine hoff false r hr ?_
    show x.2.run r = x.1.run (m false)
    rw [h, hs]; exact hτA.symm
  have hpB : (liftB x).pos τB ∉ range ((liftA x).translate 1).pos := by
    rintro ⟨s, hs⟩
    obtain ⟨r, hr, h⟩ := LA.1 s
    refine hoff true r hr ?_
    show x.1.run r = x.2.run (m true)
    have h2 : cexp ((liftA x).pos s) = cexp ((liftB x).pos τB) := by
      rw [← hs]
      show _ = cexp (deck 1 ((liftA x).pos s))
      simp [deck, fullTurn, Complex.exp_add, Complex.exp_two_pi_mul_I]
    rw [h, h2]; exact hτB.symm
  have hzne : z false ≠ z true := by
    intro h
    refine hoff false (m true) (Ioo_subset_Icc_self (hm01 true)) ?_
    show (pr x true).run (m true) = (pr x false).run (m false)
    rw [hrz, hrz, h]
  have hnear : ∀ j, ∃ δ > 0, ∀ w : ℂ, dist w (z j) < δ → ∀ s ∈ Icc (0 : ℝ) 1, (pr x j).run s = pt w →
      s ∈ Ioo ((I j).1 : ℝ) (I j).2 := fun j => near_time (hmI j) (hgt j).1 (hrz j)
  choose ε hε hεp using hnear
  set δ := min (min (ε false) (ε true)) (dist (z false) (z true) / 4) with hδd
  have hδ : 0 < δ := lt_min (lt_min (hε _) (hε _)) (by have := dist_pos.2 hzne; positivity)
  have hδε : ∀ j, δ ≤ ε j := by
    intro j; cases j
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
  have hδz : δ ≤ dist (z false) (z true) / 4 := min_le_right _ _
  have hown : ∀ j (a : Passage), (∀ t, ∃ s ∈ Icc (0 : ℝ) 1, (pr x j).run s = pt (cexp (a.pos t))) →
      ∀ w : ℂ, (∃ t, w = cexp (a.pos t) ∧ dist (cexp (a.pos t)) (z j) < δ / 4) →
        ∃ s ∈ Ioo ((I j).1 : ℝ) (I j).2, pt w = (pr x j).run s := by
    rintro j a ha w ⟨t, rfl, ht⟩
    obtain ⟨s, hs, h⟩ := ha t
    exact ⟨s, hεp j _ (ht.trans_le (by linarith [hδε j])) s hs h, h.symm⟩
  have R : ∀ j : Bool, ∃ (s : ℚ × ℚ) (q : ℂ), cexp q = rat2 s ∧ dist (cexp q) (z j) < δ / 4 ∧
      (∃ l : Lens, (if (!j) = true then l.incident (liftA x) (liftB x)
          else l.incident (liftB x) ((liftA x).translate 1)) ∧ l.scaled ∧ q ∈ points l.dom) ∧
      ∀ l : Lens, (if (!j) = true then l.incident (liftA x) (liftB x)
          else l.incident (liftB x) ((liftA x).translate 1)) → q ∈ points l.dom →
        (∃ u ∈ H, l.liftMap u = q) ∧ ∀ u ∈ H, l.liftMap u = q →
          ∃ y : ℝ, 0 < y ∧
            (∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2, pt (l.project (y : ℂ)) = (pr x j).run a) ∧
            ∃ γ : ℝ → ℂ, Continuous γ ∧ γ 0 = u ∧ γ 1 = (y : ℂ) ∧ (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ H) ∧
              ∀ t ∈ unitInterval, dist (l.project (γ t)) (z j) < δ / 4 := by
    intro j
    cases j
    · obtain ⟨s, q, h1, h2, h3, h4⟩ := route hPA hPB lAB lBC τA hpA (δ / 4) (by linarith)
      refine ⟨s, q, h1, h2, h3, fun l hl hq => ⟨(h4 l hl hq).1, fun u hu he => ?_⟩⟩
      obtain ⟨y, hy, hw, hc⟩ := (h4 l hl hq).2 u hu he
      exact ⟨y, hy, hown false (liftA x) LA.1 _ hw, hc⟩
    · obtain ⟨s, q, h1, h2, h3, h4⟩ := route hPB hPC lBC lCD τB hpB (δ / 4) (by linarith)
      refine ⟨s, q, h1, h2, h3, fun l hl hq => ⟨(h4 l hl hq).1, fun u hu he => ?_⟩⟩
      obtain ⟨y, hy, hw, hc⟩ := (h4 l hl hq).2 u hu he
      exact ⟨y, hy, hown true (liftB x) LB.1 _ hw, hc⟩
  choose s q hqs hqd hex hall using R
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show δ / 2 < 3 * δ / 4 by linarith)
  have hr0 : (0 : ℝ) < r := by linarith
  have hw : ∀ (e : Exp) (j : Bool),
      points (win (Metric.ball (e.seed j) (e.radius j))) = Metric.ball (e.seed j) (e.radius j) :=
    fun e j => Metric.isOpen_ball.interior_eq
  have hlog : ∀ (w v : ℂ), cexp w = v → ∃ n : ℤ, w = Complex.log v + (n : ℝ) * (fullTurn : ℝ) * Complex.I := by
    intro w v h
    have h' : cexp w = cexp (Complex.log v) := by
      rw [Complex.exp_log (by rw [← h]; exact Complex.exp_ne_zero _), h]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'
    refine ⟨n, ?_⟩
    rw [hn]
    simp only [fullTurn]
    push_cast
    ring
  choose n hn using fun j => hlog (q j) (rat2 (s j)) (hqs j)
  set e0 : Exp := (s, fun _ => r, fun j => !j, n, fun _ => (0, 0)) with he0
  have hq0 : ∀ j, e0.logSeed j = q j := fun j => (hn j).symm
  -- the seed moved next to its line
  have N : ∀ j : Bool, ∃ (s' : ℚ × ℚ) (n' : ℤ), dist (rat2 s') (z j) < δ / 2 ∧
      ∀ e : Exp, e.1 j = s' → e.2.1 j = r → e.2.2.1 j = (!j) → e.2.2.2.1 j = n' →
        (∃ l, lensProp e x j l) ∧ (∃ u ∈ H, (lensOf e x j).liftMap u = e.logSeed j) ∧
        e.seed j ≠ 0 ∧ e.seed j ∈ points (win (Metric.ball (e.seed j) (e.radius j))) ∧
        let u := chartSeed e x j
        3 * u.im < |u.re| ∧ (if e.side j ≠ j then 0 < u.re else u.re < 0) ∧
        (∀ y : ℝ, |y - u.re| < u.im → ∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2,
          pt ((lensOf e x j).project (y : ℂ)) = (pr x j).run a) ∧
        ∀ z : ℂ, ‖z - (u.re : ℂ)‖ ≤ 5 / 2 * u.im → 0 ≤ z.im →
          (lensOf e x j).project z ∈ Metric.ball (e.seed j) (e.radius j) := by
    intro j
    obtain ⟨a, c, ha, hC, hac, hlift, hchar, hif⟩ : ∃ a c : Passage, PL a.pos ∧ PL c.pos ∧ Bel a.pos c.pos ∧
        a.lifts (pr x j) ∧ (∀ e : Exp, e.2.2.1 j = (!j) → ∀ l : Lens,
          lensProp e x j l ↔ l.incident a c ∧ (∃ u ∈ H, u.im = 1 ∧ l.liftMap u = e.logSeed j) ∧
            e.logSeed j ∈ points l.dom) ∧
        ∀ l : Lens, (if (!j) = true then l.incident (liftA x) (liftB x)
          else l.incident (liftB x) ((liftA x).translate 1)) = l.incident a c := by
      cases j
      · refine ⟨liftA x, liftB x, hPA, hPB, lAB, hA, fun e h l => ?_, fun l => rfl⟩
        have h' : e.side false = true := h
        simp only [lensProp, if_pos h']
      · refine ⟨liftB x, (liftA x).translate 1, hPB, hPC, lBC, hB, fun e h l => ?_, fun l => rfl⟩
        have h' : e.side true = false := h
        simp only [lensProp, h', if_neg Bool.false_ne_true]
    obtain ⟨l, hinc0, -, hqd'⟩ := hex j
    have hinc : l.incident a c := (hif l).mp hinc0
    have hA' := hall j l hinc0 hqd'
    obtain ⟨u₀, hu₀, hu₀q⟩ := hA'.1
    obtain ⟨y₀, hy₀, -, γ, -, -, hγ1, -, hγd⟩ := hA'.2 u₀ hu₀ hu₀q
    have hnear0 : dist (l.project (y₀ : ℂ)) (z j) < δ / 4 := by
      rw [← hγ1]; exact hγd 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨-, W2, -, W4, W5⟩ := lens_walls ha hC hac hinc
    set W : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} with hW
    have hy₀W : (y₀ : ℂ) ∈ W := ⟨by simp, by exact_mod_cast hy₀.ne'⟩
    have hcont : ContinuousOn l.project W := Complex.continuous_exp.comp_continuousOn W4
    obtain ⟨δ₁, hδ₁, hc1⟩ := Metric.continuousWithinAt_iff.1 (hcont _ hy₀W) (δ / 8) (by linarith)
    set h := min δ₁ y₀ / 10 with hh
    have hh0 : 0 < h := by rw [hh]; exact div_pos (lt_min hδ₁ hy₀) (by norm_num)
    have hh1 : 10 * h ≤ δ₁ := by
      have := min_le_left δ₁ y₀
      rw [hh]; linarith
    have hh2 : 10 * h ≤ y₀ := by
      have := min_le_right δ₁ y₀
      rw [hh]; linarith
    have hclose : ∀ w : ℂ, 0 ≤ w.im → ‖w - (y₀ : ℂ)‖ ≤ 7 / 2 * h →
        dist (l.project w) (l.project (y₀ : ℂ)) < δ / 8 := by
      intro w hwi hwn
      have hw0 : w ≠ 0 := by
        intro h0
        rw [h0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy₀] at hwn
        linarith
      exact hc1 ⟨hwi, hw0⟩ (by rw [dist_eq_norm]; linarith)
    set G : Set ℂ := {u : ℂ | |u.re - y₀| < h ∧ h / 2 < u.im ∧ u.im < h} with hG
    have hGo : IsOpen G :=
      (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))
    have hGH : G ⊆ H := fun u hu => show 0 < u.im by linarith [hu.2.1]
    have hGne : G.Nonempty := by
      refine ⟨⟨y₀, 3 * h / 4⟩, ?_, ?_, ?_⟩
      · simpa using hh0
      · show h / 2 < 3 * h / 4
        linarith
      · show 3 * h / 4 < h
        linarith
    obtain ⟨s', _, ⟨u, hu, rfl⟩, hs'⟩ := rat2_dense.exists_mem_open
      (Complex.isOpenMap_exp _ (lens_open hinc hGo hGH)) ((hGne.image _).image _)
    obtain ⟨n', hn'⟩ := hlog _ _ hs'
    have huG := hu
    obtain ⟨hure, hu1, hu2⟩ := huG
    have huH : u ∈ H := hGH hu
    have huim : 0 < u.im := huH
    have hΦu : l.project u = rat2 s' := hs'
    have huy : ‖u - (y₀ : ℂ)‖ ≤ 7 / 2 * h := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      rw [abs_of_pos huim]
      linarith
    have hΦuy := hclose u huim.le huy
    have hsz : dist (rat2 s') (z j) < δ / 2 := by
      have h1 := dist_triangle (l.project u) (l.project (y₀ : ℂ)) (z j)
      rw [hΦu] at h1 hΦuy
      linarith
    refine ⟨s', n', hsz, fun e h1 h2 h3 h4 => ?_⟩
    have hseed : e.seed j = rat2 s' := by simp only [Exp.seed, h1, rat2]
    have hrad : e.radius j = (r : ℝ) := by simp only [Exp.radius, h2]
    have hls : e.logSeed j = l.liftMap u := by
      rw [hn']; simp only [Exp.logSeed, hseed, h4]
    have humem : l.liftMap u ∈ points l.dom := by
      obtain ⟨-, hmaps, -⟩ := hinc.1
      obtain ⟨w, hwm, ew⟩ := hmaps (show pt u ∈ half from ⟨u, huH, rfl⟩)
      have : l.liftMap u = w := by
        show unpack (l.chart (pt u)) = w
        rw [← ew, IGBlueprint.Lib.N29_5.unpack_packed]
      rw [this]; exact hwm
    have hul : l.liftMap u = e.logSeed j := hls.symm
    have hLl : e.logSeed j ∈ points l.dom := hls ▸ humem
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = u.im := ⟨_, rfl⟩
    have hκ0 : 0 < κ := hκ ▸ huim
    obtain ⟨v, hv⟩ : ∃ v : ℂ, v = ((κ⁻¹ : ℝ) : ℂ) * u := ⟨_, rfl⟩
    have hκv : (κ : ℂ) * v = u := by
      rw [hv, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hκ0.ne', Complex.ofReal_one, one_mul]
    have hvim : v.im = 1 := by
      rw [hv, Complex.im_ofReal_mul, ← hκ]
      exact inv_mul_cancel₀ hκ0.ne'
    have hvre : κ * v.re = u.re := by
      have := congrArg Complex.re hκv
      rwa [Complex.re_ofReal_mul] at this
    have hvH : v ∈ H := show 0 < v.im by rw [hvim]; exact one_pos
    set m := IGBlueprint.Lib.N29_7Fin.dil l κ with hm
    have hmi : m.incident a c := IGBlueprint.Lib.N29_7Fin.incident_dil hκ0 hinc
    have hmv : m.liftMap v = e.logSeed j := by
      rw [hm, IGBlueprint.Lib.N29_7Fin.liftMap_dil, hκv, hul]
    have hlp : ∃ l', lensProp e x j l' := ⟨m, (hchar e h3 m).2 ⟨hmi, ⟨v, hvH, hvim, hmv⟩, hLl⟩⟩
    obtain ⟨hni, ⟨v', hv'H, hv'im, hv'⟩, hnd⟩ := (hchar e h3 _).1
      (show lensProp e x j (lensOf e x j) from Classical.epsilon_spec hlp)
    obtain ⟨-, -, hEq, hvv⟩ := IGBlueprint.LensSame.same_chart ha hC hac hni hmi hnd hLl hv'H hvH hv'im
      hvim hv' hmv
    have hv'v : (lensOf e x j).liftMap v = e.logSeed j := hvv ▸ hv'
    have hproj : ∀ z : ℂ, 0 ≤ z.im → (lensOf e x j).project z = l.project ((κ : ℂ) * z) := by
      intro z hz
      show cexp ((lensOf e x j).liftMap z) = cexp (l.liftMap ((κ : ℂ) * z))
      have hzc : z ∈ closure H := by
        have e1 : H = {w : ℂ | 0 < w.im} := rfl
        rw [e1, Complex.closure_setOf_lt_im]
        exact hz
      rw [hEq hzc, hm, IGBlueprint.Lib.N29_7Fin.liftMap_dil]
    have hcs : ∃ w ∈ H, (lensOf e x j).liftMap w = e.logSeed j := ⟨v, hvH, hv'v⟩
    have hcs' : chartSeed e x j ∈ H ∧ (lensOf e x j).liftMap (chartSeed e x j) = e.logSeed j :=
      Classical.epsilon_spec (p := fun w => w ∈ H ∧ (lensOf e x j).liftMap w = e.logSeed j) hcs
    have hcu : chartSeed e x j = v := by
      obtain ⟨-, -, -, -, W5'⟩ := lens_walls ha hC hac hni
      exact W5' hcs'.1 hvH (hcs'.2.trans hv'v.symm)
    have hside : e.side j ≠ j := by
      show e.2.2.1 j ≠ j
      rw [h3]; cases j <;> decide
    have hure' := abs_lt.1 hure
    have hupos : 0 < u.re := by linarith [hure'.1]
    have F : 3 * u.im < |u.re| ∧ (if e.side j ≠ j then 0 < u.re else u.re < 0) ∧
        (∀ y : ℝ, |y - u.re| < u.im → ∃ a ∈ Ioo ((I j).1 : ℝ) (I j).2,
          pt (l.project (y : ℂ)) = (pr x j).run a) ∧
        ∀ z : ℂ, ‖z - (u.re : ℂ)‖ ≤ 5 / 2 * u.im → 0 ≤ z.im →
          l.project z ∈ Metric.ball (e.seed j) (e.radius j) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [abs_of_pos hupos]; linarith [hure'.1]
      · rw [ite_eq_left hside]; exact hupos
      · intro y hy
        have hy' := abs_lt.1 hy
        have hyy : ‖(y : ℂ) - (y₀ : ℂ)‖ ≤ 7 / 2 * h := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
          constructor <;> linarith [hy'.1, hy'.2, hure'.1, hure'.2]
        have hypos : 0 < y := by linarith [hy'.1, hure'.1]
        have h5 := hclose (y : ℂ) (by simp) hyy
        obtain ⟨t, ht⟩ := W2 y hypos
        have h6 : l.project (y : ℂ) = cexp (a.pos t) := by
          show cexp (l.liftMap (y : ℂ)) = _
          rw [ht]
        obtain ⟨σ, hσ, hrun⟩ := (lift_times hlift).1 t
        have h7 : dist (cexp (a.pos t)) (z j) < ε j := by
          rw [← h6]
          have := dist_triangle (l.project (y : ℂ)) (l.project (y₀ : ℂ)) (z j)
          linarith [hδε j]
        exact ⟨σ, hεp j _ h7 σ hσ hrun, by rw [h6, hrun]⟩
      · intro v hv hvi
        have hvy : ‖v - (y₀ : ℂ)‖ ≤ 7 / 2 * h := by
          have h5 := norm_sub_le_norm_sub_add_norm_sub v (u.re : ℂ) (y₀ : ℂ)
          have h6 : ‖(u.re : ℂ) - (y₀ : ℂ)‖ ≤ h := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            exact hure.le
          linarith
        have h5 := hclose v hvi hvy
        rw [Metric.mem_ball, hseed, hrad, ← hΦu]
        have := dist_triangle_right (l.project v) (l.project u) (l.project (y₀ : ℂ))
        linarith
    obtain ⟨F1, F2, F3, F4⟩ := F
    refine ⟨hlp, hcs, ?_, ?_, ?_⟩
    · rw [hseed, ← hs']; exact Complex.exp_ne_zero _
    · rw [hw, hrad]; exact Metric.mem_ball_self hr0
    dsimp only
    rw [hcu]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hvim, mul_one]
      rw [← hvre, abs_mul, abs_of_pos hκ0, ← hκ, mul_comm] at F1
      exact lt_of_mul_lt_mul_left F1 hκ0.le
    · rw [ite_eq_left hside] at F2 ⊢
      rw [← hvre] at F2
      exact pos_of_mul_pos_right F2 hκ0.le
    · intro y hy
      rw [hvim] at hy
      have h1 : |κ * y - u.re| < u.im := by
        rw [← hvre, ← mul_sub, abs_mul, abs_of_pos hκ0, ← hκ]
        exact (mul_lt_mul_of_pos_left hy hκ0).trans_eq (mul_one κ)
      obtain ⟨σ, hσ, e1⟩ := F3 _ h1
      refine ⟨σ, hσ, ?_⟩
      rw [hproj (y : ℂ) (by simp), ← Complex.ofReal_mul]
      exact e1
    · intro z hz hzi
      rw [hvim, mul_one] at hz
      rw [hproj z hzi]
      refine F4 _ ?_ ?_
      · have e1 : (κ : ℂ) * z - (u.re : ℂ) = (κ : ℂ) * (z - (v.re : ℂ)) := by
          rw [← hvre]; push_cast; ring
        rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ0.le, ← hκ, mul_comm (5 / 2 : ℝ)]
        exact mul_le_mul_of_nonneg_left hz hκ0.le
      · rw [Complex.im_ofReal_mul]; exact mul_nonneg hκ0.le hzi
  choose s' n' hsz N using N
  set e : Exp := (s', fun _ => r, fun j => !j, n', fun _ => (0, 0)) with he
  have hseed : ∀ j, e.seed j = rat2 (s' j) := fun _ => rfl
  have hrad : ∀ j, e.radius j = (r : ℝ) := fun _ => rfl
  refine ⟨e, show (!false) ≠ (!true) by decide, ?_, fun j => N j e rfl rfl rfl rfl⟩
  rw [hw, hw, hseed, hseed, hrad, hrad]
  refine Metric.ball_disjoint_ball ?_
  have h1 := dist_triangle4 (z false) (rat2 (s' false)) (rat2 (s' true)) (z true)
  have h2 := dist_comm (z false) (rat2 (s' false))
  linarith [hsz false, hsz true]

#print axioms place_of_times

end IGBlueprint.E3
