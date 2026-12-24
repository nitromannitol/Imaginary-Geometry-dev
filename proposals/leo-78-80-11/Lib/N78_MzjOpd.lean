import IGBlueprint.Lib.N78_MzjOpi

/-! Node 78.1, `opening`: two lenses of one pair of lines (`Lib/N78_1Opening.lean` of the other group, team/x2, 85702cb5, l. 2585 to 3065, text and names unchanged) -/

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
