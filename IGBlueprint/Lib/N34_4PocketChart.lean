import IGBlueprint.Lib.N34_4PocketRoom
import IGBlueprint.Lib.N17_2Comp
import IGBlueprint.Lib.N15_7Chamber
import IGBlueprint.Lib.N6_5InitialCouple

/-!
The chart of the pocket is the chart of the lens between the second ray and the first ray one sheet up:
both uniformize the same room and take the left ray to the same bank, so they differ by a dilation, and
the normalization at one point makes the dilation trivial.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N29_5
open IGBlueprint.Lib.N34_3 (fp)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

theorem left_ray_closure : Side.left.physicalRay ⊆ closure half := by
  rintro _ ⟨x, -, rfl⟩
  exact N9_8.realPt_mem_closure_half x

/-- Two uniformizations of one region which agree on the image of the left ray have the same ends. -/
theorem ends_of_left_bank {q g : SphereMap} {U : Region} {x y : Sph} (hU : pole ∉ U)
    (hq : Extended q half U) (hqi : InjOn q (closure half)) (hg : StripChart g U x y)
    (hb : q '' Side.left.physicalRay = g '' Side.left.physicalRay) :
    q (pt 0) = x ∧ q pole = y := by
  set K := closure Side.left.physicalRay with hK
  have hKe : K = realPt '' Iic 0 ∪ {pole} := N6_5.closure_left_physicalRay
  have hKh : K ⊆ closure half := closure_minimal left_ray_closure isClosed_closure
  have hKc : IsCompact K := isClosed_closure.isCompact
  have him : q '' K = g '' K := by
    rw [image_closure_of_isCompact hKc (hq.2.mono hKh),
      image_closure_of_isCompact hKc (hg.1.1.2.mono hKh), hb]
  have h0K : pt 0 ∈ K := by
    rw [hKe]
    exact Or.inl ⟨0, le_refl (0 : ℝ), by simp [realPt]⟩
  have h1K : pole ∈ K := by
    rw [hKe]
    exact Or.inr rfl
  have hends : ∀ p ∈ K, p ∉ Side.left.physicalRay → p = pt 0 ∨ p = pole := by
    intro p hp hn
    rw [hKe] at hp
    rcases hp with ⟨r, hr, rfl⟩ | rfl
    · left
      rcases (show r ≤ 0 from hr).lt_or_eq with h | h
      · exact absurd (N9_8.mem_physicalRay.2 (show 0 < (-1 : ℝ) * r by linarith)) hn
      · rw [h]
        simp [realPt]
    · exact Or.inr rfl
  have h0n : pt 0 ∉ Side.left.physicalRay := by
    rintro ⟨r, hr, e⟩
    have e' : (r : ℂ) = 0 := OnePoint.coe_injective e
    have h : (0 : ℝ) < -1 * r := hr
    have h' : r = 0 := by exact_mod_cast e'
    rw [h'] at h
    simp at h
  have h1n : pole ∉ Side.left.physicalRay := by
    rintro ⟨r, -, e⟩
    exact OnePoint.coe_ne_infty _ e
  have key : ∀ p ∈ K, p ∉ Side.left.physicalRay → q p = x ∨ q p = y := by
    intro p hp hn
    obtain ⟨r, hr, e⟩ : q p ∈ g '' K := him ▸ mem_image_of_mem q hp
    have hrn : r ∉ Side.left.physicalRay := by
      intro h
      obtain ⟨s, hs, e'⟩ : g r ∈ q '' Side.left.physicalRay := hb ▸ mem_image_of_mem g h
      exact hn (hqi (left_ray_closure hs) (hKh hp) (e'.trans e) ▸ hs)
    rcases hends r hr hrn with rfl | rfl
    · exact Or.inl (e.symm.trans hg.1.2.1)
    · exact Or.inr (e.symm.trans hg.1.2.2)
  have hne : q (pt 0) ≠ q pole := fun h =>
    OnePoint.coe_ne_infty _ (hqi (hKh h0K) (hKh h1K) h)
  rcases key _ h0K h0n with h0 | h0 <;> rcases key _ h1K h1n with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · exact ⟨h0, h1⟩
  · exfalso
    have hs : StripChart q U y x := ⟨⟨hq, h0, h1⟩, hqi⟩
    have hc := N17_2Comp.stripChart_comp hU hs N15_7.stripChart_exchange Subset.rfl
    rw [hq.1.2.2.1.image_eq, h1, h0] at hc
    obtain ⟨a, ha, hE⟩ := N17_2Chart.stripChart_unique hU hc hg
    have h2 := hE (N9_8.realPt_mem_closure_half 1)
    have e1 : exchange (realPt 1) = realPt (-1) := by
      have h3 : invert (realPt 1) = pt 1 := by
        change (if ((1 : ℝ) : ℂ) = 0 then pole else pt (((1 : ℝ) : ℂ))⁻¹) = pt 1
        simp
      change dilation (-1) (invert (realPt 1)) = _
      rw [h3]
      change pt (((-1 : ℝ) : ℂ) * 1) = pt ((-1 : ℝ) : ℂ)
      rw [mul_one]
    have e2 : dilation a (realPt 1) = realPt a := by
      change pt ((a : ℂ) * ((1 : ℝ) : ℂ)) = pt (a : ℂ)
      simp
    rw [Function.comp_apply, Function.comp_apply, e1, e2] at h2
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ : q (realPt (-1)) ∈ g '' Side.left.physicalRay :=
      hb ▸ mem_image_of_mem q (N9_8.mem_physicalRay.2 (show 0 < (-1 : ℝ) * (-1) by norm_num))
    have h4 : realPt s = realPt a := hg.2 (N9_8.realPt_mem_closure_half s)
      (N9_8.realPt_mem_closure_half a) (e.trans h2)
    have h5 : s = a := N9_8.realPt_injective h4
    have h6 : (0 : ℝ) < -1 * s := hs
    linarith
  · exact absurd (h0.trans h1.symm) hne

/-- The chart of the pocket is the chart of `m`, once both have norm one at the same point. -/
theorem pocket_chart {k : ℝ} {α β : Ray} {f m : Lens} (S : RoomPair k α β f m) {p : Pocket}
    (hp : p.ofChord (f.transit (fp k) (3*π/2) β)) (hs : p.side = .left)
    (hroom : f.liftMap '' points p.dom = points m.dom)
    (hbank : f.chart '' p.base = bank m.chart .left) {u ζ : ℂ}
    (hu : u ∈ H) (hu1 : ‖u‖ = 1) (hζ : ζ ∈ H) (hζ1 : ‖ζ‖ = 1)
    (he : f.liftMap (localCoord p.chart u) = m.liftMap ζ) :
    EqOn m.chart (f.chart ∘ p.chart) (closure half) := by
  have hinc : f.incident (sheets (fp k) (π/2) α 0) (sheets (fp k) (π/2) α 1) := S.full.1
  have hfv := hinc.1
  have hmv := S.half.1
  have pa : ProperLine (sheets (fp k) (π/2) α 0).pos := properLine_of_line S.strip.1
  have pA1 : ProperLine (fun t => deck 1 (Ray.logPath ⊤ α t)) := properLine_of_line S.strip.2.2.1
  have cd := Lib.N29_7.chartData_of_walls hfv pa pA1 hinc.2.2
  obtain ⟨hi1, hi2, hi3⟩ := inverse_chart cd
  set U := onSphere p.dom with hUdef
  have hU : pole ∉ U := by
    rintro ⟨w, -, hw⟩
    exact OnePoint.coe_ne_infty w hw
  have hps : StripChart p.chart U _ _ := hp.2.2.2.2.1
  have hpH : points p.dom ⊆ H := by
    obtain ⟨v, -, hV⟩ := hp.2.2.2.1
    rw [hV]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hhalf : ∀ z ∈ H, pt z ∈ half := fun z hz => mem_image_of_mem _ hz
  have hpm : MapsTo p.chart (closure half) (closure half) :=
    N17_2Comp.chart_mapsTo hps (image_mono hpH)
  have hrooms : closure m.room ⊆ closure f.room := by
    refine closure_mono (image_mono ?_)
    rw [← hroom]
    rintro _ ⟨w, hw, rfl⟩
    exact (liftMap_mem hfv (hpH hw)).1
  have hmm : MapsTo m.chart (closure half) (closure f.room) := fun w hw =>
    hrooms (hmv.2.2.2.1.mapsTo hw)
  set q : SphereMap := InverseOn f.chart (closure half) ∘ m.chart with hqdef
  have hqs : ∀ w ∈ closure half, q w ∈ closure half ∧ f.chart (q w) = m.chart w :=
    fun w hw => hi2 _ (hmm hw)
  have hqc : ContinuousOn q (closure half) := hi3.comp hmv.2.2.1 hmm
  have hqi : InjOn q (closure half) := by
    intro a ha b hb h
    refine hmv.2.2.2.1.injOn ha hb ?_
    rw [← (hqs a ha).2, ← (hqs b hb).2, h]
  have hqH : ∀ z ∈ H, ∃ v ∈ points p.dom, q (pt z) = pt v ∧ f.liftMap v = m.liftMap z := by
    intro z hz
    obtain ⟨v, hv, e⟩ : m.liftMap z ∈ f.liftMap '' points p.dom := hroom ▸ (liftMap_mem hmv hz).1
    refine ⟨v, hv, ?_, e⟩
    change InverseOn f.chart (closure half) (m.chart (pt z)) = pt v
    rw [(liftMap_mem hmv hz).2, ← e, ← (liftMap_mem hfv (hpH hv)).2]
    exact hi1 _ (subset_closure (hhalf v (hpH hv)))
  have hqb : BijOn q half U := by
    refine ⟨?_, hqi.mono subset_closure, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨v, hv, e, -⟩ := hqH z hz
      rw [e]
      exact mem_image_of_mem _ hv
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨z, hz, e⟩ := liftMap_surj hmv
        (show f.liftMap v ∈ points m.dom from hroom ▸ mem_image_of_mem _ hv)
      obtain ⟨v', hv', e1, e2⟩ := hqH z hz
      refine ⟨pt z, hhalf z hz, ?_⟩
      rw [e1, liftMap_injOn hfv (hpH hv') (hpH hv) (e2.trans e)]
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
  have hdiff : ∀ l : Lens, l.valid → DifferentiableOn ℂ l.liftMap H := fun l hl z hz =>
    (hl.1.2.2.2.2 z (hhalf z hz) (OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hqd : ∀ z ∈ H, DifferentiableAt ℂ (localCoord q) z := by
    intro z hz
    set g := localCoord q with hgdef
    have hgv : ∀ w ∈ H, g w ∈ H ∧ f.liftMap (g w) = m.liftMap w := by
      intro w hw
      obtain ⟨v, hv, e1, e2⟩ := hqH w hw
      have : g w = v := by
        change value (q (pt w)) = v
        rw [e1]
        rfl
      rw [this]
      exact ⟨hpH hv, e2⟩
    have hgz := (hgv z hz).1
    have hgc : ContinuousAt g z := by
      have h1 : ContinuousAt q (pt z) :=
        (hqc.mono subset_closure).continuousAt (hho.mem_nhds (hhalf z hz))
      have h2 : ContinuousAt (fun w => q (pt w)) z :=
        h1.comp (f := pt) OnePoint.continuous_coe.continuousAt
      have h3 : ContinuousAt value (q (pt z)) := by
        obtain ⟨v, -, e1, -⟩ := hqH z hz
        rw [e1]
        refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
        exact continuousAt_id
      exact h3.comp (f := fun w => q (pt w)) h2
    have hder : deriv f.liftMap (g z) ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn hHo (hdiff f hfv) (liftMap_injOn hfv) hgz
    have hjs : HasStrictDerivAt f.liftMap (deriv f.liftMap (g z)) (g z) :=
      ((hdiff f hfv).analyticAt (hHo.mem_nhds hgz)).hasStrictDerivAt
    set r := hjs.localInverse f.liftMap _ (g z) hder with hr
    have hra : ∀ᶠ w in 𝓝 (g z), r (f.liftMap w) = w :=
      (hjs.hasStrictFDerivAt_equiv hder).eventually_left_inverse
    have hrd : HasStrictDerivAt r (deriv f.liftMap (g z))⁻¹ (f.liftMap (g z)) :=
      hjs.to_localInverse hder
    have hev : g =ᶠ[𝓝 z] r ∘ m.liftMap := by
      filter_upwards [hgc.eventually hra, hHo.mem_nhds hz] with w hw hwH
      change g w = r (m.liftMap w)
      rw [← (hgv w hwH).2, hw]
    have hrz : DifferentiableAt ℂ r (m.liftMap z) :=
      (hgv z hz).2 ▸ hrd.hasDerivAt.differentiableAt
    exact (hrz.comp z ((hdiff m hmv).differentiableAt (hHo.mem_nhds hz))).congr_of_eventuallyEq hev
  have hqE : Extended q half U := by
    refine ⟨⟨hps.1.1.1.1, hps.1.1.1.2.1, hqb, hqc.mono subset_closure, fun z hz _ => ?_⟩, hqc⟩
    obtain ⟨w, hw, e⟩ := hz
    exact hqd z ((OnePoint.coe_injective e : w = z) ▸ hw)
  have hbase : p.base = p.chart '' Side.left.physicalRay := by
    change bank p.chart p.side = _
    rw [hs]
    rfl
  have hqb' : q '' Side.left.physicalRay = p.chart '' Side.left.physicalRay := by
    have h1 : q '' Side.left.physicalRay =
        InverseOn f.chart (closure half) '' (f.chart '' p.base) := by
      rw [hbank, hqdef, image_comp]
      rfl
    rw [h1, hbase]
    ext w
    constructor
    · rintro ⟨_, ⟨v, ⟨s, hs', rfl⟩, rfl⟩, rfl⟩
      exact ⟨s, hs', (hi1 _ (hpm (left_ray_closure hs'))).symm⟩
    · rintro ⟨s, hs', rfl⟩
      exact ⟨_, ⟨_, ⟨s, hs', rfl⟩, rfl⟩, hi1 _ (hpm (left_ray_closure hs'))⟩
  obtain ⟨h0, h1⟩ := ends_of_left_bank hU hqE hqi hps hqb'
  obtain ⟨a, ha, hE⟩ := N17_2Chart.stripChart_unique hU ⟨⟨hqE, h0, h1⟩, hqi⟩ hps
  have ha1 : a = 1 := by
    obtain ⟨v, hv, e1, e2⟩ := hqH ζ hζ
    have e3 : p.chart (pt u) = pt (localCoord p.chart u) := N17_2Chart.chart_pt hU hps hu
    have hpu : localCoord p.chart u ∈ points p.dom := by
      obtain ⟨w, hw, e⟩ := hps.1.1.1.2.2.1.mapsTo (hhalf u hu)
      have : w = localCoord p.chart u := OnePoint.coe_injective (e.trans e3)
      exact this ▸ hw
    have e4 : v = localCoord p.chart u := liftMap_injOn hfv (hpH hv) (hpH hpu) (e2.trans he.symm)
    have e5 : p.chart (dilation a (pt ζ)) = p.chart (pt u) := by
      rw [e3, ← e4, ← e1]
      exact (hE (subset_closure (hhalf ζ hζ))).symm
    have haζ : (a : ℂ) * ζ ∈ H := by
      change 0 < ((a : ℂ) * ζ).im
      rw [Complex.im_ofReal_mul]
      exact mul_pos ha hζ
    have e6 : (a : ℂ) * ζ = u := OnePoint.coe_injective
      (hps.2 (subset_closure (hhalf _ haζ)) (subset_closure (hhalf u hu)) e5)
    have e7 := congrArg norm e6
    rw [norm_mul, hζ1, hu1, mul_one, Complex.norm_real, Real.norm_of_nonneg ha.le] at e7
    exact e7
  intro w hw
  have e1 : dilation a w = w := by
    rw [ha1]
    induction w using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change pt (((1 : ℝ) : ℂ) * z) = pt z
      simp
  have e2 := hE hw
  rw [Function.comp_apply, e1] at e2
  rw [Function.comp_apply, ← e2, (hqs w hw).2]

end IGBlueprint.Lib.N34_4
