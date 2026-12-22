import IGBlueprint.Lib.N34_4ChartSide
import IGBlueprint.Lib.N34_4PocketNoise
import IGBlueprint.Lib.N5_3PairCellGeometry

/-!
The room of the lens between the second ray and the first ray one sheet up, read in the lens of the
complement of the first ray: it is a left pocket of the chord of the second ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N29_5
open IGBlueprint.Lib.N34_3 (fp)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-- The lens `f` of the complement of the first ray, a lens `m` between the second ray and the first ray
one sheet up, and the chord of the second ray in `f`. -/
structure RoomPair (k : ℝ) (α β : Ray) (f m : Lens) : Prop where
  strip : StripData (sheets (fp k) (π/2) α 0) (sheets (fp k) (3*π/2) β 0)
    (sheets (fp k) (π/2) α 1)
  up : N29_1.upSet (fun t => deck 1 (Ray.logPath ⊤ α t)) ⊆ N29_1.upSet (Ray.logPath ⊤ β)
  down : N29_1.downSet (Ray.logPath ⊤ α) ⊆ N29_1.downSet (Ray.logPath ⊤ β)
  full : f.based (fp k) (π/2) α
  half : m.incident (sheets (fp k) (3*π/2) β 0) (sheets (fp k) (π/2) α 1)
  turn : m.calibrated (sheets (fp k) (3*π/2) β 0) (sheets (fp k) (π/2) α 1)
  simple : (f.transit (fp k) (3*π/2) β).Simple
  chord : halfChord (f.transit (fp k) (3*π/2) β)
  free : noRealInterval (f.transit (fp k) (3*π/2) β) .left

theorem liftMap_mem {l : Lens} (hv : l.valid) {u : ℂ} (hu : u ∈ H) :
    l.liftMap u ∈ points l.dom ∧ l.chart (pt u) = packed (l.liftMap u) := by
  obtain ⟨w, hw, e⟩ := hv.2.1 (mem_image_of_mem pt hu)
  have h1 : l.liftMap u = w := by
    change unpack (l.chart (pt u)) = w
    rw [← e, unpack_packed]
  exact ⟨h1 ▸ hw, by rw [h1, e]⟩

theorem liftMap_injOn {l : Lens} (hv : l.valid) : InjOn l.liftMap H := by
  intro x hx y hy h
  have h1 : l.chart (pt x) = l.chart (pt y) := by
    rw [(liftMap_mem hv hx).2, (liftMap_mem hv hy).2, h]
  exact OnePoint.coe_injective (hv.2.2.2.1.injOn (subset_closure (mem_image_of_mem pt hx))
    (subset_closure (mem_image_of_mem pt hy)) h1)

theorem liftMap_surj {l : Lens} (hv : l.valid) {w : ℂ} (hw : w ∈ points l.dom) :
    ∃ u ∈ H, l.liftMap u = w := by
  obtain ⟨q, ⟨u, hu, rfl⟩, e⟩ := hv.1.2.2.1.surjOn (mem_image_of_mem pt hw)
  exact ⟨u, hu, OnePoint.coe_injective e⟩

theorem half_chartDom : H ⊆ Lib.N29_7.chartDom := fun w hw =>
  Lib.N29_7.mem_chartDom.2 ⟨le_of_lt hw, fun h => by
    rw [h] at hw
    exact lt_irrefl (0 : ℝ) hw⟩

theorem chartDom_closure {w : ℂ} (hw : w ∈ Lib.N29_7.chartDom) : pt w ∈ closure half := by
  have h : w ∈ closure H := by
    rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]
    exact (Lib.N29_7.mem_chartDom.1 hw).1
  exact map_mem_closure OnePoint.continuous_coe h fun z hz => mem_image_of_mem _ hz

/-- A point lies on the packed trace of a line exactly when it lies on the line. -/
theorem packed_mem_line (p : Passage) (hp : ProperLine p.pos) (z : ℂ) :
    packed z ∈ p.packedLine.trace ↔ z ∈ range p.pos := by
  have hsq : ∀ t : ℝ, |squeeze t| < 1 := fun t => by
    unfold squeeze
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    rw [abs_lt, lt_div_iff₀ Real.pi_pos, div_lt_one Real.pi_pos]
    constructor <;> linarith
  have hz : packed z = pt (dia z) := Lib.N29_5.packed_eq z
  have hre : |(dia z).re| < 1 := by
    have e : dia z = (squeeze z.re : ℂ) +
        (((1-|squeeze z.re|)*squeeze z.im : ℝ) : ℂ) * Complex.I :=
      (OnePoint.coe_injective hz).symm
    rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero,
      Complex.ofReal_re]
    exact hsq _
  rw [trace_line p hp, hz, pt_inj.mem_set_image]
  constructor
  · rintro ⟨u, hu, e⟩
    have hu' : u ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hu.1 fun h => ?_, lt_of_le_of_ne hu.2 fun h => ?_⟩
      · rw [← h, phi_zero] at e
        rw [← e] at hre
        norm_num at hre
      · rw [h, phi_one] at e
        rw [← e] at hre
        norm_num at hre
    rw [phi_of_mem _ hu'] at e
    refine ⟨logit u, Lib.N34_3.packed_injective ?_⟩
    rw [Lib.N29_5.packed_eq, hz, e]
  · rintro ⟨t, rfl⟩
    exact ⟨logistic t, Ioo_subset_Icc_self (logistic_mem t), phi_logistic _ _⟩

/-- The inverse of the closed chart of a lens. -/
theorem inverse_chart {f : Lens} (cd : Lib.N29_7.ChartData f) :
    (∀ w ∈ closure half, InverseOn f.chart (closure half) (f.chart w) = w) ∧
      (∀ y ∈ closure f.room, InverseOn f.chart (closure half) y ∈ closure half ∧
        f.chart (InverseOn f.chart (closure half) y) = y) ∧
      ContinuousOn (InverseOn f.chart (closure half)) (closure f.room) := by
  set g := InverseOn f.chart (closure half) with hgdef
  have hg : ∀ w ∈ closure half, g (f.chart w) = w := fun w hw => by
    have h := Classical.epsilon_spec
      (show ∃ x, x ∈ closure half ∧ f.chart x = f.chart w from ⟨w, hw, rfl⟩)
    exact cd.bij.injOn h.1 hw h.2
  have hg' : ∀ y ∈ closure f.room, g y ∈ closure half ∧ f.chart (g y) = y := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := cd.bij.surjOn hy
    rw [hg w hw]
    exact ⟨hw, rfl⟩
  refine ⟨hg, hg', ?_⟩
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f.chart '' (t ∩ closure half),
    (((ht.inter isClosed_closure).isCompact).image_of_continuousOn
      (cd.cont.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hys⟩
    exact ⟨⟨g y, ⟨hy, (hg' y hys).1⟩, (hg' y hys).2⟩, hys⟩
  · rintro ⟨⟨w, ⟨hwt, hwc⟩, rfl⟩, hys⟩
    exact ⟨show g (f.chart w) ∈ t by rw [hg w hwc]; exact hwt, hys⟩

/-- A point of the closed half plane lies on the transit curve exactly when the chart sends it to the
middle line. -/
theorem transit_mem (k : ℝ) {f : Lens} {a b : Ray} (hf : f.based (fp k) (π/2) a)
    (hs : StripData (sheets (fp k) (π/2) a 0) (sheets (fp k) (3*π/2) b 0)
      (sheets (fp k) (π/2) a 1)) {w : ℂ} (hw : w ∈ Lib.N29_7.chartDom) :
    w ∈ (f.transit (fp k) (3*π/2) b).finiteTrace ↔ f.liftMap w ∈ range (Ray.logPath ⊤ b) := by
  have hinc : f.incident (sheets (fp k) (π/2) a 0) (sheets (fp k) (π/2) a 1) := hf.1
  have cross := (cells hs (pinOrder hs)).2 f hinc
  obtain ⟨hv, -, hwl⟩ := hinc
  set b' := sheets (fp k) (3*π/2) b 0 with hb'
  have hB : b'.pos = Ray.logPath ⊤ b := by
    funext t
    show deck 0 (Ray.logPath ⊤ b t) = _
    simp [deck]
  have pb : ProperLine b'.pos := properLine_of_line hs.2.1
  have cd := Lib.N29_7.chartData_of_walls hv (properLine_of_line hs.1)
    (properLine_of_line hs.2.2.1) hwl
  obtain ⟨hg, hg', hgc⟩ := inverse_chart cd
  set g := InverseOn f.chart (closure half) with hgdef
  have htr : (f.transit (fp k) (3*π/2) b).trace = g '' (b'.packedLine.trace ∩ closure f.room) := by
    have e : (b'.packedLine.between f.entry f.exit).trace =
        b'.packedLine.trace ∩ closure f.room := cross.2.1
    show ((b'.packedLine.between f.entry f.exit).map g).trace = _
    rw [Lib.N4_1.trace_map_compact (isClosed_closure (s := f.room)).isCompact
      (by rw [e]; exact inter_subset_right) hgc, e]
  have hc := chartDom_closure hw
  have hr : f.chart (pt w) ∈ closure f.room := cd.bij.mapsTo hc
  rw [← hB, ← packed_mem_line b' pb, ← cd.packed_eq w hw]
  show pt w ∈ (f.transit (fp k) (3*π/2) b).trace ↔ f.chart (pt w) ∈ b'.packedLine.trace
  rw [htr]
  constructor
  · rintro ⟨y, hy, e⟩
    rw [← e, (hg' y hy.2).2]
    exact hy.1
  · intro h
    exact ⟨_, ⟨h, hr⟩, hg _ hc⟩

/-- The logarithmic chart sends a component of the half plane off a set to a component of the room off
the image set. -/
theorem component_image {f : Lens} (hv : f.valid) (cd : Lib.N29_7.ChartData f) {T T' : Set ℂ}
    (key : ∀ w ∈ H, (w ∈ T ↔ f.liftMap w ∈ T')) {ζ : ℂ} (hζ : ζ ∈ H \ T) :
    f.liftMap '' connectedComponentIn (H \ T) ζ =
      connectedComponentIn (points f.dom \ T') (f.liftMap ζ) := by
  obtain ⟨hg, hg', hgc⟩ := inverse_chart cd
  set g := InverseOn f.chart (closure half) with hgdef
  have hCsub : connectedComponentIn (H \ T) ζ ⊆ H \ T := connectedComponentIn_subset _ _
  have hDW : connectedComponentIn (points f.dom \ T') (f.liftMap ζ) ⊆ points f.dom \ T' :=
    connectedComponentIn_subset _ _
  have hmap : ∀ x ∈ H \ T, f.liftMap x ∈ points f.dom \ T' := fun x hx =>
    ⟨(liftMap_mem hv hx.1).1, fun h => hx.2 ((key x hx.1).2 h)⟩
  apply Subset.antisymm
  · refine (isPreconnected_connectedComponentIn.image _
      (cd.f_cont.mono (hCsub.trans (diff_subset.trans half_chartDom)))).subset_connectedComponentIn
      ⟨ζ, mem_connectedComponentIn hζ, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmap x (hCsub hx)
  · set D := connectedComponentIn (points f.dom \ T') (f.liftMap ζ) with hD
    have hΨ : ∀ x ∈ H, g (packed (f.liftMap x)) = pt x := fun x hx => by
      rw [← (liftMap_mem hv hx).2, hg _ (chartDom_closure (half_chartDom hx))]
    have hpk : MapsTo packed D (closure f.room) := fun v hv' =>
      subset_closure (mem_image_of_mem _ (hDW hv').1)
    have hΨc : ContinuousOn (fun v => g (packed v)) D :=
      hgc.comp Lib.N34_3.continuous_packed.continuousOn hpk
    have hS : ((↑) : ℂ → Sph) '' {x | x ∈ H ∧ f.liftMap x ∈ D} = (fun v => g (packed v)) '' D := by
      ext y
      constructor
      · rintro ⟨x, ⟨hx, hxD⟩, rfl⟩
        exact ⟨_, hxD, hΨ x hx⟩
      · rintro ⟨v, hv', rfl⟩
        obtain ⟨x, hx, rfl⟩ := liftMap_surj hv (hDW hv').1
        exact ⟨x, ⟨hx, hv'⟩, (hΨ x hx).symm⟩
    have hSc : IsPreconnected {x | x ∈ H ∧ f.liftMap x ∈ D} := by
      rw [← OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image, hS]
      exact isPreconnected_connectedComponentIn.image _ hΨc
    have hSC : {x | x ∈ H ∧ f.liftMap x ∈ D} ⊆ connectedComponentIn (H \ T) ζ :=
      hSc.subset_connectedComponentIn ⟨hζ.1, mem_connectedComponentIn (hmap ζ hζ)⟩
        fun x hx => ⟨hx.1, fun h => (hDW hx.2).2 ((key x hx.1).1 h)⟩
    intro v hv'
    obtain ⟨x, hx, rfl⟩ := liftMap_surj hv (hDW hv').1
    exact ⟨x, hSC ⟨hx, hv'⟩, rfl⟩

/-- The region of a pocket is the component of each of its points. -/
theorem pocket_component {c : Curve} {q : Pocket} (hq : q.ofChord c) {v : ℂ}
    (hvq : v ∈ points q.dom) : points q.dom = connectedComponentIn (H \ c.finiteTrace) v := by
  obtain ⟨z, -, e⟩ := hq.2.2.2.1
  rw [e] at hvq ⊢
  exact connectedComponentIn_eq hvq

/-- A pocket whose closure has a negative real point off the curve is a left pocket. -/
theorem pocket_left {c : Curve} {q : Pocket} (hq : q.ofChord c) {x : ℝ} (hx : x < 0)
    (hxC : (x : ℂ) ∈ closure (points q.dom)) (hxT : (x : ℂ) ∉ c.finiteTrace) : q.side = .left := by
  have h1 : realPt x ∈ closure (onSphere q.dom) :=
    map_mem_closure (f := pt) OnePoint.continuous_coe hxC fun z hz => mem_image_of_mem _ hz
  rcases N6_6Region.closed_cases hq h1 with h | h | ⟨t, ht, h⟩
  · obtain ⟨z, hz, e⟩ := (N6_6Region.dom_in hq h).1
    have e' : z = (x : ℂ) := OnePoint.coe_injective e
    rw [e'] at hz
    have : (0 : ℝ) < ((x : ℂ)).im := hz
    simp at this
  · exact N6_6.side_eq_of_sign (N9_8.mem_physicalRay.1 (hq.2.2.2.2.2.1 h))
      (show 0 < Side.left.sign * x by simpa [Side.sign] using hx)
  · exact absurd (show pt (x : ℂ) ∈ c.trace from
      ⟨t, ⟨hq.1.trans ht.1, ht.2.trans hq.2.2.1⟩, h⟩) hxT

/-- A point of `f` over the room of `m` lies in a left pocket, and that pocket is the room of `m`. -/
theorem pocket_room {k : ℝ} {α β : Ray} {f m : Lens} (S : RoomPair k α β f m) {p : Pocket}
    (hp : p.ofChord (f.transit (fp k) (3*π/2) β)) (hs : p.side = .left) {v : ℂ}
    (hv : v ∈ H) (hm : f.liftMap v ∈ points m.dom)
    (hin : (∃ p' : Pocket, p'.ofChord (f.transit (fp k) (3*π/2) β) ∧ p'.side = .left ∧
      v ∈ points p'.dom) → v ∈ points p.dom) :
    v ∈ points p.dom ∧ f.liftMap '' points p.dom = points m.dom := by
  have hinc : f.incident (sheets (fp k) (π/2) α 0) (sheets (fp k) (π/2) α 1) := S.full.1
  have pa : ProperLine (sheets (fp k) (π/2) α 0).pos := properLine_of_line S.strip.1
  have pb : ProperLine (sheets (fp k) (3*π/2) β 0).pos := properLine_of_line S.strip.2.1
  have pA1 : ProperLine (fun t => deck 1 (Ray.logPath ⊤ α t)) := properLine_of_line S.strip.2.2.1
  have hA : (sheets (fp k) (π/2) α 0).pos = Ray.logPath ⊤ α := by
    funext t
    show deck 0 (Ray.logPath ⊤ α t) = _
    simp [deck]
  have hB : (sheets (fp k) (3*π/2) β 0).pos = Ray.logPath ⊤ β := by
    funext t
    show deck 0 (Ray.logPath ⊤ β t) = _
    simp [deck]
  have cd := Lib.N29_7.chartData_of_walls hinc.1 pa pA1 hinc.2.2
  have pA : ProperLine (Ray.logPath ⊤ α) := hA ▸ pa
  have pB : ProperLine (Ray.logPath ⊤ β) := hB ▸ pb
  obtain ⟨hmap, hside⟩ := chart_side k f α β S.full S.strip S.up S.down
  set A := Ray.logPath ⊤ α with hAdef
  set B := Ray.logPath ⊤ β with hBdef
  set A1 := fun t => deck 1 (A t) with hA1def
  have hM : points m.dom = connectedComponentIn (upSet B ∩ downSet A1) (f.liftMap v) := by
    obtain ⟨vm, -, h⟩ := S.half.2.1
    have h1 : points m.dom =
        connectedComponentIn (upSet (sheets (fp k) (3*π/2) β 0).pos ∩ downSet A1) vm := h
    rw [hB] at h1
    rw [h1] at hm ⊢
    exact connectedComponentIn_eq hm
  have hW : points f.dom = connectedComponentIn (upSet A ∩ downSet A1) (f.liftMap v) := by
    obtain ⟨vm, -, h⟩ := hinc.2.1
    have h1 : points f.dom =
        connectedComponentIn (upSet (sheets (fp k) (π/2) α 0).pos ∩ downSet A1) vm := h
    rw [hA] at h1
    have h2 := hmap hv
    rw [h1] at h2 ⊢
    exact connectedComponentIn_eq h2
  have hMs : points m.dom ⊆ upSet B ∩ downSet A1 := by
    rw [hM]
    exact connectedComponentIn_subset _ _
  have hWs : points f.dom ⊆ upSet A ∩ downSet A1 := by
    rw [hW]
    exact connectedComponentIn_subset _ _
  obtain ⟨ζ, hζ, e, hvT, y, hyC, ⟨x, hx, rfl⟩, hxT⟩ := (hside _ (hmap hv)).1 (hMs hm).1
  obtain rfl : ζ = v := liftMap_injOn hinc.1 hζ hv e
  obtain ⟨p', hp', v', hv', e'⟩ := N5_3.exists_pocket_at ⟨S.simple, S.chord⟩ (z := pt ζ)
    ⟨mem_image_of_mem _ hv, hvT.2⟩
  obtain rfl : v' = ζ := OnePoint.coe_injective e'
  have hvp := hin ⟨p', hp', pocket_left hp' hx (by rw [pocket_component hp' hv']; exact hyC) hxT, hv'⟩
  refine ⟨hvp, ?_⟩
  rw [pocket_component hp hvp, component_image hinc.1 cd (T' := range B)
    (fun w hw => transit_mem k S.full S.strip (half_chartDom hw)) hvT]
  obtain ⟨hUo, hDo, hUD, hcov, -⟩ := pB.sides
  have huW : f.liftMap v' ∈ points f.dom := hmap hv
  have huB : f.liftMap v' ∈ upSet B := (hMs hm).1
  have hUr : ∀ y ∈ upSet B, y ∉ range B := fun y hy h =>
    (show y ∈ (range B)ᶜ from hcov ▸ Or.inl hy) h
  have hUA : upSet B ⊆ upSet A := by
    intro y hy
    obtain ⟨-, -, -, hc, -⟩ := pA.sides
    by_cases hyA : y ∈ range A
    · obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1
        (closure_mono S.down (pA.subset_closure_sides hyA).2) _ hUo hy
      exact absurd hq' fun h => hUD.le_bot ⟨hq, h⟩
    · have : y ∈ upSet A ∪ downSet A := hc ▸ hyA
      exact this.resolve_right fun h => hUD.le_bot ⟨hy, S.down h⟩
  apply Subset.antisymm
  · have hD : connectedComponentIn (points f.dom \ range B) (f.liftMap v') ⊆
        points f.dom \ range B := connectedComponentIn_subset _ _
    have hu : f.liftMap v' ∈ connectedComponentIn (points f.dom \ range B) (f.liftMap v') :=
      mem_connectedComponentIn ⟨huW, hUr _ huB⟩
    have hDU : connectedComponentIn (points f.dom \ range B) (f.liftMap v') ⊆ upSet B :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union hUo hDo hUD
        (fun y hy => by rw [hcov]; exact (hD hy).2) ⟨_, hu, huB⟩
    rw [hM]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hu
      fun y hy => ⟨hDU hy, (hWs (hD hy).1).2⟩
  · have hMc : IsPreconnected (points m.dom) := by
      rw [hM]
      exact isPreconnected_connectedComponentIn
    refine hMc.subset_connectedComponentIn hm fun y hy => ⟨?_, hUr _ (hMs hy).1⟩
    rw [hW]
    exact hMc.subset_connectedComponentIn hm
      (show points m.dom ⊆ upSet A ∩ downSet A1 from fun y hy => ⟨hUA (hMs hy).1, (hMs hy).2⟩) hy

end IGBlueprint.Lib.N34_4
