import IGBlueprint.Lib.N34_4MarkDefs
import IGBlueprint.Lib.N34_4GapSide
import IGBlueprint.Lib.N29_5Crosses
import IGBlueprint.Lib.N29_5PinOrder
import IGBlueprint.Lib.N29_7WallsCut
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.Lib.N15_1Cover

/-!
The side of the middle line, read in the half-plane chart of a lens: a point of the lens is above
the middle line exactly when its preimage reaches the left wall off the transit curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N29_5
open IGBlueprint.Lib.N34_3 (fp)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-- A point of the half plane off a curve reaches the negative half-line off the curve. -/
def Reaches (c : Curve) (ζ : ℂ) : Prop := ζ ∈ H \ c.finiteTrace ∧
    (closure (connectedComponentIn (H \ c.finiteTrace) ζ) ∩
      (Complex.ofReal '' Iio 0 \ c.finiteTrace)).Nonempty

private lemma squeeze_lt (t : ℝ) : |squeeze t| < 1 := by
  unfold squeeze
  have h1 := Real.neg_pi_div_two_lt_arctan t
  have h2 := Real.arctan_lt_pi_div_two t
  rw [abs_lt, lt_div_iff₀ Real.pi_pos, div_lt_one Real.pi_pos]
  constructor <;> linarith

private lemma mem_line (p : Passage) (hp : ProperLine p.pos) (z : ℂ) :
    packed z ∈ p.packedLine.trace ↔ z ∈ range p.pos := by
  have hz : packed z = pt (dia z) := Lib.N29_5.packed_eq z
  have hre : |(dia z).re| < 1 := by
    have e : dia z = (squeeze z.re : ℂ) +
        (((1-|squeeze z.re|)*squeeze z.im : ℝ) : ℂ) * Complex.I :=
      (OnePoint.coe_injective hz).symm
    rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero,
      Complex.ofReal_re]
    exact squeeze_lt _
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

private lemma between_sub {A : Curve} {x y : Sph} (h : A.precedes x y) :
    (A.between x y).openTrace ⊆ A.trace := by
  intro z hz
  have h' : z ∈ (A.between x y).trace := image_mono Ioo_subset_Icc_self hz
  obtain ⟨s, hs, rfl⟩ := (Lib.N15_1.trace_between_iff h z).1 h'
  exact ⟨s, ⟨(N17_2Step.firstTime_spec h.1).1.1.trans hs.1,
    hs.2.trans (N17_2Step.firstTime_spec h.2.1).1.2⟩, rfl⟩

/-- The side of the middle line in the chart of a lens based on the two walls. -/
theorem chart_side (k : ℝ) (f : Lens) (a b : Ray) (hf : f.based (fp k) (π/2) a)
    (hs : StripData (sheets (fp k) (π/2) a 0) (sheets (fp k) (3*π/2) b 0)
      (sheets (fp k) (π/2) a 1))
    (h1 : upSet (fun t => deck 1 (Ray.logPath ⊤ a t)) ⊆ upSet (Ray.logPath ⊤ b))
    (h0 : downSet (Ray.logPath ⊤ a) ⊆ downSet (Ray.logPath ⊤ b)) :
    MapsTo f.liftMap H (points f.dom) ∧ ∀ u ∈ points f.dom,
      (u ∈ upSet (Ray.logPath ⊤ b) ↔
        ∃ ζ ∈ H, f.liftMap ζ = u ∧ Reaches (f.transit (fp k) (3*π/2) b) ζ) := by
  have hinc : f.incident (sheets (fp k) (π/2) a 0) (sheets (fp k) (π/2) a 1) := hf.1
  have cross := (cells hs (pinOrder hs)).2 f hinc
  obtain ⟨hv, hcomp, hwl⟩ := hinc
  set a' := sheets (fp k) (π/2) a 0 with ha'
  set b' := sheets (fp k) (3*π/2) b 0 with hb'
  set c' := sheets (fp k) (π/2) a 1 with hc'
  set A := Ray.logPath ⊤ a with hAdef
  set B := Ray.logPath ⊤ b with hBdef
  set A1 := fun t => deck 1 (A t) with hA1def
  have hA : a'.pos = A := by
    funext t
    show deck 0 (A t) = A t
    simp [deck]
  have hB : b'.pos = B := by
    funext t
    show deck 0 (B t) = B t
    simp [deck]
  have hA1 : c'.pos = A1 := rfl
  have pa : ProperLine a'.pos := properLine_of_line hs.1
  have pb : ProperLine b'.pos := properLine_of_line hs.2.1
  have pc : ProperLine c'.pos := properLine_of_line hs.2.2.1
  have pA : ProperLine A := hA ▸ pa
  have pB : ProperLine B := hB ▸ pb
  have pA1 : ProperLine A1 := hA1 ▸ pc
  have cd := Lib.N29_7.chartData_of_walls hv pa pc hwl
  set g := InverseOn f.chart (closure half) with hgdef
  have hg : ∀ w ∈ closure half, g (f.chart w) = w := fun w hw => by
    have h := Classical.epsilon_spec
      (show ∃ x, x ∈ closure half ∧ f.chart x = f.chart w from ⟨w, hw, rfl⟩)
    exact cd.bij.injOn h.1 hw h.2
  have hg' : ∀ y ∈ closure f.room, g y ∈ closure half ∧ f.chart (g y) = y := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := cd.bij.surjOn hy
    rw [hg w hw]
    exact ⟨hw, rfl⟩
  have hgc : ContinuousOn g (closure f.room) := by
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
  set c := f.transit (fp k) (3*π/2) b with hcdef
  have htr : c.trace = g '' (b'.packedLine.trace ∩ closure f.room) := by
    have e : (b'.packedLine.between f.entry f.exit).trace =
        b'.packedLine.trace ∩ closure f.room := cross.2.1
    show ((b'.packedLine.between f.entry f.exit).map g).trace = _
    rw [Lib.N4_1.trace_map_compact (isClosed_closure (s := f.room)).isCompact
      (by rw [e]; exact inter_subset_right) hgc, e]
  have hHD : H ⊆ Lib.N29_7.chartDom := fun w hw =>
    Lib.N29_7.mem_chartDom.2 ⟨le_of_lt hw, fun h => by
      rw [h] at hw
      exact lt_irrefl (0 : ℝ) hw⟩
  have hH : ∀ w ∈ Lib.N29_7.chartDom, pt w ∈ closure half := by
    intro w hw
    have h : w ∈ closure H := by
      rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]
      exact (Lib.N29_7.mem_chartDom.1 hw).1
    exact map_mem_closure OnePoint.continuous_coe h fun z hz => mem_image_of_mem _ hz
  have key : ∀ w ∈ Lib.N29_7.chartDom, (w ∈ c.finiteTrace ↔ f.liftMap w ∈ range B) := by
    intro w hw
    have hc := hH w hw
    have hr : f.chart (pt w) ∈ closure f.room := cd.bij.mapsTo hc
    rw [← hB, ← mem_line b' pb, ← cd.packed_eq w hw]
    show pt w ∈ c.trace ↔ f.chart (pt w) ∈ b'.packedLine.trace
    rw [htr]
    constructor
    · rintro ⟨y, hy, e⟩
      rw [← e, (hg' y hy.2).2]
      exact hy.1
    · intro h
      exact ⟨_, ⟨h, hr⟩, hg _ hc⟩
  have hmap : MapsTo f.liftMap H (points f.dom) := by
    intro ζ hζ
    obtain ⟨u, hu, e⟩ := hv.1.2.2.1.mapsTo (mem_image_of_mem pt hζ)
    have e' : u = f.liftMap ζ := OnePoint.coe_injective e
    exact e' ▸ hu
  have hsurj : ∀ u ∈ points f.dom, ∃ ζ ∈ H, f.liftMap ζ = u := by
    intro u hu
    obtain ⟨_, ⟨ζ, hζ, rfl⟩, e⟩ := hv.1.2.2.1.surjOn (mem_image_of_mem pt hu)
    exact ⟨ζ, hζ, OnePoint.coe_injective e⟩
  refine ⟨hmap, fun u hu => ?_⟩
  obtain ⟨hUo, -, hUD, hcov, -⟩ := pB.sides
  by_cases huB : u ∈ range B
  · constructor
    · intro h
      have : u ∈ (range B)ᶜ := hcov ▸ Or.inl h
      exact absurd huB this
    · rintro ⟨ζ, hζ, rfl, hr⟩
      exact absurd ((key ζ (hHD hζ)).2 huB) hr.1.2
  obtain ⟨u₀, -, hy₀⟩ := hcomp
  have hW : points f.dom = connectedComponentIn (upSet a'.pos ∩ downSet c'.pos) u₀ := hy₀
  have hfr := gap_component_frontier pa pc u₀
  rw [← hW, hA, hA1] at hfr
  obtain ⟨hWo, hWg, hWfr⟩ := hfr
  rw [mem_upSet_iff_reaches pA pB pA1 h1 h0 hWo hWg hWfr hu huB]
  set W := points f.dom with hWdef
  obtain ⟨ζ, hζ, hζu⟩ := hsurj u hu
  have hζT : ζ ∉ c.finiteTrace := fun h => huB (hζu ▸ (key ζ (hHD hζ)).1 h)
  set C := connectedComponentIn (H \ c.finiteTrace) ζ with hCdef
  set D := connectedComponentIn (W \ range B) u with hDdef
  have hζC : ζ ∈ C := mem_connectedComponentIn ⟨hζ, hζT⟩
  have hCsub : C ⊆ H \ c.finiteTrace := connectedComponentIn_subset _ _
  have hCD : C ⊆ Lib.N29_7.chartDom := hCsub.trans (diff_subset.trans hHD)
  have hDW : D ⊆ W \ range B := connectedComponentIn_subset _ _
  have hDc : D ⊆ closure W := hDW.trans (diff_subset.trans subset_closure)
  let Ψ : ℂ → Sph := fun v => g (packed v)
  have hΨ : ∀ x ∈ H, Ψ (f.liftMap x) = pt x := fun x hx => by
    show g (packed (f.liftMap x)) = pt x
    rw [← cd.packed_eq x (hHD hx), hg _ (hH x (hHD hx))]
  have hpk : MapsTo packed (closure W) (closure f.room) := fun v hv' =>
    map_mem_closure Lib.N34_3.continuous_packed hv' fun z hz => mem_image_of_mem _ hz
  have hΨc : ContinuousOn Ψ (closure W) :=
    hgc.comp Lib.N34_3.continuous_packed.continuousOn hpk
  have himg : f.liftMap '' C = D := by
    apply Subset.antisymm
    · refine (isPreconnected_connectedComponentIn.image _
        (cd.f_cont.mono hCD)).subset_connectedComponentIn ⟨ζ, hζC, hζu⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hmap (hCsub hx).1, fun h => (hCsub hx).2 ((key x (hCD hx)).2 h)⟩
    · have hS : ((↑) : ℂ → Sph) '' {x | x ∈ H ∧ f.liftMap x ∈ D} = Ψ '' D := by
        ext y
        constructor
        · rintro ⟨x, ⟨hx, hxD⟩, rfl⟩
          exact ⟨_, hxD, hΨ x hx⟩
        · rintro ⟨v, hv', rfl⟩
          obtain ⟨x, hx, rfl⟩ := hsurj v (hDW hv').1
          exact ⟨x, ⟨hx, hv'⟩, (hΨ x hx).symm⟩
      have hSc : IsPreconnected {x | x ∈ H ∧ f.liftMap x ∈ D} := by
        rw [← OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image, hS]
        exact isPreconnected_connectedComponentIn.image _ (hΨc.mono hDc)
      have hζS : ζ ∈ {x | x ∈ H ∧ f.liftMap x ∈ D} :=
        ⟨hζ, show f.liftMap ζ ∈ D by rw [hζu]; exact mem_connectedComponentIn ⟨hu, huB⟩⟩
      have hSC : {x | x ∈ H ∧ f.liftMap x ∈ D} ⊆ C :=
        hSc.subset_connectedComponentIn hζS fun x hx =>
          ⟨hx.1, fun h => (hDW hx.2).2 ((key x (hHD hx.1)).1 h)⟩
      intro v hv'
      obtain ⟨x, hx, rfl⟩ := hsurj v (hDW hv').1
      exact ⟨x, hSC ⟨hx, hv'⟩, rfl⟩
  have pinch : ∀ y ∈ range A, y ∈ range A1 → y ∈ range B := by
    intro y hyA hyA1
    by_contra hn
    have : y ∈ upSet B ∪ downSet B := by rw [hcov]; exact hn
    obtain ⟨-, hDo, -⟩ := pB.sides
    rcases this with h | h
    · have := closure_mono h0 (pA.subset_closure_sides hyA).2
      obtain ⟨v, hvU, hvD⟩ := mem_closure_iff.1 this _ hUo h
      exact hUD.le_bot ⟨hvU, hvD⟩
    · have := closure_mono h1 (pA1.subset_closure_sides hyA1).1
      obtain ⟨v, hvD, hvU⟩ := mem_closure_iff.1 this _ hDo h
      exact hUD.le_bot ⟨hvU, hvD⟩
  constructor
  · rintro ⟨y, hyD, hyA1, hyB⟩
    have hyW : y ∈ closure W := closure_mono (hDW.trans diff_subset) hyD
    obtain ⟨w, hw, e⟩ := cd.bij.surjOn (hpk hyW)
    have hnAt : packed y ∉ a'.packedLine.trace := fun h =>
      hyB (pinch y (hA ▸ (mem_line a' pa _).1 h) hyA1)
    have hnW : y ∉ W := fun h => by
      have : y ∈ (range A1)ᶜ := by
        obtain ⟨-, -, -, hc1, -⟩ := pA1.sides
        exact hc1 ▸ Or.inr (hWg h)
      exact this hyA1
    have hx : ∃ x : ℝ, x < 0 ∧ w = pt (x : ℂ) := by
      have hcases : w = pole ∨ ∃ z : ℂ, 0 ≤ z.im ∧ w = pt z := by
        clear e
        induction w using OnePoint.rec with
        | infty => exact Or.inl rfl
        | coe z =>
          refine Or.inr ⟨z, ?_, rfl⟩
          have h : z ∈ closure H := by
            rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
            exact hw
          exact closure_minimal (s := H) (t := {z : ℂ | 0 ≤ z.im})
            (fun v (hv' : 0 < v.im) => hv'.le)
            (isClosed_le continuous_const Complex.continuous_im) h
      rcases hcases with h | ⟨z, him, rfl⟩
      · refine absurd (show packed y ∈ a'.packedLine.trace from ?_) hnAt
        rw [← e, h]
        exact hwl.1.2.1
      rcases him.lt_or_eq with h | h
      · obtain ⟨v, hvW, ev⟩ := hv.2.1 (mem_image_of_mem pt (show z ∈ H from h))
        have e' : v = y := Lib.N34_3.packed_injective (ev.trans e)
        exact absurd (e' ▸ hvW) hnW
      have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [← h])
      rcases lt_trichotomy z.re 0 with hn | hz0 | hp
      · exact ⟨z.re, hn, congrArg pt hz⟩
      · have z0 : z = 0 := by rw [hz, hz0, Complex.ofReal_zero]
        refine absurd (show packed y ∈ a'.packedLine.trace from ?_) hnAt
        rw [← e, z0]
        exact hwl.1.1
      · have m : f.chart (pt z) ∈ (a'.packedLine.between f.entry f.exit).openTrace := by
          rw [hwl.2.2.1]
          refine ⟨realPt z.re, ⟨z.re, show 0 < Side.right.sign * z.re by
            simpa [Side.sign] using hp, rfl⟩, ?_⟩
          exact congrArg (fun v => f.chart (pt v)) hz.symm
        exact absurd (e ▸ between_sub hwl.1 m) hnAt
    obtain ⟨x, hx, rfl⟩ := hx
    have hxD : (x : ℂ) ∈ Lib.N29_7.chartDom :=
      Lib.N29_7.mem_chartDom.2 ⟨by simp, Complex.ofReal_ne_zero.2 hx.ne⟩
    have hxy : f.liftMap x = y :=
      Lib.N34_3.packed_injective (by rw [← cd.packed_eq _ hxD]; exact e)
    refine ⟨ζ, hζ, hζu, ⟨hζ, hζT⟩, x, ?_, ⟨x, hx, rfl⟩, fun h => hyB (hxy ▸ (key _ hxD).1 h)⟩
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
    have h2 : Ψ y = pt (x : ℂ) := by
      show g (packed y) = _
      rw [← e, hg _ hw]
    have h3 : Ψ '' D ⊆ pt '' C := by
      rintro _ ⟨v, hv', rfl⟩
      rw [← himg] at hv'
      obtain ⟨x', hx', rfl⟩ := hv'
      exact ⟨x', hx', (hΨ x' (hCsub hx').1).symm⟩
    show pt (x : ℂ) ∈ closure (pt '' C)
    rw [← h2]
    exact closure_mono h3 (((hΨc y hyW).mono hDc).mem_closure_image hyD)
  · rintro ⟨ζ', hζ', hζ'u, -, _, hxC, ⟨x, hx, rfl⟩, hxT⟩
    have e : ζ' = ζ := by
      have h : pt ζ' = pt ζ := cd.bij.injOn (hH _ (hHD hζ')) (hH _ (hHD hζ))
        (by rw [cd.packed_eq _ (hHD hζ'), cd.packed_eq _ (hHD hζ), hζ'u, hζu])
      exact OnePoint.coe_injective h
    rw [e] at hxC
    have hxD : (x : ℂ) ∈ Lib.N29_7.chartDom :=
      Lib.N29_7.mem_chartDom.2 ⟨by simp, Complex.ofReal_ne_zero.2 hx.ne⟩
    have m : f.chart (pt (x : ℂ)) ∈ (c'.packedLine.between f.entry f.exit).openTrace := by
      rw [hwl.2.2.2]
      exact ⟨realPt x, ⟨x, show 0 < Side.left.sign * x by
        simpa [Side.sign] using hx, rfl⟩, rfl⟩
    have hy := between_sub hwl.2.1 m
    rw [cd.packed_eq _ hxD] at hy
    refine ⟨f.liftMap x, ?_, ?_, fun h => hxT ((key _ hxD).2 h)⟩
    · rw [← himg]
      exact ((cd.f_cont _ hxD).mono hCD).mem_closure_image hxC
    · rw [← hA1]
      exact (mem_line c' pc _).1 hy

end IGBlueprint.Lib.N34_4
