import IGBlueprint.S76WeldingData

/-!
# A code of the geometry of a bead

`Geom A w`: conditions on a curve `A` and a point `w` of a Polish space. `bead A w g` is then a
quantum bead with field `g` and with the geometry of `A` (`geometry_of_geom`), and every bead with
the geometry of `A` comes from such a `w` (`geom_of_geometry`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4Geom

/-- The closed half plane in the sphere. -/
abbrev K : Set Sph := closure half

instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

/-- The path, the two parameter intervals, the two banks and the chart. -/
abbrev Wit := C(Ioo (0:ℝ) 1, ℂ) × ((ℝ × ℝ) × (ℝ × ℝ)) × (C(ℝ, ℝ) × C(ℝ, ℝ)) × C(K, ℂ)

def sel {X : Type*} (x : X × X) (s : Side) : X := if s = .left then x.1 else x.2

def path (w : Wit) (t : ℝ) : ℂ := if h : t ∈ Ioo (0:ℝ) 1 then w.1 ⟨t, h⟩ else 0

def lo (w : Wit) (s : Side) : ℝ := (sel w.2.1 s).1
def hi (w : Wit) (s : Side) : ℝ := (sel w.2.1 s).2
def bk (w : Wit) (s : Side) : C(ℝ, ℝ) := sel w.2.2.1 s

lemma continuous_pt : Continuous pt := OnePoint.continuous_coe

lemma pole_mem : pole ∈ K := by
  have h1 : Tendsto (fun n : ℕ => ((n:ℝ)+1 : ℂ) * Complex.I) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have : (fun n : ℕ => ‖((n:ℝ)+1 : ℂ) * Complex.I‖) = fun n : ℕ => (n:ℝ)+1 := by
      funext n
      rw [norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_of_nonneg (by positivity)]
    rw [this]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => pt (((n:ℝ)+1 : ℂ) * Complex.I)) atTop (𝓝 pole) := by
    have h3 : Tendsto pt (coclosedCompact ℂ) (𝓝 pole) := OnePoint.tendsto_coe_infty
    rw [coclosedCompact_eq_cocompact] at h3
    exact h3.comp h1
  refine mem_closure_of_tendsto h2 (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)
  show 0 < (((n:ℝ)+1 : ℂ) * Complex.I).im
  simp
  positivity

lemma pt_mem {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ K := by
  have h1 : z ∈ closure H := by
    have : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
    rw [this]; exact hz
  exact image_closure_subset_closure_image continuous_pt ⟨z, h1, rfl⟩

lemma K_cases {x : Sph} (hx : x ∈ K) : x = pole ∨ ∃ z : ℂ, 0 ≤ z.im ∧ x = pt z := by
  have hc : IsClosed (pt '' {z : ℂ | 0 ≤ z.im} ∪ {pole}) := by
    refine isOpen_compl_iff.1 ?_
    have : (pt '' {z : ℂ | 0 ≤ z.im} ∪ {pole})ᶜ = pt '' {z : ℂ | z.im < 0} := by
      ext y
      induction y using OnePoint.rec with
      | infty => simp [pole, pt]
      | coe z => simp [pole, pt, not_le]
    rw [this]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
  have : K ⊆ pt '' {z : ℂ | 0 ≤ z.im} ∪ {pole} := by
    refine closure_minimal ?_ hc
    rintro _ ⟨z, hz, rfl⟩
    exact Or.inl ⟨z, le_of_lt (show 0 < z.im from hz), rfl⟩
  rcases this hx with ⟨z, hz, rfl⟩ | h
  · exact Or.inr ⟨z, hz, rfl⟩
  · exact Or.inl h

/-- A point of the closed half plane. -/
def kp (z : ℂ) : K := if h : pt z ∈ K then ⟨pt z, h⟩ else ⟨pole, pole_mem⟩

def chart (w : Wit) (z : ℂ) : ℂ := w.2.2.2 (kp z)

def dom (w : Wit) : Set ℂ := chart w '' H

def disk (A : Curve) (w : Wit) : Set Sph := beadProjection A '' dom w

def enter (w : Wit) : ℂ := beadWall (path w) .right (lo w .right)
def leave (w : Wit) : ℂ := beadWall (path w) .right (hi w .right)

def edge (s : Side) (x : ℝ) : ℂ := Complex.exp ((x:ℂ) + (if s = .left then π else 0)*Complex.I)

structure Geom (A : Curve) (w : Wit) : Prop where
  ends : (A.start = pt 0 ∧ A.finish = pole) ∨ (A.start = pole ∧ A.finish = pt 0)
  inj : InjOn (path w) (Ioo 0 1)
  lift : ∀ t ∈ Ioo (0:ℝ) 1, beadProjection A (path w t) = A.run t
  order : ∀ s, 0 < lo w s ∧ lo w s < hi w s ∧ hi w s < 1
  enter_eq : enter w = beadWall (path w) .left (lo w .left)
  leave_eq : leave w = beadWall (path w) .left (hi w .left)
  disj : ∀ s, Disjoint (beadWall (path w) s '' Ioo (lo w s) (hi w s))
    (beadWall (path w) s.opp '' Ioo 0 1)
  chart_inj : Function.Injective w.2.2.2
  holo : DifferentiableOn ℂ (chart w) H
  at_edge : ∀ s x, chart w (edge s x) = beadWall (path w) s (bk w s x)
  at_zero : chart w 0 = enter w
  at_pole : w.2.2.2 ⟨pole, pole_mem⟩ = leave w
  mono : ∀ s, StrictMono (bk w s)
  range_eq : ∀ s, range (bk w s) = Ioo (lo w s) (hi w s)
  proj_inj : InjOn (beadProjection A) (dom w)
  off : ∀ z ∈ dom w, beadProjection A z ∉ A.trace

def sphChart (w : Wit) (x : Sph) : Sph := if h : x ∈ K then pt (w.2.2.2 ⟨x, h⟩) else pt 0

def bead (A : Curve) (w : Wit) (g : Fld quantumStrip) : QuantumBead :=
  ⟨disk A w, fun x => beadProjection A (value (sphChart w (pt (Complex.exp (value x))))), g,
    fun s y => bk w s (if s = .left then -y else y)⟩

lemma kp_val {z : ℂ} (hz : 0 ≤ z.im) : (kp z : Sph) = pt z := by
  rw [kp, dif_pos (pt_mem hz)]

lemma isOpen_H : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

lemma H_im {z : ℂ} (hz : z ∈ H) : 0 ≤ z.im := le_of_lt (show 0 < z.im from hz)

lemma continuous_proj (A : Curve) : Continuous (beadProjection A) := by
  refine continuous_pt.comp (Complex.continuous_exp.comp ?_)
  split_ifs
  exacts [continuous_neg, continuous_id]

lemma isOpenMap_proj (A : Curve) : IsOpenMap (beadProjection A) := by
  refine OnePoint.isOpenEmbedding_coe.isOpenMap.comp (Complex.isOpenMap_exp.comp ?_)
  split_ifs
  exacts [(Homeomorph.neg ℂ).isOpenMap, IsOpenMap.id]

lemma proj_period (A : Curve) (z : ℂ) :
    beadProjection A (z + fullTurn * Complex.I) = beadProjection A z := by
  have h : (fullTurn : ℂ) * Complex.I = 2 * π * Complex.I := by
    unfold fullTurn; push_cast; ring
  unfold beadProjection
  split_ifs
  · rw [h, neg_add, Complex.exp_add, Complex.exp_neg (2 * π * Complex.I),
      Complex.exp_two_pi_mul_I, inv_one, mul_one]
  · rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma proj_wall (A : Curve) (w : Wit) (s : Side) (t : ℝ) :
    beadProjection A (beadWall (path w) s t) = beadProjection A (path w t) := by
  unfold beadWall
  split_ifs
  exacts [proj_period A _, rfl]

lemma sphChart_pt (w : Wit) {z : ℂ} (hz : 0 ≤ z.im) : sphChart w (pt z) = pt (chart w z) := by
  have h : kp z = ⟨pt z, pt_mem hz⟩ := dif_pos (pt_mem hz)
  rw [sphChart, dif_pos (pt_mem hz), chart, h]

lemma sphChart_pole (w : Wit) : sphChart w pole = pt (w.2.2.2 ⟨pole, pole_mem⟩) := by
  rw [sphChart, dif_pos pole_mem]

lemma continuousOn_chart (w : Wit) : ContinuousOn (chart w) {z : ℂ | 0 ≤ z.im} := by
  refine w.2.2.2.continuous.comp_continuousOn ?_
  rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
  have : (Subtype.val ∘ {z : ℂ | 0 ≤ z.im}.domRestrict kp) = fun z => pt z.1 := by
    funext z; exact kp_val z.2
  rw [this]
  exact continuous_pt.comp continuous_subtype_val

lemma image_sphChart (w : Wit) : sphChart w '' half = pt '' dom w := by
  rw [half, dom, image_image, image_image]
  exact image_congr fun z hz => sphChart_pt w (H_im hz)

variable {A : Curve} {w : Wit}

lemma chart_injOn (hg : Geom A w) : InjOn (chart w) H := by
  intro a ha b hb h
  have h1 := congrArg Subtype.val (hg.chart_inj h)
  rw [kp_val (H_im ha), kp_val (H_im hb)] at h1
  exact OnePoint.coe_injective h1

lemma isOpen_dom (hg : Geom A w) : IsOpen (dom w) := by
  have hI : (Complex.I : ℂ) ∈ H := show 0 < Complex.I.im by simp
  have h2I : (2 * Complex.I : ℂ) ∈ H := show 0 < (2 * Complex.I).im by simp
  rcases AnalyticOnNhd.is_constant_or_isOpen (hg.holo.analyticOnNhd isOpen_H)
      (convex_halfSpace_im_gt 0).isPreconnected with ⟨c, hc⟩ | h
  · have := chart_injOn hg hI h2I ((hc _ hI).trans (hc _ h2I).symm)
    have := congrArg Complex.im this
    simp at this
  · exact h H subset_rfl isOpen_H

lemma isConnected_dom (hg : Geom A w) : IsConnected (dom w) := by
  have hI : (Complex.I : ℂ) ∈ H := show 0 < Complex.I.im by simp
  have hH : IsConnected H := ⟨⟨_, hI⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
  exact hH.image _ hg.holo.continuousOn

lemma trace_wall (hg : Geom A w) (s : Side) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    beadProjection A (beadWall (path w) s t) ∈ A.trace := by
  rw [proj_wall, hg.lift t ht]
  exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩

lemma closure_disk (hg : Geom A w) : closure (disk A w) ⊆ disk A w ∪ A.trace := by
  have hc : IsClosed (beadProjection A '' range w.2.2.2) :=
    ((isCompact_range w.2.2.2.continuous).image (continuous_proj A)).isClosed
  have hsub : disk A w ⊆ beadProjection A '' range w.2.2.2 := by
    refine image_mono ?_
    rintro _ ⟨z, _, rfl⟩
    exact ⟨_, rfl⟩
  refine (closure_minimal hsub hc).trans ?_
  rintro _ ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  have hin : ∀ s t, t ∈ Ioo (lo w s) (hi w s) → t ∈ Ioo (0:ℝ) 1 := fun s t ht =>
    ⟨(hg.order s).1.trans ht.1, ht.2.trans (hg.order s).2.2⟩
  rcases K_cases hx with rfl | ⟨z, hz, rfl⟩
  · right
    rw [hg.at_pole]
    exact trace_wall hg _ ⟨(hg.order .right).1.trans (hg.order .right).2.1, (hg.order .right).2.2⟩
  have hk : w.2.2.2 ⟨pt z, hx⟩ = chart w z := by
    rw [chart, show kp z = ⟨pt z, hx⟩ from dif_pos hx]
  rw [hk]
  rcases hz.lt_or_eq with hz | hz
  · exact Or.inl ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  right
  have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← hz])
  have hedge : ∀ s x, beadProjection A (chart w (edge s x)) ∈ A.trace := by
    intro s x
    rw [hg.at_edge]
    refine trace_wall hg _ (hin s _ ?_)
    rw [← hg.range_eq]; exact ⟨x, rfl⟩
  rcases lt_trichotomy z.re 0 with h | h | h
  · have : edge .left (Real.log (-z.re)) = z := by
      rw [edge, if_pos rfl, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
        Real.exp_log (neg_pos.2 h), Complex.ofReal_neg, mul_neg_one, neg_neg]
      exact hzr.symm
    rw [← this]; exact hedge _ _
  · rw [hzr, h, Complex.ofReal_zero, hg.at_zero]
    exact trace_wall hg _ ⟨(hg.order .right).1,
      (hg.order .right).2.1.trans (hg.order .right).2.2⟩
  · have : edge .right (Real.log z.re) = z := by
      rw [edge, if_neg (by decide), Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_exp,
        Real.exp_log h]
      exact hzr.symm
    rw [← this]; exact hedge _ _

lemma disk_comp (hg : Geom A w) : disk A w ∈ componentsOf A.traceᶜ := by
  have hopen : IsOpen (disk A w) := isOpenMap_proj A _ (isOpen_dom hg)
  have hconn : IsConnected (disk A w) :=
    (isConnected_dom hg).image _ (continuous_proj A).continuousOn
  have hsub : disk A w ⊆ A.traceᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    exact hg.off z hz
  obtain ⟨z, hz⟩ := hconn.nonempty
  refine ⟨z, hsub hz, (hconn.isPreconnected.subset_connectedComponentIn hz hsub).antisymm ?_⟩
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hopen
    ⟨z, mem_connectedComponentIn (hsub hz), hz⟩ ?_
  rintro y ⟨hy, hyc⟩
  exact (closure_disk hg hy).resolve_right (connectedComponentIn_subset _ _ hyc)

theorem geometry_of_geom (hg : Geom A w) (γ : ℝ) (g : Fld quantumStrip) :
    (bead A w g).geometry A := by
  have hopen : IsOpen (dom w) := isOpen_dom hg
  have hval : ∀ z : ℂ, 0 ≤ z.im → value (sphChart w (pt z)) = chart w z := fun z hz => by
    rw [sphChart_pt w hz]; rfl
  refine ⟨hg.ends, path w, lo w, hi w, dom w, sphChart w, ?_, hg.inj, hg.lift, hg.order, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (Ioo (0:ℝ) 1).domRestrict (path w) = w.1 := by
      funext t; exact dif_pos t.2
    rw [this]; exact w.1.continuous
  have hstrip : StripChart (sphChart w) (pt '' dom w) (pt (enter w)) (pt (leave w)) := by
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩
    · exact OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_H
    · have hI : (Complex.I : ℂ) ∈ H := show 0 < Complex.I.im by simp
      exact IsConnected.image ⟨⟨_, hI⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩ pt
        continuous_pt.continuousOn
    · exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hopen
    · exact (isConnected_dom hg).image pt continuous_pt.continuousOn
    · rw [← image_sphChart]
      refine InjOn.bijOn_image ?_
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
      rw [sphChart_pt w (H_im ha), sphChart_pt w (H_im hb)] at h
      rw [chart_injOn hg ha hb (OnePoint.coe_injective h)]
    · rw [continuousOn_iff_continuous_domRestrict]
      have : half.domRestrict (sphChart w) = fun x => pt (w.2.2.2 ⟨x.1, subset_closure x.2⟩) := by
        funext x; exact dif_pos (subset_closure x.2)
      rw [this]
      exact continuous_pt.comp (w.2.2.2.continuous.comp (continuous_subtype_val.subtype_mk _))
    · rintro z ⟨z', hz', hzz⟩ _
      obtain rfl : z' = z := OnePoint.coe_injective hzz
      have he : localCoord (sphChart w) =ᶠ[𝓝 z'] chart w := by
        filter_upwards [isOpen_H.mem_nhds hz'] with y hy
        exact hval y (H_im hy)
      exact (hg.holo.differentiableAt (isOpen_H.mem_nhds hz')).congr_of_eventuallyEq he
    · rw [continuousOn_iff_continuous_domRestrict]
      have : K.domRestrict (sphChart w) = fun x => pt (w.2.2.2 x) := by
        funext x; exact dif_pos x.2
      show Continuous (K.domRestrict (sphChart w))
      rw [this]
      exact continuous_pt.comp w.2.2.2.continuous
    · show sphChart w (pt 0) = pt (enter w)
      rw [sphChart_pt w (z := 0) (by simp), hg.at_zero]
    · rw [sphChart_pole, hg.at_pole]
    · intro x hx y hy h
      rw [sphChart, sphChart, dif_pos hx, dif_pos hy] at h
      exact congrArg Subtype.val (hg.chart_inj (OnePoint.coe_injective h))
  refine ⟨hg.enter_eq, hg.leave_eq, hg.disj, hstrip, ?_, disk_comp hg, ?_, ?_⟩
  · exact hg.proj_inj.bijOn_image
  · intro z _
    rfl
  · intro s
    refine ⟨bk w s, (bk w s).continuous, hg.mono s, hg.range_eq s, fun y => rfl, fun x => ?_⟩
    have him : 0 ≤ (edge s x).im := by
      unfold edge
      rw [Complex.exp_im]
      cases s <;> simp [Real.sin_pi, Real.exp_nonneg]
    show sphChart w (pt (edge s x)) = _
    rw [sphChart_pt w him, hg.at_edge]

theorem geom_of_geometry {A : Curve} {B : QuantumBead} (h : B.geometry A) :
    ∃ w : Wit, Geom A w ∧ B.openDisk = disk A w ∧ ∀ s y, B.bank s y =
      bk w s (if s = .left then -y else y) := by
  obtain ⟨hends, p, a, b, U, F, hpc, hpi, hlift, hord, henter, hleave, hdisj, hstrip, hbij,
    hcomp, _, hbank⟩ := h
  obtain ⟨⟨⟨⟨_, _, hFbij, _, hFd⟩, hFc⟩, hF0, hFp⟩, hFinj⟩ := hstrip
  choose u huc hum hur hbk hat using hbank
  have hFfin : ∀ x ∈ K, F x = pt (value (F x)) := by
    intro x hx
    suffices ∃ y : ℂ, F x = pt y by
      obtain ⟨y, hy⟩ := this; rw [hy]; rfl
    rcases K_cases hx with rfl | ⟨z, hz, rfl⟩
    · exact ⟨_, hFp⟩
    rcases hz.lt_or_eq with hz | hz
    · obtain ⟨y, _, hy⟩ := hFbij.mapsTo (show pt z ∈ half from ⟨z, hz, rfl⟩)
      exact ⟨y, hy.symm⟩
    have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← hz])
    rcases lt_trichotomy z.re 0 with h | h | h
    · have : Complex.exp ((Real.log (-z.re) : ℂ) + (π:ℝ) * Complex.I) = z := by
        rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
          Real.exp_log (neg_pos.2 h), Complex.ofReal_neg, mul_neg_one, neg_neg]
        exact hzr.symm
      have h2 := hat .left (Real.log (-z.re))
      rw [if_pos rfl, this] at h2
      exact ⟨_, h2⟩
    · rw [hzr, h, Complex.ofReal_zero]; exact ⟨_, hF0⟩
    · have : Complex.exp ((Real.log z.re : ℂ) + ((0:ℝ):ℂ) * Complex.I) = z := by
        rw [Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_exp, Real.exp_log h]
        exact hzr.symm
      have h2 := hat .right (Real.log z.re)
      rw [if_neg (by decide), this] at h2
      exact ⟨_, h2⟩
  have hfc : Continuous fun x : K => value (F x.1) := by
    have h1 : Continuous fun x : K => F x.1 := continuousOn_iff_continuous_domRestrict.1 hFc
    refine (OnePoint.isOpenEmbedding_coe.toIsEmbedding).continuous_iff.2 ?_
    have : (OnePoint.some ∘ fun x : K => value (F x.1)) = fun x : K => F x.1 := by
      funext x; exact (hFfin x.1 x.2).symm
    rw [this]; exact h1
  let w : Wit := (⟨(Ioo (0:ℝ) 1).domRestrict p, continuousOn_iff_continuous_domRestrict.1 hpc⟩,
    ((a .left, b .left), (a .right, b .right)), (⟨u .left, huc .left⟩, ⟨u .right, huc .right⟩),
    ⟨fun x : K => value (F x.1), hfc⟩)
  have hp : EqOn (path w) p (Ioo 0 1) := fun t ht => dif_pos ht
  have hlo : ∀ s, lo w s = a s := fun s => by cases s <;> rfl
  have hhi : ∀ s, hi w s = b s := fun s => by cases s <;> rfl
  have hbkw : ∀ s x, bk w s x = u s x := fun s x => by cases s <;> rfl
  have hchart : ∀ z : ℂ, 0 ≤ z.im → chart w z = value (F (pt z)) := fun z hz => by
    show value (F (kp z).1) = _
    rw [kp_val hz]
  have hwall : ∀ s, ∀ t ∈ Ioo (0:ℝ) 1, beadWall (path w) s t = beadWall p s t := fun s t ht => by
    unfold beadWall; rw [hp ht]
  have hin : ∀ s, a s ∈ Ioo (0:ℝ) 1 ∧ b s ∈ Ioo (0:ℝ) 1 := fun s =>
    ⟨⟨(hord s).1, (hord s).2.1.trans (hord s).2.2⟩,
      ⟨(hord s).1.trans (hord s).2.1, (hord s).2.2⟩⟩
  have henterw : enter w = beadWall p .right (a .right) := by
    rw [enter, hlo, hwall _ _ (hin _).1]
  have hleavew : leave w = beadWall p .right (b .right) := by
    rw [leave, hhi, hwall _ _ (hin _).2]
  have hdom : dom w = U := by
    have h1 : sphChart w '' half = F '' half := by
      refine image_congr fun x hx => ?_
      have hx' : x ∈ K := subset_closure hx
      rw [sphChart, dif_pos hx']
      exact (hFfin x hx').symm
    rw [image_sphChart, hFbij.image_eq] at h1
    exact OnePoint.coe_injective.image_injective h1
  have hedge : ∀ s x, 0 ≤ (edge s x).im := fun s x => by
    unfold edge
    rw [Complex.exp_im]
    cases s <;> simp [Real.sin_pi, Real.exp_nonneg]
  have hdisk : B.openDisk = disk A w := by
    rw [disk, hdom, hbij.image_eq]
  refine ⟨w, ?_, hdisk, fun s y => by rw [hbk, hbkw]⟩
  refine
    { ends := hends
      inj := hpi.congr hp.symm
      lift := fun t ht => by rw [hp ht]; exact hlift t ht
      order := fun s => by rw [hlo, hhi]; exact hord s
      enter_eq := by rw [henterw, hlo, hwall _ _ (hin _).1]; exact henter
      leave_eq := by rw [hleavew, hhi, hwall _ _ (hin _).2]; exact hleave
      disj := ?_
      chart_inj := ?_
      holo := ?_
      at_edge := ?_
      at_zero := by rw [hchart 0 (by simp), henterw, hF0]; rfl
      at_pole := by
        show value (F pole) = _
        rw [hleavew, hFp]; rfl
      mono := fun s => by
        have : ⇑(bk w s) = u s := funext (hbkw s)
        rw [this]; exact hum s
      range_eq := fun s => by
        have : ⇑(bk w s) = u s := funext (hbkw s)
        rw [this, hlo, hhi]; exact hur s
      proj_inj := hdom ▸ hbij.injOn
      off := fun z hz => ?_ }
  · intro s
    have h1 : beadWall (path w) s '' Ioo (lo w s) (hi w s) = beadWall p s '' Ioo (a s) (b s) := by
      rw [hlo, hhi]
      exact image_congr fun t ht => hwall _ _ ⟨(hord s).1.trans ht.1, ht.2.trans (hord s).2.2⟩
    have h2 : beadWall (path w) s.opp '' Ioo 0 1 = beadWall p s.opp '' Ioo 0 1 :=
      image_congr fun t ht => hwall _ _ ht
    rw [h1, h2]; exact hdisj s
  · intro x y h
    have h' : value (F x.1) = value (F y.1) := h
    refine Subtype.ext (hFinj x.2 y.2 ?_)
    rw [hFfin x.1 x.2, hFfin y.1 y.2, h']
  · intro z hz
    have he : localCoord F =ᶠ[𝓝 z] chart w := by
      filter_upwards [isOpen_H.mem_nhds hz] with y hy
      exact (hchart y (H_im hy)).symm
    have hzU : pt z ∈ half := ⟨z, hz, rfl⟩
    have hne : F (pt z) ≠ pole := by
      rw [hFfin _ (subset_closure hzU)]; exact OnePoint.coe_ne_infty _
    exact ((hFd z hzU hne).congr_of_eventuallyEq he.symm).differentiableWithinAt
  · intro s x
    have h2 := hat s x
    have ht : u s x ∈ Ioo (a s) (b s) := by rw [← hur s]; exact ⟨x, rfl⟩
    rw [hchart _ (hedge s x), hbkw, hwall _ _ ⟨(hord s).1.trans ht.1, ht.2.trans (hord s).2.2⟩]
    unfold edge
    rw [h2]
    rfl
  · have : beadProjection A z ∈ B.openDisk := by
      rw [hdisk]; exact ⟨z, hz, rfl⟩
    obtain ⟨y, hy, he⟩ := hcomp
    rw [he] at this
    exact connectedComponentIn_subset _ _ this

end IGBlueprint.Lib.N76_4Geom
