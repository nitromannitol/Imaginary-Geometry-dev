import IGBlueprint.Lib.N6_4Transfer
import IGBlueprint.Lib.N6_4LensArg
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N6_6Region
import IGBlueprint.Lib.N5_3GeneralPaste

/-! Node 6.4, the changed pockets of two holders with the same end arcs. The
changed pockets have corresponding holder times, the same entry, exit and
base. In the right normalized chart of the first pocket the points carried to
the middle portions form a compact set missing the closed positive ray, and a
preconnected set of the half-plane avoiding it and reaching the base lies in the
window of the second changed pocket. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib

/-! ### The right normalization -/

theorem toRight_left : Side.toRight .left = mirror := rfl

theorem toRight_right : Side.toRight .right = id := rfl

theorem continuous_toRight (s : Side) : Continuous s.toRight := (N1_1.iso_toRight s).continuous

theorem toRight_mem_half (s : Side) {x : Sph} (hx : x ∈ half) : s.toRight x ∈ half := by
  cases s
  · exact (N5_4.mirror_mem_half_iff x).2 hx
  · exact hx

theorem mapsTo_toRight (s : Side) : MapsTo s.toRight (closure half) (closure half) :=
  fun _ hx => map_mem_closure (continuous_toRight s) hx fun _ hy => toRight_mem_half s hy

theorem image_toRight_half (s : Side) : s.toRight '' half = half := by
  refine Subset.antisymm (fun _ ⟨x, hx, e⟩ => e ▸ toRight_mem_half s hx) fun x hx =>
    ⟨s.toRight x, toRight_mem_half s hx, N1_1.toRight_invol s x⟩

theorem injective_toRight (s : Side) : Function.Injective s.toRight :=
  fun x y h => by rw [← N1_1.toRight_invol s x, h, N1_1.toRight_invol s y]

theorem toRight_realPt (s : Side) (y : ℝ) : s.toRight (realPt y) = realPt (s.sign * y) := by
  cases s
  · rw [toRight_left, N5_4.mirror_realPt]
    simp [Side.sign]
  · simp [toRight_right, Side.sign]

theorem toRight_pole (s : Side) : s.toRight pole = pole := by
  cases s <;> rfl

theorem toRight_pt_zero (s : Side) : s.toRight (pt 0) = pt 0 := by
  cases s
  · exact N5_4.mirror_pt_zero
  · rfl

theorem sign_mul_self (s : Side) : s.sign * s.sign = 1 := by
  cases s <;> norm_num [Side.sign]

theorem opp_sign (s : Side) : s.opp.sign = -s.sign := by
  cases s <;> norm_num [Side.opp, Side.sign]

/-- The right normalized chart of a pocket. -/
def nchart (p : Pocket) : SphereMap := p.chart ∘ p.side.toRight

variable {c : Curve} {p : Pocket}

theorem nchart_cont (hp : p.ofChord c) : ContinuousOn (nchart p) (closure half) :=
  hp.2.2.2.2.1.1.1.2.comp (continuous_toRight _).continuousOn (mapsTo_toRight _)

theorem nchart_inj (hp : p.ofChord c) : InjOn (nchart p) (closure half) :=
  hp.2.2.2.2.1.2.comp (injective_toRight _).injOn (mapsTo_toRight _)

theorem nchart_half (hp : p.ofChord c) : nchart p '' half = onSphere p.dom := by
  rw [nchart, image_comp, image_toRight_half]
  exact N9_8.image_half hp

theorem nchart_mem_dom (hp : p.ofChord c) {x : Sph} (hx : x ∈ half) : nchart p x ∈ onSphere p.dom :=
  nchart_half hp ▸ mem_image_of_mem _ hx

theorem nchart_zero (hp : p.ofChord c) : nchart p (pt 0) = c.run p.first := by
  show p.chart (p.side.toRight (pt 0)) = _
  rw [toRight_pt_zero]
  exact hp.2.2.2.2.1.1.2.1

theorem nchart_pole (hp : p.ofChord c) : nchart p pole = c.run p.last := by
  show p.chart (p.side.toRight pole) = _
  rw [toRight_pole]
  exact hp.2.2.2.2.1.1.2.2

theorem nchart_base {y : ℝ} (hy : 0 < y) : nchart p (realPt y) ∈ p.base := by
  show p.chart (p.side.toRight (realPt y)) ∈ bank p.chart p.side
  rw [toRight_realPt]
  refine mem_image_of_mem _ ⟨p.side.sign * y, ?_, rfl⟩
  show 0 < p.side.sign * (p.side.sign * y)
  rw [← mul_assoc, sign_mul_self, one_mul]
  exact hy

theorem nchart_arc (hp : p.ofChord c) {y : ℝ} (hy : y < 0) :
    nchart p (realPt y) ∈ (p.arc c).openTrace := by
  rw [← hp.2.2.2.2.2.2.2.1]
  show p.chart (p.side.toRight (realPt y)) ∈ bank p.chart p.side.opp
  rw [toRight_realPt]
  refine mem_image_of_mem _ ⟨p.side.sign * y, ?_, rfl⟩
  show 0 < p.side.opp.sign * (p.side.sign * y)
  rw [opp_sign, ← mul_assoc, neg_mul, sign_mul_self]
  linarith

/-! ### Escape to the pole in the closed half-plane -/

theorem far_escape_bar {F : SphereMap} (hF : ContinuousWithinAt F (closure half) pole)
    {T : Set Sph} (hT : IsClosed T) (hp : F pole ∉ T) :
    ∃ R : ℝ, ∀ y : ℂ, 0 ≤ y.im → R < ‖y‖ → F (pt y) ∉ T := by
  have h1 : F ⁻¹' Tᶜ ∈ 𝓝[closure half] pole := hF (hT.isOpen_compl.mem_nhds hp)
  obtain ⟨U, hUo, hpU, hUs⟩ := mem_nhdsWithin.1 h1
  have hU' : U ∈ 𝓝 (OnePoint.infty : Sph) := hUo.mem_nhds hpU
  rw [OnePoint.nhds_infty_eq] at hU'
  have hc : ((↑) : ℂ → Sph) ⁻¹' U ∈ Filter.cocompact ℂ := by
    rw [← Filter.coclosedCompact_eq_cocompact]
    exact (Filter.mem_sup.1 hU').1
  obtain ⟨C, hC, hCU⟩ := Filter.mem_cocompact.1 hc
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  refine ⟨R, fun y hy hn => ?_⟩
  have hyC : y ∉ C := fun h => by
    have := hR h
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  exact hUs ⟨hCU hyC, N14_1.mem_closure_half_of_im hy⟩

/-! ### The bad set -/

/-- The points of the closed half-plane carried into a set. -/
def badSet (χ : SphereMap) (T : Set Sph) : Set ℂ := {y : ℂ | 0 ≤ y.im ∧ χ (pt y) ∈ T}

theorem continuousOn_comp_pt {χ : SphereMap} (hχ : ContinuousOn χ (closure half)) :
    ContinuousOn (χ ∘ pt) {y : ℂ | 0 ≤ y.im} :=
  hχ.comp OnePoint.continuous_coe.continuousOn fun _ hy => N14_1.mem_closure_half_of_im hy

theorem isCompact_badSet {χ : SphereMap} (hχ : ContinuousOn χ (closure half)) {T : Set Sph}
    (hT : IsClosed T) (hp : χ pole ∉ T) : IsCompact (badSet χ T) := by
  have hcl : IsClosed (badSet χ T) :=
    (continuousOn_comp_pt hχ).preimage_isClosed_of_isClosed
      (isClosed_le continuous_const Complex.continuous_im) hT
  obtain ⟨R, hR⟩ := far_escape_bar (hχ pole N17_2Chart.pole_mem) hT hp
  refine Metric.isCompact_of_isClosed_isBounded hcl (Metric.isBounded_closedBall (x := (0 : ℂ))
    (r := R) |>.subset fun y hy => ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hR y hy.1 (not_le.1 h) hy.2

/-! ### The changed pockets -/

variable {s : Side} {d : Curve} (E : EndsData s c d) {q : Pocket}

theorem phi_contact {t : ℝ} (ht : t ∈ Icc 0 E.a) (hc : t ∈ N5_3.sideContacts s c) :
    E.φ t ∈ N5_3.sideContacts s d := by
  have hm := E.φmaps ht
  refine ⟨⟨hm.1, hm.2.trans E.u_le_one⟩, ?_⟩
  show d.run (E.φ t) ∈ N5_3.sideShore s
  rw [E.φrun t ht]
  exact hc.2

theorem psi_contact {t : ℝ} (ht : t ∈ Icc E.b 1) (hc : t ∈ N5_3.sideContacts s c) :
    E.ψ t ∈ N5_3.sideContacts s d := by
  have hm := E.ψmaps ht
  refine ⟨⟨E.hu.le.trans (E.huv.trans hm.1), hm.2⟩, ?_⟩
  show d.run (E.ψ t) ∈ N5_3.sideShore s
  rw [E.ψrun t ht]
  exact hc.2

section Changed

variable (hc : c.Simple ∧ halfChord c) (hd : d.Simple ∧ halfChord d)
  (hp : p.ofChord c) (hps : p.side = s) (hpa : p.first < E.a) (hpb : E.b < p.last)
  (hq : q.ofChord d) (hqs : q.side = s) (hqu : q.first < E.u) (hqv : E.v < q.last)
include hc hd hp hps hpa hpb hq hqs hqu hqv

/-- The changed pockets begin at corresponding times. -/
theorem first_eq : q.first = E.φ p.first := by
  obtain ⟨hpf, -⟩ := N5_3.side_contacts hp hps
  obtain ⟨hqf, -⟩ := N5_3.side_contacts hq hqs
  have hp0 : p.first ∈ Icc 0 E.a := ⟨hp.1, hpa.le⟩
  have hφlt : E.φ p.first < E.u := by
    rw [← E.φa]
    exact E.φmono hp0 ⟨E.ha.le, le_rfl⟩ hpa
  have hφc := phi_contact E hp0 hpf
  obtain ⟨t, ht, hφt⟩ := E.φsurj ⟨hq.1, hqu.le⟩
  have htc : t ∈ N5_3.sideContacts s c := by
    refine ⟨⟨ht.1, ht.2.trans E.a_le_one⟩, ?_⟩
    show c.run t ∈ N5_3.sideShore s
    rw [← E.φrun t ht, hφt]
    exact hqf.2
  have hta : t < E.a := by
    rcases lt_or_eq_of_le ht.2 with h | h
    · exact h
    · exfalso
      rw [h, E.φa] at hφt
      linarith
  apply le_antisymm
  · have htp : t ≤ p.first := by
      by_contra h
      push Not at h
      exact disjoint_left.1 (N5_3.gap_side hc hp hps) ⟨h, by linarith [E.hab]⟩ htc
    rw [← hφt]
    exact E.φmono.monotoneOn ht hp0 htp
  · by_contra h
    push Not at h
    exact disjoint_left.1 (N5_3.gap_side hd hq hqs) ⟨h, by linarith [E.huv]⟩ hφc

/-- The changed pockets end at corresponding times. -/
theorem last_eq : q.last = E.ψ p.last := by
  obtain ⟨-, hpl⟩ := N5_3.side_contacts hp hps
  obtain ⟨-, hql⟩ := N5_3.side_contacts hq hqs
  have hp1 : p.last ∈ Icc E.b 1 := ⟨hpb.le, hp.2.2.1⟩
  have hψgt : E.v < E.ψ p.last := by
    rw [← E.ψb]
    exact E.ψmono ⟨le_rfl, E.hb.le⟩ hp1 hpb
  have hψc := psi_contact E hp1 hpl
  obtain ⟨t, ht, hψt⟩ := E.ψsurj ⟨hqv.le, hq.2.2.1⟩
  have htc : t ∈ N5_3.sideContacts s c := by
    refine ⟨⟨E.ha.le.trans (E.hab.trans ht.1), ht.2⟩, ?_⟩
    show c.run t ∈ N5_3.sideShore s
    rw [← E.ψrun t ht, hψt]
    exact hql.2
  have htb : E.b < t := by
    rcases lt_or_eq_of_le ht.1 with h | h
    · exact h
    · exfalso
      rw [← h, E.ψb] at hψt
      linarith
  apply le_antisymm
  · by_contra h
    push Not at h
    exact disjoint_left.1 (N5_3.gap_side hd hq hqs) ⟨by linarith [E.huv], h⟩ hψc
  · have htp : p.last ≤ t := by
      by_contra h
      push Not at h
      exact disjoint_left.1 (N5_3.gap_side hc hp hps) ⟨by linarith [E.hab], h⟩ htc
    rw [← hψt]
    exact E.ψmono.monotoneOn hp1 ht htp

theorem run_first_eq : d.run q.first = c.run p.first := by
  rw [first_eq E hc hd hp hps hpa hpb hq hqs hqu hqv, E.φrun _ ⟨hp.1, hpa.le⟩]

theorem run_last_eq : d.run q.last = c.run p.last := by
  rw [last_eq E hc hd hp hps hpa hpb hq hqs hqu hqv, E.ψrun _ ⟨hpb.le, hp.2.2.1⟩]

/-- **The changed pockets have the same base.** -/
theorem base_eq : p.base = q.base := by
  have h1 := N5_3.height_base hc hp hps
  have h2 := N5_3.height_base hd hq hqs
  rw [run_first_eq E hc hd hp hps hpa hpb hq hqs hqu hqv,
    run_last_eq E hc hd hp hps hpa hpb hq hqs hqu hqv] at h2
  exact (N5_3.shore_height_inj.image_eq_image_iff (N5_3.side_base hp hps)
    (N5_3.side_base hq hqs)).1 (h1.trans h2.symm)

end Changed

/-- The middle portions. -/
def midSet (E : EndsData s c d) : Set Sph := c.run '' Icc E.a E.b ∪ d.run '' Icc E.u E.v

theorem isClosed_midSet : IsClosed (midSet E) :=
  ((isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run c).mono
    (Icc_subset_Icc E.ha.le E.hb.le))).union
    (isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run d).mono
    (Icc_subset_Icc E.hu.le E.hv.le)))).isClosed

theorem midSet_shore : Disjoint (midSet E) (N5_3.sideShore s) :=
  disjoint_union_left.2 ⟨E.midc, E.midd⟩

theorem nchart_nonneg_shore (hp : p.ofChord c) (hps : p.side = s) {y : ℝ} (hy : 0 ≤ y) :
    nchart p (realPt y) ∈ N5_3.sideShore s := by
  rcases hy.lt_or_eq with h | h
  · exact N5_3.side_base hp hps (nchart_base h)
  · rw [← h, show realPt 0 = pt 0 by simp [realPt], nchart_zero hp]
    exact (N5_3.side_contacts hp hps).1.2

/-- **The bad set of the first changed pocket** is compact and misses the
closed positive ray. -/
theorem badSet_props (hp : p.ofChord c) (hps : p.side = s) :
    IsCompact (badSet (nchart p) (midSet E)) ∧ (∀ w ∈ badSet (nchart p) (midSet E), 0 ≤ w.im) ∧
      ∀ x : ℝ, 0 ≤ x → (x : ℂ) ∉ badSet (nchart p) (midSet E) := by
  refine ⟨isCompact_badSet (nchart_cont hp) (isClosed_midSet E) fun h => ?_, fun w hw => hw.1,
    fun x hx hb => ?_⟩
  · rw [nchart_pole hp] at h
    exact disjoint_left.1 (midSet_shore E) h (N5_3.side_contacts hp hps).2.2
  · exact disjoint_left.1 (midSet_shore E) hb.2 (nchart_nonneg_shore hp hps hx)

/-! ### The shared window -/

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

/-- **The shared window.** A preconnected set of the half-plane whose chart image
avoids the middle portion of the second chord and which reaches a base point lies,
in the chart of the first changed pocket, in the window of the second. -/
theorem shared_dom (hc : c.Simple ∧ halfChord c) (hd : d.Simple ∧ halfChord d)
    (hp : p.ofChord c) (hps : p.side = s) (hpa : p.first < E.a) (hpb : E.b < p.last)
    (hq : q.ofChord d) (hqs : q.side = s) (hqu : q.first < E.u) (hqv : E.v < q.last)
    {L : Set ℂ} (hLH : L ⊆ QuantumZipper.H) (hLc : IsPreconnected L)
    (hLK : ∀ y ∈ L, nchart p (pt y) ∉ d.run '' Icc E.u E.v) {y₀ : ℝ} (hy₀ : 0 < y₀)
    (hy₀L : (y₀ : ℂ) ∈ closure L) :
    ∀ y ∈ L, nchart p (pt y) ∈ onSphere q.dom := by
  -- the chart values in complex coordinates
  have hval : ∀ y ∈ L, pt (localCoord (nchart p) y) = nchart p (pt y) ∧
      localCoord (nchart p) y ∈ points p.dom := fun y hy => by
    obtain ⟨y', hy', e⟩ := nchart_mem_dom hp (N17_2Chart.mem_half.2 (hLH hy))
    refine ⟨?_, ?_⟩
    · show pt (value (nchart p (pt y))) = _
      rw [← e]
      rfl
    · show value (nchart p (pt y)) ∈ _
      rw [← e]
      exact hy'
  set S := localCoord (nchart p) '' L with hS
  have hSc : IsPreconnected S := by
    refine hLc.image _ fun y hy => ?_
    have h1 : ContinuousWithinAt (nchart p ∘ pt) L y :=
      ((continuousOn_comp_pt (nchart_cont hp)) y (Set.mem_setOf.2 (le_of_lt (hLH hy)))).mono
        fun z hz => Set.mem_setOf.2 (le_of_lt (hLH hz))
    have h2 : ContinuousAt value (nchart p (pt y)) := by
      rw [← (hval y hy).1]
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact ContinuousAt.comp_continuousWithinAt (x := y) h2 h1
  have hSF : S ⊆ QuantumZipper.H \ d.finiteTrace := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨e, hmem⟩ := hval y hy
    have hdom := N9_8.dom_subset hp hmem
    refine ⟨hdom.1, fun htr => ?_⟩
    have htr' : pt (localCoord (nchart p) y) ∈ d.trace := htr
    rcases E.cov htr' with h | h
    · exact hdom.2 h
    · rw [e] at h
      exact hLK y hy h
  -- a base point
  have hb0 : nchart p (realPt y₀) ∈ q.base := by
    rw [← base_eq E hc hd hp hps hpa hpb hq hqs hqu hqv]
    exact nchart_base hy₀
  obtain ⟨x, -, hx⟩ := hq.2.2.2.2.2.1 hb0
  obtain ⟨U, hUo, hxU, hUs⟩ := N6_6Region.half_near (C := d) (N6_6Region.dom_region hq).1
    (N6_6Region.dom_closed hq) (fun h => disjoint_left.1 hq.2.2.2.2.2.2.1 (hx ▸ hb0) h)
    (hx ▸ N6_6Region.base_closure hq hb0) ((N6_6Region.dom_in hq).trans diff_subset)
  have hcl : nchart p (realPt y₀) ∈ closure (nchart p '' (pt '' L)) := by
    have hcw : ContinuousWithinAt (nchart p ∘ pt) L (y₀ : ℂ) :=
      ((continuousOn_comp_pt (nchart_cont hp)) (y₀ : ℂ) (by simp)).mono
        fun z hz => Set.mem_setOf.2 (le_of_lt (hLH hz))
    have := hcw.mem_closure_image hy₀L
    rwa [image_comp] at this
  rw [hx] at hxU
  obtain ⟨_, hzU, ⟨_, ⟨y, hy, rfl⟩, rfl⟩⟩ := mem_closure_iff.1 hcl U hUo hxU
  have hyq : nchart p (pt y) ∈ onSphere q.dom :=
    hUs ⟨hzU, (N6_6Region.dom_in hp (nchart_mem_dom hp (N17_2Chart.mem_half.2 (hLH hy)))).1⟩
  -- the component
  obtain ⟨z₀, -, hz₀⟩ := hq.2.2.2.1
  have hy'q : localCoord (nchart p) y ∈ points q.dom := by
    obtain ⟨w, hw, e⟩ := hyq
    rw [← (hval y hy).1] at e
    rw [← OnePoint.coe_injective e]
    exact hw
  have hcomp : points q.dom = connectedComponentIn (QuantumZipper.H \ d.finiteTrace)
      (localCoord (nchart p) y) := by
    rw [hz₀] at hy'q ⊢
    exact connectedComponentIn_eq hy'q
  intro y' hy'
  have hsub := hSc.subset_connectedComponentIn ⟨y, hy, rfl⟩ hSF
  rw [← hcomp] at hsub
  rw [← (hval y' hy').1]
  exact ⟨_, hsub ⟨y', hy', rfl⟩, rfl⟩

end IGBlueprint.Lib.N6_4
