import IGBlueprint.Lib.N80_3FinEdgCut
import IGBlueprint.Lib.N21_3Cmp
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.KoebeReciprocal

/-!
# Node 80.3: the inner edge of an annular cut in the exterior chart of the ray

`gq e t p` is the reciprocal exterior coordinate of `p`. The inner edge is mapped into the fill (`edge_fill`), so the modulus of the coordinate
goes to 1 there, and `inner_uni`: the coordinate read by the cut is `exp (-A w)` with a map `A` as in the edge lemma.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Clk

open N77_4Cht (openStrip Equiv' inv_mem mem_disc cont_pt)
open Edg

local notation "per" => N77_4Cht.period

/-- The reciprocal exterior coordinate of a point of the plane. -/
def gq (e : PlaneRay) (t : ℝ) (p : ℂ) : ℂ := value (e.j t (pt p))

theorem near_edge' {m : ℝ} (hm : 0 < m) (y : ℝ) : (𝓝[openStrip m] ((y : ℂ) * Complex.I)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
  have h1 : 0 < min (ε / 2) (m / 2) := lt_min (half_pos hε) (half_pos hm)
  refine ⟨((min (ε / 2) (m / 2) : ℝ) : ℂ) + y * Complex.I, ?_, ?_⟩
  · have h2 := min_le_right (ε / 2) (m / 2)
    refine mem_strip.2 ⟨by simpa using h1, ?_⟩
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
    linarith
  · rw [dist_eq_norm, sub_add_cancel_right, norm_neg, norm_real, Real.norm_of_nonneg h1.le]
    exact (min_le_left _ _).trans_lt (by linarith)

section Ray

variable {e : PlaneRay} (he : e.generated) (t : ℝ)
include he

theorem rec_disk : reciprocalDisk (e.trace t) t (e.inv t) := (N74_1Ray.atTip_of_generated he t).1

theorem gq_spec {p : ℂ} (hp : pt p ∈ unboundedComp (e.trace t)) :
    gq e t p ∈ ball (0 : ℂ) 1 ∧ e.inv t (pt (gq e t p)) = pt p ∧ gq e t p ≠ 0 ∧ N21_3.recipChart (e.inv t) (gq e t p) = p⁻¹ := by
  obtain ⟨⟨u, hu, e1⟩, h2⟩ := inv_mem (rec_disk he t).1 hp
  have e2 : gq e t p = u := by
    show value (InverseOn (e.inv t) disc (pt p)) = u
    rw [← e1]; rfl
  rw [e2]
  rw [← e1] at h2
  refine ⟨hu, h2, ?_, ?_⟩
  · rintro rfl
    rw [(rec_disk he t).2.1] at h2
    exact OnePoint.coe_ne_infty p h2.symm
  · rw [N21_3.recipChart_apply, h2, N74_1Ray.value_invert]; rfl

theorem dif_gq : DifferentiableOn ℂ (gq e t) {p | pt p ∈ unboundedComp (e.trace t)} := by
  have hf := rec_disk he t
  have hc := N21_3.isConformalBijection_chart hf
  have := SmallGammaGeodesics.CC.differentiableOn_leftInv N21_3.isOpen_puncDisc hc.1 hc.2.injOn (ψ := gq e t) fun z hz => by
    have h1 : pt (N21_3.chart (e.inv t) z) ∈ unboundedComp (e.trace t) := hc.2.mapsTo hz
    obtain ⟨h2, -, h4, h5⟩ := gq_spec he t h1
    refine N21_3.injOn_recipChart hf (N74_1Ray.zero_mem_trace e t) h2 hz.1 ?_
    rw [h5, N21_3.recipChart_eq hf hz]
  refine this.mono fun p hp => ?_
  rw [hc.2.image_eq]
  exact hp

end Ray

section Cut

variable {I : AnnularCut} (hI : I.marked)
include hI

theorem fill_closed : IsClosed I.fill := hI.2.2.1.isClosed

omit hI in
theorem finish_fill : I.stub.finish ∈ I.fill := fun h =>
  connectedComponentIn_subset _ _ h ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

theorem closure_ring (y : ℝ) : pt (exp ((y : ℂ) * Complex.I - (I.modulus : ℂ))) ∈ closure (pt '' AnnularCut.ring I.modulus) := by
  refine image_closure_subset_closure_image cont_pt ⟨_, ?_, rfl⟩
  have hm : 0 < I.modulus := hI.2.2.2.1
  have h1 : Tendsto (fun s : ℝ => exp ((s : ℂ) + (y : ℂ) * Complex.I - (I.modulus : ℂ))) (𝓝[>] 0)
      (𝓝 (exp ((y : ℂ) * Complex.I - (I.modulus : ℂ)))) := by
    have h2 : Continuous fun s : ℝ => exp ((s : ℂ) + (y : ℂ) * Complex.I - (I.modulus : ℂ)) := by fun_prop
    have h3 := h2.tendsto 0
    simp only [ofReal_zero, zero_add] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT hm] with s hs
  exact ring_mem (mem_strip.2 (by simpa using hs))

theorem cont_edge : Continuous fun y : ℝ => I.logPoint ((y : ℂ) * Complex.I) := by
  have h1 : Continuous fun y : ℝ => pt (exp ((y : ℂ) * Complex.I - (I.modulus : ℂ))) := cont_pt.comp (by fun_prop)
  exact (ext_map hI).2.comp_continuous h1 (closure_ring hI)

theorem tendsto_edge (y : ℝ) : Tendsto I.logPoint (𝓝[openStrip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 (I.logPoint ((y : ℂ) * Complex.I))) := by
  have h1 : Tendsto (fun w : ℂ => pt (exp (w - (I.modulus : ℂ)))) (𝓝[openStrip I.modulus] ((y : ℂ) * Complex.I))
      (𝓝[closure (pt '' AnnularCut.ring I.modulus)] (pt (exp ((y : ℂ) * Complex.I - (I.modulus : ℂ))))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((cont_pt.comp (by fun_prop : Continuous fun w : ℂ => exp (w - (I.modulus : ℂ)))).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw using subset_closure ⟨_, ring_mem hw, rfl⟩
  exact ((ext_map hI).2 _ (closure_ring hI y)).tendsto.comp h1

/-- A point of the inner edge is not mapped into the region. -/
theorem edge_notMem (y : ℝ) : I.logPoint ((y : ℂ) * Complex.I) ∉ I.region := by
  intro h
  have hv := value_ne (region_ne_pole hI.1 h.1)
  obtain ⟨w', hw', e'⟩ := surj_Pl hI (p := value (I.logPoint ((y : ℂ) * Complex.I))) (by rw [hv]; exact h)
  have hr := (mem_strip.1 hw').1
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_strip I.modulus) w' hw'
  set r := min ε (min (w'.re / 2) 1) with hrd
  have hr0 : 0 < r := lt_min hε (lt_min (half_pos hr) one_pos)
  have hr1 : r ≤ w'.re / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr2 : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hbs : ball w' r ⊆ openStrip I.modulus := (ball_subset_ball (min_le_left _ _)).trans hb
  have hinj : InjOn (Pl I) (ball w' r) := by
    intro a ha b hb' e
    obtain ⟨k, hk⟩ := sep_Pl hI (hbs ha) (hbs hb') e
    have h1 : ‖(k : ℂ) * per‖ < 2 := by
      have : (k : ℂ) * per = (b - w') - (a - w') := by rw [hk]; ring
      rw [this]
      rw [mem_ball, dist_eq_norm] at ha hb'
      linarith [norm_sub_le (b - w') (a - w')]
    have hk0 : k = 0 := by
      by_contra hk0
      rw [norm_mul, per_eq, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.two_pi_pos.le, norm_intCast] at h1
      have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      nlinarith [Real.pi_gt_three]
    rw [hk, hk0]; simp
  have ho : IsOpen (Pl I '' ball w' r) :=
    QuantumZipper.CA.Koebe.isOpen_image_of_injOn isOpen_ball ((dif_Pl hI).mono hbs) hinj Subset.rfl isOpen_ball
  have hop : IsOpen (pt '' (Pl I '' ball w' r)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ ho
  have hmem : I.logPoint ((y : ℂ) * Complex.I) ∈ pt '' (Pl I '' ball w' r) := ⟨_, ⟨w', mem_ball_self hr0, e'⟩, hv⟩
  have := near_edge' hI.2.2.2.1 y
  have h2 : ∀ᶠ w : ℂ in 𝓝[openStrip I.modulus] ((y : ℂ) * Complex.I), w.re < w'.re / 2 :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_re continuous_const).mem_nhds (by simpa using hr))
  obtain ⟨w, ⟨h3, h4⟩, hw⟩ := (((tendsto_edge hI y).eventually (hop.mem_nhds hmem)).and h2 |>.and self_mem_nhdsWithin).exists
  obtain ⟨_, ⟨a, ha, rfl⟩, h5⟩ := h3
  rw [← (pt_Pl hI hw).1] at h5
  obtain ⟨k, hk⟩ := sep_Pl hI (hbs ha) hw (OnePoint.coe_injective h5)
  have h6 : w.re = a.re := by rw [hk]; exact N77_4Cht.add_int_re a k
  have h7 := abs_re_le_norm (a - w')
  rw [mem_ball, dist_eq_norm] at ha
  rw [sub_re] at h7
  linarith [(abs_lt.1 (h7.trans_lt ha)).1]

/-- **The inner edge is mapped into the fill.** -/
theorem edge_fill (y : ℝ) : I.logPoint ((y : ℂ) * Complex.I) ∈ I.fill := by
  have hc := cont_edge hI
  have ho : IsOpen I.outer.region := (ext_disk hI.1).1.2.1.1
  have hcl : IsClopen {y : ℝ | I.logPoint ((y : ℂ) * Complex.I) ∈ I.fill} := by
    refine ⟨(fill_closed hI).preimage hc, ?_⟩
    have : {y : ℝ | I.logPoint ((y : ℂ) * Complex.I) ∈ I.fill} = {y : ℝ | I.logPoint ((y : ℂ) * Complex.I) ∈ I.outer.region} := by
      ext y
      refine ⟨fun h => hI.2.1 h, fun h => ?_⟩
      by_contra hn
      exact edge_notMem hI y ⟨h, hn⟩
    rw [this]; exact ho.preimage hc
  have := hcl.eq_univ ⟨I.driver, by
    show I.logPoint _ ∈ I.fill
    rw [hI.2.2.2.2.2.1]; exact finish_fill⟩
  exact (this ▸ mem_univ y : y ∈ {y : ℝ | I.logPoint ((y : ℂ) * Complex.I) ∈ I.fill})

variable {e : PlaneRay} (he : e.generated) (hst : I.stub = e.prefixTo I.time)
include he hst

omit hI in
theorem fill_eq : I.fill = (unboundedComp (e.trace I.time))ᶜ := by
  unfold AnnularCut.fill unboundedComp
  rw [hst, N27_1.PrefixState.trace_prefixTo he]

theorem Pl_ext {w : ℂ} (hw : w ∈ openStrip I.modulus) : pt (Pl I w) ∈ unboundedComp (e.trace I.time) := by
  have := (pt_Pl hI hw).2.2
  rw [fill_eq he hst] at this
  exact not_not.1 this

theorem gq_edge (y : ℝ) :
    Tendsto (fun w => ‖gq e I.time (Pl I w)‖) (𝓝[openStrip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 1) := by
  refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have hf := rec_disk he I.time
    have hsub : pt '' closedBall (0 : ℂ) r ⊆ disc := image_mono (closedBall_subset_ball hr)
    have hC : IsCompact (e.inv I.time '' (pt '' closedBall (0 : ℂ) r)) :=
      ((isCompact_closedBall 0 r).image cont_pt).image_of_continuousOn (hf.1.1.2.2.2.1.mono hsub)
    have h1 : I.logPoint ((y : ℂ) * Complex.I) ∈ (e.inv I.time '' (pt '' closedBall (0 : ℂ) r))ᶜ := by
      rintro ⟨x, hx, h2⟩
      have h3 := edge_fill hI y
      rw [fill_eq he hst, ← h2] at h3
      exact h3 (hf.1.1.2.2.1.mapsTo (hsub hx))
    filter_upwards [(tendsto_edge hI y).eventually (hC.isClosed.isOpen_compl.mem_nhds h1), self_mem_nhdsWithin] with w hw hw'
    by_contra hn
    refine hw ⟨pt (gq e I.time (Pl I w)), ⟨_, mem_closedBall_zero_iff.2 (not_lt.1 hn), rfl⟩, ?_⟩
    rw [(gq_spec he _ (Pl_ext hI he hst hw')).2.1, (pt_Pl hI hw').1]
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact (mem_ball_zero_iff.1 (gq_spec he _ (Pl_ext hI he hst hw)).1).trans hr

/-- **The exterior coordinate, read from the inner edge, is as in the edge lemma.** -/
theorem inner_uni (hm : 1 ≤ I.modulus) : ∃ A : ℂ → ℂ, Uni I.modulus A ∧
    ∀ w ∈ openStrip I.modulus, exp (-A w) = gq e I.time (Pl I w) := by
  refine exists_uni hm (h := fun w => gq e I.time (Pl I w)) ?_ (fun w _ => by simp only [Pl_per]) ?_ ?_ (gq_edge hI he hst)
  · exact (dif_gq he _).comp (dif_Pl hI) fun w hw => Pl_ext hI he hst hw
  · intro w hw w' hw' h
    have h1 := (gq_spec he _ (Pl_ext hI he hst hw)).2.1
    have h2 := (gq_spec he _ (Pl_ext hI he hst hw')).2.1
    refine sep_Pl hI hw hw' (OnePoint.coe_injective (h1.symm.trans (Eq.trans ?_ h2)))
    exact congrArg (fun v => e.inv I.time (pt v)) h
  · intro w hw
    have h1 := gq_spec he _ (Pl_ext hI he hst hw)
    exact ⟨h1.2.2.1, mem_ball_zero_iff.1 h1.1⟩

end Cut

end IGBlueprint.Lib.N80_3Fin.Clk
