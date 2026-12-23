import IGBlueprint.Lib.N47_2FinCovCls
import IGBlueprint.Lib.N47_2FinPas
import IGBlueprint.Lib.N15_7FinGap
import IGBlueprint.Lib.N60_4FinDefs

/-!
# Node 60.4: edges of a band are exposed, and `TailStep`

* `strip_slide`, `move_ends`: a chart of a region between two other points of one of its banks.
* `exposed_part`: a piece of an edge of a region of the fill is an exposed arc.
* `band_exposed`: so are the pieces of the edges of a band.
* `tailStep`: by 47.2 (`passStep`, `edgeStep`) such a piece is a piece of the walk of the shorter path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N60_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Pre pre_of_ordered real_cl sign_ray ray_sign bank_order prec_iff run_mem part_arc follow follow_part disk_ne edge_times contact_of contact_on front_cases front_rim across_sub open_sub edge_free free_dense mem0 mem1 isOpen_comp disk_closed prefix_first between_arc ArcOf passStep edgeStep first_run frontier_eq_rim)

local notation "I" => unitInterval

variable {f g : SphereMap} {U : Region} {x y z w : Sph} {c X Y : Curve} {s : Side} {Z W : BankPair} {C : Chamber} {K : ℝ}

/-! ### Other ends -/

/-- The Möbius map of the half-plane with `0 ↦ a - b⁻¹` and `∞ ↦ a`. -/
def slide (a b : ℝ) : SphereMap := translate (a : ℂ) ∘ exchange ∘ translate (b : ℂ)

theorem slide_real (a b : ℝ) {t : ℝ} (h : t + b ≠ 0) : slide a b (realPt t) = realPt (a - (t + b)⁻¹) := by
  show translate (a : ℂ) (exchange (pt ((t : ℂ) + b))) = _
  have h1 : ((t : ℂ) + b) ≠ 0 := by exact_mod_cast h
  rw [N59_2Fin.exchange_of_ne h1]
  exact congrArg pt (by push_cast; ring)

theorem slide_pole (a b : ℝ) : slide a b pole = realPt a := by
  show translate (a : ℂ) (exchange pole) = _
  rw [N59_2Fin.exchange_pole]
  exact congrArg pt (by simp)

theorem slide_cont (a b : ℝ) : Continuous (slide a b) :=
  (N5_2.continuous_translate _).comp (N17_2Rev.continuous_exchange.comp (N5_2.continuous_translate _))

theorem slide_inj (a b : ℝ) : Function.Injective (slide a b) :=
  (N5_2L.translate_injective _).comp (N7_1C.exchange_injective.comp (N5_2L.translate_injective _))

theorem slide_cl (a b : ℝ) : MapsTo (slide a b) (closure half) (closure half) := fun _ h =>
  N5_2L.translate_closure (by simp) (N17_2Raw.mapsTo_exchange (N5_2L.translate_closure (by simp) h))

theorem translate_bij (a : ℝ) : BijOn (translate (a : ℂ)) half half := by
  refine ⟨N5_2L.translate_half (by simp), (N5_2L.translate_injective _).injOn, fun z hz => ?_⟩
  refine ⟨translate (-(a : ℂ)) z, N5_2L.translate_half (by simp) hz, ?_⟩
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (by ring)

theorem slide_bij (a b : ℝ) : BijOn (slide a b) half half :=
  (translate_bij a).comp (N15_7Fin.bij_exchange.comp (translate_bij b))

/-- **A chart between two other boundary points.** -/
theorem strip_slide (hf : StripChart f U x y) (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    StripChart (f ∘ slide a b) U (f (realPt (a - b⁻¹))) (f (realPt a)) := by
  obtain ⟨⟨⟨⟨hH, hUr, hbij, hfc, hfd⟩, hfcl⟩, hx, hy⟩, hfi⟩ := hf
  have hcl : ContinuousOn (f ∘ slide a b) (closure half) := hfcl.comp (slide_cont a b).continuousOn (slide_cl a b)
  refine ⟨⟨⟨⟨hH, hUr, hbij.comp (slide_bij a b), hcl.mono subset_closure, fun z hz hne => ?_⟩, hcl⟩, ?_, ?_⟩,
    hfi.comp (slide_inj a b).injOn (slide_cl a b)⟩
  · have hz' : 0 < z.im := N17_2Chart.mem_half.1 hz
    have him : ∀ v : ℂ, 0 < v.im → v + b ≠ 0 := fun v hv h => by
      have := congrArg Complex.im h
      simp at this; linarith
    have hval : ∀ v : ℂ, 0 < v.im → slide a b (pt v) = pt (-(v + b)⁻¹ + a) := fun v hv => by
      show translate (a : ℂ) (exchange (pt (v + b))) = _
      rw [N59_2Fin.exchange_of_ne (him v hv)]; rfl
    have hm : pt (-(z + b)⁻¹ + a) ∈ half := hval z hz' ▸ (slide_bij a b).mapsTo hz
    have hne' : f (pt (-(z + b)⁻¹ + a)) ≠ pole := by rw [← hval z hz']; exact hne
    have h1 := hfd _ hm hne'
    have h2 : DifferentiableAt ℂ (fun v : ℂ => -(v + b)⁻¹ + a) z := by
      have h3 : DifferentiableAt ℂ (fun v : ℂ => v + (b : ℂ)) z := by fun_prop
      exact (h3.fun_inv (him z hz')).fun_neg.add_const _
    refine (h1.comp z h2).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz'] with v hv
    exact congrArg (fun q => value (f q)) (hval v hv)
  · show f (slide a b (pt 0)) = _
    rw [← N7_3Fin.realPt_zero, slide_real a b (by simpa using hb), zero_add]
  · show f (slide a b pole) = _
    rw [slide_pole]

/-- **The chart between two points of a bank.** -/
theorem move_ends (hf : StripChart f U c.start c.finish) (hc : c.Simple) (hb : bank f s = c.openTrace) {u v : ℝ} (hu : 0 < u) (huv : u < v)
    (hv : v < 1) : ∃ g, StripChart g U (c.run u) (c.run v) ∧ bank g s = c.run '' Ioo u v := by
  obtain ⟨θ, hθ, hr⟩ := bank_order hc hf hb
  have hIo : Ioo (0 : ℝ) 1 ⊆ I := Ioo_subset_Icc_self
  have hget : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ t, 0 < t ∧ θ t = r := fun r h => by
    have h1 : c.run r ∈ bank f s := hb ▸ ⟨r, h, rfl⟩
    obtain ⟨_, ⟨q, hq, rfl⟩, e⟩ := h1
    obtain ⟨t, ht, rfl⟩ := ray_sign hq
    exact ⟨t, ht, hc (hIo (hr t ht).1) (hIo h) ((hr t ht).2.trans e)⟩
  obtain ⟨t₁, h1, e1⟩ := hget u ⟨hu, huv.trans hv⟩
  obtain ⟨t₂, h2, e2⟩ := hget v ⟨hu.trans huv, hv⟩
  have hlt : t₁ < t₂ := (hθ.lt_iff_lt h1 h2).1 (by rw [e1, e2]; exact huv)
  have hs : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  have hs0 : s.sign ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  set b : ℝ := s.sign * (t₂ - t₁)⁻¹ with hbd
  have hd : 0 < (t₂ - t₁)⁻¹ := inv_pos.2 (by linarith)
  have hb0 : b ≠ 0 := mul_ne_zero hs0 hd.ne'
  have hsi : s.sign⁻¹ = s.sign := inv_eq_of_mul_eq_one_left hs
  have eb : s.sign * t₂ - b⁻¹ = s.sign * t₁ := by rw [hbd, mul_inv, hsi, inv_inv]; ring
  have h := strip_slide hf (s.sign * t₂) hb0
  rw [eb, ← (hr t₁ h1).2, ← (hr t₂ h2).2, e1, e2] at h
  refine ⟨_, h, ?_⟩
  have hval : ∀ τ, 0 < τ → slide (s.sign * t₂) b (realPt (s.sign * τ)) = realPt (s.sign * (t₂ - (τ + (t₂ - t₁)⁻¹)⁻¹)) := fun τ hτ => by
    have e : s.sign * τ + b = s.sign * (τ + (t₂ - t₁)⁻¹) := by rw [hbd]; ring
    rw [slide_real _ _ (by rw [e]; exact mul_ne_zero hs0 (by positivity)), e, mul_inv, hsi]
    exact congrArg realPt (by ring)
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨τ, hτ, rfl⟩ := ray_sign hq
    have h3 : (τ + (t₂ - t₁)⁻¹)⁻¹ < t₂ - t₁ := by
      rw [inv_lt_comm₀ (by positivity) (by linarith)]; linarith
    have h4 : 0 < (τ + (t₂ - t₁)⁻¹)⁻¹ := by positivity
    set m := t₂ - (τ + (t₂ - t₁)⁻¹)⁻¹ with hm
    have hm0 : 0 < m := by rw [hm]; linarith
    refine ⟨θ m, ⟨?_, ?_⟩, ?_⟩
    · rw [← e1]; exact hθ h1 hm0 (by rw [hm]; linarith)
    · rw [← e2]; exact hθ hm0 h2 (by rw [hm]; linarith)
    · rw [(hr m hm0).2]; exact congrArg f (hval τ hτ).symm
  · rintro _ ⟨r, hr', rfl⟩
    obtain ⟨m, hm, rfl⟩ := hget r ⟨hu.trans hr'.1, hr'.2.trans hv⟩
    have a1 : t₁ < m := (hθ.lt_iff_lt h1 hm).1 (e1 ▸ hr'.1)
    have a2 : m < t₂ := (hθ.lt_iff_lt hm h2).1 (e2 ▸ hr'.2)
    have h3 : 0 < (t₂ - m)⁻¹ - (t₂ - t₁)⁻¹ := sub_pos.2 (inv_strictAnti₀ (by linarith) (by linarith))
    refine ⟨_, ⟨_, sign_ray (s := s) h3, rfl⟩, ?_⟩
    show f (slide _ _ (realPt (s.sign * ((t₂ - m)⁻¹ - (t₂ - t₁)⁻¹)))) = _
    rw [hval _ h3, sub_add_cancel, inv_inv, sub_sub_cancel]
    exact (hr m hm).2.symm

/-! ### Exposed arcs -/

/-- **A piece of an edge of a region of the fill is exposed.** -/
theorem exposed_part (hf : StripChart f U c.start c.finish) (hc : c.Simple) (hb : bank f s = c.openTrace)
    (hback : BackwardsOn X c) (hd : c.openTrace ⊆ disc \ {X.finish}) (hfr : c.trace ⊆ frontier (planarFill X.trace))
    (hU : U ⊆ interior (planarFill X.trace)) {B : Region} (hB : IsOpen B) (hcB : c.openTrace ⊆ B)
    (hFB : planarFill X.trace ∩ B = closure U ∩ B) {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) : N47_2Fin.exposedArc X s (c.part u v) := by
  have hu' : u ∈ I := ⟨hu.le, (huv.trans hv).le⟩
  have hv' : v ∈ I := ⟨(hu.trans huv).le, hv.le⟩
  have h := part_arc hc hu' hv' huv
  have htr : (c.part u v).trace = c.run '' Icc u v := N15_1.trace_part c hu'.1 huv.le hv'.2
  have hop : (c.part u v).openTrace = c.run '' Ioo u v := N15_1.openTrace_part' hc hu'.1 huv hv'.2
  have hsub : (c.part u v).trace ⊆ c.openTrace := by rw [htr]; exact image_mono (Icc_subset_Ioo hu hv)
  have hsub' : (c.part u v).trace ⊆ c.trace := hsub.trans (open_sub _)
  obtain ⟨g, hg, hgb⟩ := move_ends hf hc hb hu huv hv
  refine ⟨h.simple, ⟨hsub'.trans hback.1, fun a ha b hb => ?_⟩, hsub.trans hd, hsub'.trans hfr, U, g, ?_, ?_, hU, B, hB,
    (open_sub _).trans (hsub.trans hcB), hFB⟩
  · rw [h.prec a ha b hb]; exact hback.2 a (hsub' ha) b (hsub' hb)
  · rw [h.start, h.finish]; exact hg
  · rw [hgb, hop]

theorem across_arc (hs : (Z s).Simple) (hC : C ∈ Z.disks) : ArcOf (Z s) (Z.across C s) C.leave C.enter :=
  between_arc hs (hC.2.2.1 s) (disk_ne hC)

/-- Near an open edge the closed band is the closure of the disk. -/
theorem edge_near (h : Z.ordered X) (hC : C ∈ Z.disks) (s : Side) :
    ∃ B : Region, IsOpen B ∧ (Z.across C s).openTrace ⊆ B ∧ Z.closed ∩ B = closure C.U ∩ B := by
  have hs := fun s => (h.1 s).1
  have ho := h.2.1
  obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (hs s) hC
  set R : Set Sph := (Z s.opp).trace ∪ ((Z s).run '' Icc 0 l ∪ (Z s).run '' Icc e 1) with hR
  have hrun := N17_2Window.continuous_run (Z s)
  have hRc : IsClosed R := (N9_8.isClosed_trace _).union
    ((isCompact_Icc.image hrun).isClosed.union (isCompact_Icc.image hrun).isClosed)
  have hrim : Z.rim ⊆ R ∪ (Z.across C s).openTrace := by
    have h1 : Z.rim = (Z s.opp).trace ∪ (Z s).trace := by cases s; exacts [union_comm _ _, rfl]
    rw [h1, e3]
    rintro v (hv | ⟨t, ht, rfl⟩)
    · exact Or.inl (Or.inl hv)
    rcases le_or_gt t l with h2 | h2
    · exact Or.inl (Or.inr (Or.inl ⟨t, ⟨ht.1, h2⟩, rfl⟩))
    rcases le_or_gt e t with h3 | h3
    · exact Or.inl (Or.inr (Or.inr ⟨t, ⟨h3, ht.2⟩, rfl⟩))
    · exact Or.inr ⟨t, ⟨h2, h3⟩, rfl⟩
  have hwR : ∀ w ∈ (Z.across C s).openTrace, w ∉ R := by
    intro w hwe
    have hwc := edge_free hs ho hC hwe
    have hw := across_sub hC (open_sub _ hwe)
    rw [e3] at hwe
    obtain ⟨t, ht, rfl⟩ := hwe
    have ht' : t ∈ I := ⟨hl.1.trans ht.1.le, ht.2.le.trans he.2⟩
    rintro (h1 | ⟨r, hr, h1⟩ | ⟨r, hr, h1⟩)
    · exact hwc (contact_of h1 hw (by cases s <;> decide))
    · exact ht.1.not_ge ((hs s ⟨hr.1, hr.2.trans hl.2⟩ ht' h1) ▸ hr.2)
    · exact ht.2.not_ge ((hs s ⟨he.1.trans hr.1, hr.2⟩ ht' h1) ▸ hr.1)
  have hedge : (Z.across C s).openTrace ⊆ closure C.U := (N47_2Fin.across_open hC).trans frontier_subset_closure
  refine ⟨⋃ w ∈ (Z.across C s).openTrace, connectedComponentIn Rᶜ w, isOpen_biUnion fun w _ => isOpen_comp hRc.isOpen_compl w,
    fun w hw => mem_biUnion hw (mem_connectedComponentIn (hwR w hw)), ?_⟩
  apply Subset.antisymm
  swap
  · exact inter_subset_inter_left _ (disk_closed hC)
  rintro v ⟨hv, hvB⟩
  refine ⟨?_, hvB⟩
  obtain ⟨w, hwe, hvO⟩ := mem_iUnion₂.1 hvB
  have hOR : ∀ p ∈ connectedComponentIn Rᶜ w, p ∈ Z.rim → p ∈ (Z.across C s).openTrace := fun p hp h1 =>
    (hrim h1).resolve_left (connectedComponentIn_subset _ _ hp)
  rcases hv with h1 | h1
  · obtain ⟨B, hB, hvB⟩ := mem_iUnion₂.1 h1
    by_contra hvC
    have hne : B ≠ C := fun e => hvC (e ▸ subset_closure hvB)
    obtain ⟨g, hg, -⟩ := hB.2.2.2
    have hBo := hg.1.1.1.2.1.1
    have hwB : w ∉ B.U := fun h1 => disjoint_left.1 ((h.2.2.2.2.1 B hB C hC hne).closure_right hBo) h1 (hedge hwe)
    have hfr : ∃ p ∈ connectedComponentIn Rᶜ w, p ∈ frontier B.U := by
      by_contra hn
      push Not at hn
      exact hwB (N14_1.subset_of_frontier isPreconnected_connectedComponentIn hBo hn ⟨v, hvO, hvB⟩ (mem_connectedComponentIn (hwR w hwe)))
    obtain ⟨p, hpO, hpB⟩ := hfr
    have hp1 := hOR p hpO (front_rim hB hpB)
    have hpc := edge_free hs ho hC hp1
    rcases front_cases hB hpB with rfl | rfl | ⟨s', h2⟩
    · exact hpc hB.2.1
    · exact hpc hB.1
    · have h3 := across_sub hB (open_sub _ h2)
      have h4 := across_sub hC (open_sub _ hp1)
      have : s' = s := by_contra fun h5 => hpc (contact_of h3 h4 h5)
      subst this
      exact hne ((h.2.2.2.1 s' p ⟨h3, hpc⟩).unique ⟨hB, h2⟩ ⟨hC, hp1⟩)
  · exact hedge (hOR v hvO h1)

theorem disk_interior (hZ : Z.bandLaw K X) (hC : C ∈ Z.disks) : C.U ⊆ interior (planarFill X.trace) := by
  obtain ⟨f, hf, -⟩ := hC.2.2.2
  refine interior_maximal ?_ hf.1.1.1.2.1.1
  rw [← hZ.2.1]
  exact subset_closure.trans (disk_closed hC)

/-- **The pieces of the edges of a band are exposed.** -/
theorem band_exposed (hZ : Z.bandLaw K X) (hX : X.trace ⊆ insert X.start disc) (hC : C ∈ Z.disks) (s : Side) {u v : ℝ} (hu : 0 < u)
    (huv : u < v) (hv : v < 1) : N47_2Fin.exposedArc X s ((Z.across C s).part u v) := by
  have hs := (hZ.1.1 s).1
  have ha := across_arc hs hC
  have hsub := across_sub (s := s) hC
  have hb := hZ.1.2.2.2.2.2.2.1 s
  obtain ⟨f, hf, hfb⟩ := hC.2.2.2
  obtain ⟨B, hB, h1, h2⟩ := edge_near hZ.1 hC s
  have hrim : (Z s).trace ⊆ Z.rim := by cases s; exacts [subset_union_left, subset_union_right]
  rw [hZ.2.1] at h2
  refine exposed_part (by rw [ha.start, ha.finish]; exact hf) ha.simple (hfb s) ⟨hsub.trans hb.1, fun a ha' b hb' => ?_⟩ (fun w hw => ?_)
    ?_ (disk_interior hZ hC) hB h1 h2 hu huv hv
  · rw [ha.prec a ha' b hb']; exact hb.2 a (hsub ha') b (hsub hb')
  · have hc := edge_free (fun s => (hZ.1.1 s).1) hZ.1.2.1 hC hw
    have hw' := hb.1 (hsub (open_sub _ hw))
    have hst : ∀ r, (Z r).start ∈ (Z r).trace := fun r => run_mem _ mem0
    have hfi : ∀ r, (Z r).finish ∈ (Z r).trace := fun r => run_mem _ mem1
    refine ⟨(hX hw').resolve_left fun e => hc ?_, fun e => hc ?_⟩
    · rw [e]; exact ⟨(hZ.1.1 .left).2.2 ▸ hfi _, (hZ.1.1 .right).2.2 ▸ hfi _⟩
    · rw [mem_singleton_iff.1 e]; exact ⟨(hZ.1.1 .left).2.1 ▸ hst _, (hZ.1.1 .right).2.1 ▸ hst _⟩
  · rw [frontier_eq_rim hZ]; exact hsub.trans hrim

/-! ### The tails -/

/-- **A point of a walk off `B` is a point of the walk of the shorter path.** -/
theorem point_pass (hXs : X.start ∉ disc) (hX : X.trace ⊆ insert X.start disc) (hY : Y.Prefix X) (hZ : Z.bandLaw K X)
    (hW : W.bandLaw K Y) {B : Set Sph} (hB : IsClosed B) (ht : X.trace \ B = Y.trace \ B)
    (hF : planarFill X.trace \ B = planarFill Y.trace \ B) (hf : Y.finish ∈ B) (hz : z ∈ (Z s).trace) (hzB : z ∉ B) : z ∈ (W s).trace := by
  have hpre := pre_of_ordered hZ.1
  refine (N9_8.isClosed_trace (W s)).closure_subset ?_
  refine closure_mono (s := ((Z s).trace \ Z.contacts) ∩ Bᶜ) ?_ (hB.isOpen_compl.closure_inter ⟨free_dense hpre hz, hzB⟩)
  rintro w ⟨⟨hw, hwc⟩, hwB⟩
  obtain ⟨C, ⟨hC, t, ht', rfl⟩, -⟩ := hZ.1.2.2.2.1 s w ⟨hw, hwc⟩
  have hs := (hZ.1.1 s).1
  have ha := across_arc hs hC
  set d := Z.across C s
  obtain ⟨u, v, htuv, huv⟩ := mem_nhds_iff_exists_Ioo_subset.1 (((hB.isOpen_compl.preimage (N17_2Window.continuous_run d)).inter
    isOpen_Ioo).mem_nhds ⟨hwB, ht'⟩)
  have h1 : (u + t) / 2 ∈ Ioo u v := ⟨by linarith [htuv.1], by linarith [htuv.1, htuv.2]⟩
  have h2 : (t + v) / 2 ∈ Ioo u v := ⟨by linarith [htuv.1, htuv.2], by linarith [htuv.2]⟩
  have h3 : (u + t) / 2 < (t + v) / 2 := by linarith [htuv.1, htuv.2]
  have k1 := (huv h1).2
  have k2 := (huv h2).2
  have he := band_exposed hZ hX hC s k1.1 h3 k2.2
  have htr : (d.part ((u + t) / 2) ((t + v) / 2)).trace = d.run '' Icc ((u + t) / 2) ((t + v) / 2) :=
    N15_1.trace_part d k1.1.le h3.le k2.2.le
  have hdj : Disjoint (d.part ((u + t) / 2) ((t + v) / 2)).trace B := by
    rw [htr, disjoint_left]
    rintro _ ⟨r, hr, rfl⟩
    exact (huv ⟨h1.1.trans_le hr.1, hr.2.trans_lt h2.2⟩).1
  have hYs : Y.start = X.start := by
    obtain ⟨τ, hτ, rfl⟩ := hY
    have := N17_1Fin.part_run X hτ mem0
    simpa [Curve.start] using this
  have hE := edgeStep K W Y hW (hYs ▸ hXs) s _ (passStep X Y B hB hY ht hF hf s _ he hdj)
  have hta : d.run t ∈ (d.part ((u + t) / 2) ((t + v) / 2)).openTrace := by
    rw [N15_1.openTrace_part' ha.simple k1.1.le h3 k2.2.le]
    exact ⟨t, ⟨by linarith [htuv.1], by linarith [htuv.2]⟩, rfl⟩
  obtain ⟨r, hr, e⟩ := hta
  obtain ⟨p', hp', q', hq', e'⟩ := hE (r / 2) ⟨by linarith [hr.1], by linarith [hr.2]⟩ ((r + 1) / 2) ⟨by linarith, by linarith [hr.2]⟩
  have h5 : d.run t ∈ ((d.part ((u + t) / 2) ((t + v) / 2)).part (r / 2) ((r + 1) / 2)).trace := by
    rw [N15_1.trace_part _ (by linarith [hr.1]) (by linarith) (by linarith [hr.2])]
    exact ⟨r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, e⟩
  rw [← e', N15_1.trace_part _ hp'.1.le hq'.1.le hq'.2.le] at h5
  exact (image_mono (Icc_subset_Icc hp'.1.le hq'.2.le)) h5

theorem prefix_start (hY : Y.Prefix X) : Y.start = X.start := by
  obtain ⟨τ, hτ, rfl⟩ := hY
  have := N17_1Fin.part_run X hτ mem0
  simpa [Curve.start] using this

/-- **`TailStep`.** -/
theorem tailStep : TailStep := by
  intro K X Y Z W B hXs hX hY hZ hW hB ht hF hf s θ hθ hoff
  have hZs := (hZ.1.1 s).1
  have hWs := (hW.1.1 s).1
  have hθ' : θ ∈ I := ⟨hθ.1.le, hθ.2.le⟩
  have ha := part_arc hZs hθ' mem1 hθ.2
  set a := (Z s).part θ 1
  have htr : a.trace = (Z s).run '' Icc θ 1 := N15_1.trace_part _ hθ.1.le hθ.2.le le_rfl
  have hsub : a.trace ⊆ (W s).trace := by
    rw [htr]; rintro _ ⟨r, hr, rfl⟩
    exact point_pass hXs hX hY hZ hW hB ht hF hf (run_mem _ ⟨hθ.1.le.trans hr.1, hr.2⟩) (hoff r hr)
  have hsubZ : a.trace ⊆ (Z s).trace := by rw [htr]; exact image_mono (Icc_subset_Icc hθ.1.le le_rfl)
  have hbZ := hZ.1.2.2.2.2.2.2.1 s
  have hbW := hW.1.2.2.2.2.2.2.1 s
  have hst := prefix_start hY
  have ho : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → (W s).precedes (a.run u) (a.run v) := fun u hu v hv huv => by
    have mu := run_mem a hu
    have mv := run_mem a hv
    have h1 := (hbZ.2 _ (hsubZ mu) _ (hsubZ mv)).1 ((ha.prec _ mu _ mv).1 ((prec_iff ha.simple hu hv).2 huv))
    refine (hbW.2 _ (hsub mu) _ (hsub mv)).2 ⟨hbW.1 (hsub mv), hbW.1 (hsub mu), ?_⟩
    obtain ⟨τ, hτ, rfl⟩ := hY
    have k1 := (prefix_first hτ (hbW.1 (hsub mv))).2
    have k2 := (prefix_first hτ (hbW.1 (hsub mu))).2
    rcases hτ.1.eq_or_lt with h0 | h0
    · exfalso
      have e : ∀ r ∈ I, (X.part 0 τ).run r = X.run 0 := fun r hr => by rw [N17_1Fin.part_run X hτ hr, ← h0, zero_mul]
      have e1 : (W s).run 0 = X.run 0 := (hW.1.1 s).2.1.trans (e 1 mem1)
      have e2 : (W s).run 1 = X.run 0 := (hW.1.1 s).2.2.trans (e 0 mem0)
      exact zero_ne_one (hWs mem0 mem1 (e1.trans e2.symm))
    · have h2 := h1.2.2
      rw [k1, k2] at h2
      exact le_of_mul_le_mul_left h2 h0
  obtain ⟨p', hp', q', hq', -, -, e2, e3⟩ := follow_part (follow ha.simple hWs hsub ho) mem0 mem1 zero_lt_one
  have hq1 : q' = 1 := hWs hq' mem1 (by
    rw [e2, show a.run 1 = (Z s).run 1 from ha.finish, show (Z s).run 1 = X.start from (hZ.1.1 s).2.2,
      show (W s).run 1 = Y.start from (hW.1.1 s).2.2, hst])
  subst hq1
  exact ⟨p', hp', by rw [e3, StrongMarkov.part_zero_one']⟩

end IGBlueprint.Lib.N60_4Fin
