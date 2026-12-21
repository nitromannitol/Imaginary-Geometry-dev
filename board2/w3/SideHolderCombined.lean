import IGBlueprint.Lib.N3_2SampleRead
import IGBlueprint.Lib.N3_2Pasted

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint N3_2 N4_5D N6_6Region

abbrev sideShore (side : Side) : Set Sph := closure side.physicalRay

def sideContacts (side : Side) (c : Curve) := unitInterval ∩ c.run ⁻¹' sideShore side

def SideThin (side : Side) (c : Curve) : Prop :=
  ∀ x : ℚ, (x : ℝ) ∈ side.ray → realPt x ∉ c.trace

theorem shore_cases {side : Side} {z : Sph} (hz : z ∈ sideShore side) :
    z = pole ∨ ∃ x : ℝ, 0 ≤ side.sign*x ∧ z = realPt x := by
  rcases N14_1.closure_physicalRay side hz with e | ⟨x,hx,rfl⟩
  · exact Or.inl e
  · exact Or.inr ⟨x,hx,rfl⟩

theorem shore_subset (side : Side) : sideShore side ⊆ closure half :=
  closure_minimal (by rintro _ ⟨x,_,rfl⟩; exact N9_8.realPt_mem_closure_half x) isClosed_closure

theorem sign_abs {side : Side} {x : ℝ} (hx : 0 ≤ side.sign*x) : side.sign*x = |x| := by
  cases side
  · simp only [Side.sign,neg_one_mul] at hx ⊢
    exact (abs_of_nonpos (by linarith)).symm
  · simp only [Side.sign,one_mul] at hx ⊢
    exact (abs_of_nonneg hx).symm

theorem height_radius_order {x y : ℝ} (h : |x| < |y|) :
    heightOf (realPt x) < heightOf (realPt y) := by
  rw [height_real,height_real]
  have hsq : x^2 < y^2 := by nlinarith [sq_abs x,sq_abs y,abs_nonneg x,abs_nonneg y]
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) (by linarith)) _

theorem shore_height_inj {side : Side} : InjOn heightOf (sideShore side) := by
  intro z hz w hw he
  rcases shore_cases hz with rfl|⟨x,hx,rfl⟩ <;>
    rcases shore_cases hw with rfl|⟨y,hy,rfl⟩
  · rfl
  · exact ((real_height_lt _).ne (he.symm.trans height_infty)).elim
  · exact ((real_height_lt _).ne (he.trans height_infty)).elim
  rcases lt_trichotomy |x| |y| with h|h|h
  · exact ((height_radius_order h).ne he).elim
  · rw [←sign_abs hx,←sign_abs hy] at h
    have e : x = y := mul_left_cancel₀ (by cases side <;> norm_num [Side.sign]) h
    rw [e]
  · exact ((height_radius_order h).ne he.symm).elim

theorem sideContacts_compact (side : Side) (c : Curve) : IsCompact (sideContacts side c) :=
  isCompact_Icc.inter_right (isClosed_closure.preimage (N17_2Window.continuous_run c))

theorem side_end_contacts {side : Side} {c : Curve} (hc : halfChord c) :
    (0 : ℝ) ∈ sideContacts side c ∧ 1 ∈ sideContacts side c := by
  refine ⟨⟨⟨le_rfl,zero_le_one⟩,?_⟩,⟨⟨zero_le_one,le_rfl⟩,?_⟩⟩
  · change c.start ∈ sideShore side
    rw [hc.1,← show realPt 0 = pt 0 by simp [realPt]]
    exact N14_1.zero_mem_closure_ray _
  · change c.finish ∈ sideShore side
    rw [hc.2.1]; exact N14_1.pole_mem_closure_ray _

theorem side_contact_order {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) :
    StrictMonoOn (heightOf ∘ c.run) (sideContacts side c) := by
  intro u hu v hv huv
  change heightOf (c.run u) < heightOf (c.run v)
  have h1 : c.run 1 = pole := hc.2.2.1
  rcases shore_cases hu.2 with e|⟨a,ha,ea⟩
  · have := hc.1 hu.1 (side_end_contacts (side := side) hc.2).2.1 (e.trans h1.symm)
    exact (huv.not_ge (by rw [this]; exact hv.1.2)).elim
  rw [ea]
  rcases shore_cases hv.2 with e|⟨b,hb,eb⟩
  · rw [e,height_infty]; exact real_height_lt _
  rw [eb]
  rcases lt_trichotomy |a| |b| with h|h|h
  · exact height_radius_order h
  · rw [←sign_abs ha,←sign_abs hb] at h
    have e : a = b := mul_left_cancel₀ (by cases side <;> norm_num [Side.sign]) h
    exact (huv.ne (hc.1 hu.1 hv.1 (by rw [ea,eb,e]))).elim
  · have hr := N6_6Rec.rec_of_simple hc.1 hc.2.1 h1 hc.2.2.2
    have hsame : 0 ≤ b*a := by
      cases side
      · simp only [Side.sign,neg_one_mul] at ha hb
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · simp only [Side.sign,one_mul] at ha hb
        exact mul_nonneg hb ha
    exact (huv.not_ge (times_lt hc.1 hc.2.1 h1 hr hv.1 hu.1 eb ea h hsame).le).elim

theorem side_ray_preconnected (side : Side) : IsPreconnected side.physicalRay := by
  unfold Side.physicalRay
  exact (N4_5ZE.convex_ray side).isPreconnected.image _
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn

variable {side : Side} {c : Curve} {p : Pocket}

theorem side_limits (hp : p.ofChord c) (hs : p.side = side) :
    c.run p.first ∈ closure p.base ∧ c.run p.last ∈ closure p.base := by
  have hsc := hp.2.2.2.2.1.1
  have hsub : side.physicalRay ⊆ closure half := subset_closure.trans (shore_subset side)
  unfold Pocket.base bank
  rw [hs,← hsc.2.1,← hsc.2.2]
  exact ⟨((hsc.1.2 _ (N9_8.realPt_mem_closure_half 0)).mono hsub).mem_closure_image
    (N14_1.zero_mem_closure_ray _),
    ((hsc.1.2 _ N17_2Chart.pole_mem).mono hsub).mem_closure_image
      (N14_1.pole_mem_closure_ray _)⟩

theorem side_base (hp : p.ofChord c) (hs : p.side = side) : p.base ⊆ sideShore side :=
  (show p.base ⊆ side.physicalRay by rw [← hs]; exact hp.2.2.2.2.2.1).trans subset_closure

theorem side_contacts (hp : p.ofChord c) (hs : p.side = side) :
    p.first ∈ sideContacts side c ∧ p.last ∈ sideContacts side c := by
  have he := side_limits hp hs
  have h := closure_minimal (side_base hp hs) isClosed_closure
  exact ⟨⟨⟨hp.1,hp.2.1.le.trans hp.2.2.1⟩,h he.1⟩,
    ⟨⟨hp.1.trans hp.2.1.le,hp.2.2.1⟩,h he.2⟩⟩

theorem side_height_not_base (hp : p.ofChord c) (hs : p.side = side)
    {t : ℝ} (ht : t ∈ sideContacts side c) : heightOf (c.run t) ∉ heightOf '' p.base := by
  rintro ⟨q,hq,he⟩
  have e := shore_height_inj (side_base hp hs hq) ht.2 he
  exact disjoint_left.1 hp.2.2.2.2.2.2.1 hq (e.symm ▸ N9_8.run_mem_trace c t)

end IGBlueprint.Lib.N5_3


set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint IGBlueprint.Lib.N3_2 N4_5D N6_6Region N4_3Rep N4_5B
local notation "I" => unitInterval

/-! The side component paste for a simple half-plane chord may have contacts
on the opposite shore. The contact order, gap geometry and compactness arguments
of the free-chord paste use only simplicity and the half-chord condition. -/

def SideDisks (side : Side) (c : Curve) := {U : Window // ∃ p : Pocket, p.ofChord c ∧ p.side = side ∧ p.dom = U}

def sideRepresentative {side : Side} {c : Curve} (i : SideDisks side c) : Pocket := Classical.choose i.property

theorem side_rep_info {side : Side} {c : Curve} (i : SideDisks side c) :
    (sideRepresentative i).ofChord c ∧ (sideRepresentative i).side = side ∧
      (sideRepresentative i).dom = i.val := Classical.choose_spec i.property

def sideDiskOf {side : Side} {c : Curve} {p : Pocket} (hp : p.ofChord c) (hs : p.side = side) : SideDisks side c :=
  ⟨p.dom,p,hp,hs,rfl⟩

def SidePiece (side : Side) (c : Curve) (i : SideDisks side c) (z : Curve) : Prop :=
  z.Simple ∧ z.start = c.run (sideRepresentative i).first ∧ z.finish = c.run (sideRepresentative i).last ∧
    z.trace ⊆ closure (onSphere i.val)

section
variable {side : Side} {c : Curve} {p : Pocket}

theorem height_base (hc : (c.Simple ∧ halfChord c)) (hp : p.ofChord c) (hs : p.side = side) :
    heightOf '' p.base = Ioo (heightOf (c.run p.first)) (heightOf (c.run p.last)) := by
  obtain ⟨hf,hl⟩ := side_contacts hp hs
  have hsub := (side_base hp hs).trans (shore_subset side)
  have hcont := height_cont.mono hsub
  have hconn := side_ray_preconnected side
  have hb : IsPreconnected p.base := by
    unfold Pocket.base bank
    rw [hs]
    exact hconn.image _ (hp.2.2.2.2.1.1.1.2.mono (subset_closure.trans (shore_subset side)))
  have he := side_limits hp hs
  exact open_interval_of_ends (hb.image _ hcont) (side_contact_order hc hf hl hp.2.1)
    (((height_cont _ ((shore_subset side) hf.2)).mono hsub).mem_closure_image he.1)
    (((height_cont _ ((shore_subset side) hl.2)).mono hsub).mem_closure_image he.2)
    (side_height_not_base hp hs hf) (side_height_not_base hp hs hl)

theorem gap_side (hc : (c.Simple ∧ halfChord c)) (hp : p.ofChord c) (hs : p.side = side) :
    Disjoint (Ioo p.first p.last) (sideContacts side c) := by
  obtain ⟨hf,hl⟩ := side_contacts hp hs
  refine disjoint_left.2 fun t ht htc => side_height_not_base hp hs htc ?_
  rw [height_base hc hp hs]
  exact ⟨side_contact_order hc hf htc ht.1,side_contact_order hc htc hl ht.2⟩

end

section
variable {side : Side} {c : Curve} {t a b : ℝ}

theorem gap_ends (hc : (c.Simple ∧ halfChord c)) (ht : t ∈ unitInterval) (hn : t ∉ sideContacts side c) :
    ∃ a ∈ sideContacts side c, ∃ b ∈ sideContacts side c, t ∈ Ioo a b ∧ Disjoint (Ioo a b) (sideContacts side c) := by
  obtain ⟨h0,h1⟩ := side_end_contacts (side := side) hc.2
  obtain ⟨a,⟨ha,hat⟩,hma⟩ := ((sideContacts_compact side c).inter_right (isClosed_Iic (a := t))).exists_isMaxOn
    ⟨0,h0,ht.1⟩ continuous_id.continuousOn
  obtain ⟨b,⟨hb,hbt⟩,hmb⟩ := ((sideContacts_compact side c).inter_right (isClosed_Ici (a := t))).exists_isMinOn
    ⟨1,h1,ht.2⟩ continuous_id.continuousOn
  refine ⟨a,ha,b,hb,⟨lt_of_le_of_ne hat (fun h => hn (h ▸ ha)),
    lt_of_le_of_ne hbt (fun h => hn (h.symm ▸ hb))⟩,disjoint_left.2 ?_⟩
  intro u hu huc
  rcases le_total u t with h|h
  · exact hu.1.not_ge (hma ⟨huc,h⟩)
  · exact hu.2.not_ge (hmb ⟨huc,h⟩)

theorem between_contacts (hc : (c.Simple ∧ halfChord c)) (ha : a ∈ sideContacts side c) (hb : b ∈ sideContacts side c)
    (hab : a < b) (hd : Disjoint (Ioo a b) (sideContacts side c)) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = side ∧ p.first = a ∧ p.last = b := by
  have hm := side_contact_order (side := side) hc
  obtain ⟨r,har,hrb⟩ := exists_between (hm ha hb hab)
  have hr : r ∈ heightOf '' (sideShore side) := by
    have hconn : IsPreconnected (sideShore side) := (side_ray_preconnected side).closure
    exact (hconn.image _ (height_cont.mono (shore_subset side))).ordConnected.out
      (mem_image_of_mem _ ha.2) (mem_image_of_mem _ hb.2) ⟨har.le,hrb.le⟩
  obtain ⟨z,hz,rfl⟩ := hr
  have hmiss : z ∉ c.trace := by
    rintro ⟨u,hu,rfl⟩
    have huc : u ∈ sideContacts side c := ⟨hu,hz⟩
    exact disjoint_left.1 hd ⟨(hm.lt_iff_lt ha huc).1 har,(hm.lt_iff_lt huc hb).1 hrb⟩ huc
  rcases shore_cases hz with rfl|⟨x,hx,rfl⟩
  · exact (hmiss (hc.2.2.1 ▸ N9_8.run_mem_trace c 1)).elim
  obtain ⟨p,hp,hxp,-⟩ := N6_6Pocket.exists_ispec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hmiss
  have hs : p.side = side := by
    obtain ⟨y,hy,he⟩ := hp.2.2.2.2.2.1 hxp
    have e := N4_5D.realPt_inj he
    subst y
    have hs0 : 0 < side.sign*x := lt_of_le_of_ne hx (fun h => by
      have h' : x = 0 := (mul_eq_zero.1 h.symm).resolve_left (by cases side <;> norm_num [Side.sign])
      subst x
      apply hmiss
      change pt 0 ∈ c.trace
      rw [←hc.2.1]
      exact N9_8.run_mem_trace c 0)
    exact N6_6.side_eq_of_sign hy hs0
  have hmem := mem_image_of_mem heightOf hxp
  rw [height_base hc hp hs] at hmem
  obtain ⟨hf,hl⟩ := side_contacts hp hs
  have hd' := disjoint_left.1 (gap_side hc hp hs)
  have hfb := (hm.lt_iff_lt hf hb).1 (hmem.1.trans hrb)
  have hal := (hm.lt_iff_lt ha hl).1 (har.trans hmem.2)
  refine ⟨p,hp,hs,le_antisymm (le_of_not_gt fun h => disjoint_left.1 hd ⟨h,hfb⟩ hf)
    (le_of_not_gt fun h => hd' ⟨h,hal⟩ ha),le_antisymm (le_of_not_gt fun h => hd' ⟨hfb,h⟩ hb)
    (le_of_not_gt fun h => disjoint_left.1 hd ⟨hal,h⟩ hl)⟩

end

section
variable {side : Side} {c : Curve} {p q : Pocket}

theorem dom_of_times (hc : (c.Simple ∧ halfChord c)) (hp : p.ofChord c) (hs : p.side = side)
    (hq : q.ofChord c) (ht : q.side = side)
    (hf : p.first = q.first) (hl : p.last = q.last) : p.dom = q.dom := by
  obtain ⟨a,b⟩ := side_contacts hp hs
  obtain ⟨r,hr⟩ := nonempty_Ioo.2 (side_contact_order hc a b hp.2.1)
  change r ∈ Ioo (heightOf (c.run p.first)) (heightOf (c.run p.last)) at hr
  have hr' := hr
  rw [← height_base hc hp hs] at hr
  rw [hf,hl,← height_base hc hq ht] at hr'
  obtain ⟨z,hz,rfl⟩ := hr
  obtain ⟨u,hu,he⟩ := hr'
  have e := shore_height_inj (side_base hq ht hu) (side_base hp hs hz) he
  subst u
  obtain ⟨x,_,rfl⟩ := hp.2.2.2.2.2.1 hz
  have hm : realPt x ∉ c.trace := disjoint_left.1 hp.2.2.2.2.2.2.1 hz
  have heq := region_at (dom_region hp) (dom_region hq) (dom_in hp) (dom_in hq)
    (dom_closed hp) (dom_closed hq) hm (base_closure hp hz) (base_closure hq hu)
  apply SetLike.coe_injective
  exact (Set.image_injective.mpr OnePoint.coe_injective) heq

theorem times_of_dom (hc : (c.Simple ∧ halfChord c)) (hp : p.ofChord c) (hq : q.ofChord c) (h : p.dom = q.dom) :
    p.first = q.first ∧ p.last = q.last := by
  obtain ⟨hf,hl⟩ := same_ends hp hq hc.1 (congrArg onSphere h)
  unfold Pocket.entry at hf
  unfold Pocket.exit at hl
  rw [hp.2.2.2.2.1.1.2.1,hq.2.2.2.2.1.1.2.1] at hf
  rw [hp.2.2.2.2.1.1.2.2,hq.2.2.2.2.1.1.2.2] at hl
  have hf' {r : Pocket} (hr : r.ofChord c) : r.first ∈ unitInterval := ⟨hr.1,hr.2.1.le.trans hr.2.2.1⟩
  have hl' {r : Pocket} (hr : r.ofChord c) : r.last ∈ unitInterval := ⟨hr.1.trans hr.2.1.le,hr.2.2.1⟩
  exact ⟨hc.1 (hf' hp) (hf' hq) hf,hc.1 (hl' hp) (hl' hq) hl⟩

theorem dom_of_overlap (hc : (c.Simple ∧ halfChord c)) (hp : p.ofChord c) (hs : p.side = side)
    (hq : q.ofChord c) (ht : q.side = side) {t : ℝ}
    (hu : t ∈ Ioo p.first p.last) (hv : t ∈ Ioo q.first q.last) : p.dom = q.dom := by
  have h := disjoint_left.1 (gap_side hc hp hs)
  have h' := disjoint_left.1 (gap_side hc hq ht)
  obtain ⟨a,b⟩ := side_contacts hp hs
  obtain ⟨a',b'⟩ := side_contacts hq ht
  exact dom_of_times hc hp hs hq ht
    (le_antisymm (le_of_not_gt fun e => h' ⟨e,hu.1.trans hv.2⟩ a)
      (le_of_not_gt fun e => h ⟨e,hv.1.trans hu.2⟩ a'))
    (le_antisymm (le_of_not_gt fun e => h ⟨hu.1.trans hv.2,e⟩ b')
      (le_of_not_gt fun e => h' ⟨hv.1.trans hu.2,e⟩ b))

theorem countable_disks (hc : (c.Simple ∧ halfChord c)) : Countable (SideDisks side c) := by
  have h (i : SideDisks side c) := exists_rat_btwn (side_rep_info i).1.2.1
  choose r hr using h
  refine Function.Injective.countable (f := r) ?_
  intro i j hij
  have hi := hr i
  rw [hij] at hi
  have he := dom_of_overlap hc (side_rep_info i).1 (side_rep_info i).2.1
    (side_rep_info j).1 (side_rep_info j).2.1 hi (hr j)
  rw [(side_rep_info i).2.2,(side_rep_info j).2.2] at he
  exact Subtype.ext he

end

section
variable {side : Side} {c : Curve} {t : ℝ}

theorem small_disk (hc : (c.Simple ∧ halfChord c)) (ht : t ∈ sideContacts side c)
    {U : Set Sph} (hu : U ∈ 𝓝 (c.run t)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : Pocket, p.ofChord c → p.side = side →
      t-δ < p.first → p.last < t+δ → closure (onSphere p.dom) ⊆ U := by
  have ht' := (shore_subset side) ht.2
  have htc : ContinuousOn Tsph (closure half) := fun _ h => (continuousAt_Tsph h).continuousWithinAt
  obtain ⟨r,hr,hball⟩ := compact_coordinate isClosed_closure.isCompact htc Tsph_inj ht' hu
  have hr' : Tsph ⁻¹' ball (Tsph (c.run t)) r ∈ 𝓝 (c.run t) :=
    (continuousAt_Tsph ht').preimage_mem_nhds (ball_mem_nhds _ hr)
  obtain ⟨s,hs,hout⟩ := compact_coordinate isClosed_closure.isCompact
    (height_cont.mono (shore_subset side)) shore_height_inj ht.2 hr'
  have hc' : ContinuousAt c.run t := (N17_2Window.continuous_run c).continuousAt
  have hh : ContinuousAt (heightOf ∘ c.run) t :=
    (continuousAt_const.add (Complex.continuous_im.continuousAt.comp (continuousAt_Tsph ht'))).comp hc'
  obtain ⟨δ,hδ,hnear⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (hc'.preimage_mem_nhds hr') (hh.preimage_mem_nhds (ball_mem_nhds _ hs)))
  refine ⟨δ,hδ,fun p hp hp' ha hb z hz => ?_⟩
  have hcl := closure_mono ((dom_in hp).trans sdiff_subset)
  apply hball z (hcl hz)
  have hmem {u : ℝ} (h : u ∈ Icc p.first p.last) : u ∈ ball t δ := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [h.1,h.2]
  refine disk_estimate hp ?_ (fun u h => (hnear (hmem h)).1) z hz
  intro w hw
  apply hout w (side_base hp hp' hw)
  have h := mem_image_of_mem heightOf hw
  rw [height_base hc hp hp'] at h
  have he {u : ℝ} (h : u ∈ Icc p.first p.last) :
      -s < heightOf (c.run u) - heightOf (c.run t) ∧
      heightOf (c.run u) - heightOf (c.run t) < s := by
    rw [← abs_lt,← Real.dist_eq]
    exact (hnear (hmem h)).2
  have hf := he (left_mem_Icc.mpr hp.2.1.le)
  have hl := he (right_mem_Icc.mpr hp.2.1.le)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hf.1,hl.2,h.1,h.2]

end

section
variable {side : Side} {c : Curve} {y : ℝ → Sph}

theorem interval_exists (hc : (c.Simple ∧ halfChord c)) {x : ℝ} (hx : x ∈ unitInterval) (hn : x ∉ sideContacts side c) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = side ∧ x ∈ Ioo p.first p.last := by
  obtain ⟨a,ha,b,hb,hu,hd⟩ := gap_ends hc hx hn
  obtain ⟨p,hp,hs,hf,hl⟩ := between_contacts hc ha hb (hu.1.trans hu.2) hd
  exact ⟨p,hp,hs,by rwa [hf,hl]⟩

theorem control_one (hc : (c.Simple ∧ halfChord c))
    (hpiece : ∀ p : Pocket, p.ofChord c → p.side = side → ContinuousOn y (Icc p.first p.last))
    {t : ℝ} {U : Set Sph} (hu : U ∈ 𝓝 (y t)) (a : ℝ) :
    ∀ᶠ x in 𝓝 t, ∀ p : Pocket, p.ofChord c → p.side = side →
      a ∈ Ioo p.first p.last → x ∈ Icc p.first p.last → y x ∈ U := by
  by_cases h : ∃ p : Pocket, p.ofChord c ∧ p.side = side ∧ a ∈ Ioo p.first p.last
  swap
  · exact Eventually.of_forall fun _ p hp hs ha => (h ⟨p,hp,hs,ha⟩).elim
  obtain ⟨q,hq,ht,ha⟩ := h
  have hq' : ∀ᶠ x in 𝓝 t, x ∈ Icc q.first q.last → y x ∈ U := by
    by_cases hm : t ∈ Icc q.first q.last
    · exact eventually_nhdsWithin_iff.mp ((hpiece q hq ht t hm).eventually hu)
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hm] with x hx h'
    exact (hx h').elim
  filter_upwards [hq'] with x hx p hp hs hmem
  obtain ⟨hf,hl⟩ := times_of_dom hc hp hq (dom_of_overlap hc hp hs hq ht hmem ha)
  rwa [hf,hl]

theorem continuous_pieces (hc : (c.Simple ∧ halfChord c))
    (he : EqOn y c.run (sideContacts side c))
    (hpiece : ∀ p : Pocket, p.ofChord c → p.side = side → ContinuousOn y (Icc p.first p.last))
    (himage : ∀ p : Pocket, p.ofChord c → p.side = side →
      MapsTo y (Icc p.first p.last) (closure (onSphere p.dom))) :
    ContinuousOn y unitInterval := by
  intro t ht
  by_cases hn : t ∈ sideContacts side c
  swap
  · obtain ⟨p,hp,hs,h⟩ := interval_exists hc ht hn
    exact ((hpiece p hp hs).continuousAt (Icc_mem_nhds h.1 h.2)).continuousWithinAt
  intro U hu
  have hu' : U ∈ 𝓝 (c.run t) := he hn ▸ hu
  obtain ⟨δ,hδ,hsmall⟩ := small_disk hc hn hu'
  have hnear : Ioo (t-δ/2) (t+δ/2) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  change ∀ᶠ x in 𝓝[unitInterval] t, y x ∈ U
  rw [eventually_nhdsWithin_iff]
  have hct : ContinuousAt c.run t := (N17_2Window.continuous_run c).continuousAt
  filter_upwards [hnear,hct.preimage_mem_nhds hu',control_one hc hpiece hu (t-δ/2),
      control_one hc hpiece hu (t+δ/2)] with x hx hcx hleft hright hx'
  by_cases hn' : x ∈ sideContacts side c
  · rw [he hn'];exact hcx
  obtain ⟨p,hp,hs,h⟩ := interval_exists hc hx' hn'
  have hm := Ioo_subset_Icc_self h
  by_cases hlo : t-δ < p.first
  · by_cases hhi : p.last < t+δ
    · exact hsmall p hp hs hlo hhi (himage p hp hs hm)
    exact hright p hp hs ⟨h.1.trans hx.2,by linarith⟩ hm
  exact hleft p hp hs ⟨by linarith,hx.1.trans h.2⟩ hm

end

section
variable {side : Side} {c : Curve} {y : ℝ → Sph} {p q : Pocket} {x : ℝ}

theorem membership_time (hc : (c.Simple ∧ halfChord c)) (he : EqOn y c.run (sideContacts side c))
    (hi : ∀ p : Pocket, p.ofChord c → p.side = side → InjOn y (Icc p.first p.last))
    (hm : ∀ p : Pocket, p.ofChord c → p.side = side →
      MapsTo y (Icc p.first p.last) (closure (onSphere p.dom)))
    (hq : q.ofChord c) (ht : q.side = side) (hx : x ∈ unitInterval)
    (hz : y x ∈ closure (onSphere q.dom)) : x ∈ Icc q.first q.last := by
  by_cases hh : x ∈ sideContacts side c
  · rw [he hh] at hz
    exact (run_mem hq hc.1 hx).mp hz
  obtain ⟨p,hp,hs,hxp⟩ := interval_exists hc hx hh
  have hx' := Ioo_subset_Icc_self hxp
  have hu := hm p hp hs hx'
  suffices h : p.dom = q.dom by
    obtain ⟨e,e'⟩ := times_of_dom hc hp hq h
    rwa [← e,← e']
  by_cases h : y x ∈ c.trace
  swap
  · exact disks_eq_off_trace hp hq h hu hz
  obtain ⟨u,hu',heu⟩ := h
  rw [← heu] at hu hz
  have hup := (run_mem hp hc.1 hu').mp hu
  have huq := (run_mem hq hc.1 hu').mp hz
  have hn : u ∉ sideContacts side c := by
    intro huc
    have e := hi p hp hs hup hx' ((he huc).trans heu)
    exact hh (e ▸ huc)
  have hmem {r : Pocket} (hr : r.ofChord c) (hr' : r.side = side)
      (hru : u ∈ Icc r.first r.last) : u ∈ Ioo r.first r.last := by
    obtain ⟨ha,hb⟩ := side_contacts hr hr'
    exact ⟨lt_of_le_of_ne hru.1 (fun e => hn (e ▸ ha)),
      lt_of_le_of_ne hru.2 (fun e => hn (e.symm ▸ hb))⟩
  exact dom_of_overlap hc hp hs hq ht (hmem hp hs hup) (hmem hq ht huq)

theorem pieces_inj (hc : (c.Simple ∧ halfChord c)) (he : EqOn y c.run (sideContacts side c))
    (hi : ∀ p : Pocket, p.ofChord c → p.side = side → InjOn y (Icc p.first p.last))
    (hm : ∀ p : Pocket, p.ofChord c → p.side = side →
      MapsTo y (Icc p.first p.last) (closure (onSphere p.dom))) :
    InjOn y unitInterval := by
  have h {t u : ℝ} (ht : t ∈ unitInterval) (hu : u ∈ unitInterval)
      (e : y t = y u) (hn : t ∉ sideContacts side c) : t = u := by
    obtain ⟨p,hp,hs,h⟩ := interval_exists hc ht hn
    have ht' := Ioo_subset_Icc_self h
    exact hi p hp hs ht' (membership_time hc he hi hm hp hs hu (e ▸ hm p hp hs ht')) e
  intro t ht u hu e
  by_cases ht' : t ∈ sideContacts side c
  · by_cases hu' : u ∈ sideContacts side c
    · exact hc.1 ht hu ((he ht').symm.trans (e.trans (he hu')))
    · exact (h hu ht e.symm hu').symm
  · exact h ht hu e ht'

end

section
variable {side : Side} {c : Curve} {p : Pocket}

def pasteRun (hc : (c.Simple ∧ halfChord c)) (Y : SideDisks side c → Curve) (x : ℝ) : Sph :=
  if h : x ∈ unitInterval ∧ x ∉ sideContacts side c then
    let hgap := interval_exists hc h.1 h.2
    let hp := hgap.choose_spec
    (Y (sideDiskOf hp.1 hp.2.1)).run (localTime hgap.choose x)
  else c.run x
variable (hc : (c.Simple ∧ halfChord c)) {Y : SideDisks side c → Curve}

theorem paste_contact : EqOn (pasteRun hc Y) c.run (sideContacts side c) := by
  intro x hx
  exact dif_neg (fun h => h.2 hx)

theorem paste_open (hp : p.ofChord c) (hs : p.side = side) {x : ℝ}
    (hx : x ∈ Ioo p.first p.last) :
    pasteRun hc Y x = (Y (sideDiskOf hp hs)).run (localTime p x) := by
  have h : x ∈ unitInterval ∧ x ∉ sideContacts side c :=
    ⟨⟨hp.1.trans hx.1.le,hx.2.le.trans hp.2.2.1⟩,disjoint_left.mp (gap_side hc hp hs) hx⟩
  rw [pasteRun,dif_pos h]
  let hgap := interval_exists hc h.1 h.2
  obtain ⟨hq,ht,hy⟩ := hgap.choose_spec
  have hd := dom_of_overlap hc hq ht hp hs hy hx
  obtain ⟨hf,hl⟩ := times_of_dom hc hq hp hd
  change (Y (sideDiskOf hq ht)).run (localTime hgap.choose x) = _
  rw [show sideDiskOf hq ht = sideDiskOf hp hs from Subtype.ext hd,localTime,hf,hl]
  rfl

theorem paste_closed (hY : ∀ i, SidePiece side c i (Y i)) (hp : p.ofChord c) (hs : p.side = side) :
    EqOn (pasteRun hc Y) ((Y (sideDiskOf hp hs)).run ∘ localTime p) (Icc p.first p.last) := by
  let i := sideDiskOf hp hs
  have h := hY i
  obtain ⟨hf,hl⟩ := times_of_dom hc (side_rep_info i).1 hp (side_rep_info i).2.2
  obtain ⟨ht,hu⟩ := side_contacts hp hs
  intro x hx
  rcases hx.1.eq_or_lt with e | e
  · subst x
    rw [paste_contact hc ht,Function.comp_apply,localTime,sub_self,zero_div]
    exact (h.2.1.trans (congrArg c.run hf)).symm
  rcases hx.2.eq_or_lt with f | f
  · subst x
    rw [paste_contact hc hu,Function.comp_apply,localTime,div_self (sub_pos.mpr hp.2.1).ne']
    exact (h.2.2.1.trans (congrArg c.run hl)).symm
  exact paste_open hc hp hs ⟨e,f⟩

end

section
variable {side : Side} {c : Curve} {a b : ℝ}

theorem not_all_contacts (hc : (c.Simple ∧ halfChord c)) (hm : SideThin side c) (hab : a < b) (hb : b < 1) :
    ¬ Icc a b ⊆ sideContacts side c := by
  intro h
  have hfin {t : ℝ} (ht : t ∈ Icc a b) : ∃ x : ℝ, 0 ≤ side.sign*x ∧ c.run t = realPt x := by
    rcases shore_cases (h ht).2 with e|e
    · have h1 : c.run 1 = pole := hc.2.2.1
      exact ((ht.2.trans_lt hb).ne (hc.1 (h ht).1 (side_end_contacts (side := side) hc.2).2.1 (e.trans h1.symm))).elim
    exact e
  obtain ⟨x,hx,ex⟩ := hfin (left_mem_Icc.2 hab.le)
  obtain ⟨y,hy,ey⟩ := hfin (right_mem_Icc.2 hab.le)
  have ho := side_contact_order hc (h (left_mem_Icc.2 hab.le)) (h (right_mem_Icc.2 hab.le)) hab
  simp only [Function.comp_apply,ex,ey] at ho
  have hyx : side.sign*x < side.sign*y := by
    rw [sign_abs hx,sign_abs hy]
    rcases lt_trichotomy |x| |y| with h'|h'|h'
    · exact h'
    · rw [←sign_abs hx,←sign_abs hy] at h'
      have e : x = y := mul_left_cancel₀ (by cases side <;> norm_num [Side.sign]) h'
      have e : heightOf (realPt x) = heightOf (realPt y) := by rw [e]
      exact (ho.ne e).elim
    · exact (ho.not_ge (height_radius_order h').le).elim
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hyx
  have hq0 : (0 : ℝ) < q := hx.trans_lt hq
  let z : ℚ := if side = .left then -q else q
  have hz : (z : ℝ) = side.sign*(q : ℝ) := by cases side <;> simp [z,Side.sign]
  have hz' : (z : ℝ) ∈ side.ray := by
    change 0 < side.sign*(z : ℝ)
    rw [hz,←mul_assoc,N6_6.sign_mul_self,one_mul]
    exact hq0
  have hzabs : |(z : ℝ)| = q := by rw [hz,abs_mul,abs_of_pos hq0,show |side.sign| = 1 by cases side <;> norm_num [Side.sign],one_mul]
  have hqc : realPt z ∈ sideShore side := subset_closure (N9_8.mem_physicalRay.mpr hz')
  have hcont : ContinuousOn (heightOf ∘ c.run) (Icc a b) :=
    height_cont.comp (N17_2Window.continuous_run c).continuousOn (fun _ ht => shore_subset side (h ht).2)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab.le hcont
    (show heightOf (realPt z) ∈ Icc _ _ from by
      simp only [Function.comp_apply,ex,ey]
      rw [sign_abs hx] at hq
      rw [sign_abs hy] at hq'
      exact ⟨(height_radius_order (by rwa [hzabs])).le,(height_radius_order (by rwa [hzabs])).le⟩)
  exact hm z hz' ⟨t,(h ht).1,shore_height_inj (h ht).2 hqc he⟩

theorem exists_noncontact (hc : (c.Simple ∧ halfChord c)) (hm : SideThin side c) (hab : a < b) (hb : b ≤ 1) :
    ∃ t ∈ Ioo a b, t ∉ sideContacts side c := by
  obtain ⟨s,has,hsb⟩ := exists_between hab
  obtain ⟨u,hsu,hub⟩ := exists_between hsb
  by_contra! h
  exact not_all_contacts hc hm hsu (hub.trans_le hb) fun t ht =>
    h t ⟨has.trans_le ht.1,ht.2.trans_lt hub⟩

theorem gaps_dense (hc : (c.Simple ∧ halfChord c)) (hm : SideThin side c) :
    unitInterval ⊆ closure (unitInterval \ sideContacts side c) := by
  intro t ht
  rw [Metric.mem_closure_iff]
  intro ε hε
  let a := max 0 (t-ε)
  let b := min 1 (t+ε)
  have hab : a < b := max_lt (lt_min zero_lt_one (by linarith [ht.1]))
    (lt_min (by linarith [ht.2]) (by linarith))
  obtain ⟨s,hs,hn⟩ := exists_noncontact hc hm hab (min_le_left _ _)
  obtain ⟨h0,hlo⟩ := max_lt_iff.mp hs.1
  obtain ⟨h1,hhi⟩ := lt_min_iff.mp hs.2
  exact ⟨s,⟨⟨h0.le,h1.le⟩,hn⟩,by rw [Real.dist_eq,abs_lt];constructor <;> linarith⟩

end

section
variable {side : Side} {c : Curve} (hc : (c.Simple ∧ halfChord c)) {Y : SideDisks side c → Curve} (hY : ∀ i, SidePiece side c i (Y i))

include hY in
theorem paste_in {p : Pocket} (hp : p.ofChord c) (hs : p.side = side) :
    MapsTo (pasteRun hc Y) (Icc p.first p.last) (closure (onSphere p.dom)) := by
  intro x hx
  rw [paste_closed hc hY hp hs hx]
  exact (hY (sideDiskOf hp hs)).2.2.2 ⟨_,(time_bij hp).1 hx,rfl⟩

include hY in
theorem paste_cont : ContinuousOn (pasteRun hc Y) I := by
  refine continuous_pieces hc (paste_contact hc) ?_ (fun _ => paste_in hc hY)
  intro p hp hs
  apply ContinuousOn.congr _ (paste_closed hc hY hp hs)
  exact ((N17_2Window.continuous_run _).comp
    ((continuous_id.sub continuous_const).div_const _)).continuousOn

include hY in
theorem paste_inj : InjOn (pasteRun hc Y) I := by
  refine pieces_inj hc (paste_contact hc) ?_ (fun _ => paste_in hc hY)
  intro p hp hs x hx y hy e
  rw [paste_closed hc hY hp hs hx,paste_closed hc hY hp hs hy] at e
  have h := time_bij hp
  exact h.2.1 hx hy ((hY (sideDiskOf hp hs)).1 (h.1 hx) (h.1 hy) e)

def pasteRaw : RawCurve :=
  ⟨fun t => pasteRun hc Y t,(paste_cont hc hY).restrict⟩

theorem raw_inj : Function.Injective (pasteRaw hc hY) := fun _ _ e =>
  Subtype.ext (paste_inj hc hY (Subtype.property _) (Subtype.property _) e)

def pastedPath := Curve.ofRaw (pasteRaw hc hY)

theorem pasted_simple : (pastedPath hc hY).Simple := simple_ofRaw (raw_inj hc hY)

theorem pasted_trace : (pastedPath hc hY).trace = pasteRun hc Y '' I := by
  rw [pastedPath,N15_3G1Cut.trace_ofRaw]
  exact Set.ext fun _ => ⟨fun ⟨t,ht⟩ => ⟨t,t.2,ht⟩,fun ⟨t,ht,he⟩ => ⟨⟨t,ht⟩,he⟩⟩

theorem pasted_first {t : ℝ} (ht : t ∈ I) :
    (pastedPath hc hY).firstTime {pasteRun hc Y t} = Phi (pasteRaw hc hY) ⟨t,ht⟩ := by
  have hm : pasteRun hc Y t ∈ (pastedPath hc hY).trace :=
    (pasted_trace hc hY).symm ▸ mem_image_of_mem _ ht
  obtain ⟨hu,he⟩ := N17_2Step.firstTime_spec hm
  exact pasted_simple hc hY hu (Phi (pasteRaw hc hY) ⟨t,ht⟩).2
    (he.trans (run_Phi (raw_inj hc hY) ⟨t,ht⟩).symm)

theorem pasted_precedes {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    (pastedPath hc hY).precedes (pasteRun hc Y s) (pasteRun hc Y t) := by
  rw [Curve.precedes,pasted_trace,pasted_first hc hY hs,pasted_first hc hY ht]
  exact ⟨mem_image_of_mem _ hs,mem_image_of_mem _ ht,Phi_mono _ (show (⟨s,hs⟩ : I) ≤ ⟨t,ht⟩ from hst)⟩

end

section
variable {side : Side} {c : Curve} {p : Pocket} (hc : (c.Simple ∧ halfChord c)) {Y : SideDisks side c → Curve} (hY : ∀ i, SidePiece side c i (Y i))

include hY in
theorem in_pasted (hp : p.ofChord c) (hs : p.side = side) :
    (Y (sideDiskOf hp hs)).trace = pasteRun hc Y '' Icc p.first p.last := by
  rw [image_congr (paste_closed hc hY hp hs),image_comp,(time_bij hp).image_eq]
  rfl

theorem ends_pasted (hp : p.ofChord c) (hs : p.side = side) :
    p.entry = pasteRun hc Y p.first ∧ p.exit = pasteRun hc Y p.last := by
  obtain ⟨ha,hb⟩ := side_contacts hp hs
  rw [paste_contact hc ha,paste_contact hc hb]
  exact hp.2.2.2.2.1.1.2

theorem between_pasted (hp : p.ofChord c) (hs : p.side = side) :
    (pastedPath hc hY).between p.entry p.exit = Y (sideDiskOf hp hs) := by
  let i := sideDiskOf hp hs
  obtain ⟨ha,hb⟩ := side_contacts hp hs
  obtain ⟨hf,hl⟩ := times_of_dom hc (side_rep_info i).1 hp (side_rep_info i).2.2
  have h := hY i
  obtain ⟨he,hx⟩ := ends_pasted (Y := Y) hc hp hs
  have he' : p.entry = (Y i).start := by
    rw [he,paste_contact hc ha,h.2.1,hf]
  have hx' : p.exit = (Y i).finish := by
    rw [hx,paste_contact hc hb,h.2.2.1,hl]
  rw [he',hx']
  apply between_simple (pasted_simple hc hY) h.1
  · rw [in_pasted hc hY hp hs,pasted_trace]
    exact image_mono (Icc_subset_Icc hp.1 hp.2.2.1)
  · rw [← he',← hx',he,hx]
    exact pasted_precedes hc hY ha.1 hb.1 hp.2.1.le

end

section
variable {side : Side} {c : Curve} (hc : (c.Simple ∧ halfChord c)) {Y : SideDisks side c → Curve} (hY : ∀ i, SidePiece side c i (Y i))

theorem pasted_chord : halfChord (pastedPath hc hY) := by
  obtain ⟨ha,hb⟩ := side_end_contacts (side := side) hc.2
  have h₀ := run_Phi (raw_inj hc hY) 0
  have h₁ := run_Phi (raw_inj hc hY) 1
  rw [Phi_zero _ (clock_pos (raw_inj hc hY))] at h₀
  rw [Phi_one _ (clock_pos (raw_inj hc hY))] at h₁
  refine ⟨h₀.trans ((paste_contact hc ha).trans hc.2.1),
    h₁.trans ((paste_contact hc hb).trans hc.2.2.1),?_⟩
  rw [pasted_trace]
  rintro _ ⟨x,hx,rfl⟩
  by_cases h : x ∈ sideContacts side c
  · rw [paste_contact hc h]
    exact (shore_subset side) h.2
  obtain ⟨p,hp,hs,hu⟩ := interval_exists hc hx h
  exact closure_mono ((N6_6Region.dom_in hp).trans diff_subset)
    (paste_in hc hY hp hs (Ioo_subset_Icc_self hu))

theorem pasted (hm : SideThin side c) : Pasted c (pastedPath hc hY) side := by
  refine ⟨pasted_chord hc hY,pasted_simple hc hY,?_,?_,?_,?_⟩
  · rintro _ ⟨⟨x,hx,rfl⟩,hz⟩
    rw [pasted_trace]
    exact ⟨x,hx,paste_contact hc ⟨hx,subset_closure hz⟩⟩
  · intro p hp hs
    refine ⟨?_,?_⟩
    · obtain ⟨he,hx⟩ := ends_pasted (Y := Y) hc hp hs
      obtain ⟨ha,hb⟩ := side_contacts hp hs
      rw [he,hx]
      exact pasted_precedes hc hY ha.1 hb.1 hp.2.1.le
    · rw [between_pasted hc hY hp hs]
      exact (hY (sideDiskOf hp hs)).2.2.2
  · intro p q hp hs hq ht h
    rw [(ends_pasted (Y := Y) hc hp hs).2,(ends_pasted (Y := Y) hc hq ht).1]
    exact pasted_precedes hc hY (side_contacts hp hs).2.1 (side_contacts hq ht).1.1 h
  · rw [pasted_trace]
    rintro _ ⟨x,hx,rfl⟩
    refine closure_mono ?_ (((paste_cont hc hY x hx).mono diff_subset).mem_closure_image
      (gaps_dense hc hm hx))
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨p,hp,hs,hu⟩ := interval_exists hc ht.1 ht.2
    refine mem_iUnion₂.mpr ⟨p,⟨hp,hs⟩,?_⟩
    rw [between_pasted hc hY hp hs,in_pasted hc hY hp hs]
    exact mem_image_of_mem _ (Ioo_subset_Icc_self hu)

end

end IGBlueprint.Lib.N5_3

/-! A measurable realization of the pasted path using independent
coordinates indexed by physical disks. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical
namespace IGBlueprint.Lib.N5_3
open CurveBorel N3_2
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

variable {side : Side} {c : Curve}

theorem measurable_pasteRun (hc : c.Simple ∧ halfChord c) (t : ℝ) :
    Measurable (fun Y : SideDisks side c → Curve => pasteRun hc Y t) := by
  unfold pasteRun
  by_cases h : t ∈ unitInterval ∧ t ∉ sideContacts side c
  · simp only [dif_pos h]
    exact (N1_1.measurable_run _).comp (measurable_pi_apply _)
  · simp only [dif_neg h]
    exact measurable_const

theorem sample_map (hc : c.Simple ∧ halfChord c) (P : Measure (SideDisks side c → Curve))
    (hP : ∀ᵐ Y ∂P, ∀ i, SidePiece side c i (Y i)) :
    ∃ F : (SideDisks side c → Curve) → Curve, Measurable F ∧
      ∀ᵐ Y ∂P, ∃ h : ∀ i, SidePiece side c i (Y i), F Y = pastedPath (Y := Y) hc h := by
  let N := {Y : SideDisks side c → Curve | ¬ (∀ i, SidePiece side c i (Y i))}
  have hn : P N = 0 := hP
  let S := (toMeasurable P N)ᶜ
  have hs : MeasurableSet S := (measurableSet_toMeasurable P N).compl
  have hs' : ∀ᵐ Y ∂P, Y ∈ S := by
    exact measure_eq_zero_iff_ae_notMem.mp ((measure_toMeasurable (μ := P) N).trans hn)
  have hY (Y : SideDisks side c → Curve) (h : Y ∈ S) : ∀ i, SidePiece side c i (Y i) :=
    not_not.mp (fun he => h (subset_toMeasurable P N he))
  let Z := fun Y : SideDisks side c → Curve => if h : Y ∈ S then pasteRaw (Y := Y) hc (hY Y h) else default
  have hm : Measurable Z := by
    refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
    have he : (fun Y => Z Y t) = fun Y =>
        if Y ∈ S then pasteRun hc Y t else (default : RawCurve) t := by
      funext Y
      by_cases h : Y ∈ S <;> simp only [Z,dif_pos,h,dif_neg,if_pos,if_neg] <;> rfl
    rw [he]
    exact Measurable.ite hs (measurable_pasteRun hc _) measurable_const
  have hg : ∀ᵐ Y ∂P, ∃ h : ∀ i, SidePiece side c i (Y i),
      Curve.ofRaw (Z Y) = pastedPath (Y := Y) hc h := by
    apply hs'.mono
    intro Y hy
    have e : Z Y = pasteRaw (Y := Y) hc (hY Y hy) := by
      unfold Z
      rw [dif_pos hy]
    exact ⟨hY Y hy,congrArg Curve.ofRaw e⟩
  exact ⟨Curve.ofRaw ∘ Z,continuous_ofRaw.measurable.comp hm,hg⟩

end IGBlueprint.Lib.N5_3

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical

namespace IGBlueprint.Lib.N5_3
open IGBlueprint N3_2

/-- Given legal component read laws, the physical countable paste realizes
the complete holder law, including independence in arbitrary charts. -/
theorem holder_of_pieces {k b : ℝ} {w : Word} {side : Side} {c : Curve}
    (hc : c.Simple ∧ halfChord c) (hm : SideThin side c)
    {P : Measure (SideDisks side c → Curve)} [IsProbabilityMeasure P]
    (hP : ∀ᵐ Y ∂P, ∀ i, SidePiece side c i (Y i))
    (hreads : ∀ p : Pocket, ∀ hp : p.ofChord c, ∀ hs : p.side = side,
      ∃ v, p.readsWord w v b ∧ HasLawOn P (fun Y => pullArc p (Y (sideDiskOf hp hs))) (chordal k v))
    (hi : ∀ n : ℕ, ∀ p : Fin n → Pocket, ∀ hp : ∀ i, (p i).ofChord c ∧ (p i).side = side,
      Function.Injective (Pocket.dom ∘ p) →
        iIndepFun (fun i Y => pullArc (p i) (Y (sideDiskOf (hp i).1 (hp i).2))) P) :
    ∃ Q, HolderLaw k w side b c Q := by
  letI := countable_disks (side := side) hc
  obtain ⟨F,hF,hgood⟩ := sample_map hc P hP
  have he (p : Pocket) (hp : p.ofChord c) (hs : p.side = side) :
      (fun Y => pullArc p (Y (sideDiskOf hp hs))) =ᵐ[P] p.branch ∘ F := by
    filter_upwards [hgood] with Y hy
    obtain ⟨hY,ey⟩ := hy
    rw [Function.comp_apply,ey,Pocket.branch,between_pasted hc hY hp hs]
    rfl
  have hl (p : Pocket) (hp : p.ofChord c) (hs : p.side = side) :
      ∃ v, p.readsWord w v b ∧ HasLawOn (P.map F) p.branch (chordal k v) := by
    obtain ⟨v,hread,hlaw⟩ := hreads p hp hs
    exact ⟨v,hread,law_factor hF hlaw (he p hp hs)⟩
  refine ⟨P.map F,(Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance,?_,hl,?_⟩
  · apply AeFactor.ae_map_of_ae hF
    filter_upwards [hgood] with Y hy
    obtain ⟨hY,ey⟩ := hy
    rw [ey]
    exact pasted hc hY hm
  · intro n p hp hinj
    exact across_factor hF (fun i => (hl _ (hp i).1 (hp i).2).choose_spec.2.1)
      (hi n p hp hinj) (fun i => he _ (hp i).1 (hp i).2)

end IGBlueprint.Lib.N5_3