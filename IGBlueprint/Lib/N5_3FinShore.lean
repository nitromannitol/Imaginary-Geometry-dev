import IGBlueprint.Lib.N5_3FinSecant
import IGBlueprint.Lib.N3_2Disks

/-! Contacts of a simple half-plane chord with one closed real ray, on either side, the pockets
between successive contacts, and the countable family of physical disks. This is the two-sided
form of the shore files of node 3.2; no condition is put on the opposite ray. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N4_5D N6_6Region
open N3_2 (heightOf height_cont height_real height_infty real_height_lt open_interval_of_ends)

abbrev shore (σ : Side) : Set Sph := closure σ.physicalRay

theorem height_abs {x y : ℝ} (h : |x| < |y|) : heightOf (realPt x) < heightOf (realPt y) := by
  rw [height_real,height_real]
  have := sq_lt_sq.2 h
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) (by linarith)) _

theorem shore_cases {σ : Side} {z : Sph} (hz : z ∈ shore σ) :
    z = pole ∨ ∃ x : ℝ, 0 ≤ σ.sign * x ∧ z = realPt x := by
  rcases N14_1.closure_physicalRay σ hz with e | ⟨x,hx,rfl⟩
  · exact Or.inl e
  · exact Or.inr ⟨x,hx,rfl⟩

theorem shore_subset {σ : Side} : shore σ ⊆ closure half :=
  closure_minimal (by rintro _ ⟨x,_,rfl⟩; exact N9_8.realPt_mem_closure_half x) isClosed_closure

theorem abs_inj {σ : Side} {x y : ℝ} (hx : 0 ≤ σ.sign * x) (hy : 0 ≤ σ.sign * y) (h : |x| = |y|) :
    x = y := by
  rcases abs_eq_abs.1 h with e|e
  · exact e
  · subst e
    cases σ <;> simp only [Side.sign] at hx hy <;> linarith

theorem same_sign {σ : Side} {x y : ℝ} (hx : 0 ≤ σ.sign * x) (hy : 0 ≤ σ.sign * y) : 0 ≤ x * y := by
  have h := mul_nonneg hx hy
  have e : σ.sign * x * (σ.sign * y) = σ.sign * σ.sign * (x*y) := by ring
  rwa [e,N6_6.sign_mul_self,one_mul] at h

theorem height_inj {σ : Side} : InjOn heightOf (shore σ) := by
  intro z hz w hw he
  rcases shore_cases hz with rfl|⟨x,hx,rfl⟩ <;>
    rcases shore_cases hw with rfl|⟨y,hy,rfl⟩
  · rfl
  · exact ((real_height_lt _).ne (he.symm.trans height_infty)).elim
  · exact ((real_height_lt _).ne (he.trans height_infty)).elim
  rcases lt_trichotomy |x| |y| with h|h|h
  · exact ((height_abs h).ne he).elim
  · rw [abs_inj hx hy h]
  · exact ((height_abs h).ne he.symm).elim

def contacts (σ : Side) (c : Curve) := unitInterval ∩ c.run ⁻¹' shore σ

theorem contacts_compact (σ : Side) (c : Curve) : IsCompact (contacts σ c) :=
  isCompact_Icc.inter_right (isClosed_closure.preimage (N17_2Window.continuous_run c))

theorem end_contacts {σ : Side} {c : Curve} (hc : halfChord c) :
    (0 : ℝ) ∈ contacts σ c ∧ 1 ∈ contacts σ c := by
  refine ⟨⟨⟨le_rfl,zero_le_one⟩,?_⟩,⟨⟨zero_le_one,le_rfl⟩,?_⟩⟩
  · change c.start ∈ shore σ
    rw [hc.1,← show realPt 0 = pt 0 by simp [realPt]]
    exact N14_1.zero_mem_closure_ray _
  · change c.finish ∈ shore σ
    rw [hc.2.1];exact N14_1.pole_mem_closure_ray _

theorem contact_order {σ : Side} {c : Curve} (hc : Good c) :
    StrictMonoOn (heightOf ∘ c.run) (contacts σ c) := by
  intro u hu v hv huv
  change heightOf (c.run u) < heightOf (c.run v)
  have h1 : c.run 1 = pole := hc.2.2.1
  rcases shore_cases hu.2 with e|⟨a,ha,ea⟩
  · have := hc.1 hu.1 (end_contacts (σ := σ) hc.2).2.1 (e.trans h1.symm)
    exact (huv.not_ge (by rw [this];exact hv.1.2)).elim
  rw [ea]
  rcases shore_cases hv.2 with e|⟨b,hb,eb⟩
  · rw [e,height_infty];exact real_height_lt _
  rw [eb]
  rcases lt_trichotomy |a| |b| with h|h|h
  · exact height_abs h
  · exact (huv.ne (hc.1 hu.1 hv.1 (by rw [ea,eb,abs_inj ha hb h]))).elim
  · have hr := N6_6Rec.rec_of_simple hc.1 hc.2.1 h1 hc.2.2.2
    have h' := times_lt hc.1 hc.2.1 h1 hr hv.1 hu.1 eb ea h (same_sign hb ha)
    exact (huv.not_ge h'.le).elim

variable {σ : Side} {c : Curve} {p q : Pocket} {t a b : ℝ}

theorem left_limits (hp : p.ofChord c) (_ : p.side = σ) :
    c.run p.first ∈ closure p.base ∧ c.run p.last ∈ closure p.base := by
  have hsc := hp.2.2.2.2.1.1
  have hsub : p.side.physicalRay ⊆ closure half := subset_closure.trans shore_subset
  unfold Pocket.base bank
  rw [← hsc.2.1,← hsc.2.2]
  exact ⟨((hsc.1.2 _ (N9_8.realPt_mem_closure_half 0)).mono hsub).mem_closure_image
    (N14_1.zero_mem_closure_ray _),
    ((hsc.1.2 _ N17_2Chart.pole_mem).mono hsub).mem_closure_image
      (N14_1.pole_mem_closure_ray _)⟩

theorem left_base (hp : p.ofChord c) (hs : p.side = σ) : p.base ⊆ shore σ :=
  (show p.base ⊆ σ.physicalRay by rw [← hs];exact hp.2.2.2.2.2.1).trans subset_closure

theorem left_contacts (hp : p.ofChord c) (hs : p.side = σ) :
    p.first ∈ contacts σ c ∧ p.last ∈ contacts σ c := by
  have he := left_limits hp hs
  have h := closure_minimal (left_base hp hs) isClosed_closure
  exact ⟨⟨⟨hp.1,hp.2.1.le.trans hp.2.2.1⟩,h he.1⟩,
    ⟨⟨hp.1.trans hp.2.1.le,hp.2.2.1⟩,h he.2⟩⟩

theorem height_not_base (hp : p.ofChord c) (hs : p.side = σ)
    {t : ℝ} (ht : t ∈ contacts σ c) : heightOf (c.run t) ∉ heightOf '' p.base := by
  rintro ⟨q,hq,he⟩
  have e := height_inj (left_base hp hs hq) ht.2 he
  exact disjoint_left.1 hp.2.2.2.2.2.2.1 hq (e.symm ▸ N9_8.run_mem_trace c t)

theorem physical_preconnected (σ : Side) : IsPreconnected σ.physicalRay :=
  (ray_convex σ).isPreconnected.image _
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn

theorem height_base (hc : Good c) (hp : p.ofChord c) (hs : p.side = σ) :
    heightOf '' p.base = Ioo (heightOf (c.run p.first)) (heightOf (c.run p.last)) := by
  obtain ⟨hf,hl⟩ := left_contacts hp hs
  have hsub := (left_base hp hs).trans shore_subset
  have hcont := height_cont.mono hsub
  have hb : IsPreconnected p.base :=
    (physical_preconnected p.side).image _ (hp.2.2.2.2.1.1.1.2.mono (subset_closure.trans shore_subset))
  have he := left_limits hp hs
  exact open_interval_of_ends (hb.image _ hcont) (contact_order hc hf hl hp.2.1)
    (((height_cont _ (shore_subset hf.2)).mono hsub).mem_closure_image he.1)
    (((height_cont _ (shore_subset hl.2)).mono hsub).mem_closure_image he.2)
    (height_not_base hp hs hf) (height_not_base hp hs hl)

theorem gap_left (hc : Good c) (hp : p.ofChord c) (hs : p.side = σ) :
    Disjoint (Ioo p.first p.last) (contacts σ c) := by
  obtain ⟨hf,hl⟩ := left_contacts hp hs
  refine disjoint_left.2 fun t ht htc => height_not_base hp hs htc ?_
  rw [height_base hc hp hs]
  exact ⟨contact_order hc hf htc ht.1,contact_order hc htc hl ht.2⟩

theorem gap_ends (hc : Good c) (ht : t ∈ unitInterval) (hn : t ∉ contacts σ c) :
    ∃ a ∈ contacts σ c, ∃ b ∈ contacts σ c, t ∈ Ioo a b ∧ Disjoint (Ioo a b) (contacts σ c) := by
  obtain ⟨h0,h1⟩ := end_contacts (σ := σ) hc.2
  obtain ⟨a,⟨ha,hat⟩,hma⟩ := ((contacts_compact σ c).inter_right (isClosed_Iic (a := t))).exists_isMaxOn
    ⟨0,h0,ht.1⟩ continuous_id.continuousOn
  obtain ⟨b,⟨hb,hbt⟩,hmb⟩ := ((contacts_compact σ c).inter_right (isClosed_Ici (a := t))).exists_isMinOn
    ⟨1,h1,ht.2⟩ continuous_id.continuousOn
  refine ⟨a,ha,b,hb,⟨lt_of_le_of_ne hat (fun h => hn (h ▸ ha)),
    lt_of_le_of_ne hbt (fun h => hn (h.symm ▸ hb))⟩,disjoint_left.2 ?_⟩
  intro u hu huc
  rcases le_total u t with h|h
  · exact hu.1.not_ge (hma ⟨huc,h⟩)
  · exact hu.2.not_ge (hmb ⟨huc,h⟩)

theorem between_contacts (hc : Good c) (ha : a ∈ contacts σ c) (hb : b ∈ contacts σ c)
    (hab : a < b) (hd : Disjoint (Ioo a b) (contacts σ c)) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = σ ∧ p.first = a ∧ p.last = b := by
  have hm := contact_order (σ := σ) hc
  obtain ⟨r,har,hrb⟩ := exists_between (hm ha hb hab)
  have hr : r ∈ heightOf '' shore σ :=
    ((physical_preconnected σ).closure.image _ (height_cont.mono shore_subset)).ordConnected.out
      (mem_image_of_mem _ ha.2) (mem_image_of_mem _ hb.2) ⟨har.le,hrb.le⟩
  obtain ⟨z,hz,rfl⟩ := hr
  have hmiss : z ∉ c.trace := by
    rintro ⟨u,hu,rfl⟩
    have huc : u ∈ contacts σ c := ⟨hu,hz⟩
    exact disjoint_left.1 hd ⟨(hm.lt_iff_lt ha huc).1 har,(hm.lt_iff_lt huc hb).1 hrb⟩ huc
  rcases shore_cases hz with rfl|⟨x,hx,rfl⟩
  · exact (hmiss (hc.2.2.1 ▸ N9_8.run_mem_trace c 1)).elim
  obtain ⟨p,hp,hxp,-⟩ := N6_6Pocket.exists_ispec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hmiss
  have hs : p.side = σ := by
    obtain ⟨y,hy,he⟩ := hp.2.2.2.2.2.1 hxp
    have e := N4_5D.realPt_inj he
    subst y
    have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hy
    have h' : 0 < σ.sign * x := lt_of_le_of_ne hx fun h =>
      hx0 ((mul_eq_zero.1 h.symm).resolve_left (by cases σ <;> norm_num [Side.sign]))
    exact N6_6.side_eq_of_sign hy h'
  have hmem := mem_image_of_mem heightOf hxp
  rw [height_base hc hp hs] at hmem
  obtain ⟨hf,hl⟩ := left_contacts hp hs
  have hd' := disjoint_left.1 (gap_left hc hp hs)
  have hfb := (hm.lt_iff_lt hf hb).1 (hmem.1.trans hrb)
  have hal := (hm.lt_iff_lt ha hl).1 (har.trans hmem.2)
  refine ⟨p,hp,hs,le_antisymm (le_of_not_gt fun h => disjoint_left.1 hd ⟨h,hfb⟩ hf)
    (le_of_not_gt fun h => hd' ⟨h,hal⟩ ha),le_antisymm (le_of_not_gt fun h => hd' ⟨hfb,h⟩ hb)
    (le_of_not_gt fun h => disjoint_left.1 hd ⟨hal,h⟩ hl)⟩

theorem dom_of_times (hc : Good c) (hp : p.ofChord c) (hs : p.side = σ)
    (hq : q.ofChord c) (ht : q.side = σ)
    (hf : p.first = q.first) (hl : p.last = q.last) : p.dom = q.dom := by
  obtain ⟨a,b⟩ := left_contacts hp hs
  obtain ⟨r,hr⟩ := nonempty_Ioo.2 (contact_order hc a b hp.2.1)
  change r ∈ Ioo (heightOf (c.run p.first)) (heightOf (c.run p.last)) at hr
  have hr' := hr
  rw [← height_base hc hp hs] at hr
  rw [hf,hl,← height_base hc hq ht] at hr'
  obtain ⟨z,hz,rfl⟩ := hr
  obtain ⟨u,hu,he⟩ := hr'
  have e := height_inj (left_base hq ht hu) (left_base hp hs hz) he
  subst u
  obtain ⟨x,_,rfl⟩ := hp.2.2.2.2.2.1 hz
  have hm : realPt x ∉ c.trace := disjoint_left.1 hp.2.2.2.2.2.2.1 hz
  have heq := region_at (dom_region hp) (dom_region hq) (dom_in hp) (dom_in hq)
    (dom_closed hp) (dom_closed hq) hm (base_closure hp hz) (base_closure hq hu)
  apply SetLike.coe_injective
  exact (Set.image_injective.mpr OnePoint.coe_injective) heq

theorem times_of_dom (hc : Good c) (hp : p.ofChord c) (hq : q.ofChord c) (h : p.dom = q.dom) :
    p.first = q.first ∧ p.last = q.last := by
  obtain ⟨hf,hl⟩ := same_ends hp hq hc.1 (congrArg onSphere h)
  unfold Pocket.entry at hf
  unfold Pocket.exit at hl
  rw [hp.2.2.2.2.1.1.2.1,hq.2.2.2.2.1.1.2.1] at hf
  rw [hp.2.2.2.2.1.1.2.2,hq.2.2.2.2.1.1.2.2] at hl
  exact ⟨hc.1 (time_mem hp).1 (time_mem hq).1 hf,hc.1 (time_mem hp).2 (time_mem hq).2 hl⟩

theorem dom_of_overlap (hc : Good c) (hp : p.ofChord c) (hs : p.side = σ)
    (hq : q.ofChord c) (ht : q.side = σ) {t : ℝ}
    (hu : t ∈ Ioo p.first p.last) (hv : t ∈ Ioo q.first q.last) : p.dom = q.dom := by
  have h := disjoint_left.1 (gap_left hc hp hs)
  have h' := disjoint_left.1 (gap_left hc hq ht)
  obtain ⟨a,b⟩ := left_contacts hp hs
  obtain ⟨a',b'⟩ := left_contacts hq ht
  exact dom_of_times hc hp hs hq ht
    (le_antisymm (le_of_not_gt fun e => h' ⟨e,hu.1.trans hv.2⟩ a)
      (le_of_not_gt fun e => h ⟨e,hv.1.trans hu.2⟩ a'))
    (le_antisymm (le_of_not_gt fun e => h ⟨hu.1.trans hv.2,e⟩ b')
      (le_of_not_gt fun e => h' ⟨hv.1.trans hu.2,e⟩ b))

def Disks (σ : Side) (c : Curve) := {U : Window // ∃ p : Pocket, p.ofChord c ∧ p.side = σ ∧ p.dom = U}

def representative (i : Disks σ c) : Pocket := Classical.choose i.property

theorem rep_info (i : Disks σ c) :
    (representative i).ofChord c ∧ (representative i).side = σ ∧
      (representative i).dom = i.val := Classical.choose_spec i.property

theorem countable_disks (hc : Good c) : Countable (Disks σ c) := by
  have h (i : Disks σ c) := exists_rat_btwn (rep_info i).1.2.1
  choose r hr using h
  refine Function.Injective.countable (f := r) ?_
  intro i j hij
  have hi := hr i
  rw [hij] at hi
  have he := dom_of_overlap hc (rep_info i).1 (rep_info i).2.1
    (rep_info j).1 (rep_info j).2.1 hi (hr j)
  rw [(rep_info i).2.2,(rep_info j).2.2] at he
  exact Subtype.ext he

theorem interval_exists (hc : Good c) {x : ℝ} (hx : x ∈ unitInterval) (hn : x ∉ contacts σ c) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = σ ∧ x ∈ Ioo p.first p.last := by
  obtain ⟨a,ha,b,hb,hu,hd⟩ := gap_ends hc hx hn
  obtain ⟨p,hp,hs,hf,hl⟩ := between_contacts hc ha hb (hu.1.trans hu.2) hd
  exact ⟨p,hp,hs,by rwa [hf,hl]⟩

end IGBlueprint.Lib.N5_3Fin
