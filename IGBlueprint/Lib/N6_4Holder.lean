import IGBlueprint.Lib.N5_3HolderUnique

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical

namespace IGBlueprint.Lib.N6_4
open IGBlueprint IGBlueprint.Lib N3_2 N5_3

/-! Node 6.4, the two holder law clauses. The frozen holder only traces no
open interval of its genuine shore, and the word is legal only on the
designated side. Neither restriction matters for the component resampling
law: the opposite list is never read, and a closed real trace with empty
interior already leaves the shore contact times nowhere dense. -/

/-- Keep only the designated side of a word. -/
def sideWord (w : Word) (s : Side) : Word := s.select ⟨w.left, []⟩ ⟨[], w.right⟩

theorem sideWord_atSide (w : Word) (s : Side) : (sideWord w s).atSide s = w.atSide s := by
  cases s <;> simp [sideWord, Word.atSide, Side.select]

theorem sideWord_atSide_opp (w : Word) (s : Side) : (sideWord w s).atSide s.opp = [] := by
  cases s <;> simp [sideWord, Word.atSide, Side.select, Side.opp]

theorem sideWord_cum (w : Word) (s : Side) (r : ℝ) : (sideWord w s).cum s r = w.cum s r := by
  cases s <;> rfl

theorem sideWord_cum_opp (w : Word) (s : Side) (r : ℝ) : (sideWord w s).cum s.opp r = 0 := by
  cases s <;> exact Finset.sum_eq_zero fun i _ => absurd i.2 (by simp [sideWord, Word.atSide, Side.select, Side.opp])

theorem sideWord_ordered {w : Word} (hw : w.ordered) (s : Side) : (sideWord w s).ordered := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  cases s
  · exact ⟨h1, h2, fun i => i.elim0, fun i => i.elim0⟩
  · exact ⟨fun i => i.elim0, fun i => i.elim0, h3, h4⟩

theorem sideWord_legal {w : Word} {s : Side} (hw : w.ordered)
    (hl : ∀ r, 0 ≤ r → -2 < w.cum s r) : (sideWord w s).legal := by
  refine ⟨sideWord_ordered hw s, fun e r hr => ?_⟩
  have hsame : (sideWord w s).cum s r = w.cum s r := sideWord_cum w s r
  have hopp : (sideWord w s).cum s.opp r = 0 := sideWord_cum_opp w s r
  cases s <;> cases e
  · rw [hsame]; exact hl r hr
  · simp only [Side.opp] at hopp; rw [hopp]; norm_num
  · simp only [Side.opp] at hopp; rw [hopp]; norm_num
  · rw [hsame]; exact hl r hr

theorem readsWord_sideWord {w : Word} {s : Side} {p : Pocket} (hs : p.side = s) (v : Word) (b : ℝ) :
    p.readsWord (sideWord w s) v b ↔ p.readsWord w v b := by
  subst hs
  simp only [Pocket.readsWord, Pocket.read, sideWord_cum]

theorem holderLaw_sideWord_iff {k : ℝ} {w : Word} {s : Side} {b : ℝ} {c : Curve} {P : Measure Curve} :
    HolderLaw k (sideWord w s) s b c P ↔ HolderLaw k w s b c P := by
  unfold HolderLaw
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun p hp hs => (h3 p hp hs).imp fun v hv =>
      ⟨(readsWord_sideWord hs v b).1 hv.1, hv.2⟩, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun p hp hs => (h3 p hp hs).imp fun v hv =>
      ⟨(readsWord_sideWord hs v b).2 hv.1, hv.2⟩, h4⟩

theorem holderDraw_sideWord (k : ℝ) (w : Word) (s : Side) (b : ℝ) (c : Curve) :
    holderDraw k (sideWord w s) s b c = holderDraw k w s b c := by
  unfold holderDraw
  congr 1
  funext P
  exact propext holderLaw_sideWord_iff

section
variable {side : Side} {c : Curve} {a b : ℝ}

/-- A shore contact interval of times would trace an open genuine interval. -/
theorem not_all_contacts_of_noRealInterval (hc : c.Simple ∧ halfChord c) (hn : noRealInterval c side)
    (hab : a < b) (hb : b < 1) : ¬ Icc a b ⊆ sideContacts side c := by
  intro h
  have hfin {t : ℝ} (ht : t ∈ Icc a b) : ∃ x : ℝ, 0 ≤ side.sign*x ∧ c.run t = realPt x := by
    rcases shore_cases (h ht).2 with e|e
    · have h1 : c.run 1 = pole := hc.2.2.1
      exact ((ht.2.trans_lt hb).ne (hc.1 (h ht).1 (side_end_contacts (side := side) hc.2).2.1
        (e.trans h1.symm))).elim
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
  have hcont : ContinuousOn (heightOf ∘ c.run) (Icc a b) :=
    height_cont.comp (N17_2Window.continuous_run c).continuousOn (fun _ ht => shore_subset side (h ht).2)
  have hss : side.sign * side.sign = 1 := by cases side <;> norm_num [Side.sign]
  have hmem (q : ℝ) (hq : side.sign*x < q) (hq' : q < side.sign*y) :
      side.sign*q ∈ c.realTrace ∩ side.ray := by
    have hq0 : (0 : ℝ) < q := hx.trans_lt hq
    have hz' : side.sign*q ∈ side.ray := by
      change 0 < side.sign*(side.sign*q)
      rw [←mul_assoc,hss,one_mul]
      exact hq0
    have hzabs : |side.sign*q| = q := by
      rw [abs_mul,abs_of_pos hq0,show |side.sign| = 1 by cases side <;> norm_num [Side.sign],one_mul]
    have hqc : realPt (side.sign*q) ∈ sideShore side := subset_closure (N9_8.mem_physicalRay.mpr hz')
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab.le hcont
      (show heightOf (realPt (side.sign*q)) ∈ Icc _ _ from by
        simp only [Function.comp_apply,ex,ey]
        rw [sign_abs hx] at hq
        rw [sign_abs hy] at hq'
        exact ⟨(height_radius_order (by rwa [hzabs])).le,(height_radius_order (by rwa [hzabs])).le⟩)
    exact ⟨⟨t,(h ht).1,shore_height_inj (h ht).2 hqc he⟩,hz'⟩
  let S : Set ℝ := {z | side.sign*x < side.sign*z ∧ side.sign*z < side.sign*y}
  have hS : IsOpen S :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter
      (isOpen_lt (continuous_const.mul continuous_id) continuous_const)
  have hsub : S ⊆ c.realTrace ∩ side.ray := by
    intro z hz
    have hz2 := hmem (side.sign*z) hz.1 hz.2
    rwa [←mul_assoc,hss,one_mul] at hz2
  let m : ℝ := (side.sign*x + side.sign*y)/2
  have hm : side.sign*m ∈ S := by
    change side.sign*x < side.sign*(side.sign*m) ∧ side.sign*(side.sign*m) < side.sign*y
    rw [←mul_assoc,hss,one_mul]
    constructor <;> simp only [m] <;> linarith
  have hi := interior_maximal hsub hS hm
  rw [show interior (c.realTrace ∩ side.ray) = ∅ from hn] at hi
  exact hi

theorem exists_noncontact_of_noRealInterval (hc : c.Simple ∧ halfChord c) (hn : noRealInterval c side)
    (hab : a < b) (hb : b ≤ 1) : ∃ t ∈ Ioo a b, t ∉ sideContacts side c := by
  obtain ⟨s,has,hsb⟩ := exists_between hab
  obtain ⟨u,hsu,hub⟩ := exists_between hsb
  by_contra! h
  exact not_all_contacts_of_noRealInterval hc hn hsu (hub.trans_le hb) fun t ht =>
    h t ⟨has.trans_le ht.1,ht.2.trans_lt hub⟩

theorem gaps_dense_of_noRealInterval (hc : c.Simple ∧ halfChord c) (hn : noRealInterval c side) :
    unitInterval ⊆ closure (unitInterval \ sideContacts side c) := by
  intro t ht
  rw [Metric.mem_closure_iff]
  intro ε hε
  let a := max 0 (t-ε)
  let b := min 1 (t+ε)
  have hab : a < b := max_lt (lt_min zero_lt_one (by linarith [ht.1]))
    (lt_min (by linarith [ht.2]) (by linarith))
  obtain ⟨s,hs,hn'⟩ := exists_noncontact_of_noRealInterval hc hn hab (min_le_left _ _)
  obtain ⟨h0,hlo⟩ := max_lt_iff.mp hs.1
  obtain ⟨h1,hhi⟩ := lt_min_iff.mp hs.2
  exact ⟨s,⟨⟨h0.le,h1.le⟩,hn'⟩,by rw [Real.dist_eq,abs_lt];constructor <;> linarith⟩

end

section
variable {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) {Y : SideDisks side c → Curve}
  (hY : ∀ i, SidePiece side c i (Y i))

theorem pasted_of_noRealInterval (hn : noRealInterval c side) : Pasted c (pastedPath hc hY) side := by
  refine ⟨pasted_chord hc hY,pasted_simple hc hY,?_,?_,?_,?_⟩
  · rintro _ ⟨⟨x,hx,rfl⟩,hz⟩
    rw [N5_3.pasted_trace]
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
  · rw [N5_3.pasted_trace]
    rintro _ ⟨x,hx,rfl⟩
    refine closure_mono ?_ (((paste_cont hc hY x hx).mono diff_subset).mem_closure_image
      (gaps_dense_of_noRealInterval hc hn hx))
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨p,hp,hs,hu⟩ := interval_exists hc ht.1 ht.2
    refine mem_iUnion₂.mpr ⟨p,⟨hp,hs⟩,?_⟩
    rw [between_pasted hc hY hp hs,in_pasted hc hY hp hs]
    exact mem_image_of_mem _ (Ioo_subset_Icc_self hu)

end

/-- Given legal component read laws, the physical countable paste realizes
the complete holder law, for a holder tracing no open genuine interval. -/
theorem holder_of_pieces_of_noRealInterval {k b : ℝ} {w : Word} {side : Side} {c : Curve}
    (hc : c.Simple ∧ halfChord c) (hn : noRealInterval c side)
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
    exact pasted_of_noRealInterval hc hY hn
  · intro n p hp hinj
    exact across_factor hF (fun i => (hl _ (hp i).1 (hp i).2).choose_spec.2.1)
      (hi n p hp hinj) (fun i => he _ (hp i).1 (hp i).2)

/-- The holder law exists for a simple holder tracing no open genuine interval. -/
theorem holder_exists_of_noRealInterval {k b : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (hb : -2 < b) {side : Side} {c : Curve} (hc : c.Simple ∧ halfChord c) (hn : noRealInterval c side) :
    ∃ Q, HolderLaw k w side b c Q := by
  letI := countable_disks (side := side) hc
  letI : ∀ i : SideDisks side c, IsProbabilityMeasure (sideDiskLaw k w b i) := sideDisk_prob hk hw hb
  let P := Measure.infinitePi (sideDiskLaw (side := side) (c := c) k w b)
  letI : IsProbabilityMeasure P := by unfold P; infer_instance
  have hP : ∀ᵐ Y ∂P, ∀ i, SidePiece side c i (Y i) := by
    refine ae_all_iff.mpr fun i => ?_
    have h := sideDisk_piece hk hw hb i
    rw [← Measure.infinitePi_map_eval (sideDiskLaw (side := side) (c := c) k w b) i] at h
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h
  have hreads (p : Pocket) (hp : p.ofChord c) (hs : p.side = side) :
      HasLawOn P (fun Y => pullArc p (Y (sideDiskOf hp hs))) (chordal k (pocketWord p w b)) := by
    have h := sideDisk_read hk hw hb hc hp hs
    have hM := (measurable_pi_apply (sideDiskOf hp hs) :
      Measurable (fun Y : SideDisks side c → Curve => Y (sideDiskOf hp hs)))
    rw [← Measure.infinitePi_map_eval (sideDiskLaw (side := side) (c := c) k w b) (sideDiskOf hp hs)] at h
    exact ⟨h.1.comp_aemeasurable hM.aemeasurable,
      (AEMeasurable.map_map_of_aemeasurable h.1 hM.aemeasurable).symm.trans h.2⟩
  refine holder_of_pieces_of_noRealInterval hc hn hP (fun p hp hs => ⟨pocketWord p w b,
    (pocketWord_legal_reads hp (pocket_atReal_strictMono hp) hw hb).2,hreads p hp hs⟩) ?_
  intro n p hp hi
  let j := fun i => sideDiskOf (hp i).1 (hp i).2
  have hj : Function.Injective j := fun _ _ he => hi (congrArg Subtype.val he)
  have h : iIndepFun (fun i (Y : SideDisks side c → Curve) => Y i) P :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  refine (h.precomp hj).comp₀ (fun i => pullArc (p i))
    (fun i => (measurable_pi_apply (j i)).aemeasurable) ?_
  intro i
  change AEMeasurable _ ((Measure.infinitePi (sideDiskLaw (side := side) (c := c) k w b)).map _ )
  rw [Measure.infinitePi_map_eval]
  exact (sideDisk_read hk hw hb hc (hp i).1 (hp i).2).1

/-- The holder law exists under exactly the frozen hypotheses of node 6.4. -/
theorem exists_holderLaw {k b : ℝ} (hk : flowing k) {s : Side} {w : Word} (hw : w.ordered)
    (hl : ∀ r, 0 ≤ r → -2 < w.cum s r) (hb : -2 < b) {c : Curve} (hc : Holder c s w) :
    ∃ Q, HolderLaw k w s b c Q := by
  obtain ⟨Q,hQ⟩ := holder_exists_of_noRealInterval ⟨hk.1,hk.2.le⟩ (sideWord_legal hw hl) hb
    ⟨hc.1,hc.2.1⟩ hc.2.2.1
  exact ⟨Q,holderLaw_sideWord_iff.1 hQ⟩

/-- First two clauses of node 6.4. -/
theorem holderLaw_holderDraw {k b : ℝ} (hk : flowing k) {s : Side} {w : Word} (hw : w.ordered)
    (hl : ∀ r, 0 ≤ r → -2 < w.cum s r) (hb : -2 < b) {c : Curve} (hc : Holder c s w) :
    HolderLaw k w s b c (holderDraw k w s b c) :=
  Classical.epsilon_spec (exists_holderLaw hk hw hl hb hc)

end IGBlueprint.Lib.N6_4
