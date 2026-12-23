import IGBlueprint.Lib.N55_1FinVwA
import IGBlueprint.Lib.N48_6FinRea

/-!
# Node 55.1: the strip paths run through lenses, and their projection

`prj_of`: the visits of a point by the projected path are the sum over the sheets. `run_lz`: below eight the strip path is a path through all
lenses. `hi_lz`: from eight on it is the chord of the one lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N55_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_4Fin (Chd Str Wal Con Ck Run strip stp stp_zero stp_one stp_mid estp estp_cont exch_closure real_mem pole_mem exists_wal sig_mem sig_lt i0 i1)
open IGBlueprint.Lib.N29_5Fin (lineArc lineArc_zero lineArc_one pk pk_mem pk_injective packed_eq unpack_pk packed_point mem_Ioo_of_Diam lineArc_mid Icc_cases lt Adm packed_trace)
open IGBlueprint.Lib.N53_5Fin (Hi way)

/-- A continuous function with countably many values is constant. -/
theorem const_of_countable {F : ℝ → ℂ} {a b : ℝ} (hF : ContinuousOn F (Icc a b)) (hc : (F '' Icc a b).Countable) :
    ∀ v ∈ Icc a b, F v = F a := by
  intro v hv
  by_contra hn
  have ha : a ∈ Icc a b := ⟨le_rfl, hv.1.trans hv.2⟩
  have h1 : ContinuousOn (fun v => dist (F v) (F a)) (Icc a b) :=
    fun v hv => Filter.Tendsto.dist (hF v hv) tendsto_const_nhds
  have h2 : Icc 0 (dist (F v) (F a)) ⊆ (fun v => dist (F v) (F a)) '' Icc a b := by
    have := isPreconnected_Icc.intermediate_value ha hv h1
    simpa using this
  have h3 : ((fun v => dist (F v) (F a)) '' Icc a b).Countable := by
    have := hc.image fun y => dist y (F a)
    rwa [image_image] at this
  exact absurd (h3.mono h2) (by rw [Cardinal.Real.Icc_countable_iff]; exact not_le.2 (dist_pos.2 hn))

theorem ck_visits {X : Curve} {F : ℝ → Sph} {χ : ℝ → ℝ} (hX : Ck X F χ) (z : Sph) : X.visits z = {v ∈ Icc (0:ℝ) 1 | F v = z}.encard := by
  unfold Curve.visits
  rw [hX.times]
  exact (hX.mono.injOn.mono fun _ h => h.1).encard_image

open Classical in
theorem encard_sum {ι α : Type*} (A : ι → Set α) (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (F : Finset ι) :
    (⋃ i ∈ F, A i).encard = ∑ i ∈ F, (A i).encard := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi, ← ih, encard_union_eq]
    exact disjoint_iUnion₂_right.2 fun j hj => hA i j fun h => hi (h ▸ hj)

/-- **The visits of the projected path.** -/
theorem prj_of {F : ℝ → Sph} {χ : ℝ → ℝ} (hX : Ck (Curve.ofFun F) F χ) (h0 : F 0 = pt 1) (h1 : F 1 = pt (-1))
    (hm : ∀ v ∈ Ioo (0:ℝ) 1, ∃ s, F v = packed s) (hc : ContinuousOn (fun v => expPacked (F v)) (Icc 0 1)) (u : ℂ) (E : Finset ℤ)
    (hE : ∀ n ∉ E, Vs (Curve.ofFun F) (deck n u) = 0) :
    ((Curve.ofFun F).map expPacked).visits (pt (Complex.exp u)) = ∑ n ∈ E, Vs (Curve.ofFun F) (deck n u) := by
  rw [N62_7Fin.map_ofFun hX.cF hc]
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked hc
  have e0 : expPacked (F 0) = pole := by rw [h0]; simpa [stp_zero, estp] using N48_4Fin.estp_zero fun _ => 0
  have e1 : expPacked (F 1) = pt 0 := by rw [h1]; simpa [stp_one, estp] using N48_4Fin.estp_one fun _ => 0
  have hexp : ∀ s, expPacked (packed s) = pt (Complex.exp s) := N34_5FinPrj.expPacked_pk
  have hs : StrictMonoOn ψ (Icc 0 1) := by
    refine hψ.strict fun α β hα hαβ hβ => ?_
    by_contra hn
    push Not at hn
    obtain ⟨α', q1, q2⟩ := exists_between hαβ
    obtain ⟨β', q3, q4⟩ := exists_between q2
    have hin : ∀ v ∈ Icc α' β', v ∈ Ioo (0:ℝ) 1 := fun v hv => ⟨hα.trans_lt (q1.trans_le hv.1), (hv.2.trans_lt q4).trans_le hβ⟩
    obtain ⟨s₀, hs₀⟩ := hm α' (hin α' ⟨le_rfl, q3.le⟩)
    have hval : ∀ v ∈ Icc α' β', F v = pt (value (F v)) := fun v hv => by
      obtain ⟨s, hs⟩ := hm v (hin v hv)
      rw [hs]; rfl
    have hcv : ContinuousOn (fun v => value (F v)) (Icc α' β') := fun v hv =>
      (WindSwap.continuousAt_value (by rw [hval v hv]; exact OnePoint.coe_ne_infty _)).comp_continuousWithinAt
        (hX.cF.mono (fun v hv => Ioo_subset_Icc_self (hin v hv)) v hv)
    have hcn : ((fun v => value (F v)) '' Icc α' β').Countable := by
      refine (countable_range fun n : ℤ => value (packed (deck n s₀))).mono ?_
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨s, hs⟩ := hm v (hin v hv)
      have := (hn v ⟨q1.le.trans hv.1, hv.2.trans q4.le⟩).trans (hn α' ⟨q1.le, q2.le⟩).symm
      beta_reduce at this
      rw [hs, hs₀, hexp, hexp] at this
      obtain ⟨n, hn⟩ := N29_5Fin.exp_eq_deck (OnePoint.coe_injective this)
      exact ⟨n, by beta_reduce; rw [hs, hn]⟩
    have hcst' : ∀ v ∈ Icc α' β', F v = F α' := fun v hv => by
      rw [hval v hv, hval α' ⟨le_rfl, q3.le⟩]
      exact congrArg pt (const_of_countable hcv hcn v hv)
    have m1 := Ioo_subset_Icc_self (hin α' ⟨le_rfl, q3.le⟩)
    have m2 := Ioo_subset_Icc_self (hin β' ⟨q3.le, le_rfl⟩)
    -- the clock of the path moves, so the path moves
    have hlt := hX.mono m1 m2 q3
    have hrun : ∀ r ∈ Icc (χ α') (χ β'), (Curve.ofFun F).run r = (Curve.ofFun F).run (χ α') := by
      intro r hr
      obtain ⟨v, hv, rfl⟩ := hX.surj ⟨(hX.maps m1).1.trans hr.1, hr.2.trans (hX.maps m2).2⟩
      rw [hX.run v hv, hX.run α' m1]
      exact hcst' v ⟨(hX.mono.le_iff_le m1 hv).1 hr.1, (hX.mono.le_iff_le hv m2).1 hr.2⟩
    have h9 := N47_2Fin.no_rest _ (hX.maps m1) (hX.maps m2) hlt hrun 1 i1
    have h9' := N47_2Fin.no_rest _ (hX.maps m1) (hX.maps m2) hlt hrun 0 i0
    have g1 := hX.run 0 i0
    have g2 := hX.run 1 i1
    rw [hX.zero] at g1
    rw [hX.one] at g2
    have h8 := (g1.symm.trans (h9'.trans (h9.symm.trans g2)))
    rw [h0, h1] at h8
    have := OnePoint.coe_injective h8
    norm_num at this
  have hC : Ck (Curve.ofFun fun v => expPacked (F v)) (fun v => expPacked (F v)) ψ :=
    ⟨hc, hs, hψ.maps, hψ.surj, hψ.toClk.cont, hψ.toClk.zero, hψ.toClk.one, hψ.run⟩
  rw [ck_visits hC]
  have hV : ∀ n : ℤ, Vs (Curve.ofFun F) (deck n u) = {v ∈ Icc (0:ℝ) 1 | F v = packed (deck n u)}.encard := fun n => ck_visits hX _
  simp only [hV]
  rw [← encard_sum _ (fun n m hnm => ?_)]
  · refine congrArg encard (Set.ext fun v => ?_)
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hv, e⟩
      have hv' : v ∈ Ioo (0:ℝ) 1 := by
        rcases Icc_cases hv with rfl | rfl | h
        · rw [e0] at e; exact absurd e.symm (OnePoint.coe_ne_infty _)
        · rw [e1] at e; exact absurd (OnePoint.coe_injective e).symm (Complex.exp_ne_zero _)
        · exact h
      obtain ⟨s, hs⟩ := hm v hv'
      rw [hs, hexp] at e
      obtain ⟨n, rfl⟩ := N29_5Fin.exp_eq_deck (OnePoint.coe_injective e)
      refine ⟨n, ?_, hv, hs⟩
      by_contra hn
      have := hE n hn
      rw [hV, encard_eq_zero] at this
      exact eq_empty_iff_forall_notMem.1 this v ⟨hv, hs⟩
    · rintro ⟨n, -, hv, e⟩
      exact ⟨hv, by rw [e, hexp, N29_5Fin.exp_deck]⟩
  · refine Set.disjoint_left.2 fun v h h' => ?_
    exact N29_5Fin.deck_ne hnm u (packed_inj (h.2.symm.trans h'.2))

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {l : Lens}

/-- **The strip path below eight.** -/
theorem run_lz {p : Seed} {d : Walls} (H : Run (wallLines p d).1 (wallLines p d).2 T B φ S) (hT : ∀ l ∈ T, l.occupied p d) :
    Lz (wallLines p d).1 (wallLines p d).2 T B (strip S) := by
  obtain ⟨s₀, s₁, t₀, t₁, -, W, -⟩ := exists_wal H.str H.inc H.all H.one
  obtain ⟨P, hP⟩ := H.exists_pos W
  obtain ⟨χ, hX⟩ := H.exists_ck
  have hB := H.toBase
  have ht := H.tiled W hP hT
  have hZ : ∀ {u}, u ∉ range (wallLines p d).1.pos ∩ range (wallLines p d).2.pos →
      packed u ∉ (wallLines p d).1.packedLine.trace ∩ (wallLines p d).2.packedLine.trace :=
    fun hu h => hu ⟨on_line H.str.la h.1, on_line H.str.lc h.2⟩
  have hoff : ∀ {u}, u ∉ range (wallLines p d).1.pos ∩ range (wallLines p d).2.pos → ∀ s ∈ Icc (0:ℝ) 1,
      pt (stp S s) = packed u → ∃ l ∈ T, ∃ v ∈ Ioo (0:ℝ) 1, Real.sigmoid (φ l v) = s := by
    intro u hu s hs e
    rcases Icc_cases hs with rfl | rfl | h
    · rw [stp_zero] at e
      exact absurd (OnePoint.coe_injective e) fun h => N29_5Fin.one_notMem_Diam (h ▸ pk_mem u)
    · rw [stp_one] at e
      exact absurd (OnePoint.coe_injective e) fun h => N29_5Fin.neg_one_notMem_Diam (h ▸ pk_mem u)
    · rcases H.cov (lt s) with ⟨l', hl', v, hv, e'⟩ | hz
      · exact ⟨l', hl', v, hv, by rw [e', sig_lt h]⟩
      · rw [stp_mid S h] at e
        exact absurd (pk_injective (OnePoint.coe_injective e) ▸ hz) hu
  have sI : ∀ x : ℝ, Real.sigmoid x ∈ Icc (0:ℝ) 1 := fun x => Ioo_subset_Icc_self (sig_mem x)
  refine ⟨H.str, H.inc, H.all, H.one, ?_, H.ch, fun l hl x hx _ _ => ?_, fun l hl u hu => ?_, fun u hu => ?_, fun l hl u hu hr => ?_, fun u hu hr => ?_⟩
  · obtain ⟨l, hl, -⟩ := H.dens 0 1 one_pos
    exact ⟨l, hl⟩
  · exact ⟨_, (N48_4Fin.lens_point (H.inc l hl).1 (H.cpt l hl) hx).1.symm⟩
  · obtain ⟨x, hx, e⟩ := (H.inc l hl).1.2.2.2.1.surjOn hu
    obtain ⟨g1, g2⟩ := N48_4Fin.lens_point (H.inc l hl).1 (H.cpt l hl) hx
    rw [e] at g1 g2
    exact hB.lens_gap hl (packed_inj g1 ▸ g2)
  · exact ht.1 _ ⟨line_on H.str.la hu.1, line_on H.str.lc hu.2⟩
  · show (strip S).visits _ = _
    rw [ck_visits hX]
    have hinj : InjOn (fun v => Real.sigmoid (φ l v)) {v ∈ Icc (0:ℝ) 1 | l.chart (exchange ((B l).run v)) = packed u} :=
      StrictMonoOn.injOn fun v hv v' hv' h => hB.sig_mono hl hv.1 hv'.1 h
    rw [← hinj.encard_image]
    refine congrArg encard (Set.ext fun s => ?_)
    constructor
    · rintro ⟨hs, e⟩
      obtain ⟨l', hl', v, hv, rfl⟩ := hoff hu s hs e
      have hvI := Ioo_subset_Icc_self hv
      have e2 := (H.stp_lens hl' hvI).symm.trans e
      have hr' : packed u ∈ closure l'.room := e ▸ H.stp_room hl' hvI
      obtain rfl := H.one l hl l' hl' (H.str.meet (H.inc l hl) (H.inc l' hl') hr hr' (hZ hu))
      exact ⟨v, ⟨hvI, e2⟩, rfl⟩
    · rintro ⟨v, ⟨hv, e⟩, rfl⟩
      exact ⟨sI _, (H.stp_lens hl hv).trans e⟩
  · show (strip S).visits _ = _
    rw [ck_visits hX, encard_eq_zero, eq_empty_iff_forall_notMem]
    rintro s ⟨hs, e⟩
    obtain ⟨l', hl', v, hv, rfl⟩ := hoff hu s hs e
    exact hr l' hl' (e ▸ H.stp_room hl' (Ioo_subset_Icc_self hv))

/-- The projection of the strip path below eight. -/
theorem run_prj (H : Run a c T B φ S) (u : ℂ) (E : Finset ℤ) (hE : ∀ n ∉ E, Vs (strip S) (deck n u) = 0) :
    ((strip S).map expPacked).visits (pt (Complex.exp u)) = ∑ n ∈ E, Vs (strip S) (deck n u) := by
  obtain ⟨χ, hX⟩ := H.exists_ck
  exact prj_of hX (congrArg pt (stp_zero S)) (congrArg pt (stp_one S)) (fun v hv => ⟨S (lt v), congrArg pt (stp_mid S hv)⟩)
    (estp_cont H.cS H.top H.bot) u E hE

/-- **The strip path from eight on.** -/
theorem hi_lz {b : Curve} (H : Hi a c l b) (hd : ∀ l' : Lens, l'.incident a c → points l.dom = points l'.dom)
    (htr : (Curve.ofFun (way l b)).trace = pt '' Adm a.pos c.pos) :
    Lz a c {l} (fun _ => b) (Curve.ofFun (way l b)) ∧
    (∀ (u : ℂ) (E : Finset ℤ), (∀ n ∉ E, Vs (Curve.ofFun (way l b)) (deck n u) = 0) →
      ((Curve.ofFun (way l b)).map expPacked).visits (pt (Complex.exp u)) = ∑ n ∈ E, Vs (Curve.ofFun (way l b)) (deck n u)) ∧
    ContinuousOn (fun t => expPacked (way l b t)) (Icc 0 1) := by
  obtain ⟨χ, hX⟩ := H.exists_ck
  have hbij := H.inc.1.2.2.2.1
  have hcl : IsClosed (pt '' Adm a.pos c.pos) := by rw [← htr, hX.trace]; exact (isCompact_Icc.image_of_continuousOn hX.cF).isClosed
  obtain ⟨en, ex⟩ := N46_3Fin.ends_full H.str H.apart H.inc
  have hroom : closure l.room ⊆ pt '' Adm a.pos c.pos := by
    refine closure_minimal ?_ hcl
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨z₀, -, h1⟩ := H.inc.2.1
    have h2 : z ∈ N29_1.upSet a.pos ∩ N29_1.downSet c.pos := (h1 ▸ connectedComponentIn_subset _ _ : points l.dom ⊆ _) hz
    exact ⟨pk z, N29_5Fin.pk_mem_Adm (fun h => (N29_5Fin.mem_closure_downSet H.str.lc).1 (subset_closure h2.2) h)
      (fun h => (N29_5Fin.mem_closure_upSet H.str.la).1 (subset_closure h2.1) h), rfl⟩
  have hpnt : ∀ x ∈ closure half, x ≠ pt 0 → x ≠ pole → ∃ z, l.chart x = packed z := by
    intro x hx h0 h1
    obtain ⟨w, hw, e⟩ := hroom (hbij.mapsTo hx)
    rcases hw.1 with h | rfl | rfl
    · obtain ⟨z, rfl⟩ : w ∈ range pk := by rw [N29_5Fin.range_pk]; exact h
      exact ⟨z, e.symm⟩
    · exact absurd (hbij.injOn hx pole_mem (e.symm.trans ex.symm)) h1
    · exact absurd (hbij.injOn hx (by simpa [realPt] using real_mem 0) (e.symm.trans en.symm)) h0
  have hno : ∀ u, u ∉ range a.pos ∩ range c.pos := fun u => by rw [H.apart]; exact notMem_empty u
  have hway : ∀ v ∈ Ioo (0:ℝ) 1, ∃ s, way l b v = packed s := by
    intro v hv
    have hvI := Ioo_subset_Icc_self hv
    refine hpnt _ (H.mem hvI) (fun h => H.chd.fn' v ⟨hv.1.le, hv.2⟩ ?_) fun h => H.chd.st' v ⟨hv.1, hv.2.le⟩ ?_
    · rw [← N3_2.exchange_exchange (b.run v), h, N33_1Fin.exchange_zero]
    · rw [← N3_2.exchange_exchange (b.run v), h, N17_2Ends.exchange_pole]
  have hcont : ContinuousOn (fun t => expPacked (way l b t)) (Icc 0 1) := by
    have hE : ContinuousOn expPacked (pt '' Adm a.pos c.pos) := by
      rintro _ ⟨w, hw, rfl⟩
      have h1 : ContinuousWithinAt (fun w : ℂ => expPacked (pt w)) (Adm a.pos c.pos) w := (N42_4Fin.expPacked_cont.mono fun w hw => hw.1) w hw
      show Tendsto expPacked (𝓝[pt '' Adm a.pos c.pos] (pt w)) _
      rw [show 𝓝[pt '' Adm a.pos c.pos] (pt w) = map pt (𝓝[Adm a.pos c.pos] w) from
        (OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq _ _).symm]
      exact h1
    exact hE.comp hX.cF fun t ht => hroom (hbij.mapsTo (H.mem ht))
  refine ⟨⟨H.str, by rintro _ rfl; exact H.inc, fun l' h' => ⟨l, rfl, hd l' h'⟩, by rintro _ rfl _ rfl _; rfl, ⟨l, rfl⟩,
    fun _ _ => H.chd, by rintro _ rfl; exact hpnt, ?_, fun u hu => absurd hu (hno u), ?_, ?_⟩, fun u E hE =>
      prj_of hX H.zero H.one hway hcont u E hE, hcont⟩
  · rintro _ rfl u hu
    obtain ⟨w, hw, e⟩ := hroom hu
    have e' : w = pk u := OnePoint.coe_injective e
    have := N29_5Fin.Adm_iff (e' ▸ hw)
    exact ⟨this.2, this.1⟩
  · rintro _ rfl u _ _
    exact ck_visits hX _
  · intro u _ h
    refine (ck_visits hX _).trans (encard_eq_zero.2 (eq_empty_iff_forall_notMem.2 ?_))
    rintro s ⟨hs, e⟩
    exact h l rfl (e ▸ hbij.mapsTo (H.mem hs))

end IGBlueprint.Lib.N55_1Fin
