import IGBlueprint.Lib.N11_4SscSep
import IGBlueprint.Lib.N11_4ScwFrt
import IGBlueprint.Lib.N11_4SqbPln

/-! # Node 11.4, `GateStep`, part T3: two gates which do not meet, and a path

`Bed`: a chord in a lane, with the path `P` from the first end to the launch point. Only one fact on the plane is used (`cross`): connected sets which join the first end to
the goal and the flank to the middle meet. `front_far`: a gate with a rail on the path lies before a gate from the flank to the middle. `front_near`: a gate with a rail on
the flank and one with a rail on the middle, neither around the tip. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqp
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Tfr IGBlueprint.Lib.N11_4Sqb

/-- The chord `d` after the path `P`, between the flank `W` and the middle `X`; `K` is the closed lane and `st` its first end. -/
structure Bed (d : ChordData) (P W X K : Set Sph) (st : Sph) : Prop where
  good : d.good
  conn : IsPreconnected P
  off : Disjoint P d.region
  sub : P ⊆ K
  rsub : closure d.region ⊆ K
  start : st ∈ P
  launch : d.launch ∈ P
  goal : d.goal ∉ d.region
  cross : ∀ M S : Set Sph, IsClosed M → IsPreconnected M → M ⊆ K → IsPreconnected S → S ⊆ K → Disjoint S M → st ∈ S → d.goal ∈ S →
    (M ∩ W).Nonempty → (M ∩ X).Nonempty → False

variable {far far' : Bool} {δ δ' : ℝ} {d : ChordData} {g g' : ℂ → Sph} {P W X K : Set Sph} {st : Sph}

/-- The end `c` of the middle line. -/
def tp (c : ℝ) : ℂ := ⟨0, c⟩

theorem tp_trans {c : ℝ} (h : c ∈ Icc (0 : ℝ) 1) : tp c ∈ transverse := ⟨⟨by simp [tp], h⟩, rfl⟩

theorem tp_cont : Continuous tp := by
  have : tp = fun c : ℝ => (c : ℂ) * Complex.I := by funext c; apply Complex.ext <;> simp [tp]
  rw [this]; fun_prop

theorem tp_mid : tp (1/2) = rCenter := by apply Complex.ext <;> simp [tp, rCenter]

theorem trans_eq : transverse = tp '' Icc 0 1 := by
  ext z; constructor
  · exact fun h => ⟨z.im, h.1.2, Complex.ext h.2.symm rfl⟩
  · rintro ⟨c, hc, rfl⟩; exact tp_trans hc

/-- All points of a gate are in the closure of the domain. -/
theorem long_strip (h : Cuts far δ d g) : g '' long ⊆ closure (g '' strip) := by
  rintro _ ⟨p, hp, rfl⟩
  have h1 : ContinuousWithinAt (fun t : ℝ => (⟨p.re, t⟩ : ℂ)) (Ioo 0 1) p.im := by
    have : (fun t : ℝ => (⟨p.re, t⟩ : ℂ)) = fun t : ℝ => (p.re : ℂ) + (t : ℂ) * Complex.I := by funext t; apply Complex.ext <;> simp
    rw [this]; fun_prop
  have h2 : p.im ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hp.2
  have h3 : p ∈ closure strip := h1.mem_closure h2 fun t ht => ⟨hp.1, ht⟩
  exact ((h.cont p hp).mono strip_sub).mem_closure_image h3

theorem strip_region (h : Cuts far δ d g) : g '' strip ⊆ d.region := image_subset_iff.2 fun q hq => h.inside q (strip_sub hq) hq.2

theorem long_closure (h : Cuts far δ d g) : g '' long ⊆ closure d.region := (long_strip h).trans (closure_mono (strip_region h))

/-- An end point of the chart which lies near a set of the domain. -/
theorem end_closure (hd : d.good) {e : Sph} (he : e ∈ closure half) {S : Set Sph} (h : e ∈ closure (half ∩ d.f ⁻¹' S)) : d.f e ∈ closure S :=
  closure_mono (by rintro _ ⟨u, hu, rfl⟩; exact hu.2) (((hd.2.1.2 e he).mono (inter_subset_left.trans subset_closure)).mem_closure_image h)

theorem tp_strip {c : ℝ} (h : c ∈ Ioo (0 : ℝ) 1) : tp c ∈ strip := ⟨by simp [tp], h⟩

/-- In a domain which is cut, a part which is not before the gate holds all of its hinter side. -/
theorem hi_sub_of (hd : d.good) (h : Cuts far δ d g) {q : Sph} (hq : q ∈ d.region \ g '' transverse) (hn : q ∉ frontOf d.region g) :
    g '' Hi ⊆ connectedComponentIn (d.region \ g '' transverse) q := by
  have gc := h.cont.mono withRails_sub_long
  have gi := h.inj.mono withRails_sub_long
  have hr : ∀ z ∈ rect, g z ∈ d.region := fun z hz => h.inside z (rect_sub_long hz) hz.2
  have hU : IsPreconnected d.region := hd.2.1.1.2.1.2.isPreconnected
  refine (side_or (region_open hd) hU gc gi (open_img rect_open (gc.mono rect_sub) (gi.mono rect_sub) fun z hz => hd.2.2 (hr z hz))
    (image_subset_iff.2 hr) (fun z hz => h.rails z (withRails_sub_long hz.1) ?_) hq).resolve_left fun k => hn ?_
  · by_contra hc
    push Not at hc
    exact hz.2 ⟨hz.1.1, lt_of_le_of_ne hz.1.2.1 (Ne.symm hc.1), lt_of_le_of_ne hz.1.2.2 hc.2⟩
  · have h1 : g ⟨-1, 1/2⟩ ∈ connectedComponentIn (d.region \ g '' transverse) q := k ⟨_, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, rfl⟩
    unfold frontOf
    rw [← connectedComponentIn_eq h1]
    exact mem_connectedComponentIn hq

/-- **The gate with a rail on the path lies before the far gate.** -/
theorem front_far (B : Bed d P W X K st) (h : Cuts far δ d g) (h' : Cuts true δ' d g') (hj : Disjoint (g '' long) (g' '' long)) {c c' c₁ : ℝ}
    (hc : c = 0 ∨ c = 1) (hc' : c' = 0 ∨ c' = 1) (hc₁ : c₁ = 0 ∨ c₁ = 1) (h0 : c ≠ c') (w : g' (tp c) ∈ W) (wP : g' (tp c) ∉ P) (x : g' (tp c') ∈ X)
    (xP : g' (tp c') ∉ P) (hp : g (tp c₁) ∈ P) : g rCenter ∈ frontOf d.region g' := by
  by_contra hn
  have un : ∀ {c : ℝ}, c = 0 ∨ c = 1 → tp c ∈ transverse := fun h => tp_trans (by rcases h with rfl | rfl <;> simp)
  have st := strip_off h hj
  have hq := st ⟨_, mid_strip, rfl⟩
  have hhi := hi_sub_of B.good h' hq hn
  set Y := connectedComponentIn (d.region \ g' '' transverse) (g rCenter) with hY
  have Yc : IsPreconnected Y := isPreconnected_connectedComponentIn
  have Ys : Y ⊆ d.region \ g' '' transverse := connectedComponentIn_subset _ _
  have mh : (⟨2, 1/2⟩ : ℂ) ∈ Hi := mid_hi
  have po : pole ∈ closure half := N4_5.pole_mem_closure_half
  -- the goal is behind the far gate
  have goal : d.goal ∈ closure Y := by
    have cl : IsClosed (closure half ∩ d.f ⁻¹' (g' '' transverse)) := B.good.2.1.2.preimage_isClosed_of_isClosed isClosed_closure (closed_trans h'.cont)
    obtain ⟨O, hO, Oc, Od⟩ := half_nhds (Or.inr rfl) cl fun k => h'.goal (image_mono trans_long k.2)
    have Os : d.f '' (half ∩ O) ⊆ d.region \ g' '' transverse := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨B.good.2.1.1.2.2.1.image_eq ▸ mem_image_of_mem _ hu.1, fun k => disjoint_left.1 Od hu.2 ⟨subset_closure hu.1, k⟩⟩
    have Op : IsPreconnected (d.f '' (half ∩ O)) := Oc.image _ (B.good.2.1.2.mono (inter_subset_left.trans subset_closure))
    have pO : pole ∈ closure (half ∩ O) := by
      rw [mem_closure_iff_nhds]
      intro t ht
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 po (t ∩ O) (inter_mem ht hO)
      exact ⟨y, hy.1, hy', hy.2⟩
    obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨_, pO⟩
    have hf : d.f y ∉ frontOf d.region g' := fun k => by
      have h1 : d.f '' (half ∩ O) ⊆ frontOf d.region g' := stay Op Os ⟨y, hy, rfl⟩ k
      have h4 : half ∩ O ⊆ half ∩ d.f ⁻¹' frontOf d.region g' := fun u hu => ⟨hu.1, h1 ⟨u, hu, rfl⟩⟩
      exact absurd (h'.side.1 (closure_mono h4 pO)) (by simp)
    have h2 := hi_sub_of B.good h' (Os ⟨y, hy, rfl⟩) hf
    have h3 : d.f '' (half ∩ O) ⊆ Y := by
      rw [hY, connectedComponentIn_eq (hhi ⟨_, mh, rfl⟩), ← connectedComponentIn_eq (h2 ⟨_, mh, rfl⟩)]
      exact Op.subset_connectedComponentIn ⟨y, hy, rfl⟩ Os
    have h4 : half ∩ O ⊆ half ∩ d.f ⁻¹' Y := fun u hu => ⟨hu.1, h3 ⟨u, hu, rfl⟩⟩
    exact end_closure B.good po (closure_mono h4 pO)
  have strY : g '' strip ⊆ Y := (strip_conn.image _ (h.cont.mono strip_sub)).subset_connectedComponentIn ⟨_, mid_strip, rfl⟩ st
  have pY : g (tp c₁) ∈ closure Y := closure_mono strY (long_strip h ⟨_, trans_long (un hc₁), rfl⟩)
  have Tc : IsPreconnected (P ∪ insert (g (tp c₁)) (insert d.goal Y)) :=
    B.conn.union (g (tp c₁)) hp (Or.inl rfl) (Yc.subset_closure ((subset_insert _ _).trans (subset_insert _ _)) (insert_subset pY (insert_subset goal subset_closure)))
  have clY : closure Y ⊆ K := (closure_mono (Ys.trans sdiff_subset)).trans B.rsub
  refine B.cross (g' '' transverse) _ (closed_trans h'.cont) ?_ ((image_mono trans_long).trans ((long_closure h').trans B.rsub)) Tc
    (union_subset B.sub (insert_subset (clY pY) (insert_subset (clY goal) (subset_closure.trans clY)))) ?_ (Or.inl B.start) (Or.inr (Or.inr (Or.inl rfl)))
    ⟨_, ⟨_, un hc, rfl⟩, w⟩ ⟨_, ⟨_, un hc', rfl⟩, x⟩
  · rw [trans_eq]
    exact (isPreconnected_Icc.image _ tp_cont.continuousOn).image _ (h'.cont.mono (trans_eq ▸ trans_long))
  · rw [disjoint_left]
    rintro _ hT ⟨m, hm, rfl⟩
    rcases hT with k | k | k | k
    · rw [trans_eq] at hm
      obtain ⟨y, hy, rfl⟩ := hm
      by_cases h1 : y ∈ Ioo (0 : ℝ) 1
      · exact disjoint_left.1 B.off k (strip_region h' ⟨_, tp_strip h1, rfl⟩)
      · have h2 : y = 0 ∨ y = 1 := by
          by_contra h3
          push Not at h3
          exact h1 ⟨lt_of_le_of_ne hy.1 (Ne.symm h3.1), lt_of_le_of_ne hy.2 h3.2⟩
        have h3 : y = c ∨ y = c' := by
          rcases h2 with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;> simp_all
        rcases h3 with rfl | rfl
        exacts [wP k, xP k]
    · exact disjoint_left.1 hj ⟨_, trans_long (un hc₁), rfl⟩ ⟨m, trans_long hm, k⟩
    · exact h'.goal ⟨m, trans_long hm, k⟩
    · exact (Ys k).2 ⟨m, hm, rfl⟩

local instance sphLocPath : LocallyPathConnectedSpace Sph := by
  have hfin : Module.finrank ℝ ℂ + 1 = Fintype.card (Fin 3) := by simp [Complex.finrank_real_complex]
  let e : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := onePointEquivSphereOfFinrankEq hfin
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  exact e.isOpenEmbedding.locallyPathConnectedSpace

/-- **Two gates which do not go around the tip**, the one with a rail on the flank and the other with a rail on the middle: the second lies before the first. -/
theorem front_near (B : Bed d P W X K st) (h : Cuts false δ d g) (h' : Cuts far' δ' d g') (hj : Disjoint (g '' long) (g' '' long)) {c c' : ℝ}
    (hc : c = 0 ∨ c = 1) (hc' : c' = 0 ∨ c' = 1) (hP : g (tp c) ∉ P) (hP' : g' (tp c') ∉ P)
    (hs : g (tp c) ∈ W ∧ g' (tp c') ∈ X ∨ g (tp c) ∈ X ∧ g' (tp c') ∈ W) : g' rCenter ∈ frontOf d.region g := by
  by_contra hn
  have un : ∀ {c : ℝ}, c = 0 ∨ c = 1 → c ∈ Icc (0 : ℝ) 1 := fun h => by rcases h with rfl | rfl <;> simp
  have hf : (1/2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have st := strip_off h' hj.symm
  have hq := st ⟨_, mid_strip, rfl⟩
  have hhi := hi_sub_of B.good h hq hn
  set Y := connectedComponentIn (d.region \ g '' transverse) (g' rCenter) with hY
  have Yc : IsPreconnected Y := isPreconnected_connectedComponentIn
  have Ys : Y ⊆ d.region \ g '' transverse := connectedComponentIn_subset _ _
  have YF : ∀ y ∈ Y, y ∉ frontOf d.region g := fun y hy k => by
    have h1 : Y ⊆ frontOf d.region g := stay Yc Ys hy k
    exact hn (h1 (mem_connectedComponentIn hq))
  have FR := front_sub d.region g
  -- the path with all that lies before the first gate
  have la : d.launch ∈ closure (frontOf d.region g) := end_closure B.good (N4_5.pt_mem_closure_half le_rfl) h.front
  have go : d.goal ∈ closure (frontOf d.region g) := end_closure B.good N4_5.pole_mem_closure_half (h.side.2 rfl)
  have Tc : IsPreconnected (P ∪ insert d.launch (insert d.goal (frontOf d.region g))) :=
    B.conn.union d.launch B.launch (Or.inl rfl) ((isPreconnected_connectedComponentIn : IsPreconnected (frontOf d.region g)).subset_closure
      ((subset_insert _ _).trans (subset_insert _ _)) (insert_subset la (insert_subset go subset_closure)))
  have clF : closure (frontOf d.region g) ⊆ K := (closure_mono (FR.trans sdiff_subset)).trans B.rsub
  -- a way behind it from the one rail to the other
  have Yo : IsOpen Y := ((region_open B.good).sdiff (closed_trans h.cont)).connectedComponentIn
  have m1 : (⟨1, 1/2⟩ : ℂ) ∈ Hi := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  obtain ⟨γ, hγ⟩ := (Yo.isConnected_iff_isPathConnected.1 ⟨⟨_, mem_connectedComponentIn hq⟩, Yc⟩).joinedIn _ (hhi ⟨_, m1, rfl⟩) _ (mem_connectedComponentIn hq)
  set ac : ℝ → ℂ := fun x => ⟨x, 1/2⟩ with hac
  have acc : Continuous ac := by
    have : ac = fun x : ℝ => (x : ℂ) + (1/2 : ℂ) * Complex.I := by funext x; apply Complex.ext <;> simp [hac]
    rw [this]; fun_prop
  have acl : ∀ x ∈ Icc (0 : ℝ) 1, ac x ∈ long := fun x hx => ⟨by show |x| ≤ 4; rw [abs_of_nonneg hx.1]; linarith [hx.2], by show (1/2 : ℝ) ∈ _; norm_num⟩
  have tpl : ∀ {c : ℝ}, c ∈ Icc (0 : ℝ) 1 → ∀ x ∈ uIcc c (1/2), tp x ∈ long := fun hc x hx => trans_long (tp_trans (uIcc_subset_Icc hc hf hx))
  have pc : ∀ {G : ℂ → Sph} {f : ℝ → ℂ} {a b : ℝ}, ContinuousOn G long → Continuous f → (∀ x ∈ uIcc a b, f x ∈ long) →
      IsCompact ((G ∘ f) '' uIcc a b) ∧ IsPreconnected ((G ∘ f) '' uIcc a b) := fun h1 h2 h3 => by
    have := h1.comp h2.continuousOn h3
    exact ⟨isCompact_uIcc.image_of_continuousOn this, isPreconnected_uIcc.image _ this⟩
  have u01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have a1 := pc h.cont tp_cont (tpl (un hc))
  have a2 := pc h.cont acc (a := 0) (b := 1) (u01 ▸ acl)
  have a3 := pc h'.cont tp_cont (tpl (un hc'))
  have a4 : IsCompact (range γ) ∧ IsPreconnected (range γ) := ⟨isCompact_range γ.continuous, isPreconnected_range γ.continuous⟩
  have e1 : ac 0 = tp (1/2) := rfl
  set M : Set Sph := (((g ∘ tp) '' uIcc c (1/2) ∪ (g ∘ ac) '' uIcc 0 1) ∪ range γ) ∪ (g' ∘ tp) '' uIcc c' (1/2) with hM
  have Mc : IsPreconnected M := by
    have k1 : g (tp (1/2)) ∈ (g ∘ tp) '' uIcc c (1/2) := ⟨_, right_mem_uIcc, rfl⟩
    have k2 : g (tp (1/2)) ∈ (g ∘ ac) '' uIcc 0 1 := ⟨0, left_mem_uIcc, rfl⟩
    have k3 : g (ac 1) ∈ (g ∘ ac) '' uIcc 0 1 := ⟨1, right_mem_uIcc, rfl⟩
    have k4 : g (ac 1) ∈ range γ := ⟨0, γ.source⟩
    have k5 : g' rCenter ∈ range γ := ⟨1, γ.target⟩
    have k6 : g' rCenter ∈ (g' ∘ tp) '' uIcc c' (1/2) := ⟨1/2, right_mem_uIcc, congrArg g' tp_mid⟩
    have r1 := a1.2.union _ k1 k2 a2.2
    have r2 := r1.union (g (ac 1)) (mem_union_right _ k3) k4 a4.2
    exact r2.union (g' rCenter) (mem_union_right _ k5) k6 a3.2
  -- its points
  have F_not : ∀ y, y ∉ d.region → y ∉ frontOf d.region g := fun y hy k => hy (FR k).1
  have inn : ∀ y ∈ d.region, y ∉ frontOf d.region g → y ∉ P ∪ insert d.launch (insert d.goal (frontOf d.region g)) := fun y hy hy' => by
    rintro (k | rfl | rfl | k)
    exacts [disjoint_left.1 B.off k hy, disjoint_left.1 B.off B.launch hy, B.goal hy, hy' k]
  have out : ∀ y, y ∉ d.region → y ∉ P → y ≠ d.goal → y ∉ P ∪ insert d.launch (insert d.goal (frontOf d.region g)) := fun y h1 h2 h3 => by
    rintro (k | k | k | k)
    exacts [h2 k, h2 (k ▸ B.launch), h3 k, F_not y h1 k]
  have seg : ∀ {c x : ℝ}, c = 0 ∨ c = 1 → x ∈ uIcc c (1/2) → x = c ∨ x ∈ Ioo (0 : ℝ) 1 := fun {c x} hc hx => by
    rcases hc with rfl | rfl
    · rw [uIcc_of_le (by norm_num)] at hx
      rcases hx.1.eq_or_lt with k | k
      · exact Or.inl k.symm
      · exact Or.inr ⟨k, by linarith [hx.2]⟩
    · rw [uIcc_of_ge (by norm_num)] at hx
      rcases hx.2.eq_or_lt with k | k
      · exact Or.inl k
      · exact Or.inr ⟨by linarith [hx.1], k⟩
  have ee : ∀ {c : ℝ}, c = 0 ∨ c = 1 → (tp c).im = 0 ∨ (tp c).im = 1 := id
  have MT : Disjoint (P ∪ insert d.launch (insert d.goal (frontOf d.region g))) M := by
    refine disjoint_right.2 ?_
    rintro _ (((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, rfl⟩) | ⟨x, hx, rfl⟩)
    · rcases seg hc hx with rfl | k
      · exact out _ (h.rails _ (trans_long (tp_trans (un hc))) (ee hc)) hP fun k => h.goal ⟨_, trans_long (tp_trans (un hc)), k⟩
      · exact inn _ (strip_region h ⟨_, tp_strip k, rfl⟩) fun k' => (FR k').2 ⟨_, tp_trans ⟨k.1.le, k.2.le⟩, rfl⟩
    · rw [u01] at hx
      have hin : g (ac x) ∈ d.region := h.inside _ (acl x hx) (by show (1/2 : ℝ) ∈ _; norm_num)
      rcases hx.1.eq_or_lt with rfl | k
      · exact inn _ hin fun k' => (FR k').2 ⟨_, tp_trans hf, rfl⟩
      · refine inn _ hin (h.hi_not B.good ⟨⟨?_, by show (1/2 : ℝ) ∈ _; norm_num⟩, k⟩)
        show |x| < 4
        rw [abs_of_pos k]; linarith [hx.2]
    · exact inn _ (Ys (hγ x)).1 (YF _ (hγ x))
    · rcases seg hc' hx with rfl | k
      · exact out _ (h'.rails _ (trans_long (tp_trans (un hc'))) (ee hc')) hP' fun k => h'.goal ⟨_, trans_long (tp_trans (un hc')), k⟩
      · have : g' (tp x) ∈ Y := (strip_conn.image _ (h'.cont.mono strip_sub)).subset_connectedComponentIn ⟨_, mid_strip, rfl⟩ st ⟨_, tp_strip k, rfl⟩
        exact inn _ (Ys this).1 (YF _ this)
  have MK : M ⊆ K := by
    have l1 := (long_closure h).trans B.rsub
    have l2 := (long_closure h').trans B.rsub
    rintro _ (((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, rfl⟩) | ⟨x, hx, rfl⟩)
    exacts [l1 ⟨_, tpl (un hc) x hx, rfl⟩, l1 ⟨_, acl x (u01 ▸ hx), rfl⟩, B.rsub (subset_closure (Ys (hγ x)).1), l2 ⟨_, tpl (un hc') x hx, rfl⟩]
  have p1 : g (tp c) ∈ M := Or.inl (Or.inl (Or.inl ⟨c, left_mem_uIcc, rfl⟩))
  have p2 : g' (tp c') ∈ M := Or.inr ⟨c', left_mem_uIcc, rfl⟩
  have fin := B.cross M _ (((a1.1.union a2.1).union a4.1).union a3.1).isClosed Mc MK Tc
    (union_subset B.sub (insert_subset (clF la) (insert_subset (clF go) (subset_closure.trans clF)))) MT (Or.inl B.start) (Or.inr (Or.inr (Or.inl rfl)))
  rcases hs with ⟨k, k'⟩ | ⟨k, k'⟩
  exacts [fin ⟨_, p1, k⟩ ⟨_, p2, k'⟩, fin ⟨_, p2, k'⟩ ⟨_, p1, k⟩]

end IGBlueprint.Lib.N11_4Sqp
