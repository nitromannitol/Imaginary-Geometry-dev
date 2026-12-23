import IGBlueprint.Lib.N77_5FinFstRerCut

/-!
# Node 77.5: `rerouteStep : RerouteStep`

A chord `Z'` with the head and the tail of `Z` is close to a chord which follows `Z` a little longer at both ends: `head_step` for `Z`, `Z'`
gives `C₁`, which follows `Z` and then `Z'`; `tail_step` for `C₁`, `Z` gives `C₂`, which ends along `Z`. The cuts are rational disks around interior
points of `Z` on the two new common pieces.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinFst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_3Fin (run_part_zero run_part_one trace_part)

variable {X Y Z C : Curve} {a b θ θ' : ℝ} {O V : Set Sph}

theorem Glued.run_zero (G : Glued X Y C a b θ θ' V) : C.run 0 = X.run 0 := by
  rw [←run_part_zero C 0 θ,G.head]; exact run_part_zero _ _ _

theorem Glued.run_one (G : Glued X Y C a b θ θ' V) : C.run 1 = Y.run 1 := by
  rw [←run_part_one C θ' 1,G.tail]; exact run_part_one _ _ _

theorem Glued.run_low (G : Glued X Y C a b θ θ' V) : C.run θ = X.run a := by
  rw [←run_part_one C 0 θ,G.head]; exact run_part_one _ _ _

theorem Glued.run_high (G : Glued X Y C a b θ θ' V) : C.run θ' = Y.run b := by
  rw [←run_part_zero C θ' 1,G.tail]; exact run_part_zero _ _ _

theorem Glued.chord (G : Glued X Y C a b θ θ' (O ∩ closure half)) (hX : Chord X) (hY : Chord Y) (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) :
    Chord C := by
  refine ⟨G.simple,G.run_zero.trans hX.2.1,G.run_one.trans hY.2.2.1,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  have h1 := (G.lt.trans G.lt1).le
  rcases le_total t θ with h | h
  · have h2 : C.run t ∈ (C.part 0 θ).trace := by rw [trace_part C le_rfl G.pos.le h1]; exact ⟨t,⟨ht.1,h⟩,rfl⟩
    rw [G.head,trace_part X le_rfl ha.1 ha.2] at h2
    obtain ⟨s,hs,e⟩ := h2
    exact e ▸ hX.2.2.2 ⟨s,⟨hs.1,hs.2.trans ha.2⟩,rfl⟩
  rcases le_total t θ' with h' | h'
  · exact (G.mid ⟨t,⟨h,h'⟩,rfl⟩).2
  · have h2 : C.run t ∈ (C.part θ' 1).trace := by rw [trace_part C (G.pos.trans G.lt).le G.lt1.le le_rfl]; exact ⟨t,⟨h',ht.2⟩,rfl⟩
    rw [G.tail,trace_part Y hb.1 hb.2 le_rfl] at h2
    obtain ⟨s,hs,e⟩ := h2
    exact e ▸ hY.2.2.2 ⟨s,⟨hb.1.trans hs.1,hs.2⟩,rfl⟩

theorem fd_head (G : Glued X Y C a b θ θ' (O ∩ closure half)) (hX : X.Simple) {u u' ε : ℝ} (hO : ∀ x ∈ O, ∀ y ∈ O, sdist x y ≤ ε)
    (hu : 0 ≤ u) (hua : u < a) (ha : a ≤ 1) (hub : u' < b) (hb : b < 1) (h1 : X.run '' Icc u a ⊆ O) (h2 : Y.run '' Icc u' b ⊆ O)
    (h : u = 0 ∧ u' = 0 ∨ 0 < u ∧ 0 < u' ∧ Y.part 0 u' = X.part 0 u) : Y.fd C ≤ ε := by
  have ha0 : 0 < a := hu.trans_lt hua
  obtain ⟨r,hr,r1,r2,r3⟩ := head_cut hX G.head ha0 ha G.pos.le (u := u) ⟨hu,hua.le⟩
  have hθ1 : θ ≤ 1 := (G.lt.trans G.lt1).le
  have hrO : C.run '' Icc r θ ⊆ O := by
    rw [←trace_part C hr.1 hr.2 hθ1,r2,trace_part X hu hua.le ha]; exact h1
  have hr0 : u = 0 ↔ r = 0 := by
    constructor
    · intro e
      exact G.simple ⟨hr.1,hr.2.trans hθ1⟩ ⟨le_rfl,zero_le_one⟩ (by rw [r3,G.run_zero,e])
    · intro e
      exact hX ⟨hu,hua.le.trans ha⟩ ⟨le_rfl,zero_le_one⟩ (by rw [←r3,←G.run_zero,e])
  refine fd_mid (V := O) hO hub (hr.2.trans_lt G.lt) ?_ (.inr ⟨hb,G.lt1,G.tail.symm⟩) h2 ?_
  · rcases h with ⟨h,h'⟩ | ⟨h,h',e⟩
    · exact .inl ⟨h',hr0.1 h⟩
    · exact .inr ⟨h',lt_of_le_of_ne hr.1 fun e => h.ne' (hr0.2 e.symm),e.trans r1.symm⟩
  · rintro _ ⟨t,ht,rfl⟩
    rcases le_total t θ with h | h
    · exact hrO ⟨t,⟨ht.1,h⟩,rfl⟩
    · exact (G.mid ⟨t,⟨h,ht.2⟩,rfl⟩).1

theorem fd_tail (G : Glued X Y C a b θ θ' (O ∩ closure half)) (hY : Y.Simple) {v v' ε : ℝ} (hO : ∀ x ∈ O, ∀ y ∈ O, sdist x y ≤ ε)
    (ha : 0 < a) (hav : a < v) (hb : 0 ≤ b) (hbv : b < v') (hv' : v' ≤ 1) (h1 : X.run '' Icc a v ⊆ O) (h2 : Y.run '' Icc b v' ⊆ O)
    (h : v = 1 ∧ v' = 1 ∨ v < 1 ∧ v' < 1 ∧ X.part v 1 = Y.part v' 1) : X.fd C ≤ ε := by
  have hb1 : b < 1 := hbv.trans_le hv'
  have hθ0 : 0 ≤ θ' := (G.pos.trans G.lt).le
  obtain ⟨r,hr,r1,r2,r3⟩ := tail_cut hY G.tail hb hb1 G.lt1.le (v := v') ⟨hbv.le,hv'⟩
  have hrO : C.run '' Icc θ' r ⊆ O := by
    rw [←trace_part C hθ0 hr.1 hr.2,r1,trace_part Y hb hbv.le hv']; exact h2
  have hr0 : v' = 1 ↔ r = 1 := by
    constructor
    · intro e
      exact G.simple ⟨hθ0.trans hr.1,hr.2⟩ ⟨zero_le_one,le_rfl⟩ (by rw [r3,G.run_one,e])
    · intro e
      exact hY ⟨hb.trans hbv.le,hv'⟩ ⟨zero_le_one,le_rfl⟩ (by rw [←r3,←G.run_one,e])
  refine fd_mid (V := O) hO hav (G.lt.trans_le hr.1) (.inr ⟨ha,G.pos,G.head.symm⟩) ?_ h1 ?_
  · rcases h with ⟨h,h'⟩ | ⟨h,h',e⟩
    · exact .inl ⟨h,hr0.1 h'⟩
    · exact .inr ⟨h,lt_of_le_of_ne hr.2 fun e => h'.ne (hr0.2 e),e.trans r2.symm⟩
  · rintro _ ⟨t,ht,rfl⟩
    rcases le_total t θ' with h | h
    · exact (G.mid ⟨t,⟨ht.1,h⟩,rfl⟩).1
    · exact hrO ⟨t,⟨h,ht.2⟩,rfl⟩

/-- The time of the common head on the second chord. -/
theorem head_time {Z' : Curve} (hZ : Chord Z) (hZ' : Chord Z') {u : ℝ} (h : sameHead Z Z' u) :
    ∃ u', (u = 0 ∧ u' = 0 ∨ 0 < u ∧ 0 < u' ∧ Z'.part 0 u' = Z.part 0 u) ∧ 0 ≤ u ∧ 0 ≤ u' ∧ u' < 1 ∧
      (u = 0 ∨ u ∈ Ioo (0 : ℝ) 1 ∧ Z.run u ∈ half) ∧ Z.run u = Z'.run u' ∧ Z.run '' Icc 0 u = Z'.run '' Icc 0 u' := by
  rcases h with rfl | ⟨hu,hh,u',hu',e⟩
  · refine ⟨0,.inl ⟨rfl,rfl⟩,le_rfl,le_rfl,one_pos,.inl rfl,?_,?_⟩
    · exact hZ.2.1.trans hZ'.2.1.symm
    · rw [Icc_self,image_singleton,image_singleton,show Z.run 0 = Z'.run 0 from hZ.2.1.trans hZ'.2.1.symm]
  have e1 : Z'.run u' = Z.run u := by rw [←run_part_one Z' 0 u',e]; exact run_part_one _ _ _
  have h0 : 0 < u' := lt_of_le_of_ne hu'.1 fun h => run_ne hZ.1 le_rfl hu.1 hu.2.le (by
    rw [←e1,←h]; exact hZ.2.1.trans hZ'.2.1.symm)
  have h1 : u' < 1 := lt_of_le_of_ne hu'.2 fun h => run_ne hZ.1 hu.1.le hu.2 le_rfl (by
    rw [←e1,h]; exact hZ'.2.2.1.trans hZ.2.2.1.symm)
  refine ⟨u',.inr ⟨hu.1,h0,e⟩,hu.1.le,h0.le,h1,.inr ⟨hu,hh⟩,e1.symm,?_⟩
  rw [←trace_part Z le_rfl hu.1.le hu.2.le,←trace_part Z' le_rfl hu'.1 hu'.2,e]

theorem tail_time {Z' : Curve} (hZ : Chord Z) (hZ' : Chord Z') {v : ℝ} (h : sameTail Z Z' v) :
    ∃ v', (v = 1 ∧ v' = 1 ∨ v < 1 ∧ v' < 1 ∧ Z'.part v' 1 = Z.part v 1) ∧ v ≤ 1 ∧ v' ≤ 1 ∧ 0 < v' ∧
      (v = 1 ∨ v ∈ Ioo (0 : ℝ) 1 ∧ Z.run v ∈ half) ∧ Z.run v = Z'.run v' := by
  rcases h with rfl | ⟨hv,hh,v',hv',e⟩
  · exact ⟨1,.inl ⟨rfl,rfl⟩,le_rfl,le_rfl,one_pos,.inl rfl,hZ.2.2.1.trans hZ'.2.2.1.symm⟩
  have e1 : Z'.run v' = Z.run v := by rw [←run_part_zero Z' v' 1,e]; exact run_part_zero _ _ _
  have h0 : 0 < v' := lt_of_le_of_ne hv'.1 fun h => run_ne hZ.1 le_rfl hv.1 hv.2.le (by
    rw [←e1,←h]; exact hZ.2.1.trans hZ'.2.1.symm)
  have h1 : v' < 1 := lt_of_le_of_ne hv'.2 fun h => run_ne hZ.1 hv.1.le hv.2 le_rfl (by
    rw [←e1,h]; exact hZ'.2.2.1.trans hZ.2.2.1.symm)
  exact ⟨v',.inr ⟨hv.2,h1,e⟩,hv.2.le,h1.le,h0,.inr ⟨hv,hh⟩,e1.symm⟩

/-- **A chord with the head and the tail of `Z` is close to one which follows `Z` a little longer at both ends.** -/
theorem rerouteStep : RerouteStep := by
  intro Z Z' hZ hZ' hF u v huv hH hT ε hε
  obtain ⟨u',H,hu0,hu0',hu1',Hu,eu,Su⟩ := head_time hZ hZ' hH
  obtain ⟨v',T,hv1,hv1',hv0',Hv,ev⟩ := tail_time hZ hZ' hT
  have huv' : u' < v' := by
    by_contra h
    push Not at h
    have h1 : Z.run v ∈ Z.run '' Icc 0 u := by rw [Su,ev]; exact ⟨v',⟨hv0'.le,h⟩,rfl⟩
    obtain ⟨s,hs,e⟩ := h1
    exact run_ne hZ.1 hs.1 (hs.2.trans_lt huv) hv1 e
  set m := (u+v)/2 with hm
  have hum : u < m := by rw [hm]; linarith
  have hmv : m < v := by rw [hm]; linarith
  set m' := (u'+v')/2 with hm'
  have hum' : u' < m' := by rw [hm']; linarith
  have hmv' : m' < v' := by rw [hm']; linarith
  have hε3 : 0 < ε/3 := by linarith
  -- the exchange behind the head
  obtain ⟨O₁,o1,o2,o3⟩ := exists_small (Z.run u) hε3
  obtain ⟨a,ha,b,hb,c1,c2,C₁,θ,θ',G⟩ := head_step hZ.1 hZ'.1 hZ.2.2.2 hZ'.2.2.2 hu0 hu0' hum hum' (hmv.le.trans hv1) (hmv'.le.trans hv1') eu Su
    (acc_head hZ Hu) o1 o2
  have ha0 : 0 < a := hu0.trans_lt ha.1
  have ha1 : a ≤ 1 := (ha.2.trans hmv).le.trans hv1
  have hbv : b < v' := hb.2.trans hmv'
  have hb0 : 0 ≤ b := hu0'.trans hb.1.le
  have hb1 : b < 1 := hbv.trans_le hv1'
  have hC₁ : Chord C₁ := G.chord hZ hZ' ⟨ha0.le,ha1⟩ ⟨hb0,hb1.le⟩
  have f1 : Z'.fd C₁ ≤ ε/3 := fd_head G hZ.1 o3 hu0 ha.1 ha1 hb.1 hb1 c1 c2 H
  -- the common tail on the new chord
  obtain ⟨v₁,hv₁,hv₁1,ev₁,T₁⟩ : ∃ v₁, θ' < v₁ ∧ v₁ ≤ 1 ∧ C₁.run v₁ = Z.run v ∧ (v₁ = 1 ∧ v = 1 ∨ v₁ < 1 ∧ v < 1 ∧ C₁.part v₁ 1 = Z.part v 1) := by
    rcases T with ⟨e,e'⟩ | ⟨h,h',e⟩
    · exact ⟨1,G.lt1,le_rfl,by rw [e]; exact hC₁.2.2.1.trans hZ.2.2.1.symm,.inl ⟨rfl,e⟩⟩
    · obtain ⟨r,hr,-,r1,r2⟩ := tail_cut hZ'.1 G.tail hb0 hb1 G.lt1.le (v := v') ⟨hbv.le,hv1'⟩
      refine ⟨r,lt_of_le_of_ne hr.1 fun e1 => ?_,hr.2,r2.trans ev.symm,.inr ⟨lt_of_le_of_ne hr.2 fun e1 => ?_,h,r1.trans e⟩⟩
      · exact run_ne hZ'.1 hb0 hbv hv1' (by rw [←G.run_high,←r2,e1])
      · exact run_ne hZ'.1 hv0'.le h' le_rfl (by rw [←r2,e1,G.run_one])
  have hθ0 : 0 < θ' := G.pos.trans G.lt
  have S₁ : C₁.run '' Icc v₁ 1 = Z.run '' Icc v 1 := by
    rcases T₁ with ⟨e,e'⟩ | ⟨h,h',e⟩
    · rw [e,e',Icc_self,image_singleton,image_singleton,show C₁.run 1 = Z.run 1 from hC₁.2.2.1.trans hZ.2.2.1.symm]
    · rw [←trace_part C₁ (hθ0.trans hv₁).le hv₁1 le_rfl,←trace_part Z (hu0.trans huv.le) hv1 le_rfl,e]
  -- the exchange in front of the tail
  obtain ⟨O₂,o4,o5,o6⟩ := exists_small (Z.run v) hε3
  obtain ⟨a₂,ha₂,b₂,hb₂,d1,d2,C₂,φ,φ',G₂⟩ := tail_step hC₁.1 hZ.1 hC₁.2.2.2 hZ.2.2.2 hv₁1 hv1 hv₁ hmv hθ0.le (hu0.trans hum.le) ev₁ S₁
    (acc_tail hZ Hv) o4 o5
  have ha₂0 : 0 < a₂ := hθ0.trans ha₂.1
  have ha₂1 : a₂ ≤ 1 := ha₂.2.le.trans hv₁1
  have hb₂0 : 0 ≤ b₂ := (hu0.trans hum.le).trans hb₂.1.le
  have hb₂1 : b₂ < 1 := hb₂.2.trans_le hv1
  have hC₂ : Chord C₂ := G₂.chord hC₁ hZ ⟨ha₂0.le,ha₂1⟩ ⟨hb₂0,hb₂1.le⟩
  have f2 : C₁.fd C₂ ≤ ε/3 := fd_tail G₂ hZ.1 o6 ha₂0 ha₂.2 hb₂0 hb₂.2 hv1 d1 d2 T₁
  obtain ⟨r,hr,r1,-,-⟩ := head_cut hC₁.1 G₂.head ha₂0 ha₂1 G₂.pos.le (u := θ) ⟨G.pos.le,(G.lt.trans ha₂.1).le⟩
  have hφ1 : φ ≤ 1 := (G₂.lt.trans G₂.lt1).le
  -- the disks
  obtain ⟨t₁,ht₁,i1⟩ := hF u a hu0 ha.1 ha1
  obtain ⟨t₂,ht₂,i2⟩ := hF b₂ v hb₂0 hb₂.2 hv1
  have ht₁I : t₁ ∈ unitInterval := ⟨hu0.trans ht₁.1.le,ht₁.2.le.trans ha1⟩
  have ht₂I : t₂ ∈ unitInterval := ⟨hb₂0.trans ht₂.1.le,ht₂.2.le.trans hv1⟩
  obtain ⟨D₁,p1,p2⟩ := exists_disc i1 (closed_image Z 0 u) (by
    rintro ⟨s,hs,e⟩; exact run_ne hZ.1 hs.1 (hs.2.trans_lt ht₁.1) ht₁I.2 e)
  obtain ⟨D₂,p3,p4⟩ := exists_disc i2 (closed_image Z v 1) (by
    rintro ⟨s,hs,e⟩; exact run_ne hZ.1 ht₂I.1 (ht₂.2.trans_le hs.1) hs.2 e.symm)
  have k1 := (disc_compact D₁).isClosed
  have k2 := (disc_compact D₂).isClosed
  obtain ⟨s1,s2,s3,s4⟩ := share_first hZ.1 hC₂.1 k1 (r1.trans G.head) ha0 ha1 hr.1 (hr.2.trans hφ1) ⟨ht₁I.1,ht₁.2.le⟩ p1
  obtain ⟨l1,l2,l3,l4⟩ := share_last hZ.1 hC₂.1 k2 G₂.tail hb₂0 hb₂1 (G₂.pos.trans G₂.lt).le G₂.lt1.le ⟨ht₂.1.le,ht₂I.2⟩ p3
  have n1 : (Z.trace ∩ D₁.set).Nonempty := ⟨_,⟨t₁,ht₁I,rfl⟩,p1⟩
  have n2 : (Z.trace ∩ D₂.set).Nonempty := ⟨_,⟨t₂,ht₂I,rfl⟩,p3⟩
  refine ⟨(D₁,D₂),⟨n1,n2,?_⟩,?_,?_,C₂,hC₂,⟨s4,l4,?_⟩,Prod.ext s1 l1,?_⟩
  · show Z.firstTime D₁.set < lastT Z D₂.set
    linarith [ht₁.2,ha.2,hb₂.1,ht₂.1]
  · refine not_le.1 fun h => disjoint_left.1 p2 (N4_6ClosedHit.first_hits k1 (not_disjoint_iff_nonempty_inter.2 n1)) ⟨_,⟨(N4_1.firstTime_mem Z _).1,h⟩,rfl⟩
  · exact not_le.1 fun h => disjoint_left.1 p4 (lastT_mem k2 n2) ⟨_,⟨h,lastT_le Z _⟩,rfl⟩
  · exact (s2.trans hr.2).trans_lt (G₂.lt.trans_le l2)
  · have := IGBlueprint.Lib.fd_triangle Z' C₁ C₂
    linarith

end IGBlueprint.Lib.N77_5FinFst
