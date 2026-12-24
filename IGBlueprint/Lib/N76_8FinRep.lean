import IGBlueprint.Lib.N76_8FinDet

/-!
# Node 76.8: representations of the projected path

`Rep A z`: the curve `A` is the projection of a chord in the one gap between two lines with the projections `z`. `rep_uniq`: the curve determines
the pair `z`. `one_inj`: it determines the chord in a given lens. `rep_turn`: the inverted reversal of `A` has the exchanged pair.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function
open scoped NNReal Real

namespace IGBlueprint.Lib.N76_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (lineArc mem_closure_upSet mem_closure_downSet)
open IGBlueprint.Lib.N46_3Fin (Aa Cs lpr)
open IGBlueprint.Lib.N62_7Fin (Clk ofFun_reparam)
open IGBlueprint.Lib.N74_3Fin (one fr tl fr_fun)
open IGBlueprint.Lib.N77_2Fin (ng ngl range_time packed_time exp_fun)

variable {a c a' c' : Passage} {l l' : Lens} {b b' A : Curve} {f g : ℝ → ℂ}

/-! ### Lines with the same sides -/

theorem range_of_down (hf : ProperLine f) (hg : ProperLine g) (h1 : ∀ z ∈ range f, z ∉ downSet g) (h2 : ∀ z ∈ range g, z ∉ downSet f) :
    range f = range g :=
  N29_1.Above.range_eq hf hg (fun z hz => (mem_closure_upSet hf).2 (h2 z hz)) fun z hz => (mem_closure_upSet hg).2 (h1 z hz)

theorem range_of_up (hf : ProperLine f) (hg : ProperLine g) (h1 : ∀ z ∈ range f, z ∉ upSet g) (h2 : ∀ z ∈ range g, z ∉ upSet f) :
    range f = range g := by
  have key : ∀ {f g : ℝ → ℂ}, (∀ z ∈ range f, z ∉ upSet g) → ∀ z ∈ range (ngl f), z ∉ downSet (ngl g) := fun {f g} h z hz hd => by
    rw [N77_2Fin.range_ngl] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    rw [N77_2Fin.down_ngl] at hd
    exact h w hw (by simpa using hd)
  have h := range_of_down (N77_2Fin.proper_ngl hf) (N77_2Fin.proper_ngl hg) (key h1) (key h2)
  rw [N77_2Fin.range_ngl,N77_2Fin.range_ngl] at h
  exact (Homeomorph.neg ℂ).injective.image_injective h

/-! ### The walls -/

/-- **The curve determines the walls** up to one deck translation, which also moves the lifts. -/
theorem same_walls {φ φ' : ℝ → ℝ} (G : Gap a c l) (hb : Cd b) (h : Ck A l b φ) (G' : Gap a' c' l') (hb' : Cd b') (h' : Ck A l' b' φ') :
    ∃ m : ℤ, range a.pos = range (deck m ∘ a'.pos) ∧ range c.pos = range (deck m ∘ c'.pos) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, ∀ t' ∈ Ioo (0:ℝ) 1, φ t = φ' t' → lpr l (b.run t) = deck m (lpr l' (b'.run t')) := by
  obtain ⟨m,hm⟩ := two_lifts G hb h G' hb' h'
  have pa := G.str.la
  have pc := G.str.lc
  have pa' := G'.str.la
  have pc' := G'.str.lc
  have s1 : ∀ z ∈ range a.pos ∪ range c.pos, z ∉ downSet (deck m ∘ a'.pos) ∧ z ∉ upSet (deck m ∘ c'.pos) := fun z hz => by
    obtain ⟨t,ht,rfl⟩ := swept G hb hz
    obtain ⟨t',ht',e⟩ := h'.surj_mid (h.mid t ht)
    rw [hm t ht t' ht' e.symm]
    have := G'.ful.lpr_mem (hb'.aa ht')
    exact ⟨fun h => this.1 ((N50_2Fin.LastZ.deck_side pa' m _).2.1 h),fun h => this.2 ((N50_2Fin.LastZ.deck_side pc' m _).1.1 h)⟩
  have s2 : ∀ z ∈ range (deck m ∘ a'.pos) ∪ range (deck m ∘ c'.pos), z ∉ downSet a.pos ∧ z ∉ upSet c.pos := fun z hz => by
    have h1 : ∃ w ∈ range a'.pos ∪ range c'.pos, deck m w = z := by
      rcases hz with ⟨s,rfl⟩ | ⟨s,rfl⟩
      · exact ⟨_,.inl ⟨s,rfl⟩,rfl⟩
      · exact ⟨_,.inr ⟨s,rfl⟩,rfl⟩
    obtain ⟨w,hw,rfl⟩ := h1
    obtain ⟨t',ht',rfl⟩ := swept G' hb' hw
    obtain ⟨t,ht,e⟩ := h.surj_mid (h'.mid t' ht')
    rw [←hm t ht t' ht' e]
    exact G.ful.lpr_mem (hb.aa ht)
  exact ⟨m,range_of_down pa (N29_2.properLine_deck pa' m) (fun z hz => (s1 z (.inl hz)).1) fun z hz => (s2 z (.inl hz)).1,
    range_of_up pc (N29_2.properLine_deck pc' m) (fun z hz => (s1 z (.inr hz)).2) fun z hz => (s2 z (.inr hz)).2,hm⟩

/-- Lines with the same range up to a deck translation have the same projection. -/
theorem proj_same {m : ℤ} (ha : ProperLine a.pos) (ha' : ProperLine a'.pos) (h : range a.pos = range (deck m ∘ a'.pos)) :
    a.packedLine.map expPacked = a'.packedLine.map expPacked := by
  have pd := N29_2.properLine_deck ha' m
  obtain ⟨ψ,h1,h2,h3⟩ := N29_9Fin.exists_clock ha pd h
  let q : Passage := ⟨a'.I,deck m ∘ a'.pos,a'.arg,0⟩
  have e : a.packedLine = q.packedLine := packed_time (a := q) pd (h1.orderIsoOfSurjective ψ h2) (funext h3)
  rw [e,exp_fun (a := q) pd,exp_fun ha']
  refine N1_2.ofFun_congr fun t _ => ?_
  rw [show q.pos = deck m ∘ a'.pos from rfl,N36_2Fin.arc_deck rfl,N36_2Fin.expPacked_dk]

/-! ### The chord -/

/-- Two functions with matched clocks give the same curve. -/
theorem same_of_clocks {f g : ℝ → Sph} {φ φ' : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h : Clk φ) (h' : Clk φ')
    (he : ∀ t ∈ Icc (0:ℝ) 1, ∀ t' ∈ Icc (0:ℝ) 1, φ t = φ' t' → f t = g t') : Curve.ofFun f = Curve.ofFun g := by
  choose! r hr hφ using fun u (hu : u ∈ Icc (0:ℝ) 1) => h.surj hu
  have k1 : ∀ t ∈ Icc (0:ℝ) 1, f (r (φ t)) = f t := fun t ht => by
    obtain ⟨t',ht',e⟩ := h'.surj (h.maps ht)
    rw [he _ (hr _ (h.maps ht)) t' ht' ((hφ _ (h.maps ht)).trans e.symm),he t ht t' ht' e.symm]
  have k2 : ∀ t ∈ Icc (0:ℝ) 1, f (r (φ' t)) = g t := fun t ht => he _ (hr _ (h'.maps ht)) t ht (hφ _ (h'.maps ht))
  have hc : ContinuousOn (fun u => f (r u)) (Icc 0 1) := by
    let ψ : unitInterval → unitInterval := fun u => ⟨φ u,h.maps u.2⟩
    have hψ : Continuous ψ := (continuousOn_iff_continuous_domRestrict.1 h.cont).subtype_mk _
    have hs : Surjective ψ := fun v => by
      obtain ⟨u,hu,e⟩ := h.surj v.2
      exact ⟨⟨u,hu⟩,Subtype.ext e⟩
    have hq := hψ.isClosedMap.isQuotientMap hψ hs
    refine continuousOn_iff_continuous_domRestrict.2 (hq.continuous_iff.2 ?_)
    exact (continuousOn_iff_continuous_domRestrict.1 hf).congr fun u => (k1 u u.2).symm
  rw [ofFun_reparam hc h k1,ofFun_reparam hc h' k2]

/-- **The curve determines the chord of a lens.** -/
theorem one_inj (G : Gap a c l) (hb : Cd b) (hb' : Cd b') (e : one l b = one l b') : b = b' := by
  obtain ⟨φ,h⟩ := exists_ck G hb
  obtain ⟨φ',h'⟩ := exists_ck G hb'
  rw [←e] at h'
  obtain ⟨m,h1,-,h3⟩ := same_walls G hb h G hb' h'
  obtain rfl := range_deck_zero G.str.la h1.symm
  rw [←N42_1Fin.ofFun_run b,←N42_1Fin.ofFun_run b']
  refine same_of_clocks (N17_2Window.continuous_run b).continuousOn h.toClk h'.toClk fun t ht t' ht' e => ?_
  rcases eq_or_lt_of_le ht.1 with rfl | t0
  · rw [h.toClk.zero] at e
    have : t' = 0 := by
      by_contra hn
      rcases eq_or_lt_of_le ht'.2 with rfl | t1
      · rw [h'.toClk.one] at e; exact zero_ne_one e
      · exact (h'.mid t' ⟨lt_of_le_of_ne ht'.1 (Ne.symm hn),t1⟩).1.ne e
    rw [this,hb.st,hb'.st]
  · rcases eq_or_lt_of_le ht.2 with rfl | t1
    · rw [h.toClk.one] at e
      have : t' = 1 := by
        by_contra hn
        rcases eq_or_lt_of_le ht'.1 with rfl | t0'
        · rw [h'.toClk.zero] at e; exact one_ne_zero e
        · exact (h'.mid t' ⟨t0',lt_of_le_of_ne ht'.2 hn⟩).2.ne e.symm
      rw [this,hb.fn,hb'.fn]
    · have hm := h.mid t ⟨t0,t1⟩
      rw [e] at hm
      have m' : t' ∈ Ioo (0:ℝ) 1 := by
        refine ⟨lt_of_le_of_ne ht'.1 fun h0 => ?_,lt_of_le_of_ne ht'.2 fun h0 => ?_⟩
        · rw [←h0,h'.toClk.zero] at hm; exact lt_irrefl _ hm.1
        · rw [h0,h'.toClk.one] at hm; exact lt_irrefl _ hm.2
      have h4 := h3 t ⟨t0,t1⟩ t' m' e
      rw [show ∀ z, deck 0 z = z from fun z => by simp [deck]] at h4
      exact G.ful.lpr_inj (hb.aa ⟨t0,t1⟩) (hb'.aa m') h4

/-! ### Representations -/

/-- The curve is the projection of a chord between two lines with these projections. -/
def Rep (A : Curve) (z : DirectedPair) : Prop :=
  ∃ a c l b, Gap a c l ∧ Cd b ∧ a.lifts z.1 ∧ c.lifts z.2 ∧ A = one l b

/-- **The curve determines the pair.** -/
theorem rep_uniq {z z' : DirectedPair} (h : Rep A z) (h' : Rep A z') : z = z' := by
  obtain ⟨a,c,l,b,G,hb,l1,l2,rfl⟩ := h
  obtain ⟨a',c',l',b',G',hb',l1',l2',e⟩ := h'
  obtain ⟨φ,k⟩ := exists_ck G hb
  obtain ⟨φ',k'⟩ := exists_ck G' hb'
  rw [←e] at k'
  obtain ⟨m,h1,h2,-⟩ := same_walls G hb k G' hb' k'
  refine Prod.ext ?_ ?_
  · rw [←l1.2,←l1'.2]; exact proj_same G.str.la G'.str.la h1
  · rw [←l2.2,←l2'.2]; exact proj_same G.str.lc G'.str.lc h2

/-- The reversed chord in another scale. -/
theorem cd_turn (hb : Cd b) {r : ℝ} (hr : 0 < r) : Cd (fr r b) := by
  have hF : ContinuousOn (fun t => dilation r (exchange (b.run (1-t)))) (Icc 0 1) :=
    ((N61_1.continuous_dilation hr.ne').comp (N17_2Rev.continuous_exchange.comp
      ((N17_2Window.continuous_run b).comp (continuous_const.sub continuous_id)))).continuousOn
  obtain ⟨χ,h⟩ := N62_7Fin.exists_clocked hF
  have hi := N74_3Fin.dil_inj hr
  have e0 : dilation r (exchange pole) = pt 0 := by
    have : exchange pole = pt 0 := by rw [←N17_2Ends.exchange_pt_zero,N3_2.exchange_exchange]
    rw [this]; show pt ((r:ℂ)*0) = pt 0; rw [mul_zero]
  have e1 : dilation r (exchange (pt 0)) = pole := by rw [N17_2Ends.exchange_pt_zero]; rfl
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have run : ∀ u ∈ Icc (0:ℝ) 1, (fr r b).run (χ u) = dilation r (exchange (b.run (1-u))) := fun u hu => by
    rw [fr_fun hr]; exact h.run u hu
  refine ⟨?_,?_,?_,fun v hv => ?_,fun x => ?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨u,hu,rfl⟩ := h.surj hv
    rw [run u hu]
    exact PocketExist.mapsTo_dil_closure hr (N48_4Fin.exch_closure (hb.sub ⟨1-u,N74_3Fin.flip01 hu,rfl⟩))
  · have := run 0 m0
    rw [h.toClk.zero,sub_zero,hb.fn,e0] at this; exact this
  · have := run 1 m1
    rw [h.toClk.one,sub_self,hb.st,e1] at this; exact this
  · obtain ⟨u,hu,rfl⟩ := h.surj (Ioo_subset_Icc_self hv)
    have u0 : u ≠ 0 := by rintro rfl; rw [h.toClk.zero] at hv; exact lt_irrefl _ hv.1
    have u1 : u ≠ 1 := by rintro rfl; rw [h.toClk.one] at hv; exact lt_irrefl _ hv.2
    have h1 := hb.mid (1-u) ⟨by linarith [lt_of_le_of_ne hu.2 u1],by linarith [lt_of_le_of_ne hu.1 u0.symm]⟩
    rw [run u hu]
    exact ⟨fun e => h1.2 (hi (e.trans e0.symm)),fun e => h1.1 (hi (e.trans e1.symm))⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · refine ⟨0,m0,?_⟩
      have := run 0 m0
      rw [h.toClk.zero,sub_zero,hb.fn,e0] at this
      rw [this]; simp [realPt]
    · obtain ⟨t,ht,e⟩ := hb.real (-(r/x))
      refine ⟨χ (1-t),h.maps (N74_3Fin.flip01 ht),?_⟩
      rw [run _ (N74_3Fin.flip01 ht),sub_sub_cancel,e]
      have hn : ((-(r/x) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast neg_ne_zero.2 (div_ne_zero hr.ne' hx)
      show dilation r (exchange (pt ((-(r/x) : ℝ) : ℂ))) = pt (x:ℂ)
      rw [N6_3.exchange_pt hn]
      show pt ((r:ℂ)*_) = _
      congr 1
      have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx
      have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      push_cast
      field_simp

/-- **The inverted reversal of the curve.** -/
theorem rep_turn {z : DirectedPair} (h : Rep A z) : Rep (invertedReverse A) (swapReversed z) := by
  obtain ⟨a,c,l,b,G,hb,l1,l2,rfl⟩ := h
  obtain ⟨r,hr,G'⟩ := G.turn
  have hb' := cd_turn hb hr
  exact ⟨ng c,ng a,tl r l,fr r b,G',hb',N77_2Fin.ng_lifts l2,N77_2Fin.ng_lifts l1,(N74_3Fin.one_turn hr G.str G.inc hb.sub hb'.sub).symm⟩

end IGBlueprint.Lib.N76_8Fin
