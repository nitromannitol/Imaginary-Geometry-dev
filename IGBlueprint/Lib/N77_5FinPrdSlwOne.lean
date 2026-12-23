import IGBlueprint.Lib.N77_5FinPrdSlwUni

/-!
# 77.5, `SecondLaw`: both tips are in one lens

`two_of`: if a component of the complement of the stubs and the second path has a chart from tip to tip, both tips lie in one lens.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinPrd.Slw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N77_1Fin
open IGBlueprint.Lib.N77_5FinFst (Fam ch Cl exists_cl Rd exists_rd outS once Nice ord_lifts Chord)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)

variable {Y X : Curve} {ι : Type} {L : ι → Lens} {i : ι} {s t : ℝ} {f : SphereMap} {G : Region}

/-- A point of the middle line which is not over the outer line is in the open gap. -/
theorem gap_mem {f g : ℝ → ℂ} (h : Core f g) {x : ℝ} (ho : ∀ r, Complex.exp (g x) ≠ Complex.exp (f r)) : g x ∈ Gap f (deck 1 ∘ f) := by
  have h1 : Complex.exp (g x) ∈ Slit f := by
    rintro (h2 | ⟨_, ⟨r, rfl⟩, h2⟩)
    · exact Complex.exp_ne_zero _ h2
    · exact ho r h2.symm
  obtain ⟨w, hw, e⟩ := (bijOn_gap h.lf (h.lo.trans h.hi)).surjOn h1
  rw [gap_pt h hw e.symm]
  exact hw

variable (hF : Fam Y L) (hX : Nice X Y)
include hF hX

/-- A connected set off the second path which touches the lens stays in the lens. -/
theorem stay (hG : IsPreconnected G) (hGY : Disjoint G Y.trace) (h : (G ∩ lensMap (L i) '' half).Nonempty) : G ⊆ lensMap (L i) '' half := by
  have hcs : IsClosed (lensMap (L i) '' closure half) :=
    ((isClosed_closure.isCompact : IsCompact (closure half : Set Sph)).image_of_continuousOn (lens_cont' hF hX i)).isClosed
  refine hG.subset_left_of_subset_union (lens_open hF hX i) hcs.isOpen_compl
    (disjoint_left.2 fun p h1 h2 => h2 (image_mono subset_closure h1)) (fun p hp => ?_) h
  by_cases h1 : p ∈ lensMap (L i) '' closure half
  · obtain ⟨z, hz, rfl⟩ := h1
    refine .inl ⟨z, ?_, rfl⟩
    by_contra hn
    exact disjoint_left.1 hGY hp (lens_rim hF hX i hz hn)
  · exact .inr h1

/-- A point of the lift off the second path is an interior point of a chord. -/
theorem in_lens {r : ℝ} (h : pt (Complex.exp ((relativeLift (heldLift Y) X).pos r)) ∉ Y.trace) :
    ∃ i, ∀ τ, Cl (L i) (relativeLift (heldLift Y) X) (ch Y (L i) X) τ →
      ∃ u, TipAt Y (L i) X (pt (Complex.exp ((relativeLift (heldLift Y) X).pos r))) u ∧ τ u = r := by
  have ho := ord_lifts hX.ord
  have hc := core_of_ordered ho
  have h1 : ∀ x, Complex.exp ((relativeLift (heldLift Y) X).pos r) ≠ Complex.exp ((heldLift Y).pos x) := by
    obtain ⟨y, κY, RY⟩ := exists_rd (N77_5FinFst.cuts_left hc) ho.1
    intro x he
    refine h ⟨κY (y.symm x), ⟨(RY.kap.mem _).1.le, (RY.kap.mem _).2.le⟩, ?_⟩
    rw [RY.run, y.apply_symm_apply, he]
  have h2 := gap_mem hc h1
  obtain ⟨i, hi⟩ := hF.all _ ⟨_, h2, rfl⟩
  have h3 : (relativeLift (heldLift Y) X).pos r ∈ points (L i).dom := hi ▸ mem_connectedComponentIn h2
  refine ⟨i, fun τ C => ?_⟩
  have hok := Lin.lift_ok hc (hF.inc i).1
  obtain ⟨u, hu, e⟩ := C.onto r h3
  have h4 : (ch Y (L i) X).run u ∈ half := by
    obtain ⟨v1, v2⟩ := C.val u hu
    obtain ⟨z, hz, e'⟩ := hok.surj h3
    have h5 : value ((ch Y (L i) X).run u) = z := by
      refine hok.inj v2 ⟨subset_closure hz, fun h => ?_⟩ ((C.lift u hu).trans (by rw [e, e']))
      rw [mem_singleton_iff] at h; rw [h] at hz; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)
    rw [← v1, h5]; exact mem_half.2 hz
  exact ⟨u, ⟨hu, h4, by rw [(C.half hok (Ioo_subset_Icc_self hu) h4).2, e]⟩, e⟩

/-- **Both tips are in one lens.** -/
theorem two_of (hs : singleEnds X s t) (hA : (retainedPair X s t).1.finish ∉ Y.trace) (hD : (outS (retainedPair X s t)).start ∉ Y.trace)
    (hf : TipChart (retainedPair X s t).1 (outS (retainedPair X s t)) Y G f) : ∃ i a b, Two Y (L i) X s t a b := by
  have hc := core_of_ordered (ord_lifts hX.ord)
  obtain ⟨⟨c, κ, R⟩, d, δ, N⟩ := rays hX
  have e1 : (retainedPair X s t).1.finish = _ := R.finish s
  have e2 : (outS (retainedPair X s t)).start = _ := out_start N
  rw [e1] at hA
  rw [e2] at hD
  obtain ⟨i, hi⟩ := in_lens hF hX hA
  obtain ⟨j, hj⟩ := in_lens hF hX hD
  obtain ⟨τ, C⟩ := exists_cl hc (hF.inc i).1
  obtain ⟨τ', C'⟩ := exists_cl hc (hF.inc j).1
  obtain ⟨a, ha, ea⟩ := hi τ C
  obtain ⟨b, hb, eb⟩ := hj τ' C'
  have hG : IsPreconnected G := by obtain ⟨x, -, rfl⟩ := hf.1; exact isPreconnected_connectedComponentIn
  have hGY : Disjoint G Y.trace := by
    obtain ⟨x, -, rfl⟩ := hf.1
    exact disjoint_left.2 fun p hp h => connectedComponentIn_subset _ _ hp (.inr h)
  have near : ∀ {k : ι} {q z : Sph}, q ∈ half → z ∈ closure half → f z = lensMap (L k) q → (G ∩ lensMap (L k) '' half).Nonempty := by
    intro k q z hq hz e
    have h4 : f ⁻¹' (lensMap (L k) '' half) ∈ 𝓝[closure half] z :=
      (hf.2.1.1.2 _ hz).tendsto (by rw [e]; exact (lens_open hF hX k).mem_nhds ⟨q, hq, rfl⟩)
    obtain ⟨O', hO', heO, hsub⟩ := mem_nhdsWithin.1 h4
    obtain ⟨y, hyO, hy⟩ := _root_.mem_closure_iff.1 hz O' hO' heO
    exact ⟨f y, hf.2.1.1.1.2.2.1.mapsTo hy, hsub ⟨hyO, subset_closure hy⟩⟩
  have s1 := near ha.2.1 pt_zero_mem (hf.2.1.2.1.trans (e1.trans ha.2.2.symm))
  have s2 := near hb.2.1 pole_mem (hf.2.1.2.2.trans (e2.trans hb.2.2.symm))
  obtain ⟨y, hy⟩ : G.Nonempty := s1.mono inter_subset_left
  obtain ⟨p, hp, ep⟩ := stay hF hX hG hGY s1 hy
  obtain ⟨p', hp', ep'⟩ := stay hF hX hG hGY s2 hy
  have hij : i = j := by
    obtain ⟨w, hw, -, w2⟩ := lens_pt hF i hp
    obtain ⟨v, hv, -, v2⟩ := lens_pt hF j hp'
    have h5 : Complex.exp w = Complex.exp v := OnePoint.coe_injective (w2.symm.trans (ep.trans (ep'.symm.trans v2)))
    have h6 := (bijOn_gap hc.lf (Lin.below hc)).injOn (Lin.dom_sub (hF.inc i).1 hw) (Lin.dom_sub (hF.inc j).1 hv) h5
    refine hF.inj (TopologicalSpace.Opens.ext ?_)
    obtain ⟨z, -, ez⟩ := (hF.inc i).1.2.1
    obtain ⟨z', -, ez'⟩ := (hF.inc j).1.2.1
    show points (L i).dom = points (L j).dom
    rw [ez] at hw ⊢
    rw [ez', ← h6] at hv
    rw [ez', connectedComponentIn_eq hw, connectedComponentIn_eq hv]
  subst hij
  have h7 : c s < -(d t) := by
    have h3 := hs.2.2
    rw [R.cap, R.outer N (t := t) fun x => once hc (tip_time hc (hF.inc i).1 C' hb.1 hb.2.1 hb.2.2).2, R.kap.mono.lt_iff_lt] at h3
    exact (OrderIso.lt_symm_apply c).1 h3
  refine ⟨i, a, b, ?_, e1 ▸ ha, e2 ▸ hb⟩
  by_contra hn
  have h8 := C.mono b hb.1 a ha.1 (not_lt.1 hn)
  rw [ea, (tip_time hc (hF.inc i).1 C hb.1 hb.2.1 hb.2.2).1] at h8
  exact absurd h7 (not_lt.2 h8)

end IGBlueprint.Lib.N77_5FinPrd.Slw
