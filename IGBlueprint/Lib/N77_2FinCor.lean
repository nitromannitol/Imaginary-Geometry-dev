import IGBlueprint.Lib.N77_2FinPas

/-!
# Node 77.2: the primitive form of the order

`Core f g`: two proper lines `f ≤ g ≤ f + 2πi` without common arcs. For lifts this is the same as `orderedLifts`
(`core_of_ordered`, `ordered_of_core`). The primitive form does not change under translation, change of time and the
half turn `z ↦ -z` with reversal of time (`Core.trans`, `Core.time`, `Core.neg`), and it fixes the sheet of the second line (`Core.sheet`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

structure Core (f g : ℝ → ℂ) : Prop where
  lf : ProperLine f
  lg : ProperLine g
  lo : Below f g
  hi : Below g (deck 1 ∘ f)
  n1 : ∀ s t : ℝ, s < t → ¬ f '' Icc s t ⊆ range g
  n2 : ∀ s t : ℝ, s < t → ¬ g '' Icc s t ⊆ range (deck 1 ∘ f)

theorem core_of_ordered {a b : Passage} {x : DirectedPair} (h : orderedLifts a b x) : Core a.pos b.pos := by
  obtain ⟨⟨ha, -⟩, ⟨hb, -⟩, H⟩ := h
  obtain ⟨fa, ia⟩ := proper_of_line ha
  obtain ⟨fb, ib⟩ := proper_of_line hb
  obtain ⟨l1, l2, n1, n2, -⟩ := H 0
  have ea : (a.translate 0).pos = a.pos := deck_zero_comp _
  have eb : (b.translate 0).pos = b.pos := deck_zero_comp _
  refine ⟨fa,fb,?_,?_,fun s t hst hs => ?_,fun s t hst hs => ?_⟩
  · have : Below (a.translate 0).pos (b.translate 0).pos := ⟨l1.1, l1.2.1⟩
    rwa [ea, eb] at this
  · have : Below (b.translate 0).pos (deck 1 ∘ a.pos) := ⟨l2.1, l2.2.1⟩
    rwa [eb] at this
  · exact n1 (shared_of_sub (by rw [ea]; exact fa) (by rw [eb]; exact fb) ia ib hst (by rw [ea, eb]; exact hs))
  · exact n2 (shared_of_sub (by rw [eb]; exact fb) (proper_deck fa 1) ib ia hst (by rw [eb]; exact hs))

variable {f g : ℝ → ℂ}

/-- Translation of two ordered lines. -/
theorem below_trans (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) (n : ℤ) : Below (deck n ∘ f) (deck n ∘ g) := by
  have key (z : ℂ) : deck n (deck (-n) z) = z := by simp only [deck]; push_cast; ring
  have a (z : ℂ) := side_deck hf 0 n (deck (-n) z)
  have b (z : ℂ) := side_deck hg 0 n (deck (-n) z)
  simp only [key,zero_add,deck_zero_comp] at a b
  exact ⟨fun z hz => (b z).2.2 (h.1 ((a z).2.1 hz)),fun z hz => (a z).1.2 (h.2 ((b z).1.1 hz))⟩

theorem sub_trans {S : Set ℝ} (n : ℤ) : (deck n ∘ f) '' S ⊆ range (deck n ∘ g) ↔ f '' S ⊆ range g := by
  have hi : Injective (deck n) := fun x y h => add_right_cancel h
  rw [image_comp,range_comp,image_subset_image_iff hi]

theorem Core.trans (h : Core f g) (n : ℤ) : Core (deck n ∘ f) (deck n ∘ g) := by
  have e : deck 1 ∘ deck n ∘ f = deck n ∘ deck 1 ∘ f := by rw [deck_comp,deck_comp,add_comm]
  refine ⟨proper_deck h.lf n,proper_deck h.lg n,below_trans h.lf h.lg h.lo n,?_,fun s t hst => ?_,fun s t hst => ?_⟩
  · rw [e]; exact below_trans h.lg (proper_deck h.lf 1) h.hi n
  · rw [sub_trans]; exact h.n1 s t hst
  · rw [e,sub_trans]; exact h.n2 s t hst

/-! ### Change of time -/

theorem proper_time (h : ProperLine f) (o : ℝ ≃o ℝ) : ProperLine (f ∘ o) :=
  ⟨h.cont.comp o.continuous,h.inj.comp o.injective,h.lo.comp o.tendsto_atBot,h.hi.comp o.tendsto_atTop⟩

theorem range_time (f : ℝ → ℂ) (o : ℝ ≃o ℝ) : range (f ∘ o) = range f := o.surjective.range_comp f

theorem up_congr (h : range f = range g) : upSet f = upSet g := by unfold upSet; rw [h]

theorem down_congr (h : range f = range g) : downSet f = downSet g := by unfold downSet; rw [h]

theorem below_congr {f' g' : ℝ → ℂ} (hf : range f = range f') (hg : range g = range g') (h : Below f g) : Below f' g' := by
  unfold Below at h ⊢
  rwa [up_congr hf,up_congr hg,down_congr hf,down_congr hg] at h

theorem arc_time (o : ℝ ≃o ℝ) (s t : ℝ) : (f ∘ o) '' Icc s t = f '' Icc (o s) (o t) := by
  rw [image_comp,o.image_Icc]

theorem Core.time (h : Core f g) (o o' : ℝ ≃o ℝ) : Core (f ∘ o) (g ∘ o') := by
  have e : range (deck 1 ∘ f) = range (deck 1 ∘ f ∘ o) := by
    rw [←Function.comp_assoc,range_time]
  refine ⟨proper_time h.lf o,proper_time h.lg o',below_congr (range_time f o).symm (range_time g o').symm h.lo,
    below_congr (range_time g o').symm e h.hi,fun s t hst => ?_,fun s t hst => ?_⟩
  · rw [arc_time,range_time]; exact h.n1 _ _ (o.strictMono hst)
  · rw [arc_time,←e]; exact h.n2 _ _ (o'.strictMono hst)

/-! ### The sheet of the second line -/

theorem range_sub (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) (h' : Below g f) : range f ⊆ range g := by
  rintro _ ⟨t,rfl⟩
  exact mem_range_of_notMem hg (h.down hf t) (h'.up hf t)

theorem Core.sheet (h : Core f g) {n : ℤ} (h' : Core f (deck n ∘ g)) : n = 0 := by
  have hb := h.lo.trans h.hi
  by_contra hn
  rcases lt_or_gt_of_ne hn with hn | hn
  · have h1 := below_trans h.lg (proper_deck h.lf 1) h.hi n
    rw [deck_comp] at h1
    have h2 := h1.trans (below_deck h.lf hb (by omega : n+1 ≤ 0))
    rw [deck_zero_comp] at h2
    exact h'.n1 0 1 zero_lt_one ((image_subset_range _ _).trans (range_sub h.lf h'.lg h'.lo h2))
  · have h1 := (below_deck h.lf hb (by omega : 1 ≤ n)).trans (below_trans h.lf h.lg h.lo n)
    exact h'.n2 0 1 zero_lt_one ((image_subset_range _ _).trans (range_sub h'.lg (proper_deck h.lf 1) h'.hi h1))

/-! ### The half turn -/

/-- The half turn of a line, run backwards. -/
def ngl (f : ℝ → ℂ) (t : ℝ) : ℂ := -f (-t)

theorem ngl_ngl (f : ℝ → ℂ) : ngl (ngl f) = f := by funext t; simp [ngl]

theorem proper_ngl (h : ProperLine f) : ProperLine (ngl f) := by
  refine ⟨(h.cont.comp continuous_neg).neg,fun s t hst => neg_injective (h.inj (neg_injective hst)),?_,?_⟩
  · have := tendsto_neg_atTop_atBot.comp (h.hi.comp tendsto_neg_atBot_atTop)
    exact this
  · have := tendsto_neg_atBot_atTop.comp (h.lo.comp tendsto_neg_atTop_atBot)
    exact this

theorem range_ngl (f : ℝ → ℂ) : range (ngl f) = (Homeomorph.neg ℂ) '' range f := by
  ext z; constructor
  · rintro ⟨t,rfl⟩; exact ⟨_,⟨-t,rfl⟩,rfl⟩
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩; exact ⟨-t,by simp [ngl]⟩

theorem comp_ngl (f : ℝ → ℂ) (z w : ℂ) : z ∈ connectedComponentIn (range (ngl f))ᶜ w ↔ -z ∈ connectedComponentIn (range f)ᶜ (-w) := by
  have h := fun (w : ℂ) (hw : w ∈ (range f)ᶜ) => (Homeomorph.neg ℂ).image_connectedComponentIn hw
  have e : (range (ngl f))ᶜ = (Homeomorph.neg ℂ) '' (range f)ᶜ := by
    rw [range_ngl,image_compl_eq (Homeomorph.neg ℂ).bijective]
  by_cases hw : -w ∈ (range f)ᶜ
  · have h1 := h _ hw
    rw [←e] at h1
    have h2 : (Homeomorph.neg ℂ) (-w) = w := neg_neg w
    rw [h2] at h1
    rw [←h1]
    constructor
    · rintro ⟨u,hu,rfl⟩; change - -u ∈ _; rwa [neg_neg]
    · exact fun hz => ⟨_,hz,neg_neg z⟩
  · have hw' : w ∉ (range (ngl f))ᶜ := by
      rw [e]; rintro ⟨u,hu,rfl⟩; exact hw (by change - -u ∈ _; rwa [neg_neg])
    rw [connectedComponentIn_eq_empty hw,connectedComponentIn_eq_empty hw']
    simp

theorem up_ngl (f : ℝ → ℂ) (z : ℂ) : z ∈ upSet (ngl f) ↔ -z ∈ downSet f := by
  unfold upSet downSet
  simp only [mem_ofPred_eq,comp_ngl]
  constructor
  · intro h
    filter_upwards [tendsto_neg_atBot_atTop.eventually h] with y hy
    simpa using hy
  · intro h
    filter_upwards [tendsto_neg_atTop_atBot.eventually h] with y hy
    simpa using hy

theorem down_ngl (f : ℝ → ℂ) (z : ℂ) : z ∈ downSet (ngl f) ↔ -z ∈ upSet f := by
  have h := up_ngl (ngl f) (-z)
  rw [ngl_ngl,neg_neg] at h
  exact h.symm

theorem below_ngl (h : Below f g) : Below (ngl g) (ngl f) :=
  ⟨fun z hz => (down_ngl f z).2 (h.2 ((down_ngl g z).1 hz)),fun z hz => (up_ngl g z).2 (h.1 ((up_ngl f z).1 hz))⟩

theorem ngl_deck (n : ℤ) (f : ℝ → ℂ) : ngl (deck n ∘ f) = deck (-n) ∘ ngl f := by
  funext t; simp only [ngl,comp_apply,deck]; push_cast; ring

theorem sub_ngl {s t : ℝ} : (ngl f) '' Icc s t ⊆ range (ngl g) ↔ f '' Icc (-t) (-s) ⊆ range g := by
  constructor
  · rintro h _ ⟨u,hu,rfl⟩
    obtain ⟨v,hv⟩ := h (mem_image_of_mem _ (show -u ∈ Icc s t from ⟨by linarith [hu.2],by linarith [hu.1]⟩))
    exact ⟨-v,neg_injective (hv.trans (by simp [ngl]))⟩
  · rintro h _ ⟨u,hu,rfl⟩
    obtain ⟨v,hv⟩ := h (mem_image_of_mem _ (show -u ∈ Icc (-t) (-s) from ⟨by linarith [hu.2],by linarith [hu.1]⟩))
    exact ⟨-v,by simp only [ngl,neg_neg]; rw [hv]⟩

/-- **The half turn of an ordered pair**, with the second line one sheet higher. -/
theorem Core.neg (h : Core f g) : Core (ngl f) (deck 1 ∘ ngl g) := by
  have pf := proper_ngl h.lf
  have pg := proper_ngl h.lg
  have h1 := below_ngl h.lo
  have h2 := below_ngl h.hi
  rw [ngl_deck] at h2
  have h3 := below_trans (proper_deck pf (-1)) pg h2 1
  rw [deck_comp,show (1 : ℤ) + -1 = 0 from rfl,deck_zero_comp] at h3
  refine ⟨pf,proper_deck pg 1,h3,below_trans pg pf h1 1,fun s t hst hs => ?_,fun s t hst hs => ?_⟩
  · have e : deck 1 ∘ ngl g = ngl (deck (-1) ∘ g) := by rw [ngl_deck,neg_neg]
    rw [e,sub_ngl] at hs
    have h4 : (deck 1 ∘ f) '' Icc (-t) (-s) ⊆ range g := by
      have := (sub_trans (f := f) (g := deck (-1) ∘ g) (S := Icc (-t) (-s)) 1).2 hs
      rwa [deck_comp,show (1 : ℤ) + -1 = 0 from rfl,deck_zero_comp] at this
    obtain ⟨s',t',h5,h6⟩ := sub_symm h.lg (proper_deck h.lf 1) (neg_lt_neg hst) h4
    exact h.n2 _ _ h5 h6
  · rw [sub_trans,sub_ngl] at hs
    obtain ⟨s',t',h5,h6⟩ := sub_symm h.lf h.lg (neg_lt_neg hst) hs
    exact h.n1 _ _ h5 h6

/-! ### Back to the lifts -/

theorem sides_closure (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) :
    range f ⊆ closure (downSet g) ∧ range g ⊆ closure (upSet f) := by
  constructor
  · rintro _ ⟨t,rfl⟩; exact (mem_closure_downSet hg).2 (h.down hf t)
  · rintro _ ⟨t,rfl⟩; exact (mem_closure_upSet hf).2 (h.up hg t)

theorem not_shared {a b : Passage} (ha : Continuous a.pos) (hb : Continuous b.pos)
    (h : ∀ s t : ℝ, s < t → ¬ a.pos '' Icc s t ⊆ range b.pos) : ¬ a.sharedAny b := by
  rintro ⟨s,-,u,-,t,-,v,-,hsu,-,he⟩
  have tr (c : Passage) (hc : Continuous c.pos) (s u : ℝ) : (c.piece s u).trace = pt '' ((fun x => c.pos (s+(u-s)*x)) '' unitInterval) := by
    have h1 : Continuous fun x : ℝ => pt (c.pos (s+(u-s)*x)) :=
      OnePoint.continuous_coe.comp (hc.comp (continuous_const.add (continuous_const.mul continuous_id)))
    unfold Passage.piece
    rw [N5_2.trace_ofFun h1.continuousOn,image_image]
  have h1 := tr a ha s u
  rw [he,tr b hb t v] at h1
  have h2 := (image_injective.2 (fun x y e => OnePoint.coe_injective e : Injective pt)) h1
  refine h s u hsu ?_
  rintro _ ⟨x,hx,rfl⟩
  have hx' : a.pos x ∈ (fun x => a.pos (s+(u-s)*x)) '' unitInterval := by
    refine ⟨(x-s)/(u-s),⟨div_nonneg (by linarith [hx.1]) (by linarith),(div_le_one (by linarith)).2 (by linarith [hx.2])⟩,?_⟩
    dsimp only
    rw [mul_div_cancel₀ _ (sub_pos.2 hsu).ne',add_sub_cancel]
  rw [←h2] at hx'
  obtain ⟨y,-,hy⟩ := hx'
  exact ⟨_,hy⟩

theorem noShare_of (h : ∀ s t : ℝ, s < t → ¬ f '' Icc s t ⊆ range g) : NoShare f g := fun x y _ _ hxy _ he =>
  h x y hxy (he ▸ image_subset_range _ _)

/-- **The primitive form gives the ordered lifts.** -/
theorem ordered_of_core {a b : Passage} {A B : Curve} (ha : a.lifts A) (hb : b.lifts B) (h : Core a.pos b.pos) :
    orderedLifts a b (A,B) := by
  refine ⟨ha,hb,fun i => ?_⟩
  have hi := h.trans i
  have e : (a.translate (i+1)).pos = deck 1 ∘ (a.translate i).pos := by
    show deck (i+1) ∘ a.pos = deck 1 ∘ deck i ∘ a.pos
    rw [deck_comp,add_comm]
  have pc := proper_deck hi.lf 1
  have hH : Below (b.translate i).pos (a.translate (i+1)).pos := by rw [e]; exact hi.hi
  have pc' : ProperLine (a.translate (i+1)).pos := by rw [e]; exact pc
  have n2' : ∀ s t : ℝ, s < t → ¬ (b.translate i).pos '' Icc s t ⊆ range (a.translate (i+1)).pos := by rw [e]; exact hi.n2
  obtain ⟨c1,c2⟩ := sides_closure hi.lf hi.lg hi.lo
  obtain ⟨c3,c4⟩ := sides_closure hi.lg pc' hH
  refine ⟨⟨hi.lo.1,hi.lo.2,c1,c2⟩,⟨hH.1,hH.2,c3,c4⟩,not_shared hi.lf.cont hi.lg.cont hi.n1,not_shared hi.lg.cont pc'.cont n2',?_⟩
  exact logPartition_of hi.lf hi.lg e hi.lo hH (noShare_of hi.n1) fun x y x' y' hxy hxy' he =>
    n2' x' y' hxy' (he ▸ image_subset_range _ _)

end IGBlueprint.Lib.N77_2Fin
