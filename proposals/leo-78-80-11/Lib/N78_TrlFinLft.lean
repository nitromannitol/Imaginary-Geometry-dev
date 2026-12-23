import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N30_1RawClock
import IGBlueprint.Lib.N29_5FinPart
import IGBlueprint.Lib.N29_1Capacity
import IGBlueprint.Lib.N74_1Ray
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N29_8NameDefs

/-! Node 78.1. Taken over from `proposals/open-pieces/78.1/TrialProofs.lean.txt` of the other group, l. 6077 to 7046, with text and names unchanged,
over the common words `N78_1FinWrd`. Lifts, their order and lens charts. -/

section
/-! Copies of library lemmas on lifts, their order and lens charts, restated over the definitions of
`BlockQ2` (the library modules that hold them cannot be imported next to it). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.SeedM
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
  IGBlueprint.Lib.N74_1Ray

local notation "I" => unitInterval
/-- An injective continuous time correspondence on `[0,1]` is an increasing change of time after rescaling. -/
theorem exists_clock {R : ℝ → ℝ} (hc : ContinuousOn R unitInterval) (hi : InjOn R unitInterval) :
    ∃ e : unitInterval ≃o unitInterval, ∀ u : unitInterval, R u = R 0 + (R 1 - R 0) * (e u : ℝ) := by
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hne : R 1 - R 0 ≠ 0 := sub_ne_zero.2 (fun h => one_ne_zero (hi h1 h0 h))
  let f := fun u : ℝ => (R u - R 0) / (R 1 - R 0)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := div_self hne
  have hfc : ContinuousOn f unitInterval := (hc.sub continuousOn_const).div_const _
  have hfi : InjOn f unitInterval := by
    intro a ha b hb he
    apply hi ha hb
    have hh : R a - R 0 = R b - R 0 := (div_left_inj' hne).1 he
    linarith
  have hfm : StrictMonoOn f unitInterval := by
    apply ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one _ hfc hfi
    rw [hf0, hf1]
    exact zero_le_one
  let g (u : unitInterval) : unitInterval := ⟨f u, by
    refine ⟨?_, ?_⟩
    · rw [← hf0]; exact hfm.monotoneOn h0 u.2 u.2.1
    · rw [← hf1]; exact hfm.monotoneOn u.2 h1 u.2.2⟩
  have hgm : StrictMono g := fun u v huv => hfm u.2 v.2 huv
  have hgs : Surjective g := by
    intro u
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hfc
      (show (u : ℝ) ∈ Icc (f 0) (f 1) by rw [hf0, hf1]; exact u.2)
    exact ⟨⟨t, ht⟩, Subtype.ext he⟩
  refine ⟨hgm.orderIsoOfSurjective g hgs, fun u => ?_⟩
  change R u = R 0 + (R 1 - R 0) * f u
  dsimp only [f]
  field_simp
  ring

/-- An arc of one line inside the other line is a common piece. -/
theorem shared_of_sub {a b : Passage} (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hIa : a.I = univ)
    (hIb : b.I = univ) {s t : ℝ} (hst : s < t) (hsub : a.pos '' Icc s t ⊆ range b.pos) : a.sharedAny b := by
  let ATime := fun u : ℝ => s + (t-s)*u
  have hAc : Continuous ATime := continuous_const.add (continuous_const.mul continuous_id)
  have hAi : Injective ATime := fun u v he => mul_left_cancel₀ (sub_ne_zero.2 hst.ne') (add_left_cancel he)
  have hMap : MapsTo ATime unitInterval (Icc s t) := by
    intro u hu
    have h1 : 0 ≤ (t-s)*u := mul_nonneg (sub_nonneg.2 hst.le) hu.1
    have h2 : (t-s)*u ≤ t-s := mul_le_of_le_one_right (sub_nonneg.2 hst.le) hu.2
    change s ≤ s+(t-s)*u ∧ s+(t-s)*u ≤ t
    exact ⟨by linarith, by linarith⟩
  let R := invFun b.pos ∘ a.pos ∘ ATime
  have hR (u : ℝ) (hu : u ∈ unitInterval) : b.pos (R u) = a.pos (ATime u) :=
    invFun_eq (hsub (mem_image_of_mem _ (hMap hu)))
  have hRc : ContinuousOn R unitInterval :=
    (continuousOn_time hb).comp (ha.cont.comp hAc).continuousOn fun u hu => hsub (mem_image_of_mem _ (hMap hu))
  have hRi : InjOn R unitInterval := by
    intro u hu v hv he
    exact hAi (ha.inj (by rw [← hR u hu, ← hR v hv, he]))
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨e, he⟩ := exists_clock hRc hRi
  have hpt : Continuous pt := OnePoint.continuous_coe
  let A : RawCurve := ⟨fun u => pt (a.pos (ATime u)), hpt.comp (ha.cont.comp (hAc.comp continuous_subtype_val))⟩
  let B : RawCurve := ⟨fun u => pt (b.pos (R 0 + (R 1 - R 0) * u)),
    hpt.comp (hb.cont.comp (continuous_const.add (continuous_const.mul continuous_subtype_val)))⟩
  have hcost : matchCost A B = 0 := N1_2.matchCost_eq_zero_of e fun u => by
    change pt (a.pos (ATime u)) = pt (b.pos (R 0 + (R 1 - R 0) * (e u : ℝ)))
    rw [← he u, hR u u.2]
  refine ⟨s, by rw [hIa]; trivial, t, by rw [hIa]; trivial, R 0, by rw [hIb]; trivial, R 1, by rw [hIb]; trivial, hst,
    fun h => zero_ne_one (hRi h0 h1 h), ?_⟩
  have haeq : a.piece s t = Curve.ofRaw A := N17_2Chart.ofFun_eq fun u => rfl
  have hbeq : b.piece (R 0) (R 1) = Curve.ofRaw B := N17_2Chart.ofFun_eq fun u => rfl
  rw [haeq, hbeq]
  exact Quot.sound hcost

theorem proper_of_line {a : Passage} (h : a.line) : ProperLine a.pos ∧ a.I = univ :=
  ⟨⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, h.1⟩

theorem deck_comp (m n : ℤ) (f : ℝ → ℂ) : deck m ∘ deck n ∘ f = deck (m + n) ∘ f := by
  funext t; exact deck_add _ _ _

theorem proper_deck {f : ℝ → ℂ} (hf : N29_1.ProperLine f) (i : ℤ) :
    N29_1.ProperLine (deck i ∘ f) := by
  have hre : Complex.re ∘ (deck i ∘ f) = Complex.re ∘ f := by
    funext t
    simp [deck, Complex.mul_re, Complex.mul_im]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Continuous.comp (g := deck i) (by unfold deck; fun_prop) hf.cont
  · intro x y h
    exact hf.inj (add_right_cancel (b := (fullTurn * i * Complex.I : ℂ)) h)
  · rw [hre]; exact hf.lo
  · rw [hre]; exact hf.hi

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

theorem sig_onto {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ∃ t, sig t = x := by
  refine ⟨Real.log (x/(1-x)),?_⟩
  have h1 : 0 < 1-x := sub_pos.2 hx.2
  unfold sig
  rw [Real.exp_log (div_pos hx.1 h1)]
  field_simp
  ring

/-- A strictly increasing function of the points between the ends, extended to the ends. -/
theorem exists_iso {g : ℝ → ℝ} (hg : StrictMono g) (hm : ∀ t, g t ∈ Ioo (0 : ℝ) 1) (hs : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ t, g t = x) :
    ∃ E : I ≃o I, E 0 = 0 ∧ E 1 = 1 ∧ ∀ t, (E ⟨sig t,sig_mem t⟩ : ℝ) = g t := by
  classical
  have hmid (u : I) (h0 : u ≠ 0) (h1 : u ≠ 1) : ∃ t, sig t = u := sig_onto
    ⟨lt_of_le_of_ne u.2.1 fun h => h0 (Subtype.ext h.symm),lt_of_le_of_ne u.2.2 fun h => h1 (Subtype.ext h)⟩
  have h01 : (1 : I) ≠ 0 := one_ne_zero
  let F : I → I := fun u => if u = 0 then 0 else if u = 1 then 1 else
    ⟨g (Real.log ((u : ℝ)/(1-u))),(hm _).1.le,(hm _).2.le⟩
  have F0 : F 0 = 0 := by simp [F]
  have F1 : F 1 = 1 := by simp [F]
  have Fs (t : ℝ) : F ⟨sig t,sig_mem t⟩ = ⟨g t,(hm t).1.le,(hm t).2.le⟩ := by
    have a0 : (⟨sig t,sig_mem t⟩ : I) ≠ 0 := fun h => (sig_pos t).ne' (congrArg Subtype.val h)
    have a1 : (⟨sig t,sig_mem t⟩ : I) ≠ 1 := fun h => (sig_lt_one t).ne (congrArg Subtype.val h)
    simp only [F,a0,a1,ite_false,log_sig]
  have hF : StrictMono F := by
    intro u v huv
    have hv0 : v ≠ 0 := fun h => by rw [h] at huv; exact not_lt_of_ge u.2.1 huv
    have hu1 : u ≠ 1 := fun h => by rw [h] at huv; exact not_lt_of_ge v.2.2 huv
    by_cases hu : u = 0
    · rw [hu,F0]
      by_cases hv : v = 1
      · rw [hv,F1]; exact zero_lt_one
      · obtain ⟨t,ht⟩ := hmid v hv0 hv
        rw [show v = ⟨sig t,sig_mem t⟩ from Subtype.ext ht.symm,Fs]; exact (hm t).1
    · obtain ⟨s,hs'⟩ := hmid u hu hu1
      rw [show u = ⟨sig s,sig_mem s⟩ from Subtype.ext hs'.symm,Fs]
      by_cases hv : v = 1
      · rw [hv,F1]; exact (hm s).2
      · obtain ⟨t,ht⟩ := hmid v hv0 hv
        rw [show v = ⟨sig t,sig_mem t⟩ from Subtype.ext ht.symm,Fs]
        refine hg (sig_strictMono.lt_iff_lt.1 ?_)
        rw [hs',ht]; exact huv
  have hFs : Function.Surjective F := by
    intro v
    by_cases hv0 : v = 0
    · exact ⟨0,hv0 ▸ F0⟩
    by_cases hv1 : v = 1
    · exact ⟨1,hv1 ▸ F1⟩
    obtain ⟨t,ht⟩ := hs v ⟨lt_of_le_of_ne v.2.1 fun h => hv0 (Subtype.ext h.symm),lt_of_le_of_ne v.2.2 fun h => hv1 (Subtype.ext h)⟩
    exact ⟨⟨sig t,sig_mem t⟩,by rw [Fs]; exact Subtype.ext ht⟩
  exact ⟨hF.orderIsoOfSurjective F hFs,F0,F1,fun t => congrArg Subtype.val (Fs t)⟩

theorem arc_cont {f : ℝ → ℂ} (hf : ProperLine f) : ContinuousOn (fun t => pt (lineArc f t)) I :=
  OnePoint.continuous_coe.comp_continuousOn (lineArc_continuousOn hf)

theorem exp_pk (w : ℂ) : expPacked (pt (pk w)) = pt (Complex.exp w) := by
  rw [← N29_5Fin.packed_eq]; exact N34_3.expPacked_packed_gap w

/-- `expPacked` is continuous along a packed line with its ends. -/
theorem exp_arc_cont {f : ℝ → ℂ} (hf : ProperLine f) : ContinuousOn (fun t => expPacked (pt (lineArc f t))) I := by
  refine (N34_3.continuousOn_expPacked_gap univ).comp
    (OnePoint.continuous_coe.comp_continuousOn (lineArc_continuousOn hf)) fun t ht => ?_
  rcases Icc_cases ht with rfl | rfl | h
  · rw [lineArc_zero]; exact Or.inl (Or.inl rfl)
  · rw [lineArc_one]; exact Or.inl (Or.inr rfl)
  · refine Or.inr ⟨f (N29_5Fin.lt t),mem_univ _,?_⟩
    rw [lineArc_mid h]; exact N29_5Fin.packed_eq _

theorem packed_fun (a : Passage) : a.packedLine = Curve.ofFun fun t => pt (lineArc a.pos t) :=
  N1_2.ofFun_congr fun u _ => by
    unfold lineArc
    split_ifs <;> rfl

theorem exp_fun {a : Passage} (ha : ProperLine a.pos) :
    a.packedLine.map expPacked = Curve.ofFun fun t => expPacked (pt (lineArc a.pos t)) := by
  rw [packed_fun,N62_7Fin.map_ofFun (arc_cont ha) (exp_arc_cont ha)]

/-- The clock of a curve along a lift. -/
theorem exp_arc {f : ℝ → ℂ} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    expPacked (pt (lineArc f u)) = pt (Complex.exp (f (N29_5Fin.lt u))) := by rw [lineArc_mid hu, exp_pk]

theorem line_clock {a : Passage} (ha : ProperLine a.pos) : ∃ E : I ≃ₜ I, StrictMono E ∧ StrictMono E.symm ∧ E 0 = 0 ∧ E 1 = 1 ∧
    ∀ t, (a.packedLine.map expPacked).run (E t) = expPacked (pt (lineArc a.pos t)) := by
  let p : RawCurve := ⟨fun u => expPacked (pt (lineArc a.pos u)),(exp_arc_cont ha).domRestrict⟩
  have e : a.packedLine.map expPacked = Curve.ofRaw p := by
    rw [exp_fun ha,N1_2.ofFun_eq_ofRaw (q := p) fun _ => rfl]
  rw [e]
  refine N30_1RawClock.exists_raw_clock fun x y hxy => ?_
  by_contra! hn
  have hxy' : (x : ℝ) < y := hxy
  obtain ⟨x',h1,h2⟩ := exists_between hxy'
  obtain ⟨y',h3,h4⟩ := exists_between h2
  have mx : x' ∈ Ioo (0 : ℝ) 1 := ⟨x.2.1.trans_lt h1,h2.trans_le y.2.2⟩
  have my : y' ∈ Ioo (0 : ℝ) 1 := ⟨mx.1.trans h3,h4.trans_le y.2.2⟩
  have hl : N29_5Fin.lt x' < N29_5Fin.lt y' := lt_strictMono mx my h3
  have key (s : ℝ) (hs : s ∈ Icc (N29_5Fin.lt x') (N29_5Fin.lt y')) : Complex.exp (a.pos s) = Complex.exp (a.pos (N29_5Fin.lt x')) := by
    have h5 (u : ℝ) (hu : u ∈ Icc x' y') : pt (Complex.exp (a.pos (N29_5Fin.lt u))) = p x := by
      have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨mx.1.trans_le hu.1,hu.2.trans_lt my.2⟩
      rw [←exp_arc hu']
      exact hn ⟨u,Ioo_subset_Icc_self hu'⟩ ⟨(h1.trans_le hu.1).le,(hu.2.trans_lt h4).le⟩
    rw [←lt_image_Icc mx my h3.le] at hs
    obtain ⟨u,hu,rfl⟩ := hs
    exact OnePoint.coe_injective ((h5 u hu).trans (h5 x' ⟨le_rfl,h3.le⟩).symm)
  have hc := const_of_exp_one (S := Icc (N29_5Fin.lt x') (N29_5Fin.lt y')) (d := fun s => a.pos s - a.pos (N29_5Fin.lt x'))
    isPreconnected_Icc (ha.cont.sub continuous_const).continuousOn
    (fun s hs => by rw [Complex.exp_sub,key s hs,div_self (Complex.exp_ne_zero _)]) ⟨le_rfl,hl.le⟩ ⟨hl.le,le_rfl⟩
  exact hl.ne (ha.inj (sub_left_injective hc))

/-- **Two lifts of one curve** differ by a sheet and a change of time. -/
theorem lift_unique {a b : Passage} {A : Curve} (ha : a.lifts A) (hb : b.lifts A) :
    ∃ (n : ℤ) (o : ℝ ≃o ℝ), b.pos = deck n ∘ a.pos ∘ o := by
  have pa := (proper_of_line ha.1).1
  have pb := (proper_of_line hb.1).1
  obtain ⟨E,h1,h2,h3,h4,h5⟩ := line_clock pa
  obtain ⟨F,g1,g2,g3,g4,g5⟩ := line_clock pb
  rw [ha.2] at h5
  rw [hb.2] at g5
  let G : I ≃o I := (StrictMono.orderIsoOfSurjective (fun u => E.symm (F u)) (h2.comp g1) (E.symm.surjective.comp F.surjective))
  have hG (u : I) : G u = E.symm (F u) := rfl
  have G0 : G 0 = 0 := by rw [hG,g3]; exact E.toEquiv.symm_apply_eq.2 h3.symm
  have G1 : G 1 = 1 := by rw [hG,g4]; exact E.toEquiv.symm_apply_eq.2 h4.symm
  have key (u : I) : expPacked (pt (lineArc b.pos u)) = expPacked (pt (lineArc a.pos (G u))) := by
    rw [←g5,←h5,hG,E.apply_symm_apply]
  have mid (t : ℝ) : (G ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · have := G.strictMono (show (0 : I) < ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ from N74_1Ray.sig_pos t)
      rwa [G0] at this
    · have := G.strictMono (show (⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ : I) < 1 from N74_1Ray.sig_lt_one t)
      rwa [G1] at this
  let o' : ℝ → ℝ := fun t => N29_5Fin.lt (G ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩)
  have hm : StrictMono o' := fun s t hst => lt_strictMono (mid s) (mid t) (G.strictMono (N74_1Ray.sig_strictMono hst))
  have hs : Surjective o' := fun y => by
    obtain ⟨u,hu,rfl⟩ := N29_5Fin.exists_lt y
    let v : I := G.symm ⟨u,Ioo_subset_Icc_self hu⟩
    have hv : G v = ⟨u,Ioo_subset_Icc_self hu⟩ := G.apply_symm_apply _
    have hv' : (v : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · refine lt_of_le_of_ne v.2.1 fun h => ?_
        have : v = 0 := Subtype.ext h.symm
        rw [this,G0] at hv
        exact hu.1.ne (congrArg Subtype.val hv)
      · refine lt_of_le_of_ne v.2.2 fun h => ?_
        have : v = 1 := Subtype.ext h
        rw [this,G1] at hv
        exact hu.2.ne' (congrArg Subtype.val hv)
    obtain ⟨t,ht⟩ := sig_onto hv'
    refine ⟨t,?_⟩
    have : (⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ : I) = v := Subtype.ext ht
    simp only [o',this,hv]
  let o : ℝ ≃o ℝ := hm.orderIsoOfSurjective o' hs
  have hexp (t : ℝ) : Complex.exp (b.pos t) = Complex.exp (a.pos (o t)) := by
    have h6 := key ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩
    rw [exp_arc ⟨N74_1Ray.sig_pos _,N74_1Ray.sig_lt_one _⟩,exp_arc (mid t),
      show N29_5Fin.lt (N74_1Ray.sig t) = t from N74_1Ray.log_sig t] at h6
    exact OnePoint.coe_injective h6
  obtain ⟨n,hn⟩ := exp_eq_deck (hexp 0)
  refine ⟨n,o,funext fun t => ?_⟩
  have hc := const_of_exp_one (S := univ) (d := fun s => b.pos s - a.pos (o s)) isPreconnected_univ
    (pb.cont.sub (pa.cont.comp o.continuous)).continuousOn
    (fun s _ => by rw [Complex.exp_sub,hexp,div_self (Complex.exp_ne_zero _)]) (mem_univ t) (mem_univ 0)
  rw [hn,sub_eq_iff_eq_add] at hc
  rw [hc]
  simp only [comp_apply,deck]; ring

/-- The packed line does not see a change of time. -/
theorem packed_time {a b : Passage} (ha : ProperLine a.pos) (o : ℝ ≃o ℝ) (h : b.pos = a.pos ∘ o) : b.packedLine = a.packedLine := by
  obtain ⟨E,E0,E1,Es⟩ := exists_iso (g := fun t => N74_1Ray.sig (o t)) (fun s t hst => N74_1Ray.sig_strictMono (o.strictMono hst))
    (fun t => ⟨N74_1Ray.sig_pos _,N74_1Ray.sig_lt_one _⟩) fun x hx => by
      obtain ⟨t,rfl⟩ := sig_onto hx
      exact ⟨o.symm t,by simp⟩
  have hb : ProperLine b.pos := h ▸ proper_time ha o
  let p : RawCurve := ⟨fun u => pt (lineArc a.pos u),(arc_cont ha).domRestrict⟩
  let q : RawCurve := ⟨fun u => pt (lineArc b.pos u),(arc_cont hb).domRestrict⟩
  rw [packed_fun a,packed_fun b,N1_2.ofFun_eq_ofRaw (q := q) fun _ => rfl,N1_2.ofFun_eq_ofRaw (q := p) fun _ => rfl]
  refine Quot.sound (N1_2.matchCost_eq_zero_of E fun u => ?_)
  show pt (lineArc b.pos u) = pt (lineArc a.pos (E u))
  rcases Icc_cases u.2 with h0 | h0 | h0
  · have : u = 0 := Subtype.ext h0
    rw [this,E0]; exact congrArg pt (lineArc_zero.trans lineArc_zero.symm)
  · have : u = 1 := Subtype.ext h0
    rw [this,E1]; exact congrArg pt (lineArc_one.trans lineArc_one.symm)
  · obtain ⟨t,ht⟩ := sig_onto h0
    obtain rfl : u = ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ := Subtype.ext ht.symm
    rw [Es]
    have hl (s : ℝ) : N29_5Fin.lt (N74_1Ray.sig s) = s := N74_1Ray.log_sig s
    rw [lineArc_mid h0,lineArc_mid ⟨N74_1Ray.sig_pos _,N74_1Ray.sig_lt_one _⟩,hl,hl,h]
    rfl

end IGBlueprint.SeedM

namespace IGBlueprint.SeedM
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N29_8

lemma chart_image_half {l : Lens} (hl : l.valid) : l.chart '' half = l.room := by
  obtain ⟨hunif, hmaps, -, -, -⟩ := hl
  apply Subset.antisymm hmaps.image_subset
  rintro q ⟨w, hw, rfl⟩
  obtain ⟨z, hz, h⟩ := hunif.2.2.1.surjOn (show pt w ∈ onSphere l.dom from mem_image_of_mem _ hw)
  refine ⟨z, hz, ?_⟩
  obtain ⟨w', hw', h'⟩ := hmaps hz
  have h2 : unpack (l.chart z) = w := OnePoint.coe_injective h
  rw [← h', unpack_packed] at h2
  rw [← h', h2]

lemma pt_zero_closure_half : pt 0 ∈ closure half := by
  simpa [realPt] using N9_8.realPt_mem_closure_half 0

lemma pole_closure_half : pole ∈ closure half := by
  have h1 : Tendsto (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have : (fun n : ℕ => ‖(((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I‖) = fun n : ℕ => (n : ℝ) + 1 := by
      funext n
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [this]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ => pt ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I)) atTop (𝓝 pole) := by
    refine OnePoint.tendsto_coe_infty.comp ?_
    rwa [coclosedCompact_eq_cocompact]
  refine mem_closure_of_tendsto h2 (Eventually.of_forall fun n => mem_image_of_mem _ ?_)
  show 0 < ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I).im
  simp
  positivity

lemma pole_not_half : pole ∉ half := OnePoint.infty_notMem_image_coe

lemma liftMap_diff {l : Lens} (hl : l.valid) :
    DifferentiableOn ℂ l.liftMap H ∧ InjOn l.liftMap H ∧ MapsTo l.liftMap H (points l.dom) ∧
      SurjOn l.liftMap H (points l.dom) := by
  obtain ⟨⟨-, -, hb, -, hdf⟩, -, -, -, -⟩ := hl
  have hm : ∀ z ∈ H, pt z ∈ half := fun z hz => mem_image_of_mem _ hz
  refine ⟨fun z hz => ?_, ?_, ?_, ?_⟩
  · exact (hdf z (hm z hz) (OnePoint.coe_ne_infty _)).differentiableWithinAt
  · intro z hz w hw h
    have : (pt ∘ unpack ∘ l.chart) (pt z) = (pt ∘ unpack ∘ l.chart) (pt w) := congrArg pt h
    exact OnePoint.coe_injective (hb.injOn (hm z hz) (hm w hw) this)
  · intro z hz
    obtain ⟨u, hu, e⟩ := hb.mapsTo (hm z hz)
    exact (OnePoint.coe_injective e : u = l.liftMap z) ▸ hu
  · intro w hw
    obtain ⟨q, ⟨z, hz, rfl⟩, e⟩ := hb.surjOn (show pt w ∈ onSphere l.dom from mem_image_of_mem _ hw)
    exact ⟨z, hz, OnePoint.coe_injective e⟩

lemma chart_eq {l j : Lens} (hl : l.valid) (hj : j.valid)
    (hdom : points l.dom = points j.dom) (h0 : l.entry = j.entry) (h1 : l.exit = j.exit)
    (hR : bank l.chart .right = bank j.chart .right)
    (hL : bank l.chart .left = bank j.chart .left)
    {wl wj : ℂ} (hwl : wl ∈ H) (hwj : wj ∈ H) (hnl : ‖wl‖ = 1) (hnj : ‖wj‖ = 1)
    (hw : l.liftMap wl = j.liftMap wj) : EqOn l.chart j.chart (closure half) := by
  have hroom : l.room = j.room := by
    change packed '' points l.dom = packed '' points j.dom
    rw [hdom]
  have hlb := hl.2.2.2.1
  have hjb := hj.2.2.2.1
  have hlc := hl.2.2.1
  have hjc := hj.2.2.1
  set G : SphereMap := InverseOn j.chart (closure half) ∘ l.chart with hG
  have hGs : ∀ q ∈ closure half, G q ∈ closure half ∧ j.chart (G q) = l.chart q := by
    intro q hq
    have h : l.chart q ∈ j.chart '' closure half := by
      rw [hjb.image_eq, ← hroom]
      exact hlb.mapsTo hq
    exact Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ j.chart x = l.chart q) h
  have hGu : ∀ q ∈ closure half, ∀ t ∈ closure half, j.chart t = l.chart q → G q = t :=
    fun q hq t ht e => hjb.injOn (hGs q hq).1 ht ((hGs q hq).2.trans e.symm)
  have hGh : ∀ q ∈ half, G q ∈ half := by
    intro q hq
    have h : l.chart q ∈ j.chart '' half := by
      rw [chart_image_half hj, ← hroom, ← chart_image_half hl]
      exact mem_image_of_mem _ hq
    obtain ⟨t, ht, e⟩ := h
    rw [hGu q (subset_closure hq) t (subset_closure ht) e]
    exact ht
  have hGbij : BijOn G half half := by
    refine ⟨hGh, fun q hq t ht e => ?_, fun t ht => ?_⟩
    · have h : l.chart q = l.chart t := by
        rw [← (hGs q (subset_closure hq)).2, ← (hGs t (subset_closure ht)).2, e]
      exact hlb.injOn (subset_closure hq) (subset_closure ht) h
    · have h : j.chart t ∈ l.chart '' half := by
        rw [chart_image_half hl, hroom, ← chart_image_half hj]
        exact mem_image_of_mem _ ht
      obtain ⟨q, hq, e⟩ := h
      exact ⟨q, hq, hGu q (subset_closure hq) t (subset_closure ht) e.symm⟩
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hinv : ContinuousOn (InverseOn j.chart (closure half)) (j.chart '' closure half) := by
    have hu : ∀ y ∈ j.chart '' closure half,
        InverseOn j.chart (closure half) y ∈ closure half ∧
          j.chart (InverseOn j.chart (closure half) y) = y := fun y hy =>
      Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ j.chart x = y) hy
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨j.chart '' (t ∩ closure half),
      ((hK.inter_left ht).image_of_continuousOn (hjc.mono inter_subset_right)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy1, hy2⟩
      exact ⟨⟨_, ⟨hy1, (hu y hy2).1⟩, (hu y hy2).2⟩, hy2⟩
    · rintro ⟨⟨q, ⟨hqt, hq⟩, rfl⟩, hy2⟩
      refine ⟨?_, hy2⟩
      have e : InverseOn j.chart (closure half) (j.chart q) = q :=
        hjb.injOn (hu _ hy2).1 hq (hu _ hy2).2
      show InverseOn j.chart (closure half) (j.chart q) ∈ t
      rw [e]
      exact hqt
  have hGc : ContinuousOn G (closure half) := by
    refine hinv.comp hlc fun q hq => ?_
    rw [hjb.image_eq, ← hroom]
    exact hlb.mapsTo hq
  -- the map of the upper half plane
  set g : ℂ → ℂ := value ∘ G ∘ pt with hg
  have hm : ∀ z ∈ H, pt z ∈ half := fun z hz => mem_image_of_mem _ hz
  have hgH : ∀ z ∈ H, g z ∈ H ∧ G (pt z) = pt (g z) := by
    intro z hz
    obtain ⟨u, hu, e⟩ := hGh _ (hm z hz)
    have : g z = u := by
      change value (G (pt z)) = u
      rw [← e]
      rfl
    exact ⟨this ▸ hu, this ▸ e.symm⟩
  have hjg : ∀ z ∈ H, j.liftMap (g z) = l.liftMap z := by
    intro z hz
    change unpack (j.chart (pt (g z))) = unpack (l.chart (pt z))
    rw [← (hgH z hz).2, (hGs _ (subset_closure (hm z hz))).2]
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hgc : ContinuousOn g H := by
    intro z hz
    have h1 : ContinuousAt G (pt z) := by
      have ho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
      exact (hGc.mono subset_closure).continuousAt (ho.mem_nhds (hm z hz))
    have h2 : ContinuousAt (fun w => G (pt w)) z :=
      h1.comp (f := pt) OnePoint.continuous_coe.continuousAt
    have h3 : ContinuousAt value (G (pt z)) := by
      rw [(hgH z hz).2]
      refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
      exact continuousAt_id
    exact (h3.comp (f := fun w => G (pt w)) h2).continuousWithinAt
  obtain ⟨hld, -, hlm, -⟩ := liftMap_diff hl
  obtain ⟨hjd, hji, -, -⟩ := liftMap_diff hj
  have hgd : ∀ z ∈ H, DifferentiableAt ℂ g z := by
    intro z hz
    have hgz := (hgH z hz).1
    have hder : deriv j.liftMap (g z) ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn hHo hjd hji hgz
    have hjs : HasStrictDerivAt j.liftMap (deriv j.liftMap (g z)) (g z) :=
      (hjd.analyticAt (hHo.mem_nhds hgz)).hasStrictDerivAt
    set k := hjs.localInverse j.liftMap _ (g z) hder with hk
    have hka : ∀ᶠ w in 𝓝 (g z), k (j.liftMap w) = w :=
      (hjs.hasStrictFDerivAt_equiv hder).eventually_left_inverse
    have hkd : HasStrictDerivAt k (deriv j.liftMap (g z))⁻¹ (j.liftMap (g z)) :=
      hjs.to_localInverse hder
    have hev : g =ᶠ[𝓝 z] k ∘ l.liftMap := by
      have hc : ContinuousAt g z := hgc.continuousAt (hHo.mem_nhds hz)
      filter_upwards [hc.eventually hka, hHo.mem_nhds hz] with w hw hwH
      change g w = k (l.liftMap w)
      rw [← hjg w hwH, hw]
    have hlz : DifferentiableAt ℂ l.liftMap z := hld.differentiableAt (hHo.mem_nhds hz)
    have hkz : DifferentiableAt ℂ k (l.liftMap z) := hjg z hz ▸ hkd.hasDerivAt.differentiableAt
    exact (hkz.comp z hlz).congr_of_eventuallyEq hev
  -- the marked points
  have hG1pos : ∀ t : ℝ, 0 < t → ∃ s : ℝ, 0 < s ∧ G (realPt t) = realPt s := by
    intro t ht
    have h : l.chart (realPt t) ∈ bank j.chart .right := by
      rw [← hR]
      exact ⟨_, ⟨t, show 0 < 1 * t by simpa using ht, rfl⟩, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := h
    have hs' : 0 < 1 * s := hs
    exact ⟨s, by simpa using hs',
      hGu _ (N9_8.realPt_mem_closure_half t) _ (N9_8.realPt_mem_closure_half s) e⟩
  have hG1neg : ∀ t : ℝ, t < 0 → ∃ s : ℝ, s < 0 ∧ G (realPt t) = realPt s := by
    intro t ht
    have h : l.chart (realPt t) ∈ bank j.chart .left := by
      rw [← hL]
      exact ⟨_, ⟨t, show 0 < -1 * t by linarith, rfl⟩, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := h
    have hs' : 0 < -1 * s := hs
    exact ⟨s, by linarith,
      hGu _ (N9_8.realPt_mem_closure_half t) _ (N9_8.realPt_mem_closure_half s) e⟩
  have hGzero : G (pt 0) = pt 0 :=
    hGu _ pt_zero_closure_half _ pt_zero_closure_half h0.symm
  have hGpole : G pole = pole := hGu _ pole_closure_half _ pole_closure_half h1.symm
  obtain ⟨a, ha, hGa⟩ := hG1pos 1 one_pos
  -- compare with the dilation
  have hdil : Extended (dilation a) half half := by
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hc : Continuous (dilation a) := by
      have : dilation a = (Homeomorph.mulLeft₀ (a : ℂ) haC).onePointCongr := by
        funext q
        induction q using OnePoint.rec <;> rfl
      rw [this]
      exact (Homeomorph.mulLeft₀ (a : ℂ) haC).onePointCongr.continuous
    have hmap : ∀ {b : ℝ}, 0 < b → MapsTo (dilation b) half half := by
      rintro b hb _ ⟨z, hz, rfl⟩
      refine ⟨(b : ℂ) * z, ?_, rfl⟩
      show 0 < ((b : ℂ) * z).im
      rw [Complex.im_ofReal_mul]
      exact mul_pos hb hz
    have hho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
    have hconn : IsConnected half :=
      (show IsConnected H from
        ⟨⟨Complex.I, show 0 < Complex.I.im by simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩).image pt
        OnePoint.continuous_coe.continuousOn
    have hreg : IsRegion half := ⟨hho, hconn⟩
    have hbij : BijOn (dilation a) half half := by
      refine ⟨hmap ha, ?_, ?_⟩
      · rintro _ ⟨z, -, rfl⟩ _ ⟨w, -, rfl⟩ h
        have h' : (a : ℂ) * z = (a : ℂ) * w := OnePoint.coe_injective h
        rw [mul_left_cancel₀ haC h']
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨pt ((a⁻¹ : ℝ) * z), ?_, ?_⟩
        · exact hmap (inv_pos.2 ha) (mem_image_of_mem _ hz)
        · show pt ((a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z)) = pt z
          rw [Complex.ofReal_inv, mul_inv_cancel_left₀ haC]
    refine ⟨⟨hreg, hreg, hbij, hc.continuousOn, fun z _ _ => ?_⟩, hc.continuousOn⟩
    have : localCoord (dilation a) = fun w => (a : ℂ) * w := rfl
    rw [this]
    exact differentiableAt_id.const_mul _
  have hGext : Extended G half half := by
    have hho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
    have hreg : IsRegion half := hdil.1.1
    refine ⟨⟨hreg, hreg, hGbij, hGc.mono subset_closure, fun z hz _ => ?_⟩, hGc⟩
    have hzH : z ∈ H := by
      obtain ⟨u, hu, e⟩ := hz
      exact (OnePoint.coe_injective e : u = z) ▸ hu
    exact hgd z hzH
  have hdi : InjOn (dilation a) (closure half) := by
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    intro q _ t _ h
    induction q using OnePoint.rec <;> induction t using OnePoint.rec
    · rfl
    · exact absurd h.symm (OnePoint.coe_ne_infty _)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · have h' := OnePoint.coe_injective h
      rw [mul_left_cancel₀ haC h']
  have hGdil : EqOn G (dilation a) (closure half) := by
    have hdr : ∀ t : ℝ, dilation a (realPt t) = realPt (a * t) := by
      intro t
      show pt ((a : ℂ) * (t : ℂ)) = pt ((a * t : ℝ) : ℂ)
      push_cast
      rfl
    refine N6_6.eqOn_of_signs (σ := 1) (T := pt '' ((fun t : ℝ => (t : ℂ)) '' Iic 0)) (by norm_num)
      hGext hdil hdi (fun u hu hp => pole_not_half (hp ▸ hu)) ?_ ?_ ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨s, hs, e⟩ := hG1pos t (by simpa using ht)
      rw [e]
      rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
      have h' : (u : ℂ) = (s : ℂ) := OnePoint.coe_injective h
      have : u = s := by exact_mod_cast h'
      exact absurd (show u ≤ 0 from hu) (not_le.2 (this ▸ hs))
    · intro t ht
      obtain ⟨s, hs, e⟩ := hG1neg t (by simpa using ht)
      rw [e]
      exact ⟨_, ⟨s, hs.le, rfl⟩, rfl⟩
    · intro t ht
      rw [hdr]
      rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
      have h' : (u : ℂ) = ((a * t : ℝ) : ℂ) := OnePoint.coe_injective h
      have e : u = a * t := by exact_mod_cast h'
      have : 0 < a * t := mul_pos ha (by simpa using ht)
      exact absurd (show u ≤ 0 from hu) (not_le.2 (e ▸ this))
    · intro t ht
      rw [hdr]
      have : a * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)
      exact ⟨_, ⟨a * t, this, rfl⟩, rfl⟩
    · refine ⟨_, ⟨0, le_refl (0 : ℝ), rfl⟩, ?_⟩
      show pt ((0 : ℝ) : ℂ) = pt ((a : ℂ) * 0)
      simp
    · rw [hGa, hdr, mul_one]
  have ha1 : a = 1 := by
    have hz : g wl = wj := by
      apply hji (hgH wl hwl).1 hwj
      rw [hjg wl hwl, hw]
    have h : G (pt wl) = dilation a (pt wl) := hGdil (subset_closure (hm wl hwl))
    have h' : pt (g wl) = pt ((a : ℂ) * wl) := (hgH wl hwl).2.symm.trans h
    have h'' : wj = (a : ℂ) * wl := hz ▸ OnePoint.coe_injective h'
    have := congrArg (fun z : ℂ => ‖z‖) h''
    simp only [norm_mul, hnl, hnj, Complex.norm_real, mul_one] at this
    rw [Real.norm_of_nonneg ha.le] at this
    exact this.symm
  intro q hq
  have h := hGdil hq
  have e : dilation a q = q := by
    rw [ha1]
    induction q using OnePoint.rec
    · rfl
    · show pt (((1 : ℝ) : ℂ) * _) = pt _
      simp
  rw [← (hGs q hq).2, h, e]

/-- The same with the two points at height one. -/
lemma chart_eq_im {l j : Lens} (hl : l.valid) (hj : j.valid)
    (hdom : points l.dom = points j.dom) (h0 : l.entry = j.entry) (h1 : l.exit = j.exit)
    (hR : bank l.chart .right = bank j.chart .right)
    (hL : bank l.chart .left = bank j.chart .left)
    {wl wj : ℂ} (hwl : wl ∈ H) (hwj : wj ∈ H) (hnl : wl.im = 1) (hnj : wj.im = 1)
    (hw : l.liftMap wl = j.liftMap wj) : EqOn l.chart j.chart (closure half) := by
  have hroom : l.room = j.room := by
    change packed '' points l.dom = packed '' points j.dom
    rw [hdom]
  have hlb := hl.2.2.2.1
  have hjb := hj.2.2.2.1
  have hlc := hl.2.2.1
  have hjc := hj.2.2.1
  set G : SphereMap := InverseOn j.chart (closure half) ∘ l.chart with hG
  have hGs : ∀ q ∈ closure half, G q ∈ closure half ∧ j.chart (G q) = l.chart q := by
    intro q hq
    have h : l.chart q ∈ j.chart '' closure half := by
      rw [hjb.image_eq, ← hroom]
      exact hlb.mapsTo hq
    exact Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ j.chart x = l.chart q) h
  have hGu : ∀ q ∈ closure half, ∀ t ∈ closure half, j.chart t = l.chart q → G q = t :=
    fun q hq t ht e => hjb.injOn (hGs q hq).1 ht ((hGs q hq).2.trans e.symm)
  have hGh : ∀ q ∈ half, G q ∈ half := by
    intro q hq
    have h : l.chart q ∈ j.chart '' half := by
      rw [chart_image_half hj, ← hroom, ← chart_image_half hl]
      exact mem_image_of_mem _ hq
    obtain ⟨t, ht, e⟩ := h
    rw [hGu q (subset_closure hq) t (subset_closure ht) e]
    exact ht
  have hGbij : BijOn G half half := by
    refine ⟨hGh, fun q hq t ht e => ?_, fun t ht => ?_⟩
    · have h : l.chart q = l.chart t := by
        rw [← (hGs q (subset_closure hq)).2, ← (hGs t (subset_closure ht)).2, e]
      exact hlb.injOn (subset_closure hq) (subset_closure ht) h
    · have h : j.chart t ∈ l.chart '' half := by
        rw [chart_image_half hl, hroom, ← chart_image_half hj]
        exact mem_image_of_mem _ ht
      obtain ⟨q, hq, e⟩ := h
      exact ⟨q, hq, hGu q (subset_closure hq) t (subset_closure ht) e.symm⟩
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hinv : ContinuousOn (InverseOn j.chart (closure half)) (j.chart '' closure half) := by
    have hu : ∀ y ∈ j.chart '' closure half,
        InverseOn j.chart (closure half) y ∈ closure half ∧
          j.chart (InverseOn j.chart (closure half) y) = y := fun y hy =>
      Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ j.chart x = y) hy
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨j.chart '' (t ∩ closure half),
      ((hK.inter_left ht).image_of_continuousOn (hjc.mono inter_subset_right)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy1, hy2⟩
      exact ⟨⟨_, ⟨hy1, (hu y hy2).1⟩, (hu y hy2).2⟩, hy2⟩
    · rintro ⟨⟨q, ⟨hqt, hq⟩, rfl⟩, hy2⟩
      refine ⟨?_, hy2⟩
      have e : InverseOn j.chart (closure half) (j.chart q) = q :=
        hjb.injOn (hu _ hy2).1 hq (hu _ hy2).2
      show InverseOn j.chart (closure half) (j.chart q) ∈ t
      rw [e]
      exact hqt
  have hGc : ContinuousOn G (closure half) := by
    refine hinv.comp hlc fun q hq => ?_
    rw [hjb.image_eq, ← hroom]
    exact hlb.mapsTo hq
  -- the map of the upper half plane
  set g : ℂ → ℂ := value ∘ G ∘ pt with hg
  have hm : ∀ z ∈ H, pt z ∈ half := fun z hz => mem_image_of_mem _ hz
  have hgH : ∀ z ∈ H, g z ∈ H ∧ G (pt z) = pt (g z) := by
    intro z hz
    obtain ⟨u, hu, e⟩ := hGh _ (hm z hz)
    have : g z = u := by
      change value (G (pt z)) = u
      rw [← e]
      rfl
    exact ⟨this ▸ hu, this ▸ e.symm⟩
  have hjg : ∀ z ∈ H, j.liftMap (g z) = l.liftMap z := by
    intro z hz
    change unpack (j.chart (pt (g z))) = unpack (l.chart (pt z))
    rw [← (hgH z hz).2, (hGs _ (subset_closure (hm z hz))).2]
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hgc : ContinuousOn g H := by
    intro z hz
    have h1 : ContinuousAt G (pt z) := by
      have ho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
      exact (hGc.mono subset_closure).continuousAt (ho.mem_nhds (hm z hz))
    have h2 : ContinuousAt (fun w => G (pt w)) z :=
      h1.comp (f := pt) OnePoint.continuous_coe.continuousAt
    have h3 : ContinuousAt value (G (pt z)) := by
      rw [(hgH z hz).2]
      refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
      exact continuousAt_id
    exact (h3.comp (f := fun w => G (pt w)) h2).continuousWithinAt
  obtain ⟨hld, -, hlm, -⟩ := liftMap_diff hl
  obtain ⟨hjd, hji, -, -⟩ := liftMap_diff hj
  have hgd : ∀ z ∈ H, DifferentiableAt ℂ g z := by
    intro z hz
    have hgz := (hgH z hz).1
    have hder : deriv j.liftMap (g z) ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn hHo hjd hji hgz
    have hjs : HasStrictDerivAt j.liftMap (deriv j.liftMap (g z)) (g z) :=
      (hjd.analyticAt (hHo.mem_nhds hgz)).hasStrictDerivAt
    set k := hjs.localInverse j.liftMap _ (g z) hder with hk
    have hka : ∀ᶠ w in 𝓝 (g z), k (j.liftMap w) = w :=
      (hjs.hasStrictFDerivAt_equiv hder).eventually_left_inverse
    have hkd : HasStrictDerivAt k (deriv j.liftMap (g z))⁻¹ (j.liftMap (g z)) :=
      hjs.to_localInverse hder
    have hev : g =ᶠ[𝓝 z] k ∘ l.liftMap := by
      have hc : ContinuousAt g z := hgc.continuousAt (hHo.mem_nhds hz)
      filter_upwards [hc.eventually hka, hHo.mem_nhds hz] with w hw hwH
      change g w = k (l.liftMap w)
      rw [← hjg w hwH, hw]
    have hlz : DifferentiableAt ℂ l.liftMap z := hld.differentiableAt (hHo.mem_nhds hz)
    have hkz : DifferentiableAt ℂ k (l.liftMap z) := hjg z hz ▸ hkd.hasDerivAt.differentiableAt
    exact (hkz.comp z hlz).congr_of_eventuallyEq hev
  -- the marked points
  have hG1pos : ∀ t : ℝ, 0 < t → ∃ s : ℝ, 0 < s ∧ G (realPt t) = realPt s := by
    intro t ht
    have h : l.chart (realPt t) ∈ bank j.chart .right := by
      rw [← hR]
      exact ⟨_, ⟨t, show 0 < 1 * t by simpa using ht, rfl⟩, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := h
    have hs' : 0 < 1 * s := hs
    exact ⟨s, by simpa using hs',
      hGu _ (N9_8.realPt_mem_closure_half t) _ (N9_8.realPt_mem_closure_half s) e⟩
  have hG1neg : ∀ t : ℝ, t < 0 → ∃ s : ℝ, s < 0 ∧ G (realPt t) = realPt s := by
    intro t ht
    have h : l.chart (realPt t) ∈ bank j.chart .left := by
      rw [← hL]
      exact ⟨_, ⟨t, show 0 < -1 * t by linarith, rfl⟩, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := h
    have hs' : 0 < -1 * s := hs
    exact ⟨s, by linarith,
      hGu _ (N9_8.realPt_mem_closure_half t) _ (N9_8.realPt_mem_closure_half s) e⟩
  have hGzero : G (pt 0) = pt 0 :=
    hGu _ pt_zero_closure_half _ pt_zero_closure_half h0.symm
  have hGpole : G pole = pole := hGu _ pole_closure_half _ pole_closure_half h1.symm
  obtain ⟨a, ha, hGa⟩ := hG1pos 1 one_pos
  -- compare with the dilation
  have hdil : Extended (dilation a) half half := by
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hc : Continuous (dilation a) := by
      have : dilation a = (Homeomorph.mulLeft₀ (a : ℂ) haC).onePointCongr := by
        funext q
        induction q using OnePoint.rec <;> rfl
      rw [this]
      exact (Homeomorph.mulLeft₀ (a : ℂ) haC).onePointCongr.continuous
    have hmap : ∀ {b : ℝ}, 0 < b → MapsTo (dilation b) half half := by
      rintro b hb _ ⟨z, hz, rfl⟩
      refine ⟨(b : ℂ) * z, ?_, rfl⟩
      show 0 < ((b : ℂ) * z).im
      rw [Complex.im_ofReal_mul]
      exact mul_pos hb hz
    have hho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
    have hconn : IsConnected half :=
      (show IsConnected H from
        ⟨⟨Complex.I, show 0 < Complex.I.im by simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩).image pt
        OnePoint.continuous_coe.continuousOn
    have hreg : IsRegion half := ⟨hho, hconn⟩
    have hbij : BijOn (dilation a) half half := by
      refine ⟨hmap ha, ?_, ?_⟩
      · rintro _ ⟨z, -, rfl⟩ _ ⟨w, -, rfl⟩ h
        have h' : (a : ℂ) * z = (a : ℂ) * w := OnePoint.coe_injective h
        rw [mul_left_cancel₀ haC h']
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨pt ((a⁻¹ : ℝ) * z), ?_, ?_⟩
        · exact hmap (inv_pos.2 ha) (mem_image_of_mem _ hz)
        · show pt ((a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z)) = pt z
          rw [Complex.ofReal_inv, mul_inv_cancel_left₀ haC]
    refine ⟨⟨hreg, hreg, hbij, hc.continuousOn, fun z _ _ => ?_⟩, hc.continuousOn⟩
    have : localCoord (dilation a) = fun w => (a : ℂ) * w := rfl
    rw [this]
    exact differentiableAt_id.const_mul _
  have hGext : Extended G half half := by
    have hho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
    have hreg : IsRegion half := hdil.1.1
    refine ⟨⟨hreg, hreg, hGbij, hGc.mono subset_closure, fun z hz _ => ?_⟩, hGc⟩
    have hzH : z ∈ H := by
      obtain ⟨u, hu, e⟩ := hz
      exact (OnePoint.coe_injective e : u = z) ▸ hu
    exact hgd z hzH
  have hdi : InjOn (dilation a) (closure half) := by
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    intro q _ t _ h
    induction q using OnePoint.rec <;> induction t using OnePoint.rec
    · rfl
    · exact absurd h.symm (OnePoint.coe_ne_infty _)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · have h' := OnePoint.coe_injective h
      rw [mul_left_cancel₀ haC h']
  have hGdil : EqOn G (dilation a) (closure half) := by
    have hdr : ∀ t : ℝ, dilation a (realPt t) = realPt (a * t) := by
      intro t
      show pt ((a : ℂ) * (t : ℂ)) = pt ((a * t : ℝ) : ℂ)
      push_cast
      rfl
    refine N6_6.eqOn_of_signs (σ := 1) (T := pt '' ((fun t : ℝ => (t : ℂ)) '' Iic 0)) (by norm_num)
      hGext hdil hdi (fun u hu hp => pole_not_half (hp ▸ hu)) ?_ ?_ ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨s, hs, e⟩ := hG1pos t (by simpa using ht)
      rw [e]
      rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
      have h' : (u : ℂ) = (s : ℂ) := OnePoint.coe_injective h
      have : u = s := by exact_mod_cast h'
      exact absurd (show u ≤ 0 from hu) (not_le.2 (this ▸ hs))
    · intro t ht
      obtain ⟨s, hs, e⟩ := hG1neg t (by simpa using ht)
      rw [e]
      exact ⟨_, ⟨s, hs.le, rfl⟩, rfl⟩
    · intro t ht
      rw [hdr]
      rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
      have h' : (u : ℂ) = ((a * t : ℝ) : ℂ) := OnePoint.coe_injective h
      have e : u = a * t := by exact_mod_cast h'
      have : 0 < a * t := mul_pos ha (by simpa using ht)
      exact absurd (show u ≤ 0 from hu) (not_le.2 (e ▸ this))
    · intro t ht
      rw [hdr]
      have : a * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)
      exact ⟨_, ⟨a * t, this, rfl⟩, rfl⟩
    · refine ⟨_, ⟨0, le_refl (0 : ℝ), rfl⟩, ?_⟩
      show pt ((0 : ℝ) : ℂ) = pt ((a : ℂ) * 0)
      simp
    · rw [hGa, hdr, mul_one]
  have ha1 : a = 1 := by
    have hz : g wl = wj := by
      apply hji (hgH wl hwl).1 hwj
      rw [hjg wl hwl, hw]
    have h : G (pt wl) = dilation a (pt wl) := hGdil (subset_closure (hm wl hwl))
    have h' : pt (g wl) = pt ((a : ℂ) * wl) := (hgH wl hwl).2.symm.trans h
    have h'' : wj = (a : ℂ) * wl := hz ▸ OnePoint.coe_injective h'
    have := congrArg Complex.im h''
    rw [hnj, Complex.im_ofReal_mul, hnl, mul_one] at this
    exact this.symm
  intro q hq
  have h := hGdil hq
  have e : dilation a q = q := by
    rw [ha1]
    induction q using OnePoint.rec
    · rfl
    · show pt (((1 : ℝ) : ℂ) * _) = pt _
      simp
  rw [← (hGs q hq).2, h, e]

end IGBlueprint.SeedM
end
