import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Topology.Baire.LocallyCompactRegular
import MoT.TopMoore

/-!
# Every path between two different points contains an arc between them

Take a closed set `F` of times, containing `0` and `1`, on whose gaps `γ` returns to its value,
minimal
for inclusion. Then `γ` identifies two times of `F` only if they are the ends of one gap, and the
parameter of the arc is a monotone function of `[0,1]` onto `[0,1]` which is constant exactly on the
closed gaps.
-/

open Set Function Topology MoT.Top.Moore
open scoped unitInterval

namespace MoT.Pf.S01_M3

/-- `(a, b)` is a gap of `F`. -/
def Gap (F : Set I) (a b : I) : Prop := a ∈ F ∧ b ∈ F ∧ a < b ∧ Disjoint (Ioo a b) F

/-- Closed sets of times with both ends, such that `g` has equal values at the ends of each gap. -/
def Good {X : Type*} (g : I → X) (F : Set I) : Prop :=
  IsClosed F ∧ (0 : I) ∈ F ∧ (1 : I) ∈ F ∧ ∀ a b, Gap F a b → g a = g b

section Minimal

variable {X : Type*} [TopologicalSpace X] [T2Space X] {g : I → X}

/-- The intersection of a chain of good sets is good. -/
theorem good_sInter (hg : Continuous g) {c : Set (Set I)} (hc : ∀ F ∈ c, Good g F)
    (hchain : IsChain (· ⊆ ·) c) (hne : c.Nonempty) : Good g (⋂₀ c) := by
  refine ⟨isClosed_sInter fun F hF => (hc F hF).1, fun F hF => (hc F hF).2.1,
    fun F hF => (hc F hF).2.2.1, fun a b hab => ?_⟩
  obtain ⟨ha, hb, hlt, hdis⟩ := hab
  have hD : IsClosed {p : I × I | g p.1 = g p.2} :=
    isClosed_eq (hg.comp continuous_fst) (hg.comp continuous_snd)
  suffices h : (a, b) ∈ closure {p : I × I | g p.1 = g p.2} by
    rw [hD.closure_eq] at h
    exact h
  rw [mem_closure_iff_nhds]
  intro W hW
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
  -- a compact piece of the gap whose ends are near `a` and `b`
  obtain ⟨m, ham, hmb⟩ := exists_between hlt
  obtain ⟨a', ⟨haa', ha'm⟩, ha'U⟩ : ∃ a', a' ∈ Ioo a m ∧ Ico a a' ⊆ U := by
    obtain ⟨u, hu, husub⟩ := exists_Ico_subset_of_mem_nhds hU ⟨m, ham⟩
    obtain ⟨a', h1, h2⟩ := exists_between (lt_min hu ham)
    exact ⟨a', ⟨h1, lt_of_lt_of_le h2 (min_le_right _ _)⟩,
      (Ico_subset_Ico_right (h2.le.trans (min_le_left _ _))).trans husub⟩
  obtain ⟨b', ⟨hmb', hb'b⟩, hb'V⟩ : ∃ b', b' ∈ Ioo m b ∧ Ioc b' b ⊆ V := by
    obtain ⟨l, hl, hlsub⟩ := exists_Ioc_subset_of_mem_nhds hV ⟨m, hmb⟩
    obtain ⟨b', h1, h2⟩ := exists_between (max_lt hl hmb)
    exact ⟨b', ⟨lt_of_le_of_lt (le_max_right _ _) h1, h2⟩,
      (Ioc_subset_Ioc_left ((le_max_left _ _).trans h1.le)).trans hlsub⟩
  have hab' : a' ≤ b' := (ha'm.trans hmb').le
  -- one member of the chain misses the piece
  obtain ⟨F, hF, hFd⟩ : ∃ F ∈ c, Disjoint (Icc a' b') F := by
    by_contra hcon
    push Not at hcon
    have : Nonempty c := hne.to_subtype
    have hn : (Icc a' b' ∩ ⋂ F : c, (F : Set I)).Nonempty := by
      refine isCompact_Icc.inter_iInter_nonempty _ (fun F => (hc F F.2).1) fun u => ?_
      obtain ⟨F₀, hF₀⟩ : ∃ F₀ : c, ∀ F ∈ u, (F₀ : Set I) ⊆ F := by
        classical
        induction u using Finset.induction with
        | empty => exact ⟨Classical.arbitrary c, by simp⟩
        | insert F u _ ih =>
          obtain ⟨F₀, h₀⟩ := ih
          rcases hchain.total F₀.2 F.2 with h | h
          · refine ⟨F₀, fun G hG => ?_⟩
            rcases Finset.mem_insert.1 hG with rfl | hG
            exacts [h, h₀ G hG]
          · refine ⟨F, fun G hG => ?_⟩
            rcases Finset.mem_insert.1 hG with rfl | hG
            exacts [Subset.rfl, h.trans (h₀ G hG)]
      obtain ⟨t, ht, htF⟩ := not_disjoint_iff.1 (hcon F₀ F₀.2)
      exact ⟨t, ht, mem_iInter₂.2 fun G hG => hF₀ G hG htF⟩
    obtain ⟨t, ht, htF⟩ := hn
    rw [← sInter_eq_iInter] at htF
    exact disjoint_left.1 hdis ⟨haa'.trans_le ht.1, ht.2.trans_lt hb'b⟩ htF
  -- the gap of that member which contains the piece
  have haF : a ∈ F := ha F hF
  have hbF : b ∈ F := hb F hF
  have hFc : IsClosed F := (hc F hF).1
  have hLc : IsCompact (F ∩ Icc a a') := (hFc.inter isClosed_Icc).isCompact
  have hRc : IsCompact (F ∩ Icc b' b) := (hFc.inter isClosed_Icc).isCompact
  obtain ⟨p, ⟨⟨hpF, hp1, hp2⟩, hpmax⟩⟩ := hLc.exists_isGreatest ⟨a, haF, le_rfl, haa'.le⟩
  obtain ⟨q, ⟨⟨hqF, hq1, hq2⟩, hqmin⟩⟩ := hRc.exists_isLeast ⟨b, hbF, hb'b.le, le_rfl⟩
  have hpa' : p < a' :=
    lt_of_le_of_ne hp2 fun h => disjoint_left.1 hFd ⟨le_rfl, hab'⟩ (h ▸ hpF)
  have hb'q : b' < q :=
    lt_of_le_of_ne hq1 fun h => disjoint_left.1 hFd ⟨hab', le_rfl⟩ (h ▸ hqF)
  have hgap : Gap F p q := by
    refine ⟨hpF, hqF, hpa'.trans (lt_of_le_of_lt hab' hb'q), disjoint_left.2 fun t ht htF => ?_⟩
    rcases lt_or_ge t a' with h | h
    · exact absurd (hpmax ⟨htF, hp1.trans ht.1.le, h.le⟩) (not_le.2 ht.1)
    rcases le_or_gt t b' with h' | h'
    · exact disjoint_left.1 hFd ⟨h, h'⟩ htF
    · exact absurd (hqmin ⟨htF, h'.le, ht.2.le.trans hq2⟩) (not_le.2 ht.2)
  exact ⟨(p, q), hUV ⟨ha'U ⟨hp1, hpa'⟩, hb'V ⟨hb'q, hq2⟩⟩, (hc F hF).2.2.2 p q hgap⟩

/-- There is a minimal good set. -/
theorem exists_minimal (hg : Continuous g) : ∃ F, Minimal (Good g) F := by
  have huniv : Good g univ := by
    refine ⟨isClosed_univ, mem_univ _, mem_univ _, fun a b h => ?_⟩
    obtain ⟨m, ham, hmb⟩ := exists_between h.2.2.1
    exact absurd (mem_univ m) (disjoint_left.1 h.2.2.2 ⟨ham, hmb⟩)
  refine zorn_superset {F | Good g F} fun c hc hchain => ?_
  rcases c.eq_empty_or_nonempty with rfl | hne
  · exact ⟨univ, huniv, by simp⟩
  · exact ⟨⋂₀ c, good_sInter hg hc hchain hne, fun s hs => sInter_subset_of_mem hs⟩

omit [TopologicalSpace X] [T2Space X] in
/-- In a minimal good set two times with the same value are the ends of a gap. -/
theorem gap_of_eq {F : Set I} (hF : Minimal (Good g) F) {s t : I} (hs : s ∈ F) (ht : t ∈ F)
    (_hst : s < t) (h : g s = g t) : Disjoint (Ioo s t) F := by
  have hgood : Good g (F \ Ioo s t) := by
    refine ⟨hF.1.1.sdiff isOpen_Ioo, ⟨hF.1.2.1, fun h => not_lt_bot h.1⟩,
      ⟨hF.1.2.2.1, fun h => not_top_lt h.2⟩, fun a b hab => ?_⟩
    obtain ⟨⟨haF, ha⟩, ⟨hbF, hb⟩, hlt, hdis⟩ := hab
    by_cases hc : Disjoint (Ioo a b) F
    · exact hF.1.2.2.2 a b ⟨haF, hbF, hlt, hc⟩
    obtain ⟨c, hcab, hcF⟩ := not_disjoint_iff.1 hc
    have hcst : c ∈ Ioo s t := by
      by_contra h'
      exact disjoint_left.1 hdis hcab ⟨hcF, h'⟩
    have hsab : s ∉ Ioo a b := fun h' =>
      disjoint_left.1 hdis h' ⟨hs, fun h'' => lt_irrefl _ h''.1⟩
    have htab : t ∉ Ioo a b := fun h' =>
      disjoint_left.1 hdis h' ⟨ht, fun h'' => lt_irrefl _ h''.2⟩
    have hsa : s ≤ a := not_lt.1 fun h' => hsab ⟨h', hcst.1.trans hcab.2⟩
    have hbt : b ≤ t := not_lt.1 fun h' => htab ⟨hcab.1.trans hcst.2, h'⟩
    have has : a = s := (hsa.eq_or_lt.resolve_right
      fun h' => ha ⟨h', hcab.1.trans hcst.2⟩).symm
    have hbt' : b = t := hbt.eq_or_lt.resolve_right fun h' => hb ⟨hcst.1.trans hcab.2, h'⟩
    rw [has, hbt', h]
  have hsub : F ⊆ F \ Ioo s t := hF.2 hgood sdiff_subset
  exact disjoint_left.2 fun x hx hxF => (hsub hxF).2 hx

end Minimal

/-! ## The parameter -/

/-- The ends of the gaps form a countable set. -/
theorem countable_ends (F : Set I) : {a | ∃ b, Gap F a b}.Countable ∧ {b | ∃ a, Gap F a
    b}.Countable := by
  constructor
  · choose! r hr using fun a (ha : a ∈ {a | ∃ b, Gap F a b}) => ha
    refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun a => Ioo a (r a)) ?_
      (fun _ _ => isOpen_Ioo) (fun a ha => nonempty_Ioo.2 (hr a ha).2.2.1)
    intro a ha a' ha' hne
    rcases lt_or_gt_of_ne hne with h | h
    · refine disjoint_left.2 fun t ht ht' => ?_
      exact disjoint_left.1 (hr a ha).2.2.2 ⟨h, ht'.1.trans ht.2⟩ (hr a' ha').1
    · refine disjoint_left.2 fun t ht ht' => ?_
      exact disjoint_left.1 (hr a' ha').2.2.2 ⟨h, ht.1.trans ht'.2⟩ (hr a ha).1
  · choose! l hl using fun b (hb : b ∈ {b | ∃ a, Gap F a b}) => hb
    refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun b => Ioo (l b) b) ?_
      (fun _ _ => isOpen_Ioo) (fun b hb => nonempty_Ioo.2 (hl b hb).2.2.1)
    intro b hb b' hb' hne
    rcases lt_or_gt_of_ne hne with h | h
    · refine disjoint_left.2 fun t ht ht' => ?_
      exact disjoint_left.1 (hl b' hb').2.2.2 ⟨ht'.1.trans ht.2, h⟩ (hl b hb).2.1
    · refine disjoint_left.2 fun t ht ht' => ?_
      exact disjoint_left.1 (hl b hb).2.2.2 ⟨ht.1.trans ht'.2, h⟩ (hl b' hb').2.1

/-- A countable set of inner points of `F`, no ends of gaps, which meets every interval that
    contains an
inner point of `F`, when `F` has no inner point with gaps on both sides. -/
theorem exists_marks {F : Set I} (hF : IsClosed F) (h0 : (0 : I) ∈ F) (h1 : (1 : I) ∈ F)
    (hiso : ∀ a c b, Gap F a c → Gap F c b → False) :
    ∃ C : Set I, C.Countable ∧ C ⊆ F ∩ Ioo 0 1 ∧ (∀ c ∈ C, ∀ b, ¬ Gap F c b) ∧
      (∀ c ∈ C, ∀ a, ¬ Gap F a c) ∧
      ∀ a b : I, (F ∩ Ioo 0 1 ∩ Ioo a b).Nonempty → (C ∩ Ioo a b).Nonempty := by
  set E : Set I := {a | ∃ b, Gap F a b} ∪ {b | ∃ a, Gap F a b} with hE
  have hEc : E.Countable := (countable_ends F).1.union (countable_ends F).2
  set G : Set I := (F ∩ Ioo 0 1) \ E with hG
  -- `G` is dense in the inner points of `F`
  have hdense : ∀ a b : I, (F ∩ Ioo 0 1 ∩ Ioo a b).Nonempty → (G ∩ Ioo a b).Nonempty := by
    rintro a b ⟨c, ⟨hcF, hc01⟩, hcab⟩
    have : CompactSpace F := isCompact_iff_compactSpace.1 hF.isCompact
    set Y : Set F := Subtype.val ⁻¹' Ioo (0 : I) 1 with hY
    have hYo : IsOpen Y := isOpen_Ioo.preimage continuous_subtype_val
    have : LocallyCompactSpace Y := hYo.locallyCompactSpace
    have hnot : ∀ y : Y, ¬ IsOpen ({y} : Set Y) := by
      intro y hy
      have h2 := hYo.isOpenMap_subtype_val _ hy
      rw [image_singleton] at h2
      obtain ⟨W, hW, hWy⟩ := isOpen_induced_iff.1 h2
      set z : I := ((y : F) : I) with hz
      have hz01 : z ∈ Ioo (0 : I) 1 := y.2
      have hzF : z ∈ F := (y : F).2
      have honly : ∀ t ∈ F, t ∈ W → t = z := by
        intro t htF htW
        have h3 : (⟨t, htF⟩ : F) ∈ Subtype.val ⁻¹' W := htW
        rw [hWy, mem_singleton_iff] at h3
        exact congrArg Subtype.val h3
      have hzW : z ∈ W := by
        have h3 : (y : F) ∈ Subtype.val ⁻¹' W := by rw [hWy]; exact rfl
        exact h3
      have hWn : W ∈ 𝓝 z := hW.mem_nhds hzW
      -- a gap on each side of `z`
      have hleft : ∃ p, Gap F p z := by
        obtain ⟨l, hl, hlW⟩ := exists_Ioc_subset_of_mem_nhds hWn ⟨0, hz01.1⟩
        obtain ⟨l', hll', hl'z⟩ := exists_between hl
        have hS : IsCompact (F ∩ Icc 0 l') := (hF.inter isClosed_Icc).isCompact
        obtain ⟨p, ⟨hpF, _, hpl⟩, hpmax⟩ := hS.exists_isGreatest ⟨0, h0, le_rfl, bot_le⟩
        refine ⟨p, hpF, hzF, hpl.trans_lt hl'z, disjoint_left.2 fun t ht htF => ?_⟩
        rcases le_or_gt t l' with h | h
        · exact absurd (hpmax ⟨htF, bot_le, h⟩) (not_le.2 ht.1)
        · exact ht.2.ne (honly t htF (hlW ⟨hll'.trans h, ht.2.le⟩))
      have hright : ∃ q, Gap F z q := by
        obtain ⟨u, hu, huW⟩ := exists_Ico_subset_of_mem_nhds hWn ⟨1, hz01.2⟩
        obtain ⟨u', hzu', hu'u⟩ := exists_between hu
        have hS : IsCompact (F ∩ Icc u' 1) := (hF.inter isClosed_Icc).isCompact
        obtain ⟨q, ⟨hqF, huq, _⟩, hqmin⟩ :=
          hS.exists_isLeast ⟨1, h1, show u' ≤ (1 : I) from le_top, le_rfl⟩
        refine ⟨q, hzF, hqF, hzu'.trans_le huq, disjoint_left.2 fun t ht htF => ?_⟩
        rcases le_or_gt u' t with h | h
        · exact absurd (hqmin ⟨htF, h, show t ≤ (1 : I) from le_top⟩) (not_le.2 ht.2)
        · exact ht.1.ne' (honly t htF (huW ⟨ht.1.le, h.trans hu'u⟩))
      obtain ⟨p, hp⟩ := hleft
      obtain ⟨q, hq⟩ := hright
      exact hiso p z q hp hq
    have hd : Dense (⋂ e ∈ E, {y : Y | ((y : F) : I) ≠ e}) := by
      refine dense_biInter_of_isOpen (fun e _ => ?_) hEc (fun e _ => ?_)
      · exact isOpen_ne.preimage (continuous_subtype_val.comp continuous_subtype_val)
      · refine dense_iff_inter_open.2 fun U hU ⟨y, hy⟩ => ?_
        by_contra h
        rw [not_nonempty_iff_eq_empty] at h
        have hsub : ∀ y' ∈ U, ((y' : F) : I) = e := by
          intro y' hy'
          by_contra hne
          exact (eq_empty_iff_forall_notMem.1 h y') ⟨hy', hne⟩
        have hUy : U = {y} := eq_singleton_iff_unique_mem.2 ⟨hy, fun y' hy' =>
          Subtype.ext (Subtype.ext ((hsub y' hy').trans (hsub y hy).symm))⟩
        exact hnot y (hUy ▸ hU)
    have hcY : (⟨c, hcF⟩ : F) ∈ Y := hc01
    obtain ⟨y, hyab, hyE⟩ := hd.inter_open_nonempty
      {y : Y | ((y : F) : I) ∈ Ioo a b}
      (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_subtype_val)) ⟨⟨⟨c, hcF⟩,
          hcY⟩, hcab⟩
    refine ⟨((y : F) : I), ⟨⟨(y : F).2, y.2⟩, fun h => ?_⟩, hyab⟩
    exact mem_iInter₂.1 hyE _ h rfl
  obtain ⟨C, hCG, hCc, hGC⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace G).exists_countable_dense_subset
  refine ⟨C, hCc, hCG.trans sdiff_subset, fun c hc b h => (hCG hc).2 (Or.inl ⟨b, h⟩),
    fun c hc a h => (hCG hc).2 (Or.inr ⟨a, h⟩), fun a b hab => ?_⟩
  obtain ⟨x, hxG, hxab⟩ := hdense a b hab
  obtain ⟨t, ht, htC⟩ := mem_closure_iff.1 (hGC hxG) _ isOpen_Ioo hxab
  exact ⟨t, htC, ht⟩

/-- If `F` has no inner point with gaps on both sides, and `(0,1)` is not a gap, then there is a
    monotone
continuous function, mapping `F` onto `[0,1]`, which identifies two points of `F` only across a
    gap. -/
theorem exists_param {F : Set I} (hF : IsClosed F) (h0 : (0 : I) ∈ F) (h1 : (1 : I) ∈ F)
    (hiso : ∀ a c b, Gap F a c → Gap F c b → False) (h01 : ¬ Gap F 0 1) :
    ∃ φ : I → I, Continuous φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ φ '' F = univ ∧ (∀ a b, Gap F a b → φ a = φ b) ∧
      ∀ s ∈ F, ∀ t ∈ F, s < t → φ s = φ t → Gap F s t := by
  obtain ⟨C, hCc, hCF, hCl, hCr, hCd⟩ := exists_marks hF h0 h1 hiso
  -- a point of `F` strictly between two points of `F` gives a mark there
  have hmark : ∀ a ∈ F, ∀ b ∈ F, a < b → ¬ Gap F a b → (C ∩ Ioo a b).Nonempty := by
    intro a ha b hb hab h
    have hne : ¬ Disjoint (Ioo a b) F := fun hd => h ⟨ha, hb, hab, hd⟩
    obtain ⟨t, ht, htF⟩ := not_disjoint_iff.1 hne
    exact hCd a b ⟨t, ⟨htF, bot_le.trans_lt ht.1, ht.2.trans_le le_top⟩, ht⟩
  have : Countable C := hCc.to_subtype
  have : DenselyOrdered C := ⟨fun c c' h => by
    obtain ⟨t, htC, ht⟩ := hmark c (hCF c.2).1 c' (hCF c'.2).1 h (hCl _ c.2 _)
    exact ⟨⟨t, htC⟩, ht.1, ht.2⟩⟩
  have : NoMinOrder C := ⟨fun c => by
    obtain ⟨t, htC, ht⟩ := hmark 0 h0 c (hCF c.2).1 (hCF c.2).2.1 (hCr _ c.2 _)
    exact ⟨⟨t, htC⟩, ht.2⟩⟩
  have : NoMaxOrder C := ⟨fun c => by
    obtain ⟨t, htC, ht⟩ := hmark c (hCF c.2).1 1 h1 (hCF c.2).2.2 (hCl _ c.2 _)
    exact ⟨⟨t, htC⟩, ht.1⟩⟩
  have : Nonempty C := by
    obtain ⟨t, htC, _⟩ := hmark 0 h0 1 h1 zero_lt_one h01
    exact ⟨⟨t, htC⟩⟩
  set D : Set I := Subtype.val ⁻¹' (range fun q : ℚ => (q : ℝ)) ∩ Ioo 0 1 with hD
  have hDd : Dense D := by
    refine dense_of_exists_between fun a b hab => ?_
    obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (show (a : ℝ) < b from hab)
    have hq : (q : ℝ) ∈ I := ⟨a.2.1.trans haq.le, hqb.le.trans b.2.2⟩
    exact ⟨⟨q, hq⟩, ⟨⟨q, rfl⟩, bot_le.trans_lt (show a < ⟨q, hq⟩ from haq),
      (show (⟨q, hq⟩ : I) < b from hqb).trans_le le_top⟩, haq, hqb⟩
  have hDc : D.Countable :=
    ((countable_range _).preimage Subtype.val_injective).mono inter_subset_left
  have : Countable D := hDc.to_subtype
  have : DenselyOrdered D := ⟨fun a b h => by
    obtain ⟨d, hd, had, hdb⟩ := hDd.exists_between (show (a : I) < b from h)
    exact ⟨⟨d, hd⟩, had, hdb⟩⟩
  have : NoMinOrder D := ⟨fun a => by
    obtain ⟨d, hd, _, hda⟩ := hDd.exists_between (show (0 : I) < a from a.2.2.1)
    exact ⟨⟨d, hd⟩, hda⟩⟩
  have : NoMaxOrder D := ⟨fun a => by
    obtain ⟨d, hd, had, _⟩ := hDd.exists_between (show (a : I) < 1 from a.2.2.2)
    exact ⟨⟨d, hd⟩, had⟩⟩
  have : Nonempty D := by
    obtain ⟨d, hd, _⟩ := hDd.exists_between (show (0 : I) < 1 from zero_lt_one)
    exact ⟨⟨d, hd⟩⟩
  obtain ⟨e⟩ := Order.iso_of_countable_dense C D
  set φ : I → I := fun s => sSup ((fun c : C => ((e c : D) : I)) '' {c : C | (c : I) < s}) with hφ
  have hmono : Monotone φ := fun s t hst =>
    sSup_le_sSup (image_mono fun c (hc : (c : I) < s) => hc.trans_le hst)
  have hle : ∀ (c : C) (s : I), (c : I) < s → ((e c : D) : I) ≤ φ s := fun c s h =>
    le_sSup ⟨c, h, rfl⟩
  have hge : ∀ (c : C) (s : I), (∀ c' : C, (c' : I) < s → c' < c) → φ s ≤ ((e c : D) : I) :=
    fun c s h => sSup_le <| by
      rintro _ ⟨c', hc', rfl⟩
      exact (e.strictMono (h c' hc')).le
  have hval : ∀ c : C, φ c = ((e c : D) : I) := by
    intro c
    refine le_antisymm (hge c c fun c' h => h) (le_of_not_gt fun h => ?_)
    obtain ⟨d, hd, h2, h3⟩ := hDd.exists_between h
    have h4 : e.symm ⟨d, hd⟩ < c := by
      rw [← e.lt_iff_lt, e.apply_symm_apply]
      exact h3
    have h5 := hle _ _ h4
    rw [e.apply_symm_apply] at h5
    exact absurd h2 (not_lt.2 h5)
  have hrange : ∀ d ∈ D, d ∈ φ '' C := fun d hd =>
    ⟨(e.symm ⟨d, hd⟩ : I), (e.symm ⟨d, hd⟩).2, by rw [hval, e.apply_symm_apply]⟩
  have hcont : Continuous φ :=
    hmono.continuous_of_denseRange (hDd.mono fun d hd => image_subset_range _ _ (hrange d hd))
  have hφ0 : φ 0 = 0 := by
    refine le_antisymm (sSup_le ?_) bot_le
    rintro _ ⟨c, hc, rfl⟩
    exact absurd (show (c : I) < 0 from hc) not_lt_bot
  have honto : φ '' F = univ := by
    have hcl : IsClosed (φ '' F) := (hF.isCompact.image hcont).isClosed
    refine eq_univ_of_univ_subset ?_
    rw [← hDd.closure_eq]
    exact closure_minimal (fun d hd => image_mono (hCF.trans inter_subset_left) (hrange d hd)) hcl
  have hφ1 : φ 1 = 1 := by
    obtain ⟨s, _, hs⟩ : (1 : I) ∈ φ '' F := honto ▸ mem_univ _
    exact le_antisymm le_top (hs.symm.le.trans (hmono (show s ≤ (1 : I) from le_top)))
  refine ⟨φ, hcont, hφ0, hφ1, honto, fun a b hab => ?_, fun s hs t ht hst h => ?_⟩
  · have hset : {c : C | (c : I) < b} = {c : C | (c : I) < a} := by
      ext c
      refine ⟨fun h => ?_, fun h => lt_trans h hab.2.2.1⟩
      rcases lt_trichotomy (c : I) a with h' | h' | h'
      · exact h'
      · exact absurd (h' ▸ hab) (hCl _ c.2 b)
      · exact absurd (hCF c.2).1 (disjoint_left.1 hab.2.2.2 ⟨h', h⟩)
    simp only [hφ, hset]
  · by_contra hng
    obtain ⟨c, hcC, hc⟩ := hmark s hs t ht hst hng
    obtain ⟨c', hc'C, hc'⟩ := hmark s hs c (hCF hcC).1 hc.1 (hCr _ hcC _)
    have h2 : φ s ≤ ((e ⟨c', hc'C⟩ : D) : I) := hge _ _ fun c'' h'' => h''.trans hc'.1
    have h3 : ((e ⟨c', hc'C⟩ : D) : I) < ((e ⟨c, hcC⟩ : D) : I) :=
      e.strictMono (show (⟨c', hc'C⟩ : C) < ⟨c, hcC⟩ from hc'.2)
    have h4 := hle ⟨c, hcC⟩ t hc.2
    exact absurd h (h2.trans_lt (h3.trans_le h4)).ne

/-- **M3.** In a Hausdorff space every path between different points contains an arc between
    them. -/
theorem exists_arc_of_path {X : Type*} [TopologicalSpace X] [T2Space X] {x y : X} (hxy : x ≠ y)
    (γ : Path x y) : ∃ A, IsArc A x y ∧ A ⊆ range γ := by
  obtain ⟨F, hF⟩ := exists_minimal (g := γ) γ.continuous
  have hFc : IsClosed F := hF.1.1
  have h0 : (0 : I) ∈ F := hF.1.2.1
  have h1 : (1 : I) ∈ F := hF.1.2.2.1
  have hiso : ∀ a c b, Gap F a c → Gap F c b → False := by
    intro a c b hac hcb
    have h := gap_of_eq hF hac.1 hcb.2.1 (hac.2.2.1.trans hcb.2.2.1)
      ((hF.1.2.2.2 a c hac).trans (hF.1.2.2.2 c b hcb))
    exact disjoint_left.1 h ⟨hac.2.2.1, hcb.2.2.1⟩ hac.2.1
  have h01 : ¬ Gap F 0 1 := fun h => by
    have := hF.1.2.2.2 0 1 h
    rw [γ.source, γ.target] at this
    exact hxy this
  obtain ⟨φ, hφc, hφ0, hφ1, honto, hgapφ, hφgap⟩ := exists_param hFc h0 h1 hiso h01
  -- on `F`, the values of `φ` and of `γ` identify the same times
  have hiff : ∀ s ∈ F, ∀ t ∈ F, (φ s = φ t ↔ γ s = γ t) := by
    intro s hs t ht
    rcases lt_trichotomy s t with h | rfl | h
    · exact ⟨fun e => hF.1.2.2.2 s t (hφgap s hs t ht h e),
        fun e => hgapφ s t ⟨hs, ht, h, gap_of_eq hF hs ht h e⟩⟩
    · simp
    · exact ⟨fun e => (hF.1.2.2.2 t s (hφgap t ht s hs h e.symm)).symm,
        fun e => (hgapφ t s ⟨ht, hs, h, gap_of_eq hF ht hs h e.symm⟩).symm⟩
  have hsur : ∀ u : I, ∃ s ∈ F, φ s = u := fun u =>
    show u ∈ φ '' F from honto ▸ mem_univ u
  choose τ hτF hτ using hsur
  set α : I → X := fun u => γ (τ u) with hα
  have hαφ : ∀ s ∈ F, α (φ s) = γ s := fun s hs => (hiff _ (hτF _) s hs).1 (hτ _)
  have : CompactSpace F := isCompact_iff_compactSpace.1 hFc.isCompact
  have hq : IsQuotientMap (fun s : F => φ s) := by
    have hc : Continuous fun s : F => φ s := hφc.comp continuous_subtype_val
    refine hc.isClosedMap.isQuotientMap hc fun u => ?_
    exact ⟨⟨τ u, hτF u⟩, hτ u⟩
  refine ⟨range α, ⟨α, ?_, ?_, ?_, ?_, rfl⟩, ?_⟩
  · refine hq.continuous_iff.2 ?_
    have : (α ∘ fun s : F => φ s) = fun s : F => γ s := funext fun s => hαφ s s.2
    rw [this]
    exact γ.continuous.comp continuous_subtype_val
  · intro u v h
    have := (hiff _ (hτF u) _ (hτF v)).2 h
    rwa [hτ, hτ] at this
  · rw [← hφ0, hαφ 0 h0, γ.source]
  · rw [← hφ1, hαφ 1 h1, γ.target]
  · rintro _ ⟨u, rfl⟩
    exact ⟨τ u, rfl⟩

end MoT.Pf.S01_M3
