import IGBlueprint.Lib.N11_4AwtWay

/-!
# Node 11.4, B4: the tip and the end are joined within the hull

`exists_hull`: the hull `S` is `hullA J` with all of the closed half plane up to the level `11/2 L` which is off a neighbourhood `O` of `Z`.
`exists_join`: one use of Janiszewski's theorem. `A` is the lower side with the flanks which have a shield and the path: off it the region of the chord
joins the end to the box. `B` is the lower side with the path, the levels beyond `11/2 L`, the closure of `O` and the late parts of the flanks: off it a way
through `hullA J` joins them. The early parts of the flanks are off `O` and off the far levels, so `A ∩ B` is the lower side with the
path and the late parts. The path begins on the lower side and the late parts end there; so `A ∩ B` is connected.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint
namespace Lib.N11_4Awt

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf FlankFacts)
open IGBlueprint.Lib.N11_4Wlk (Fit)
open IGBlueprint.Lib.N11_4Wlk.Rba (Sh finite_sh)

variable {J : Junction} {P Z V O : Set Sph} {x : ArrChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- The closed half plane up to the level `11/2 L`. -/
def room (J : Junction) : Set Sph := closure half ∩ closure (J.e.near (-(11 / 2 * J.L)))

/-- The hull. -/
def hullO (J : Junction) (O : Set Sph) : Set Sph := hullA J ∪ room J \ O

theorem exists_hull (hJ : Fit J) (sP : SeatA J P Z) (hV : IsClosed V) (hVZ : Disjoint V Z) :
    ∃ O : Set Sph, IsOpen O ∧ Disjoint (closure O) (hullA J ∪ V) ∧ HullS J Z (hullO J O) := by
  have hL := hJ.pos
  obtain ⟨O, h1, h2, h3⟩ := N11_4Rba.exists_room (M := Z ∩ room J) (Q := hullA J ∪ V)
    (sP.central.inter (isClosed_closure.inter isClosed_closure)) ((hullA_closed hJ).union hV) (by
      rw [disjoint_left]
      rintro p ⟨hp, -⟩ (h | h)
      · exact disjoint_left.1 sP.hull hp h
      · exact disjoint_left.1 hVZ h hp)
  refine ⟨O, h1, h3, ?_⟩
  constructor
  · exact (hullA_closed hJ).union ((isClosed_closure.inter isClosed_closure).inter h1.isClosed_compl)
  · exact subset_union_left
  · exact union_subset (hullA_half hJ) fun p hp => hp.1.1
  · exact union_subset ((hullA_near hJ).trans (near_sub _ (by linarith))) fun p hp =>
      N11_4Fre.closure_near J.e (by linarith) hp.1.2
  · rw [disjoint_left]
    rintro p (h | h) hz
    · exact disjoint_left.1 sP.hull hz h
    · exact h.2 (h2 ⟨hz, h.1⟩)

/-- Near the end the region of the chord holds a connected set which ends there. -/
theorem region_tail (ok : ChdA J x r N₀ B₀) {U : Set Sph} (hU : U ∈ 𝓝 (J.e.turn (pt 0))) :
    ∃ T : Set Sph, IsPreconnected T ∧ T.Nonempty ∧ T ⊆ (x.zoomed J .redraw).region ∧ T ⊆ U ∧ J.e.turn (pt 0) ∈ closure T := by
  have hf := ok.good.2.1
  set f := (x.zoomed J .redraw).f with hfd
  have hc : Continuous fun y : ℝ => pt ((y : ℂ) * I) := OnePoint.continuous_coe.comp (by fun_prop)
  have hh : ∀ y : ℝ, 0 < y → pt ((y : ℂ) * I) ∈ half := fun y hy => (N11_4FrD.half_eq _).2 (by simpa using hy)
  have hl : f pole = J.e.turn (pt 0) := ok.goal
  have h1 : Tendsto (fun y : ℝ => pt ((y : ℂ) * I)) atTop (𝓝 pole) := by
    have h1 : Tendsto (fun y : ℝ => ((y : ℂ) * I)) atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_abs_atTop_atTop.congr fun y => ?_
      simp
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h1
    exact OnePoint.tendsto_coe_infty.comp h1
  have ht : Tendsto (fun y : ℝ => f (pt ((y : ℂ) * I))) atTop (𝓝 (J.e.turn (pt 0))) := by
    rw [← hl]
    exact (hf.2 _ pole_mem_closure_half).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1,
      (eventually_gt_atTop 0).mono fun y hy => subset_closure (hh y hy)⟩)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ht hU)
  set m := max M 1 with hm
  have hm0 : ∀ y ∈ Ici m, 0 < y := fun y hy => one_pos.trans_le ((le_max_right M 1).trans hy)
  refine ⟨(fun y : ℝ => f (pt ((y : ℂ) * I))) '' Ici m, ?_, ⟨_, mem_image_of_mem _ self_mem_Ici⟩, ?_, ?_, ?_⟩
  · exact isPreconnected_Ici.image _ (hf.2.comp hc.continuousOn fun y hy => subset_closure (hh y (hm0 y hy)))
  · rintro _ ⟨y, hy, rfl⟩
    exact mem_image_of_mem _ (hh y (hm0 y hy))
  · rintro _ ⟨y, hy, rfl⟩
    exact hM y ((le_max_left M 1).trans hy)
  · exact mem_closure_of_tendsto ht ((eventually_ge_atTop m).mono fun y hy => mem_image_of_mem _ hy)

theorem flk_closed (J : Junction) (x : ArrChord) (t : Side) : IsClosed (flk J (dep x) t) :=
  (arrShift J .redraw x).isClosedMap _ (isClosed_trace _)

/-- The lower side with the flanks which have a shield and the path. -/
def Wa (J : Junction) (x : ArrChord) : Set Sph := (halfᶜ ∪ arrPath J .redraw x) ∪ ⋃ i : Sh J, flk J (dep x) i.1

theorem Wa_sub (J : Junction) (x : ArrChord) : Wa J x ⊆ arrCut J .redraw x := by
  rintro p ((h | ⟨q, hq, rfl⟩) | h)
  · exact half_arrCut' h
  · exact mem_image_of_mem _ (Or.inr (Or.inr hq))
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
    exact mem_image_of_mem (arrShift J .redraw x) (Or.inr (Or.inl (mem_iUnion.2 ⟨i.1, hq⟩)))
where
  half_arrCut' {p : Sph} (h : p ∉ half) : p ∈ arrCut J .redraw x := by
    obtain ⟨q, rfl⟩ := (arrShift J .redraw x).surjective p
    exact mem_image_of_mem _ (Or.inl fun hq => h ((dilationHomeo_mem_half (Real.exp_pos _) q).2 hq))

/-- **The tip and the end are joined within the hull, off the cut of the key.** -/
theorem exists_join (hJ : Fit J) (hA : Arcs J) (hU : ∃ c, Uses (J.A.mid J.i) J.e c) (hP : Disjoint P (J.box .free).F.box.area)
    (hOd : Disjoint (closure O) (hullA J ∪ V)) (ok : ChdA J x r N₀ B₀) (F : FlankFacts J P (dep x)) (hE : EarlyA J V x)
    (hk : SlitA J (x.key J .redraw)) (R : RestA J x) :
    ∃ Y ⊆ hullO J O, IsPreconnected Y ∧ (J.box .free).F.box.F '' fore ⊆ Y ∧ J.e.turn (pt 0) ∈ closure Y ∧
      Y ⊆ (gcut J (x.key J .redraw))ᶜ := by
  have hL := hJ.pos
  have hB : (J.box .free).F.box.valid := hJ.box.valid.1
  have hG : ∀ i : Sh J, _ := fun i => hE i.1 i.2
  choose g s hs0 hs1 g1 g2 g3 g4 g5 g6 using hG
  have := finite_sh J
  obtain ⟨W1, W2, ⟨q₀, hq₀, hq₀h⟩, W3, W4⟩ := path_facts ok R
  have hreg := inner_region hJ hP ok F hk R
  set k := x.key J .redraw with hkd
  set D := (x.zoomed J .redraw).region with hD
  set W := arrPath J .redraw x with hW
  set lo := (J.e.near (-(11 / 2 * J.L)))ᶜ with hlo
  set Lt : Set Sph := ⋃ i, g i '' Icc (s i) 1 with hLt
  have sub1 : ∀ i, Icc (s i) 1 ⊆ Icc (0 : ℝ) 1 := fun i => Icc_subset_Icc_left (hs0 i)
  have hHlo : ∀ p ∈ hullA J, p ∉ lo := fun p hp h => h (near_sub _ (by linarith) (hullA_near hJ hp))
  have hHLt : ∀ p ∈ hullA J, p ∉ Lt := fun p hp h => by
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 h
    exact g6 i u hu hp
  have hHO : ∀ p ∈ hullA J, p ∉ closure O := fun p hp h => disjoint_left.1 hOd h (Or.inl hp)
  have hWk : k.2.trace ⊆ W := by
    obtain ⟨h, -, -, h3, -, -⟩ := R.rest
    exact subset_union_left.trans h3.subset
  -- the closed part of `B`
  set B₁ : Set Sph := ((W ∪ lo) ∪ closure O) ∪ Lt with hB₁
  have cLt : IsClosed Lt := isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image_of_continuousOn ((g1 i).mono (sub1 i))).isClosed
  have cB₁ : IsClosed B₁ := ((W1.union (N11_4FrD.far_closed _ _)).union isClosed_closure).union cLt
  have cA : IsClosed (Wa J x) := (N15_3Acc.isClosed_compl_half.union W1).union
    (isClosed_iUnion_of_finite fun i => flk_closed J x i.1)
  -- the intersection
  have hAB : Wa J x ∩ (halfᶜ ∪ B₁) = (halfᶜ ∪ W) ∪ Lt := by
    refine Subset.antisymm ?_ ?_
    · rintro p ⟨hp | hp, hb⟩
      · exact Or.inl hp
      · obtain ⟨i, hp⟩ := mem_iUnion.1 hp
        rw [← g3 i] at hp
        obtain ⟨u, hu, rfl⟩ := hp
        rcases le_total (s i) u with h | h
        · exact Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨h, hu.2⟩⟩)
        · obtain ⟨hv, hn⟩ := g5 i u ⟨hu.1, h⟩
          rcases hb with hb | ((hb | hb) | hb) | hb
          · exact Or.inl (Or.inl hb)
          · exact Or.inl (Or.inr hb)
          · exact absurd (near_sub _ (by linarith) hn) hb
          · exact absurd (Or.inr hv) (disjoint_left.1 hOd hb)
          · exact Or.inr hb
    · rintro p ((hp | hp) | hp)
      · exact ⟨Or.inl (Or.inl hp), Or.inl hp⟩
      · exact ⟨Or.inl (Or.inr hp), Or.inr (Or.inl (Or.inl (Or.inl hp)))⟩
      · refine ⟨Or.inr ?_, Or.inr (Or.inr hp)⟩
        obtain ⟨i, hp⟩ := mem_iUnion.1 hp
        exact mem_iUnion.2 ⟨i, g3 i ▸ image_mono (sub1 i) hp⟩
  have pLt : ∀ i, J.e.turn pole ∈ g i '' Icc (s i) 1 := fun i => by
    have h : J.e.turn pole ∈ flk J (dep x) i.1 := by
      have hc := ok.chord i.1 i.2
      have e1 : ∀ e : End, ∀ {a : ℝ} (ha : a ≠ 0), dilationHomeo ha (e.turn pole) = e.turn pole := fun e a ha => by
        cases e
        · exact dilationHomeo_pole ha
        · show dilationHomeo ha (exchange pole) = exchange pole
          rw [show exchange pole = pt 0 from N33_1Fin.exchange_pole]
          exact dilationHomeo_zero ha
      have e2 : J.e.turn pole ∈ (x.c i.1).trace := by
        rcases N11_4Rba.ends_line J.e with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
        · rw [← hc.2.1]; exact finish_mem _
        · rw [← hc.1]; exact start_mem _
      exact ⟨_, e2, e1 J.e _⟩
    rw [← g3 i] at h
    obtain ⟨u, hu, e⟩ := h
    refine ⟨u, ⟨le_of_lt (not_le.1 fun h => ?_), hu.2⟩, e⟩
    exact goal_out J.e (5 * J.L) (e ▸ (g5 i u ⟨hu.1, h⟩).2)
  have hconn : IsPreconnected (Wa J x ∩ (halfᶜ ∪ B₁)) := by
    rw [hAB]
    have h1 : IsPreconnected (halfᶜ ∪ W) := IsPreconnected.union q₀ hq₀h hq₀ N15_3Acc.isConnected_compl_half.isPreconnected W2
    have g0 : J.e.turn pole ∈ halfᶜ ∪ W := Or.inl (turn_pole_notMem _)
    refine isPreconnected_of_forall (J.e.turn pole) fun q hq => ?_
    rcases hq with hq | hq
    · exact ⟨_, subset_union_left, g0, hq, h1⟩
    · obtain ⟨i, hq⟩ := mem_iUnion.1 hq
      exact ⟨_, (subset_iUnion (fun i => g i '' Icc (s i) 1) i).trans subset_union_right, pLt i, hq,
        isPreconnected_Icc.image _ ((g1 i).mono (sub1 i))⟩
  -- the way off `B`
  have hWn : ∀ p ∈ hullA J, p ∉ k.2.trace → p ∉ W := fun p hp h h' =>
    h (W4 p h' (near_sub _ (by linarith) (hullA_near hJ hp)))
  have hHB : ∀ p ∈ hullA J, p ∉ k.2.trace → p ∉ B₁ := fun p hp h => by
    rintro (((h1 | h1) | h1) | h1)
    exacts [hWn p hp h h1, hHlo p hp h1, hHO p hp h1, hHLt p hp h1]
  obtain ⟨Q, Q1, Q2, Q3, Q4, Q5, Q6, q, hq, hqn⟩ := hull_way hJ hA hU hk
  have hQp : pole ∉ Q := fun h => by
    rcases N11_4Rba.ends_line J.e with ⟨-, e⟩ | ⟨e, -⟩
    · exact goal_out J.e (5 * J.L) (e.symm ▸ hullA_near hJ (Q3 h))
    · exact Q5 (e.symm ▸ h)
  have hfo : IsOpen ((J.box .free).F.box.F '' fore) := by
    have h1 : IsOpen fore := by
      have e : fore = {z : ℂ | (-1 < z.re ∧ z.re < 0) ∧ |z.im| < 2} := rfl
      rw [e]
      exact ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)).inter
        (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)
    exact N11_4FrD.box_isOpen hB h1 fun w hw => ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
      by linarith [(abs_lt.1 hw.2).1], by linarith [(abs_lt.1 hw.2).2]⟩
  have hm : (J.box .free).F.box.F ⟨-1 / 2, 0⟩ ∈ (J.box .free).F.box.F '' fore :=
    mem_image_of_mem _ ⟨⟨by show (-1 : ℝ) < -1 / 2; norm_num, by show (-1 / 2 : ℝ) < 0; norm_num⟩, by show |(0 : ℝ)| < 2; norm_num⟩
  obtain ⟨Q', p1, p2, p3, ⟨b, hbQ, hbF⟩, a', ha'Q, ha'n⟩ := push Q1 Q2 (Q3.trans (hullA_half hJ)) hQp cB₁
    (disjoint_left.2 fun p hp => hHB p (Q3 hp) (disjoint_left.1 Q4 hp)) Q6 hq hfo (N10_9Fin.isOpen_near J.e (7 * J.L)) hm hqn
  obtain ⟨T, T1, ⟨a, ha⟩, T2, T3, T4⟩ := region_tail ok ((N10_9Fin.isOpen_near J.e (7 * J.L)).mem_nhds (N11_4Rfl.end_near _ _))
  have hDh : D ⊆ half := ok.good.2.2
  have hNc : IsPreconnected (half ∩ J.e.near (7 * J.L)) := by
    have h := N11_4Avt.half_disc J.e (-(7 * J.L))
    rwa [neg_neg] at h
  have hNB : ∀ p ∈ half ∩ J.e.near (7 * J.L), p ∉ B₁ := fun p hp => hHB p (near_hull hJ hp) fun h =>
    disjoint_left.1 hk.low h (subset_closure (near_sub _ (by linarith) hp.2))
  have hDA : Disjoint D (Wa J x) := by
    rw [disjoint_left]
    intro p hp h
    obtain ⟨z, -, e⟩ := chd_isComp ok
    rw [hD, e] at hp
    exact connectedComponentIn_subset _ _ hp (Wa_sub J x h)
  have ha'2 : a' ∈ half ∩ J.e.near (7 * J.L) := ⟨p2 ha'Q, ha'n⟩
  obtain ⟨E, E1, E2, E3, E4⟩ := N11_4Rba.jan_join cA (N15_3Acc.isClosed_compl_half.union cB₁) hconn ok.good.2.1.1.2.1.2.isPreconnected
    (IsPreconnected.union a' ha'2 ha'Q hNc p1) hDA (by
      rw [disjoint_left]
      rintro p (hp | hp) (h | h)
      · exact h hp.1
      · exact hNB p hp h
      · exact h (p2 hp)
      · exact disjoint_left.1 p3 hp h) (T2 ha) (hreg hbF) (Or.inl ⟨hDh (T2 ha), T3 ha⟩) (Or.inr hbQ)
  -- the set
  have hcut : gcut J k ⊆ Wa J x ∪ lo := by
    rw [gcut_eq]
    rintro p ((h | h | h) | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inr fun h' => h (near_sub _ (by linarith) h')
    · exact Or.inl (Or.inl (Or.inr (hWk h)))
    · obtain ⟨i, h⟩ := mem_iUnion.1 h
      exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, (F.sub i.1 i.2).1 h⟩))
  have hTH : T ⊆ hullA J := fun p hp => near_hull hJ ⟨hDh (T2 hp), T3 hp⟩
  have hFH : (J.box .free).F.box.F '' fore ⊆ hullA J := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : z.re ∈ Icc (-1 : ℝ) 2 := ⟨hz.1.1.le, by linarith [hz.1.2]⟩
    exact Or.inr (Or.inl (mem_image_of_mem _ ⟨h1, hz.2.le⟩))
  have hoffD : ∀ p ∈ D, p ∈ hullA J → p ∉ gcut J k := fun p hp hH h =>
    (hcut h).elim (disjoint_left.1 hDA hp) (hHlo p hH)
  refine ⟨(T ∪ E) ∪ (J.box .free).F.box.F '' fore, ?_, IsPreconnected.union b (Or.inr E3) hbF
    (IsPreconnected.union a ha E2 T1 E1) (fore_conn hJ), subset_union_right,
    closure_mono (subset_union_left.trans subset_union_left) T4, ?_⟩
  · rintro p ((hp | hp) | hp)
    · exact Or.inl (hTH hp)
    · refine Or.inr ⟨⟨subset_closure (not_not.1 fun h => disjoint_left.1 E4 hp (Or.inr (Or.inl h))), subset_closure (not_not.1 fun h =>
        disjoint_left.1 E4 hp (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr h))))))⟩, fun h =>
        disjoint_left.1 E4 hp (Or.inr (Or.inr (Or.inl (Or.inr (subset_closure h)))))⟩
    · exact Or.inl (hFH hp)
  · rintro p ((hp | hp) | hp) h
    · exact hoffD p (T2 hp) (hTH hp) h
    · exact (hcut h).elim (fun h => disjoint_left.1 E4 hp (Or.inl h)) fun h =>
        disjoint_left.1 E4 hp (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr h)))))
    · exact hoffD p (hreg hp) (hFH hp) h

end Lib.N11_4Awt
end IGBlueprint
