import IGBlueprint.Lib.N64_5FinTrk
import IGBlueprint.Lib.N60_4FinJor
import IGBlueprint.Lib.N59_2MapSimple

/-!
# Node 64.5: the two sides of a closed curve made of two arcs

* `side_agree`: a chart of a region and a chart of a larger region have a piece of their banks in common, on which the two arcs run in the same direction. Then
  the banks are on the same side.
* `strip_loc`: a Jordan region is connected near a boundary point.
* `two_sides`: two arcs with the same ends cut the sphere into two regions; `strip_sides`: each of them has a chart whose banks are the arcs.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem real_cl realPt_front Spin spin_exchange spin_translate prec_iff same_side strip_ne)
open InteractingSLE.Foundations.ThetaCurve (isJordanCurve_arc_union IsArcFrom)
open InteractingSLE.WangWu (jordanIn jordanOut JordanSides compl_eq_jordanIn_union_jordanOut disjoint_jordanIn_jordanOut)

local notation "I" => unitInterval

variable {f h S S' : SphereMap} {U W : Region} {a b : Curve} {s s' : Side} {x y p : Sph}

/-- **The side of a common piece of two banks.** -/
theorem side_agree (ha : a.Simple) (hb : b.Simple) (hf : StripChart f U a.start a.finish) (hfa : bank f s = a.openTrace)
    (hh : StripChart h W b.start b.finish) (hhb : bank h s' = b.openTrace) (hUW : U ⊆ W) (hp : pole ∉ W) {u v u' v' : ℝ} {χ : ℝ → ℝ}
    (T : Trk id a u v b u' v' χ) (hu : 0 < u) (hv : v < 1) (hu' : 0 < u') (hv' : v' < 1) : s = s' := by
  obtain ⟨g, hg, hgb⟩ := N60_4Fin.move_ends hf ha hfa hu T.lt hv
  obtain ⟨ψ, P⟩ := Trk.of_part ha T.hu T.hv T.lt
  obtain ⟨ψ', P'⟩ := P.inv
  have hc : (a.part u v).Simple := N4_5B.simple_part ha hu.le T.lt hv.le
  have hs : (a.part u v).start = a.run u := N60_4Fin.part_start a u v
  have hfi : (a.part u v).finish = a.run v := N60_4Fin.part_finish a u v
  have ho : (a.part u v).openTrace = a.run '' Ioo u v := by
    have := P.image
    rw [image_id] at this
    exact this
  have hrun : ∀ t ∈ I, (a.part u v).run t = b.run (χ (ψ' t)) ∧ ψ' t ∈ Icc u v := fun t ht => by
    have h1 := P'.maps ht
    refine ⟨?_, h1⟩
    rw [T.run _ h1]; exact (P'.run t ht).symm
  refine same_side hc hb (hs ▸ hfi ▸ hg) (hgb.trans ho.symm) hh hhb hUW hp ?_ ?_ fun r hr r' hr' hrr => ?_
  · rw [ho]
    have := T.image
    rw [image_id] at this
    rw [← this]
    exact image_mono (Ioo_subset_Ioo hu'.le hv'.le)
  · rw [hs]
    have := T.runL
    rw [id] at this
    rw [← this]
    exact run_ne hb T.hu' mem1 (by linarith [T.lt'])
  · rw [(hrun r (Ioo_subset_Icc_self hr)).1, (hrun r' (Ioo_subset_Icc_self hr')).1]
    have m1 := (hrun r (Ioo_subset_Icc_self hr)).2
    have m2 := (hrun r' (Ioo_subset_Icc_self hr')).2
    exact (prec_iff hb (T.mem m1) (T.mem m2)).2
      ((T.lt_iff m1 m2).2 ((P'.lt_iff (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hr')).2 hrr)).le

/-- **A Jordan region is connected near a boundary point.** -/
theorem strip_loc (hf : StripChart f U x y) (t : ℝ) {O : Set Sph} (hO : IsOpen O) (hm : f (realPt t) ∈ O) :
    ∃ K, IsPreconnected K ∧ K ⊆ U ∩ O ∧ ∃ O', IsOpen O' ∧ f (realPt t) ∈ O' ∧ O' ⊆ O ∧ U ∩ O' ⊆ K := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  obtain ⟨O₁, hO₁, hsub⟩ := (continuousOn_iff'.1 hf.1.1.2) O hO
  have ht₁ : realPt t ∈ O₁ := by
    have : realPt t ∈ f ⁻¹' O ∩ closure half := ⟨hm, real_cl t⟩
    rw [hsub] at this; exact this.1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hO₁.preimage OnePoint.continuous_coe) (t : ℂ) ht₁
  set B : Set ℂ := ball (t : ℂ) r with hB
  have hBo : IsOpen (pt '' B) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  set R : Set Sph := f '' (closure half \ pt '' B) with hR
  have hRc : IsClosed R := ((hK.diff hBo).image_of_continuousOn (hf.1.1.2.mono sdiff_subset)).isClosed
  have hin : ∀ z ∈ B, pt z ∈ closure half → f (pt z) ∈ O := fun z hz hz' => by
    have : pt z ∈ O₁ ∩ closure half := ⟨hball hz, hz'⟩
    rw [← hsub] at this; exact this.1
  refine ⟨f '' (pt '' (H ∩ B)), ?_, ?_, O \ R, hO.sdiff hRc, ⟨hm, ?_⟩, sdiff_subset, ?_⟩
  · refine IsPreconnected.image ?_ _ (hf.1.1.2.mono ?_)
    · refine IsPreconnected.image ?_ _ OnePoint.continuous_coe.continuousOn
      exact (((convex_halfSpace_im_gt 0).inter (convex_ball _ _))).isPreconnected
    · rintro _ ⟨z, hz, rfl⟩; exact subset_closure ⟨z, hz.1, rfl⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨hf.1.1.1.2.2.1.mapsTo ⟨z, hz.1, rfl⟩, hin z hz.2 (subset_closure ⟨z, hz.1, rfl⟩)⟩
  · rintro ⟨q, ⟨hq, hq'⟩, e⟩
    exact hq' (hf.2 hq (real_cl t) e ▸ ⟨(t : ℂ), mem_ball_self hr, rfl⟩)
  · rintro w ⟨hw, -, hwR⟩
    rw [(N38_1Fin.frontier_strip hf).2.2] at hw
    obtain ⟨q, hq, rfl⟩ := hw
    have h1 : q ∈ pt '' B := by_contra fun h => hwR ⟨q, ⟨subset_closure hq, h⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := h1
    exact ⟨_, ⟨z, ⟨N17_2Chart.mem_half.1 hq, hz⟩, rfl⟩, rfl⟩

/-- A Möbius map which takes a point to infinity, with its inverse. -/
theorem to_pole (p : Sph) : ∃ S S' : SphereMap, Continuous S ∧ Continuous S' ∧ (∀ z, S' (S z) = z) ∧ (∀ z, S (S' z) = z) ∧ Spin S ∧ Spin S' ∧ S p = pole := by
  have ht : ∀ a z, translate (-a) (translate a z) = z := fun a z => by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg pt (by ring)
  have ht' : ∀ a z, translate a (translate (-a) z) = z := fun a z => by simpa using ht (-a) z
  by_cases hp : p = pole
  · subst hp
    refine ⟨translate 0, translate (-0), N5_2.continuous_translate _, N5_2.continuous_translate _, ht 0, ht' 0, spin_translate _, spin_translate _, rfl⟩
  · refine ⟨exchange ∘ translate (-value p), translate (value p) ∘ exchange, N17_2Rev.continuous_exchange.comp (N5_2.continuous_translate _),
      (N5_2.continuous_translate _).comp N17_2Rev.continuous_exchange, fun z => ?_, fun z => ?_, spin_exchange.comp (spin_translate _),
      (spin_translate _).comp spin_exchange, ?_⟩
    · simp only [Function.comp, N3_2.exchange_exchange, ht']
    · simp only [Function.comp, ht, N3_2.exchange_exchange]
    · show exchange (translate _ p) = _
      conv_lhs => rw [← N47_2Fin.pt_value hp]
      rw [show value (pt (value p)) = value p from rfl, show translate (-value p) (pt (value p)) = pt 0 from congrArg pt (by ring),
        N59_2Fin.exchange_zero]

/-- Two arcs with the same ends and no other common point. -/
structure Loop (a b : Curve) : Prop where
  sa : a.Simple
  sb : b.Simple
  start : a.start = b.start
  finish : a.finish = b.finish
  off : Disjoint a.openTrace b.openTrace

theorem trace_split (ha : a.Simple) (z : Sph) : z ∈ a.openTrace ↔ z ∈ a.trace ∧ z ≠ a.start ∧ z ≠ a.finish := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : t ∈ I := ⟨ht.1.le, ht.2.le⟩
    exact ⟨run_mem _ ht', fun e => ht.1.ne' (ha ht' mem0 e), fun e => ht.2.ne (ha ht' mem1 e)⟩
  · rintro ⟨⟨t, ht, rfl⟩, h2, h3⟩
    exact ⟨t, ⟨ht.1.lt_of_ne fun e => h2 (e ▸ rfl), ht.2.lt_of_ne fun e => h3 (e ▸ rfl)⟩, rfl⟩

theorem Loop.meet (hl : Loop a b) : a.trace ∩ b.trace ⊆ {a.start, a.finish} := by
  rintro z ⟨hz1, hz2⟩
  by_contra hn
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn
  exact disjoint_left.1 hl.off ((trace_split hl.sa z).2 ⟨hz1, hn⟩) ((trace_split hl.sb z).2 ⟨hz2, hl.start ▸ hn.1, hl.finish ▸ hn.2⟩)

/-- The image of a loop under a homeomorphism. -/
theorem Loop.map (hl : Loop a b) (hS : Continuous S) (hi : Function.Injective S) : Loop (a.map S) (b.map S) ∧
    (a.map S).trace = S '' a.trace ∧ (b.map S).trace = S '' b.trace ∧ (a.map S).openTrace = S '' a.openTrace ∧
    (b.map S).openTrace = S '' b.openTrace ∧ (a.map S).start = S a.start ∧ (a.map S).finish = S a.finish := by
  have ea := N59_2.map_endpoints (A := a) hS.continuousOn
  have eb := N59_2.map_endpoints (A := b) hS.continuousOn
  have oa := N59_2.map_openTrace hl.sa hS hi
  have ob := N59_2.map_openTrace hl.sb hS hi
  refine ⟨⟨N59_2.map_simple hl.sa hS hi, N59_2.map_simple hl.sb hS hi, ?_, ?_, ?_⟩, N7_1C.trace_map a hS, N7_1C.trace_map b hS, oa, ob, ea.1, ea.2⟩
  · rw [ea.1, eb.1, hl.start]
  · rw [ea.2, eb.2, hl.finish]
  · rw [oa, ob]; exact (disjoint_image_iff hi).2 hl.off

theorem two_sides_pole (hl : Loop a b) (hpa : pole ∉ a.trace) (hpb : pole ∉ b.trace) : ∃ U V : Region, IsRegion U ∧ IsRegion V ∧ Disjoint U V ∧
    pole ∈ V ∧ U ∪ V = (a.trace ∪ b.trace)ᶜ := by
  set A : Set ℂ := (fun t => value (a.run t)) '' Icc 0 1 with hA
  set B : Set ℂ := (fun t => value (b.run t)) '' Icc 0 1 with hB
  have eA : pt '' A = a.trace := N60_4Fin.arc_image hpa
  have eB : pt '' B = b.trace := N60_4Fin.arc_image hpb
  have hJ := isJordanCurve_arc_union (N60_4Fin.arc_from hl.sa hpa) (hl.start.symm ▸ hl.finish.symm ▸ N60_4Fin.arc_from hl.sb hpb) (by
    rintro z ⟨hz1, hz2⟩
    have h2 := hl.meet ⟨eA ▸ mem_image_of_mem pt hz1, eB ▸ mem_image_of_mem pt hz2⟩
    rcases h2 with h2 | h2
    · left; rw [← h2]; rfl
    · right; rw [mem_singleton_iff] at h2 ⊢; rw [← h2]; rfl)
  have eJ : pt '' (A ∪ B) = a.trace ∪ b.trace := by rw [image_union, eA, eB]
  obtain ⟨o1, c1, b1, n1, o2, c2, b2, -, -⟩ := JordanSides hJ
  have hJc := InteractingSLE.WangWu.isClosed_of_isJordanCurve hJ
  have hcov := compl_eq_jordanIn_union_jordanOut (A ∪ B)
  have hdis := disjoint_jordanIn_jordanOut (A ∪ B)
  have hpc : pole ∈ closure (pt '' jordanOut (A ∪ B)) := by
    rw [_root_.mem_closure_iff]
    intro O hO hO'
    obtain ⟨K, hK, hKO⟩ : ∃ K : Set ℂ, IsCompact K ∧ pt '' Kᶜ ⊆ O := by
      refine ⟨(pt ⁻¹' O)ᶜ, ?_, by rw [compl_compl]; exact image_preimage_subset _ _⟩
      exact ((OnePoint.isOpen_def.1 hO).1 hO')
    obtain ⟨z, hz, hz'⟩ : ∃ z ∈ jordanOut (A ∪ B), z ∉ K := by
      by_contra hn
      push Not at hn
      exact b2 (hK.isBounded.subset hn)
    exact ⟨pt z, hKO ⟨z, hz', rfl⟩, z, hz, rfl⟩
  have hV : insert pole (pt '' jordanOut (A ∪ B)) = (pt '' (jordanIn (A ∪ B) ∪ (A ∪ B)))ᶜ := by
    ext z
    induction z using OnePoint.rec with
    | infty =>
      refine ⟨fun _ => ?_, fun _ => Or.inl rfl⟩
      rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty w e
    | coe z =>
      constructor
      · rintro (h1 | ⟨w, hw, e⟩)
        · exact absurd h1 (OnePoint.coe_ne_infty z)
        · rw [← OnePoint.coe_injective e]
          rintro ⟨w', hw', e'⟩
          rw [OnePoint.coe_injective e'] at hw'
          exact hw'.elim (fun h1 => disjoint_left.1 hdis h1 hw) fun h1 => hw.1 h1
      · intro h1
        by_cases h2 : z ∈ A ∪ B
        · exact absurd ⟨z, Or.inr h2, rfl⟩ h1
        · have h3 : z ∈ (A ∪ B)ᶜ := h2
          rw [hcov] at h3
          exact h3.elim (fun h4 => absurd ⟨z, Or.inl h4, rfl⟩ h1) fun h4 => Or.inr ⟨z, h4, rfl⟩
  refine ⟨pt '' jordanIn (A ∪ B), insert pole (pt '' jordanOut (A ∪ B)), ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ o1, n1.image _,
    c1.image _ OnePoint.continuous_coe.continuousOn⟩, ⟨?_, ⟨pole, Or.inl rfl⟩, ?_⟩, ?_, Or.inl rfl, ?_⟩
  · rw [hV]
    have h1 : jordanIn (A ∪ B) ∪ (A ∪ B) = closure (jordanIn (A ∪ B)) := by
      rw [closure_eq_self_union_frontier, (JordanSides hJ).2.2.2.2.2.2.2.1]
    rw [h1]
    exact (b1.isCompact_closure.image OnePoint.continuous_coe).isClosed.isOpen_compl
  · refine (c2.image _ OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert _ _) (insert_subset hpc subset_closure)
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ (h1 | ⟨w, hw, e⟩)
    · exact OnePoint.coe_ne_infty z h1
    · rw [OnePoint.coe_injective e] at hw; exact disjoint_left.1 hdis hz hw
  · rw [hV, ← eJ, image_union]
    ext z
    simp only [mem_union, mem_compl_iff, not_or]
    constructor
    · rintro (⟨w, hw, rfl⟩ | h1)
      · rintro ⟨w', hw', e⟩
        rw [OnePoint.coe_injective e] at hw'; exact hw.1 hw'
      · exact h1.2
    · intro h1
      by_cases h2 : z ∈ pt '' jordanIn (A ∪ B)
      · exact Or.inl h2
      · exact Or.inr ⟨h2, h1⟩

/-- **Two arcs with the same ends cut the sphere into two regions.** -/
theorem two_sides (hl : Loop a b) (hpa : p ∉ a.trace) (hpb : p ∉ b.trace) : ∃ U V : Region, IsRegion U ∧ IsRegion V ∧ Disjoint U V ∧
    p ∈ V ∧ U ∪ V = (a.trace ∪ b.trace)ᶜ := by
  obtain ⟨S, S', hS, hS', h1, h2, -, -, hp⟩ := to_pole p
  have hi : Function.Injective S := Function.LeftInverse.injective h1
  obtain ⟨hl', ta, tb, -⟩ := hl.map hS hi
  have hoff : ∀ T : Set Sph, p ∉ T → pole ∉ S '' T := fun T hT ⟨z, hz, e⟩ => hT (hi (e.trans hp.symm) ▸ hz)
  obtain ⟨U, V, hU, hV, hd, hpV, hun⟩ := two_sides_pole hl' (ta ▸ hoff _ hpa) (tb ▸ hoff _ hpb)
  have him : ∀ T : Set Sph, S' '' T = S ⁻¹' T := fun T => congrFun (image_eq_preimage_of_inverse h2 h1) T
  refine ⟨S ⁻¹' U, S ⁻¹' V, ⟨hU.1.preimage hS, him U ▸ hU.2.image _ hS'.continuousOn⟩, ⟨hV.1.preimage hS, him V ▸ hV.2.image _ hS'.continuousOn⟩,
    hd.preimage _, by rw [mem_preimage, hp]; exact hpV, ?_⟩
  rw [← preimage_union, hun, ta, tb, ← image_union, preimage_compl, preimage_image_eq _ hi]

/-- **The chart of a side.** -/
theorem strip_sides (hl : Loop a b) (hU : IsRegion U) (hfr : frontier U ⊆ a.trace ∪ b.trace) (hdis : Disjoint U (a.trace ∪ b.trace)) (hpU : p ∉ U)
    (hpa : p ∉ a.trace) (hpb : p ∉ b.trace) : frontier U = a.trace ∪ b.trace ∧ ∃ f, StripChart f U a.start a.finish ∧
      ((bank f .left = a.openTrace ∧ bank f .right = b.openTrace) ∨ (bank f .left = b.openTrace ∧ bank f .right = a.openTrace)) := by
  obtain ⟨S, S', hS, hS', h1, h2, sS, sS', hp⟩ := to_pole p
  have hi : Function.Injective S := Function.LeftInverse.injective h1
  have hi' : Function.Injective S' := Function.LeftInverse.injective h2
  obtain ⟨hl', ta, tb, oa, ob, e0, e1⟩ := hl.map hS hi
  have hoff : ∀ T : Set Sph, p ∉ T → pole ∉ S '' T := fun T hT ⟨z, hz, e⟩ => hT (hi (e.trans hp.symm) ▸ hz)
  let Ψ : Sph ≃ₜ Sph := ⟨⟨S, S', h1, h2⟩, hS, hS'⟩
  have hfS : frontier (S '' U) = S '' frontier U := (Ψ.image_frontier U).symm
  have back : ∀ T : Set Sph, S' '' (S '' T) = T := fun T => by rw [← image_comp, show S' ∘ S = id from funext h1, image_id]
  have hSo : IsOpen (S '' U) := (Ψ.isOpen_image (s := U)).2 hU.1
  obtain ⟨g1, f, hf, hb⟩ := N60_4Fin.jordan_strip (U := S '' U) hl'.sa hl'.sb hl'.start hl'.finish hl'.off (ta ▸ hoff _ hpa) (tb ▸ hoff _ hpb)
    ⟨hSo, hU.2.image _ hS.continuousOn⟩ (hoff _ hpU) (by rw [hfS, ta, tb, ← image_union]; exact image_mono hfr)
    (by rw [ta, tb, ← image_union]; exact (disjoint_image_iff hi).2 hdis)
  refine ⟨?_, S' ∘ f, ?_, ?_⟩
  · rw [hfS, ta, tb, ← image_union] at g1
    exact hi.image_injective g1
  · have := sS'.strip hf
    rwa [back, e0, e1, h1, h1] at this
  · unfold bank at hb ⊢
    rw [image_comp, image_comp]
    refine hb.imp (fun h => ?_) fun h => ?_ <;> rw [h.1, h.2, oa, ob, back, back] <;> exact ⟨rfl, rfl⟩

end IGBlueprint.Lib.N64_5Fin
