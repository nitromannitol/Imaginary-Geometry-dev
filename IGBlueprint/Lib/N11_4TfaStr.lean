import IGBlueprint.Lib.N11_4TfaClk

/-! # Node 11.4, the third gate: the clauses of the near flanks, without labels

`Strand J H Q ε F s τ T`: one flank as a path from the end. Up to the time `s` it lies in `H`; `τ` is its first visit of the level `20L`; from `s` to `T` it
is a central arc; after `T` it stays beyond `15L`. `Room`: distances between the fixed sets. From a strand on each side and `Room` follow `Flk` (`flk_of`),
`Alike` (`alike_of`), and what the key does not see (`unseen`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

local notation "I" => unitInterval

/-- One flank as a path from the end, in the coordinates of the shields. -/
structure Strand (J : Junction) (H Q : Set Sph) (ε : ℝ) (F : ℝ → Sph) (s τ T : ℝ) : Prop where
  cont : ContinuousOn F I
  inj : InjOn F I
  half : ∀ u ∈ I, F u ∈ closure half
  start : F 0 = endPt J
  fin : F 1 = farPt J
  s0 : 0 ≤ s
  sτ : s ≤ τ
  τT : τ ≤ T
  T1 : T ≤ 1
  reach : ∀ u ∈ Ico 0 τ, F u ∈ lev J 20
  top : F τ ∈ extendedLevel J.e (-(20 * J.L))
  early : ∀ u ∈ Icc 0 s, F u ∈ H
  arc : ∀ u ∈ Icc s T, F u ∈ cap J 20 → F u ∈ Q
  far : ∀ u ∈ Icc T 1, F u ∉ lev J 15
  tip : F T ∉ lev J 20
  late : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → F u ∉ lev J 8 → F v ∉ lev J 6
  sep : ∀ a b c, s ≤ a → a ≤ b → b ≤ c → c ≤ T → F a ∈ cap J 8 → F b ∉ lev J 11 → F c ∈ cap J 20 → 2 * ε ≤ rdist J (F c) (F a)

/-- Distances between the fixed sets. -/
structure Room (J : Junction) (N : Set Sph) (Q : Side → Set Sph) (ε : ℝ) : Prop where
  pos : 0 < J.L
  low : ∀ p ∈ cap J 20, p ∉ lev J 6 → ∀ q ∈ N, 2 * ε ≤ rdist J p q
  sides : ∀ t t', t ≠ t' → ∀ p ∈ Q t, ∀ q ∈ Q t', 2 * ε ≤ rdist J p q
  disj : ∀ t t', t ≠ t' → Disjoint (Q t) (Q t')

namespace Strand

variable {J : Junction} {H Q : Set Sph} {ε : ℝ} {F : ℝ → Sph} {s τ T : ℝ} (S : Strand J H Q ε F s τ T)
include S

theorem τI : τ ∈ I := ⟨S.s0.trans S.sτ, S.τT.trans S.T1⟩
theorem sI : s ∈ I := ⟨S.s0, S.sτ.trans S.τI.2⟩
theorem TI : T ∈ I := ⟨S.τI.1.trans S.τT, S.T1⟩

theorem ne_far {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : F u ≠ farPt J := fun h => h1.ne (S.inj ⟨h0, h1.le⟩ I1 (h.trans S.fin.symm))

theorem top' : F τ ∈ cap J 20 ∧ F τ ∉ lev J 20 := by
  have h := (mem_level J).1 S.top
  exact ⟨⟨h.1, h.2.le⟩, fun k => ((mem_lev J).1 k).2.ne h.2⟩

theorem near {u : ℝ} (hu : u ∈ Icc 0 τ) : F u ∈ cap J 20 := by
  rcases hu.2.eq_or_lt with h | h
  · rw [h]; exact S.top'.1
  · exact lev_cap J _ (S.reach u ⟨hu.1, h⟩)

theorem sτ' (hH : H ⊆ lev J 5) (hL : 0 < J.L) : s < τ := S.sτ.lt_of_ne fun h =>
  S.top'.2 (lev_mono hL (by norm_num) (hH (h ▸ S.early s ⟨S.s0, le_rfl⟩)))

theorem on_arc {u : ℝ} (h : s ≤ u) (h' : u ≤ τ) : F u ∈ Q := S.arc u ⟨h, h'.trans S.τT⟩ (S.near ⟨S.s0.trans h, h'⟩)

theorem cover {u : ℝ} (hu : u ∈ Icc 0 τ) : F u ∈ H ∪ Q := (le_total u s).imp (fun h => S.early u ⟨hu.1, h⟩) fun h => S.on_arc h hu.2

/-- After a visit of the level `8L` the flank is on its central arc. -/
theorem after (hH : H ⊆ lev J 5) (hL : 0 < J.L) {u : ℝ} (hu : 0 ≤ u) (h : F u ∉ lev J 8) : s ≤ u := by
  by_contra k
  exact h (lev_mono hL (by norm_num) (hH (S.early u ⟨hu, (not_le.1 k).le⟩)))

end Strand

variable {J : Junction} {N : Set Sph} {H Q : Side → Set Sph} {ε : ℝ} {F : Side → ℝ → Sph} {s τ T : Side → ℝ}

theorem trace_seg {F : ℝ → Sph} {a b : ℝ} (hF : ContinuousOn F I) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : (seg F a b).trace = F '' Icc a b := by
  rw [seg_trace hF ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩, uIcc_of_le hab]

/-- The end of a path in a closed level. -/
theorem first_cap (J : Junction) {F : ℝ → Sph} (hF : ContinuousOn F I) {u a : ℝ} (hu : u ∈ I) (h0 : F 0 = endPt J) (h : ∀ v ∈ Ico 0 u, F v ∈ lev J a) :
    F u ∈ cap J a := by
  rcases hu.1.eq_or_lt with h1 | h1
  · rw [← h1, h0]; exact lev_cap J _ (N11_4Rfl.end_near _ _)
  · have hw : ContinuousWithinAt F (Ico 0 u) u := (hF u hu).mono fun v hv => ⟨hv.1, hv.2.le.trans hu.2⟩
    have hs : F '' Ico 0 u ⊆ cap J a := by rintro _ ⟨v, hv, rfl⟩; exact lev_cap J a (h v hv)
    refine closure_minimal hs (cap_closed J a) (hw.mem_closure_image ?_)
    rw [closure_Ico h1.ne]; exact ⟨h1.le, le_rfl⟩

section
variable (R : Room J N Q ε) (hN : N ⊆ lev J 5) (hH : ∀ t, H t ⊆ N) (S : ∀ t, Strand J (H t) (Q t) ε (F t) (s t) (τ t) (T t))
include R hN hH S

/-- A point of a flank after a visit of the level `11L` is far from the core. -/
theorem far_core (t : Side) {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ T t) (h11 : F t b ∉ lev J 11) (h20 : F t c ∈ cap J 20) :
    ∀ q ∈ core J N (fun t => seg (F t) 0 (τ t)), 2 * ε ≤ rdist J (F t c) q := by
  have hL := R.pos
  have hH' : ∀ t, H t ⊆ lev J 5 := fun t => (hH t).trans hN
  have h8 : F t b ∉ lev J 8 := fun h => h11 (lev_mono hL (by norm_num) h)
  have hsb := (S t).after (hH' t) hL hb h8
  have hcI : c ∈ I := ⟨hb.trans hbc, hc.trans (S t).T1⟩
  have h6 : F t c ∉ lev J 6 := (S t).late b ⟨hb, hbc.trans hcI.2⟩ c hcI hbc h8
  have hQ : F t c ∈ Q t := (S t).arc c ⟨hsb.trans hbc, hc⟩ h20
  rintro q (hq | hq)
  · exact R.low _ h20 h6 q hq
  · obtain ⟨t', hq⟩ := mem_iUnion.1 hq
    have P := S t'
    have h0 : 0 < τ t' := P.s0.trans_lt (P.sτ' (hH' t') hL)
    obtain ⟨u, hu, rfl, hv⟩ := (mem_first J P.cont P.inj le_rfl h0 P.τI.2).1 hq
    by_cases ht : t = t'
    · subst ht
      rcases le_total u (s t) with h | h
      · exact R.low _ h20 h6 _ (hH t (P.early u ⟨hu.1, h⟩))
      · have hub : u ≤ b := by
          by_contra k
          exact h8 (hv b ⟨hb, not_le.1 k⟩)
        refine P.sep u b c h hub hbc hc ?_ h11 h20
        exact first_cap J P.cont ⟨hu.1, hu.2.trans P.τI.2⟩ P.start hv
    · rcases P.cover hu with h | h
      · exact R.low _ h20 h6 _ (hH t' h)
      · exact R.sides t t' ht _ hQ _ h

/-- **The clauses of the near flanks.** -/
theorem flk_of : Flk J N Q ε fun t => seg (F t) 0 (τ t) := by
  have hL := R.pos
  have hH' : ∀ t, H t ⊆ lev J 5 := fun t => (hH t).trans hN
  have h0 : ∀ t, 0 < τ t := fun t => (S t).s0.trans_lt ((S t).sτ' (hH' t) hL)
  have clk := fun t => run_seg (S t).cont (S t).inj le_rfl (h0 t) (S t).τI.2
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t p hp => ?_⟩
  · obtain ⟨θ, h1, h2, h3, h4, h5, h6⟩ := clk t
    intro u hu v hv e
    rw [h6 u hu, h6 v hv] at e
    have k := fun {w} (hw : w ∈ I) => (⟨(h2 hw).1, (h2 hw).2.trans (S t).τI.2⟩ : θ w ∈ I)
    exact h1.injOn hu hv ((S t).inj (k hu) (k hv) e)
  · exact (seg_ends (S t).cont I0 (S t).τI).1.trans (S t).start
  · show (seg (F t) 0 (τ t)).finish ∈ _
    rw [(seg_ends (S t).cont I0 (S t).τI).2]; exact (S t).top
  · obtain ⟨θ, h1, h2, h3, h4, h5, h6⟩ := clk t
    intro u hu
    have hu' : u ∈ I := ⟨hu.1, hu.2.le⟩
    show (seg (F t) 0 (τ t)).run u ∈ _
    rw [h6 u hu']
    exact (S t).reach _ ⟨(h2 hu').1, by rw [← h5]; exact h1 hu' I1 hu.2⟩
  · rw [trace_seg (S t).cont le_rfl (h0 t).le (S t).τI.2]
    rintro _ ⟨u, hu, rfl⟩
    exact (S t).half u ⟨hu.1, hu.2.trans (S t).τI.2⟩
  · rw [trace_seg (S t).cont le_rfl (h0 t).le (S t).τI.2]
    rintro _ ⟨u, hu, rfl⟩
    exact ((S t).cover hu).imp (fun h => hH t h) id
  · obtain ⟨θ, h1, h2, h3, h4, h5, h6⟩ := clk t
    intro u hu v hv huv
    show (seg (F t) 0 (τ t)).run u ∉ _ → (seg (F t) 0 (τ t)).run v ∈ _ ∧ (seg (F t) 0 (τ t)).run v ∉ _
    rw [h6 u hu, h6 v hv]
    intro h
    have h7 := (h1.le_iff_le hu hv).2 huv
    exact ⟨(S t).on_arc (((S t).after (hH' t) hL (h2 hu).1 h).trans h7) (h2 hv).2,
      (S t).late _ ⟨(h2 hu).1, (h2 hu).2.trans (S t).τI.2⟩ _ ⟨(h2 hv).1, (h2 hv).2.trans (S t).τI.2⟩ h7 h⟩
  · obtain ⟨v, hv, u, hu, rfl, h⟩ := mem_last J (S t).cont (S t).inj le_rfl (h0 t) (S t).τI.2 hp
    exact far_core R hN hH S t hv.1 hu.1 (hu.2.trans (S t).τT) h ((S t).near ⟨hv.1.trans hu.1, hu.2⟩)

/-- **The near flanks of the record look the same.** -/
theorem alike_of : Alike J N (fun t => seg (F t) 0 (τ t)) (fun t => seg (F t) (s t) (τ t)) := by
  have hL := R.pos
  have hH' : ∀ t, H t ⊆ lev J 5 := fun t => (hH t).trans hN
  have h0 : ∀ t, s t < τ t := fun t => (S t).sτ' (hH' t) hL
  have h0' : ∀ t, 0 < τ t := fun t => (S t).s0.trans_lt (h0 t)
  have low : ∀ t, ∀ u ∈ Icc 0 (s t), F t u ∈ lev J 5 := fun t u hu => hH' t ((S t).early u hu)
  -- traces
  have tr : ∀ t, N ∪ (seg (F t) (s t) (τ t)).trace = N ∪ (seg (F t) 0 (τ t)).trace := fun t => by
    rw [trace_seg (S t).cont le_rfl (h0' t).le (S t).τI.2, trace_seg (S t).cont (S t).s0 (S t).sτ (S t).τI.2]
    refine Subset.antisymm (union_subset_union_right _ (image_mono (Icc_subset_Icc_left (S t).s0))) ?_
    rintro p (hp | ⟨u, hu, rfl⟩)
    · exact Or.inl hp
    · rcases le_total u (s t) with h | h
      · exact Or.inl (hH t ((S t).early u ⟨hu.1, h⟩))
      · exact Or.inr ⟨u, ⟨h, hu.2⟩, rfl⟩
  have fr : ∀ t, N ∪ first J (seg (F t) (s t) (τ t)) = N ∪ first J (seg (F t) 0 (τ t)) := fun t => by
    ext p
    refine or_congr_right' fun hp => ?_
    rw [mem_first J (S t).cont (S t).inj le_rfl (h0' t) (S t).τI.2, mem_first J (S t).cont (S t).inj (S t).s0 (h0 t) (S t).τI.2]
    constructor
    · rintro ⟨u, hu, e, h⟩
      refine ⟨u, ⟨(S t).s0.trans hu.1, hu.2⟩, e, fun v hv => ?_⟩
      rcases le_total v (s t) with h1 | h1
      · exact lev_mono hL (by norm_num) (low t v ⟨hv.1, h1⟩)
      · exact h v ⟨h1, hv.2⟩
    · rintro ⟨u, hu, rfl, h⟩
      rcases le_total u (s t) with h1 | h1
      · exact absurd (hH t ((S t).early u ⟨hu.1, h1⟩)) hp
      · exact ⟨u, ⟨h1, hu.2⟩, rfl, fun v hv => h v ⟨(S t).s0.trans hv.1, hv.2⟩⟩
  have fin : ∀ t, (seg (F t) (s t) (τ t)).finish = (seg (F t) 0 (τ t)).finish := fun t => by
    rw [(seg_ends (S t).cont (S t).sI (S t).τI).2, (seg_ends (S t).cont I0 (S t).τI).2]
  have dist : ∀ {A B : Side → Set Sph}, (∀ t, N ∪ A t = N ∪ B t) → N ∪ ⋃ t, A t = N ∪ ⋃ t, B t := fun h => by
    rw [union_iUnion, union_iUnion]; exact iUnion_congr h
  refine ⟨?_, ?_, fun t => ?_⟩
  · unfold cut on
    rw [union_assoc, union_assoc]
    refine congrArg (halfᶜ ∪ ·) (dist fun t => ?_)
    rw [← union_assoc, ← union_assoc]
    show N ∪ (seg (F _) (s _) (τ _)).trace ∪ outArc J t (seg (F _) (s _) (τ _)).finish = _
    rw [tr, fin]
  · exact dist fr
  · ext p
    show p ∈ front J (seg (F t) (s t) (τ t)) ↔ p ∈ front J (seg (F t) 0 (τ t))
    rw [mem_front J (S t).cont (S t).inj le_rfl (h0' t) (S t).τI.2, mem_front J (S t).cont (S t).inj (S t).s0 (h0 t) (S t).τI.2]
    constructor
    · rintro ⟨u, hu, e, h, v, hv, hv8⟩
      refine ⟨u, ⟨(S t).s0.trans hu.1, hu.2⟩, e, fun v hv => ?_, v, ⟨(S t).s0.trans hv.1, hv.2⟩, hv8⟩
      rcases le_total v (s t) with h1 | h1
      · exact lev_mono hL (by norm_num) (low t v ⟨hv.1, h1⟩)
      · exact h v ⟨h1, hv.2⟩
    · rintro ⟨u, hu, e, h, v, hv, hv8⟩
      have h1 := (S t).after (hH' t) hL hv.1 hv8
      exact ⟨u, ⟨h1.trans hv.2, hu.2⟩, e, fun v hv => h v ⟨(S t).s0.trans hv.1, hv.2⟩, v, ⟨h1, hv.2⟩, hv8⟩

/-- **What the key does not see of a flank.** -/
theorem unseen (t : Side) {u : ℝ} (hu : u ∈ I) (h15 : F t u ∈ lev J 15) :
    F t u ∈ (seg (F t) 0 (τ t)).trace ∪ str J N ε (fun t => seg (F t) 0 (τ t)) \ lev J 6 := by
  have hL := R.pos
  have hH' : ∀ t, H t ⊆ lev J 5 := fun t => (hH t).trans hN
  have P := S t
  have h0 : ∀ t, 0 ≤ τ t := fun t => (S t).τI.1
  rw [trace_seg P.cont le_rfl (h0 t) P.τI.2]
  rcases le_or_gt u (τ t) with h | h
  · exact Or.inl ⟨u, ⟨hu.1, h⟩, rfl⟩
  have huT : u ≤ T t := by
    by_contra k
    exact P.far u ⟨(not_le.1 k).le, hu.2⟩ h15
  -- the first time after `u` at the level `20L`
  set A : Set ℝ := Icc u (T t) ∩ (F t) ⁻¹' (lev J 20)ᶜ with hA
  have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset
    ((P.cont.mono (Icc_subset_Icc hu.1 P.T1)).preimage_isClosed_of_isClosed isClosed_Icc (lev_open J 20).isClosed_compl) inter_subset_left
  have hAn : A.Nonempty := ⟨T t, ⟨huT, le_rfl⟩, P.tip⟩
  set w := sInf A with hw
  have wA : w ∈ A := hAc.sInf_mem hAn
  have bef : ∀ v ∈ Ico u w, F t v ∈ lev J 20 := fun v hv => by
    by_contra k
    exact absurd (csInf_le hAc.bddBelow ⟨⟨hv.1, hv.2.le.trans wA.1.2⟩, k⟩) (not_le.2 hv.2)
  have huw : u < w := wA.1.1.lt_of_ne fun e => wA.2 (e ▸ lev_mono hL (by norm_num) h15)
  have hcap : ∀ v ∈ Icc u w, F t v ∈ cap J 20 := fun v hv => by
    rcases hv.2.eq_or_lt with rfl | hlt
    · have hc : ContinuousWithinAt (F t) (Ico u w) w := (P.cont w ⟨hu.1.trans wA.1.1, wA.1.2.trans P.T1⟩).mono fun v hv =>
        ⟨hu.1.trans hv.1, hv.2.le.trans (wA.1.2.trans P.T1)⟩
      have hs : F t '' Ico u w ⊆ cap J 20 := by rintro _ ⟨v, hv, rfl⟩; exact lev_cap J 20 (bef v hv)
      refine closure_minimal hs (cap_closed J 20) (hc.mem_closure_image ?_)
      rw [closure_Ico huw.ne]; exact ⟨huw.le, le_rfl⟩
    · exact lev_cap J _ (bef v ⟨hv.1, hlt⟩)
  have h11 : F t (τ t) ∉ lev J 11 := fun k => P.top'.2 (lev_mono hL (by norm_num) k)
  have h8 : F t (τ t) ∉ lev J 8 := fun k => P.top'.2 (lev_mono hL (by norm_num) k)
  have hvI : ∀ v ∈ Icc u w, v ∈ I := fun v hv => ⟨hu.1.trans hv.1, hv.2.trans (wA.1.2.trans P.T1)⟩
  have h6 : ∀ v ∈ Icc u w, F t v ∉ lev J 6 := fun v hv => P.late _ P.τI v (hvI v hv) (h.le.trans hv.1) h8
  have hx : ∀ x ∈ Icc (0 : ℝ) 1, u + (w - u) * x ∈ Icc u w := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  refine Or.inr ⟨⟨fun x => F t (u + (w - u) * x), ?_, ?_, ?_, fun x hx' => ?_⟩, h6 u ⟨le_rfl, huw.le⟩⟩
  · exact P.cont.comp (by fun_prop) fun x hx' => hvI _ (hx x hx')
  · show F t (u + (w - u) * 0) = _
    rw [mul_zero, add_zero]
  · show F t (u + (w - u) * 1) ∉ _
    rw [mul_one, add_sub_cancel]; exact wA.2
  · set v := u + (w - u) * x with hv
    have hvw := hx x hx'
    have hvT : v ≤ T t := hvw.2.trans wA.1.2
    refine ⟨P.half v (hvI v hvw), (hcap v hvw).1, fun t' => ?_, far_core R hN hH S t (h0 t) (h.le.trans hvw.1) hvT h11 (hcap v hvw)⟩
    show F t v ∉ (seg (F t') 0 (τ t')).trace
    rw [trace_seg (S t').cont le_rfl (h0 t') (S t').τI.2]
    rintro ⟨y, hy, e⟩
    by_cases ht : t' = t
    · subst ht
      have := P.inj ⟨hy.1, hy.2.trans P.τI.2⟩ (hvI v hvw) e
      linarith [hy.2, hvw.1]
    · have hvQ : F t v ∈ Q t := P.arc v ⟨P.sτ.trans (h.le.trans hvw.1), hvT⟩ (hcap v hvw)
      rcases (S t').cover hy with k | k
      · exact h6 v hvw (lev_mono hL (by norm_num) (hH' t' (e ▸ k)))
      · exact disjoint_left.1 (R.disj t' t ht) k (e ▸ hvQ)

end

end IGBlueprint.Lib.N11_4Tfa
