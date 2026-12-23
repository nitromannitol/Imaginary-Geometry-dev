import IGBlueprint.Lib.N78_MhdOrd

/-!
# Node 78.1, `flowPart_misses`: where the points of the moving path are

`Seat`: the moving path `B` beside the held line `A`, with all plane data of `A`. `Seat.locate`: a point of `B` in the open strip is a contact of
the two walls, or in the piece of `B` in a complete disk, or on `B` after the entrance of the last disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Mhd

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N79_1RulHld (Arm Tame dev)
open IGBlueprint.Lib.N79_1Rul (complete IsLast)
open IGBlueprint.Lib.N79_1Cross (ext)

variable {I : AnnularCut} {A B : Curve} {second : Bool} {f g : ℝ → ℂ} {e e' s₀ s₀' H Y Y' ρ σ : ℝ}

/-- The moving path beside the held line. -/
structure Seat (I : AnnularCut) (A : Curve) (second : Bool) (B : Curve) (f g : ℝ → ℂ) (e e' s₀ s₀' H Y Y' ρ σ : ℝ) : Prop where
  stage : N79_1RulPas.Stage I A second f g e e' s₀ s₀' H Y Y' ρ σ
  arm : ∃ y, Arm B (if second then I.force else I.driver) I.modulus y
  near : B.trace ⊆ closure (pt '' I.gap A second)

theorem seat_data {a b c : Passage} (ha : ProperLine a.pos) (hb : ProperLine b.pos) (Ia : a.I = univ) (Ib : b.I = univ)
    (h1 : a.lower b) (h2 : b.lower c) (n1 : ¬ a.sharedAny b) :
    range b.pos ⊆ closure (upSet a.pos ∩ downSet c.pos) := by
  rintro _ ⟨t, rfl⟩
  have h3 := N79_1RulSty.mem_gap ha hb Ia Ib h1 n1 (z := b.pos t) ((mem_closure_upSet ha).1 (h1.2.2.2 ⟨t, rfl⟩))
    ((mem_closure_downSet hb).1 (hb.subset_closure_sides ⟨t, rfl⟩).2)
  exact closure_mono (inter_subset_inter_right _ h2.1) h3

/-- **An ordered pair has all plane data.** -/
theorem exists_seat (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) :
    I.separated ∧ Tame I A second ∧ (∃ y, Arm A (if !second then I.force else I.driver) I.modulus y) ∧
      ∃ f g e e' s₀ s₀' H Y Y' ρ σ, Seat I A second B f g e e' s₀ s₀' H Y Y' ρ σ := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  cases second
  · have o : I.ordered (B, A) := o
    obtain ⟨P, Q⟩ := arms_of hm o
    have hs := separated_of hI o
    have hT := tame_second hI o
    obtain ⟨f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := N79_1RulPas.exists_stage hs Q hT
    refine ⟨hs, hT, ⟨_, Q⟩, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S, ⟨_, P⟩, fun x hx => ?_⟩
    obtain ⟨t, ht, rfl⟩ := hx
    rw [P.run_pt ht]
    refine N79_1RulHld.closure_pt.2 ?_
    have h1 := (o.2.2 (-1)).2
    rw [show (-1 + 1 : ℤ) = 0 by norm_num] at h1
    have h2 := (o.2.2 0).1
    rw [translate_zero, translate_zero] at h2
    rw [translate_zero] at h1
    have h3 := seat_data (N29_2.properLine_deck Q.proper (-1)) P.proper rfl rfl h1.1 h2 h1.2.2
    exact h3 ⟨t, N79_1RulHld.Arm.ext_mid ht⟩
  · have o : I.ordered (A, B) := o
    obtain ⟨P, Q⟩ := arms_of hm o
    have hs := separated_of hI o
    have hT := tame_first o
    obtain ⟨f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := N79_1RulPas.exists_stage hs P hT
    refine ⟨hs, hT, ⟨_, P⟩, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S, ⟨_, Q⟩, fun x hx => ?_⟩
    obtain ⟨t, ht, rfl⟩ := hx
    rw [Q.run_pt ht]
    refine N79_1RulHld.closure_pt.2 ?_
    obtain ⟨h1, h2, h3, -⟩ := o.2.2 0
    rw [translate_zero, translate_zero] at h1 h3
    rw [translate_zero, zero_add] at h2
    have h3 := seat_data P.proper Q.proper rfl rfl h1 h2 h3
    exact h3 ⟨t, N79_1RulHld.Arm.ext_mid ht⟩

/-- A disk whose closure meets the outer edge has its exit there. -/
theorem last_of (S : N79_1RulPas.Stage I A second f g e e' s₀ s₀' H Y Y' ρ σ) {D : Chamber} (hD : D ∈ I.disks A second)
    (h : (closure D.U ∩ I.oneEdge).Nonempty) : IsLast I A second D := by
  refine ⟨hD, ?_⟩
  obtain ⟨U, W, hUD, hUW, hUs, hUG, hc⟩ := S.read_disk hD
  have hD' := hD
  rw [S.disks] at hD'
  obtain ⟨-, hm, -, hx, hy⟩ := hD'
  refine hy.resolve_right fun hy => ?_
  have hcl := N79_1Rul.Nea.ends_closure hm
  rcases hc with ⟨s, s', hR, rfl⟩ | hc
  · obtain ⟨x, h1, w, hw, rfl⟩ := h
    have hw : w.re = I.modulus := hw
    have h1 : w ∈ closure W := N79_1RulHld.closure_pt.1 (hUD ▸ h1)
    have h2 : w.re ≤ ρ := closure_minimal (S.two.room_facts hR).left (isClosed_le Complex.continuous_re continuous_const) h1
    linarith [S.two.ρM]
  · obtain ⟨t, ht0, htK, ht⟩ := S.contact hx
    obtain ⟨t', ht0', htK', ht'⟩ := S.contact hy.1
    have c1 := hc t (closure_mono hUW (N79_1RulHld.closure_pt.1 (by rw [← ht, ← hUD]; exact hcl.1))) htK
    have c2 := hc t' (closure_mono hUW (N79_1RulHld.closure_pt.1 (by rw [← ht', ← hUD]; exact hcl.2))) htK'
    have h3 := hy.2
    rw [ht, ht', c1, c2] at h3
    exact lt_irrefl _ h3

namespace Seat

variable (S : Seat I A second B f g e e' s₀ s₀' H Y Y' ρ σ)
include S

/-- The moving path up to a time before its end is a walk. -/
theorem walk {u : ℝ} (hu0 : 0 < u) (hu : u < 1) : N79_1RulMov.Walk I A second (B.part 0 u) := by
  obtain ⟨y, P⟩ := S.arm
  refine ⟨fun a ha b hb hab => ?_, ?_, ?_⟩
  · rw [N1_1.part_run B ⟨hu0.le, hu.le⟩ ha, N1_1.part_run B ⟨hu0.le, hu.le⟩ hb] at hab
    have key : ∀ v ∈ Icc (0 : ℝ) 1, u * v ∈ Icc (0 : ℝ) 1 := fun v hv =>
      ⟨mul_nonneg hu0.le hv.1, (mul_le_of_le_one_right hu0.le hv.2).trans hu.le⟩
    exact mul_left_cancel₀ hu0.ne' (P.simple (key a ha) (key b hb) hab)
  · rw [N1_1J.part_start]
    refine P.start.trans ?_
    unfold AnnularCut.start; cases second <;> rfl
  · rw [N60_4Fin.part_tr B le_rfl hu0.le hu.le]
    rintro _ ⟨t, ht, rfl⟩
    have hI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hu.le⟩
    refine ⟨S.near ⟨t, hI, rfl⟩, ?_⟩
    have h2 : (value (B.run t)).re < I.modulus := lt_of_le_of_ne (P.re t hI).2 fun h => by
      have := P.edge t hI h; linarith [ht.2]
    rw [P.run_pt hI]
    rcases (P.re t hI).1.eq_or_lt with h | h
    · exact Or.inr ⟨_, h.symm, rfl⟩
    · exact Or.inl ⟨_, ⟨h, h2⟩, rfl⟩

/-- **Where the points of the moving path are.** -/
theorem locate {D₀ : Chamber} (hD₀ : IsLast I A second D₀) {ζ : ℂ} (hζ : ζ ∈ I.openStrip) (h : pt ζ ∈ B.trace) :
    pt ζ ∈ (I.pieces A second).1.trace ∩ (I.pieces A second).2.trace ∨ (∃ D ∈ complete I A second, pt ζ ∈ (D.piece B).trace) ∨
      pt ζ ∈ (B.after (B.through {D₀.enter})).trace := by
  obtain ⟨y, P⟩ := S.arm
  have T := S.stage.two
  obtain ⟨t, ht, he⟩ := h
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h1 => by
    rw [h1, show B.run 1 = _ from P.finish] at he
    have h2 := congrArg Complex.re (N79_1RulHld.pt_emb.injective he)
    simp at h2; linarith [hζ.2]
  -- a time close to the end
  obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ : ∃ u ∈ Ioo t 1, ρ < (value (B.run u)).re := by
    have h1 : ContinuousAt (fun u => (ext B u).re) 1 := (Complex.continuous_re.comp P.proper.cont).continuousAt
    have h2 : ∀ᶠ u in 𝓝 (1 : ℝ), ρ < (ext B u).re := h1.eventually (lt_mem_nhds (by
      show ρ < (ext B 1).re; rw [P.ext_right le_rfl]; simpa using T.ρM))
    obtain ⟨a, ha, h3⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (nhdsWithin_le_nhds h2 : ∀ᶠ u in 𝓝[≤] (1 : ℝ), ρ < (ext B u).re)
    obtain ⟨u, hu, hu'⟩ := exists_between (max_lt ht1 ha)
    refine ⟨u, ⟨(le_max_left _ _).trans_lt hu, hu'⟩, ?_⟩
    have h4 := h3 ⟨(le_max_right _ _).trans_lt hu, hu'.le⟩
    have h5 : u ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans ((le_max_left _ _).trans hu.le), hu'.le⟩
    rwa [mem_ofPred_eq, N79_1RulHld.Arm.ext_mid h5] at h4
  have hu0 : 0 < u := ht.1.trans_lt hu1
  have hL := S.walk hu0 hu2
  have hLf : (B.part 0 u).run 1 = B.run u := N1_1J.part_finish B 0 u
  have hfar : ρ < (value ((B.part 0 u).run 1)).re := by rw [hLf]; exact hu3
  obtain ⟨hit, ord⟩ := S.stage.visit hL (Or.inl hfar)
  -- the same in the times of `B`
  have hsub : (B.part 0 u).trace = B.run '' Icc 0 u := N60_4Fin.part_tr B le_rfl hu0.le hu2.le
  have hrun : ∀ v ∈ Icc (0 : ℝ) 1, (B.part 0 u).run v = B.run (u * v) := fun v hv => by
    exact N1_1.part_run B ⟨hu0.le, hu2.le⟩ hv
  set F := dev f s₀ H
  set K := dev g s₀' H
  set τ : Sph → ℝ := fun x => B.firstTime {x}
  have hitB : ∀ s, 0 ≤ s → F s ∈ range K → τ (pt (F s)) ∈ Icc 0 u ∧ B.run (τ (pt (F s))) = pt (F s) := fun s hs hK => by
    have h1 := hit s hs hK
    rw [hsub] at h1
    obtain ⟨v, hv, h2⟩ := h1
    have h3 : τ (pt (F s)) = v := by rw [← h2]; exact N79_1RulMov.first_eq P.simple ⟨hv.1, hv.2.trans hu2.le⟩
    rw [h3]; exact ⟨hv, h2⟩
  have ordB : ∀ s s', 0 ≤ s → s < s' → F s ∈ range K → F s' ∈ range K → τ (pt (F s)) < τ (pt (F s')) := fun s s' h1 h2 h3 h4 => by
    have h5 := ord s s' h1 h2 h3 h4
    have back : ∀ r, 0 ≤ r → F r ∈ range K → τ (pt (F r)) = u * (B.part 0 u).firstTime {pt (F r)} := fun r hr hrK => by
      obtain ⟨v1, v2⟩ := N17_2Step.firstTime_spec (hit r hr hrK)
      rw [hrun _ v1] at v2
      have h6 : u * (B.part 0 u).firstTime {pt (F r)} ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hu0.le v1.1, (mul_le_of_le_one_right hu0.le v1.2).trans hu2.le⟩
      exact P.simple (Icc_subset_Icc_right hu2.le (hitB r hr hrK).1) h6 ((hitB r hr hrK).2.trans v2.symm)
    rw [back s h1 h3, back s' (h1.trans h2.le) h4]
    exact mul_lt_mul_of_pos_left h5 hu0
  -- the contact times
  set Z : Set ℝ := Icc (0 : ℝ) u ∩ (fun t => value (B.run t)) ⁻¹' (range F ∩ range K) with hZ
  have hcB : ContinuousOn (fun t => value (B.run t)) (Icc 0 u) := by
    refine P.proper.cont.continuousOn.congr fun v hv => ?_
    exact (N79_1RulHld.Arm.ext_mid ⟨hv.1, hv.2.trans hu2.le⟩).symm
  have hZc : IsClosed Z := hcB.preimage_isClosed_of_isClosed isClosed_Icc ((N79_1RulPas.closed_line T.pF).inter (N79_1RulPas.closed_line T.pK))
  have at_ : ∀ x ∈ Z, ∃ s, 0 ≤ s ∧ F s ∈ range K ∧ B.run x = pt (F s) ∧ τ (pt (F s)) = x := by
    rintro x ⟨hx, ⟨s, hs⟩, hK⟩
    have hs : F s = value (B.run x) := hs
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hu2.le⟩
    have hr : B.run x = pt (F s) := by rw [P.run_pt hxI, hs]
    refine ⟨s, ?_, by rw [hs]; exact hK, hr, by rw [← hr]; exact N79_1RulMov.first_eq P.simple hxI⟩
    by_contra h1
    have h2 := T.neg s (not_le.1 h1)
    rw [hs] at h2
    exact absurd (P.re x hxI).1 (not_le.2 h2)
  have mem : ∀ s, 0 ≤ s → F s ∈ range K → τ (pt (F s)) ∈ Z := fun s hs hsK => by
    obtain ⟨h1, h2⟩ := hitB s hs hsK
    exact ⟨h1, by rw [mem_preimage, h2]; exact ⟨⟨s, rfl⟩, hsK⟩⟩
  by_cases htZ : t ∈ Z
  · obtain ⟨s, hs, hsK, hr, -⟩ := at_ t htZ
    left; rw [← he, hr]; exact S.stage.contact_mem hs hsK
  right
  have z0 : (0 : ℝ) ∈ Z := by
    have h1 : F 0 = value (B.run 0) := by
      rw [show B.run 0 = (B.part 0 u).start from (N1_1J.part_start B 0 u).symm, hL.2.1, S.stage.start]
      show dev f s₀ H 0 = _; rw [N79_1RulHld.dev_left le_rfl]; simp [value, pt]
    exact ⟨⟨le_rfl, hu0.le⟩, ⟨0, h1⟩, ⟨0, (T.same 0 le_rfl).symm.trans h1⟩⟩
  have b1 : BddAbove (Z ∩ Iic t) := ⟨t, fun x hx => hx.2⟩
  have b2 : BddBelow (Z ∩ Ici t) := ⟨t, fun x hx => hx.2⟩
  have hu' := (hZc.inter isClosed_Iic).csSup_mem ⟨0, z0, ht.1⟩ b1
  have hu : ∀ x ∈ Z ∩ Iic t, x ≤ sSup (Z ∩ Iic t) := fun x hx => le_csSup b1 hx
  have hv : ∀ x ∈ Z ∩ Ici t, sInf (Z ∩ Ici t) ≤ x := fun x hx => csInf_le b2 hx
  by_cases hne : (Z ∩ Ici t).Nonempty
  · left
    have v := (hZc.inter isClosed_Ici).csInf_mem hne b2
    set x := sSup (Z ∩ Iic t)
    set z := sInf (Z ∩ Ici t)
    obtain ⟨a, ha, haK, -, ha'⟩ := at_ x hu'.1
    obtain ⟨b, hb, hbK, -, hb'⟩ := at_ z v.1
    have hxt : x < t := lt_of_le_of_ne hu'.2 fun h => htZ (h ▸ hu'.1)
    have hty : t < z := lt_of_le_of_ne v.2 fun h => htZ (h ▸ v.1)
    have hab : a < b := by
      rcases lt_trichotomy a b with h | h | h
      · exact h
      · rw [h, hb'] at ha'; linarith
      · have := ordB b a hb h hbK haK; rw [ha', hb'] at this; linarith
    obtain ⟨D, hD, d1, d2⟩ := S.stage.complete_exists ha hab haK hbK (fun c hcI hcK => by
      have hc0 := ha.trans hcI.1.le
      have o1 := ordB a c ha hcI.1 haK hcK
      have o2 := ordB c b hc0 hcI.2 hcK hbK
      rw [ha'] at o1
      rw [hb'] at o2
      rcases le_total (τ (pt (F c))) t with h | h
      · exact absurd (hu _ ⟨mem c hc0 hcK, h⟩) (not_le.2 o1)
      · exact absurd (hv _ ⟨mem c hc0 hcK, h⟩) (not_le.2 o2))
    refine ⟨D, hD, ?_⟩
    show _ ∈ (B.part (B.firstTime {D.enter}) (B.firstTime {D.leave})).trace
    rw [d1, d2, show B.firstTime {pt (dev f s₀ H a)} = x from ha', show B.firstTime {pt (dev f s₀ H b)} = z from hb',
      N60_4Fin.part_tr B hu'.1.1.1 (hxt.trans hty).le (v.1.1.2.trans hu2.le)]
    exact ⟨t, ⟨hxt.le, hty.le⟩, he⟩
  · right
    have hσ := mem σ T.pos T.meet
    have h1 : τ (pt (F σ)) < t := not_le.1 fun h => hne ⟨_, hσ, h⟩
    rw [N14_1.after_through_simple P.simple, (S.stage.last_spec hD₀).1, N60_4Fin.part_tr B hσ.1.1 (hσ.1.2.trans hu2.le) le_rfl]
    exact ⟨t, ⟨h1.le, ht1.le⟩, he⟩

end Seat

end IGBlueprint.Lib.N78_Mhd
