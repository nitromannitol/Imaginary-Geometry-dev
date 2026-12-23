import IGBlueprint.Lib.N79_1RulPasLan
import IGBlueprint.Lib.N79_1RulNeaDet
import IGBlueprint.Lib.N68_2FinFlk
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N79_1Nest
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Step 1b of 79.1, `PassStep`: the frame of a tame line, with more data

`exists_full`: as `N79_1Rul.Nea.exists_frame`, and moreover the two old lines do not meet the new vertical pieces, and the lower curve of
`AnnularCut.pieces` is a simple curve from the common beginning. `first_order`: hence that curve has the order of the lower new line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N79_1RulPas

open IGBlueprint N29_1 N29_5Fin N79_1Rul N79_1RulHld
open IGBlueprint.Lib.N79_1Cross (ext)

variable {I : AnnularCut} {A : Curve}

theorem _root_.IGBlueprint.Lib.N79_1RulHld.Arm.base_time {A : Curve} {e M Y : ℝ} (P : Arm A e M Y) {s : ℝ} (h : (ext A s).re = 0) :
    pt (((ext A s).im : ℂ) * Complex.I) ∈ A.trace := by
  rcases P.range_iff.1 ⟨s, rfl⟩ with ⟨-, h1⟩ | h1 | ⟨h1, -⟩
  · rw [h1, ← P.start]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  · rwa [← eq_im h]
  · rw [h] at h1; exact absurd P.wide (not_lt.2 h1)

/-- A segment of the edge followed by a simple curve which does not come back to it. -/
theorem seg_join {x y : ℝ} (hxy : x ≠ y) {c : Curve} (hc : c.Simple) (h0 : c.start = pt ((y : ℂ) * Complex.I))
    (hd : ∀ t ∈ uIcc y x, pt ((t : ℂ) * Complex.I) ∈ c.trace → t = y) :
    (((linePiece x y).map (atInfinity fun z => z * Complex.I)).join c).Simple ∧
      (((linePiece x y).map (atInfinity fun z => z * Complex.I)).join c).start = pt ((x : ℂ) * Complex.I) := by
  obtain ⟨l1, l2, -⟩ := line_spec x y
  have hj := l2.trans h0.symm
  have hcont : ContinuousOn (fun t : ℝ => realPt (x + t * (y - x))) (Icc 0 1) :=
    (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn
  obtain ⟨φ, h⟩ := N62_7Fin.exists_clocked hcont
  have hs : (linePiece x y).Simple := h.simple fun a _ b _ he => by
    have h1 : ((x + a * (y - x) : ℝ) : ℂ) = ((x + b * (y - x) : ℝ) : ℂ) := pt_emb.injective he
    have h2 : x + a * (y - x) = x + b * (y - x) := by exact_mod_cast h1
    exact mul_right_cancel₀ (sub_ne_zero.2 hxy.symm) (by linarith)
  have hi : Function.Injective (atInfinity fun z : ℂ => z * Complex.I) := by
    intro a b hab
    induction a using OnePoint.rec with
    | infty =>
      induction b using OnePoint.rec with
      | infty => rfl
      | coe b => exact absurd hab (OnePoint.infty_ne_coe _)
    | coe a =>
      induction b using OnePoint.rec with
      | infty => exact absurd hab (OnePoint.coe_ne_infty _)
      | coe b =>
        have h1 : a * Complex.I = b * Complex.I := pt_emb.injective hab
        rw [mul_right_cancel₀ Complex.I_ne_zero h1]
  refine ⟨N7_3Fin.simple_join hj (ExtWangWuLevel.map_simple hs cont_timesI hi).1 hc fun p hp hp' => ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := (line_trace x y).1 hp
    rw [h0, hd t ht hp']
  · obtain ⟨θ, -, h1, -⟩ := N60_4Fin.join_split hj
    have h2 := N60_4Fin.part_start (((linePiece x y).map (atInfinity fun z => z * Complex.I)).join c) 0 θ
    rw [h1, l1] at h2
    exact h2.symm

/-- The second line is held. -/
theorem full_second {Y : ℝ} (hs : I.separated) (P : Arm A I.force I.modulus Y) (h : Tame I A false) :
    ∃ s₀ s₀' : ℝ, N79_1RulHld.Frame I (I.pieces A false).1 (I.pieces A false).2 (ext (AnnularCut.liftShift A (-1))) (ext A)
      (I.force + fullTurn * (-1 : ℤ)) I.force s₀ s₀' I.driver (Y + fullTurn * (-1 : ℤ)) Y ∧
      (∀ s, (ext (AnnularCut.liftShift A (-1)) s).re = 0 →
        (ext (AnnularCut.liftShift A (-1)) s).im ∉ Ioc (ext (AnnularCut.liftShift A (-1)) s₀).im I.driver) ∧
      (∀ s, (ext A s).re = 0 → (ext A s).im ∉ Ico I.driver (ext A s₀').im) ∧
      (I.pieces A false).1.Simple ∧ (I.pieces A false).1.start = pt ((I.driver : ℂ) * Complex.I) := by
  have h2π : 0 < fullTurn := by unfold fullTurn; positivity
  have P' := P.shift (-1)
  have hr := P.range_shift (-1)
  have hb0 : Below (ext A) (deck 1 ∘ ext A) := ⟨h.1.1, h.1.2.1⟩
  have hb : Below (ext (AnnularCut.liftShift A (-1))) (ext A) := by
    have h3 := below_deck_succ P.proper hb0 (-1)
    rw [show (-1 + 1 : ℤ) = 0 by norm_num, deck_zero_comp] at h3
    unfold Below; rw [up_congr hr, down_congr hr]; exact h3
  have h0 : I.driver < I.force := by have := hs.1; linarith
  have h1 : I.force < I.driver + fullTurn := by have := hs.2; linarith
  have hoff := h.2
  simp only [forbidden] at hoff
  rw [if_neg (by decide)] at hoff
  set A' := AnnularCut.liftShift A (-1) with hA'
  have hsub : ∀ y : ℝ, pt ((y : ℂ) * Complex.I) ∈ A'.trace → pt (((y + fullTurn : ℝ) : ℂ) * Complex.I) ∈ A.trace := by
    intro y hy
    rw [hA', shift_trace] at hy
    obtain ⟨x, hx, hx'⟩ := hy
    obtain ⟨w, rfl⟩ := exists_pt (fun h => P.pole (h ▸ hx) : x ≠ pole)
    have h5 : deck (-1) w = (y : ℂ) * Complex.I := pt_emb.injective hx'
    have h6 : w = ((y + fullTurn : ℝ) : ℂ) * Complex.I := by
      have : w = deck (-1) w + fullTurn * Complex.I := by simp [deck]
      rw [this, h5]; push_cast; ring
    exact h6 ▸ hx
  have hstart' : A'.start = pt (((I.force - fullTurn : ℝ) : ℂ) * Complex.I) := by
    rw [P'.start]; congr 2; push_cast; ring
  -- the two nearest contacts
  set S : Set ℝ := {y ∈ Icc (I.force - fullTurn) I.driver | pt ((y : ℂ) * Complex.I) ∈ A'.trace} with hS
  set S' : Set ℝ := {y ∈ Icc I.driver I.force | pt ((y : ℂ) * Complex.I) ∈ A.trace} with hS'
  have hSn : S.Nonempty := ⟨I.force - fullTurn, ⟨le_rfl, by linarith⟩, hstart' ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hSn' : S'.Nonempty := ⟨I.force, ⟨h0.le, le_rfl⟩, P.start ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hSb : BddAbove S := ⟨I.driver, fun y hy => hy.1.2⟩
  have hSb' : BddBelow S' := ⟨I.driver, fun y hy => hy.1.1⟩
  have hu := (closed_base (isClosed_trace A') _ _).csSup_mem hSn hSb
  have hv := (closed_base (isClosed_trace A) _ _).csInf_mem hSn' hSb'
  have eu : I.nearestBase A .right = sSup S := rfl
  have ev : I.nearestBase A .left = sInf S' := rfl
  set u := sSup S
  set v := sInf S'
  have hu1 : u < I.driver := by
    refine lt_of_le_of_ne hu.1.2 fun he => ?_
    refine hoff (u + fullTurn) (Or.inr ⟨by linarith, by linarith⟩) (hsub u hu.2)
  have hv1 : I.driver < v := by
    refine lt_of_le_of_ne hv.1.1 fun he => ?_
    exact hoff v (Or.inl ⟨by linarith, he.ge⟩) hv.2
  have su := N17_2Step.firstTime_spec hu.2
  have sv := N17_2Step.firstTime_spec hv.2
  have imF : ∀ {B : Curve} {x : ℝ}, B.firstTime {pt ((x : ℂ) * Complex.I)} ∈ Icc (0 : ℝ) 1 →
      B.run (B.firstTime {pt ((x : ℂ) * Complex.I)}) = pt ((x : ℂ) * Complex.I) → (ext B (B.firstTime {pt ((x : ℂ) * Complex.I)})).im = x := by
    intro B x h1 h2
    rw [Arm.ext_mid h1, h2]; show ((x : ℂ) * Complex.I).im = x; simp
  have hud : I.driver ≠ u := hu1.ne'
  have tu1 : A'.firstTime {pt ((u : ℂ) * Complex.I)} < 1 := lt_of_le_of_ne su.1.2 fun h => by
    have h3 := su.2
    rw [h, show A'.run 1 = _ from P'.finish] at h3
    have h4 := congrArg Complex.re (pt_emb.injective h3)
    simp at h4; exact P.wide.ne' h4
  have hB := seg_join (c := A'.between (pt ((u : ℂ) * Complex.I)) A'.finish) hud (by
      show (A'.part _ (A'.firstTime {A'.finish})).Simple
      rw [N34_3.firstTime_finish P'.simple]
      exact (N68_2Fin.part_simple tu1 (P'.simple.mono (Icc_subset_Icc_left su.1.1))).1) (between_spec hu.2 _).1
    (fun y hy he => by
      rw [uIcc_of_le hu1.le] at hy
      exact le_antisymm (le_csSup hSb ⟨⟨hu.1.1.trans hy.1, hy.2⟩, (between_spec hu.2 _).2 he⟩) hy.1)
  refine ⟨A'.firstTime {pt ((u : ℂ) * Complex.I)}, A.firstTime {pt ((v : ℂ) * Complex.I)}, ?_, fun s hs hm => ?_, fun s hs hm => ?_, hB⟩
  rotate_left
  · rw [imF su.1 su.2] at hm
    exact absurd (le_csSup hSb ⟨⟨hu.1.1.trans hm.1.le, hm.2⟩, P'.base_time hs⟩) (not_le.2 hm.1)
  · rw [imF sv.1 sv.2] at hm
    exact absurd (csInf_le hSb' ⟨⟨hm.1, hm.2.le.trans hv.1.2⟩, P.base_time hs⟩) (not_le.2 hm.2)
  refine (frame_of P' P hb (by push_cast; linarith) su.1 sv.1 su.2 sv.2 (by push_cast; linarith [hu.1.1]) hu1 hv1 hv.1.2 ?_ ?_ ?_ ?_
      (Or.inr ?_))
  · intro s hsI hs0 y hy he
    rw [uIcc_of_le hu1.le] at hy
    have h3 : y ∈ S := ⟨⟨hu.1.1.trans hy.1, hy.2⟩, s, hsI, he⟩
    have h4 : y = u := le_antisymm (le_csSup hSb h3) hy.1
    rw [h4, ← su.2] at he
    exact hs0.ne' (P'.simple hsI su.1 he)
  · intro s hsI hs0 y hy he
    rw [uIcc_of_ge hv1.le] at hy
    have h3 : y ∈ S' := ⟨⟨hy.1, hy.2.trans hv.1.2⟩, s, hsI, he⟩
    have h4 : y = v := le_antisymm hy.2 (csInf_le hSb' h3)
    rw [h4, ← sv.2] at he
    exact hs0.ne' (P.simple hsI sv.1 he)
  · intro x
    show x ∈ (((linePiece I.driver (I.nearestBase A .right)).map _).join
      (A'.between (pt ((I.nearestBase A .right : ℝ) * Complex.I)) A'.finish)).trace ↔ _
    rw [eu, N7_3Fin.trace_join ((line_spec I.driver u).2.1.trans (between_spec hu.2 _).1.symm), mem_union, line_trace,
      between_trace P'.simple]
  · intro x
    show x ∈ (((linePiece I.driver (I.nearestBase A .left)).map _).join
      (A.between (pt ((I.nearestBase A .left : ℝ) * Complex.I)) A.finish)).trace ↔ _
    rw [ev, N7_3Fin.trace_join ((line_spec I.driver v).2.1.trans (between_spec hv.2 _).1.symm), mem_union, line_trace,
      between_trace P.simple]
  · intro y hy
    exact hoff y (Or.inl ⟨hu.1.1.trans hy.1, hy.2⟩)

/-- **The frame of a tame line, with more data.** -/
theorem exists_full {second : Bool} {Y₀ : ℝ} (hs : I.separated) (P : Arm A (if !second then I.force else I.driver) I.modulus Y₀)
    (h : Tame I A second) : ∃ (f g : ℝ → ℂ) (e e' s₀ s₀' H Y Y' : ℝ),
      N79_1RulHld.Frame I (I.pieces A second).1 (I.pieces A second).2 f g e e' s₀ s₀' H Y Y' ∧
      I.disks A second = chambers I (I.pieces A second).1 (I.pieces A second).2 (Gap f g) ∧ I.gap A second = Gap f g ∧
      I.start second = pt ((H : ℂ) * Complex.I) ∧ (∀ s, (f s).re = 0 → (f s).im ∉ Ioc (f s₀).im H) ∧
      (∀ s, (g s).re = 0 → (g s).im ∉ Ico H (g s₀').im) ∧ (I.pieces A second).1.Simple ∧
      (I.pieces A second).1.start = pt ((H : ℂ) * Complex.I) := by
  cases second
  · obtain ⟨s₀, s₀', F, h1, h2, h3, h4⟩ := full_second hs P h
    have hG : I.gap A false = Gap (ext (AnnularCut.liftShift A (-1))) (ext A) := by
      unfold Gap; rw [up_congr (P.range_shift (-1))]; rfl
    exact ⟨_, _, _, _, _, _, _, _, _, F, by rw [← hG]; rfl, hG, rfl, h1, h2, h3, h4⟩
  · have P : Arm A I.driver I.modulus Y₀ := P
    have F := frame_first hs P h
    have P' := P.shift 1
    have hG : I.gap A true = Gap (ext A) (ext (AnnularCut.liftShift A 1)) := by
      unfold Gap; rw [down_congr (P.range_shift 1)]; rfl
    have h0 : I.driver < I.force := by have := hs.1; linarith
    have h1 : I.force < I.driver + fullTurn := by have := hs.2; linarith
    have h2π : 0 < fullTurn := by unfold fullTurn; positivity
    have hoff := h.2
    simp only [forbidden, ite_true] at hoff
    have z0 : ∀ {B : Curve} {x : ℝ}, B.start = pt ((x : ℂ) * Complex.I) → (ext B 0).im = x := by
      intro B x h
      rw [Arm.ext_mid ⟨le_rfl, zero_le_one⟩, show B.run 0 = _ from h]; show ((x : ℂ) * Complex.I).im = x; simp
    have hB := seg_join (c := A) h0.ne' P.simple P.start (fun y hy he => by
      rw [uIcc_of_le h0.le] at hy
      by_contra hne
      exact hoff y ⟨⟨by linarith [hy.1], hy.2⟩, hne⟩ he)
    refine ⟨_, _, _, _, _, _, _, _, _, F, by rw [← hG]; rfl, hG, rfl, fun s hs hm => ?_, fun s hs hm => ?_, hB⟩
    · rw [z0 P.start] at hm
      exact hoff _ ⟨⟨by linarith [hm.1], hm.2⟩, hm.1.ne'⟩ (P.base_time hs)
    · rw [z0 P'.start] at hm
      push_cast at hm
      have h3 := P'.base_time hs
      rw [shift_trace] at h3
      obtain ⟨x, hx, hx'⟩ := h3
      obtain ⟨w, rfl⟩ := exists_pt (fun h => P.pole (h ▸ hx) : x ≠ pole)
      set y := (ext (AnnularCut.liftShift A 1) s).im
      have h5 : deck 1 w = (y : ℂ) * Complex.I := pt_emb.injective hx'
      have h6 : w = ((y - fullTurn : ℝ) : ℂ) * Complex.I := by
        have : w = deck 1 w - fullTurn * Complex.I := by simp [deck]
        rw [this, h5]; push_cast; ring
      refine hoff (y - fullTurn) ⟨⟨by linarith [hm.1], by linarith [hm.2]⟩, fun h => ?_⟩ (h6 ▸ hx)
      have h : y - fullTurn = I.driver := h
      linarith [hm.2]

/-- **The lower curve has the order of the lower line.** -/
theorem first_order {B C : Curve} {f g : ℝ → ℂ} {e e' s₀ s₀' H Y Y' : ℝ} (F : N79_1RulHld.Frame I B C f g e e' s₀ s₀' H Y Y') (hB : B.Simple)
    (h0 : B.start = pt ((H : ℂ) * Complex.I)) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hsB : pt (dev f s₀ H s) ∈ B.trace)
    (htB : pt (dev f s₀ H t) ∈ B.trace) (h : B.firstTime {pt (dev f s₀ H s)} < B.firstTime {pt (dev f s₀ H t)}) : s < t := by
  have X := F.X
  have hF := side_dev X.D X.wide X.s1 X.re X.right
  set k := dev f s₀ H with hk
  have hT : 0 < 2 - s₀ := by linarith [X.s1]
  have pos : ∀ t, 0 ≤ t → 0 ≤ (k t).re := fun t ht => by
    rcases le_total t 1 with h | h
    · rw [hk, dev_mid ht h]; simp
    · rw [hk, dev_right X.D.re0 h]; exact X.D.pos _ (by linarith [X.D.s0])
  have late : ∀ t, pt (k t) ∈ B.trace → t ≤ 2 - s₀ := fun t ht => by
    by_contra h
    have h1 := hF.re_right (not_le.1 h).le
    have h2 := ((F.B.mem _).1 ht).2.2
    linarith [not_le.1 h]
  have him : (fun t => pt (k t)) '' Icc 0 (2 - s₀) = B.run '' Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine (F.B.mem _).2 ⟨⟨t, rfl⟩, pos t ht.1, ?_⟩
      rcases ht.2.eq_or_lt with h | h
      · rw [h, hF.re_right le_rfl]; linarith
      · exact (hF.re t h).le
    · intro hx
      have hx : x ∈ B.trace := hx
      obtain ⟨z, rfl⟩ := exists_pt (fun h => F.B.pole (h ▸ hx) : x ≠ pole)
      obtain ⟨⟨t, rfl⟩, h1, h2⟩ := (F.B.mem z).1 hx
      refine ⟨t, ⟨?_, late t hx⟩, rfl⟩
      by_contra h
      rw [dev_left (not_le.1 h).le] at h1
      simp at h1; exact h h1
  obtain ⟨φ, -, -, -, hm, hmap, hφ, -⟩ := N79_1Nest.change_of_time hT.le zero_le_one
    ((OnePoint.continuous_coe.comp hF.proper.cont).continuousOn) (fun a _ b _ hab => hF.proper.inj (pt_emb.injective hab))
    (N17_2Window.continuous_run B).continuousOn hB him (by
      show pt (k 0) = B.start
      rw [h0, hk, dev_left le_rfl]; simp)
  have key : ∀ t, 0 ≤ t → pt (k t) ∈ B.trace → B.firstTime {pt (k t)} = φ t := fun t ht htB => by
    have h1 : t ∈ Icc 0 (2 - s₀) := ⟨ht, late t htB⟩
    obtain ⟨h2, h3⟩ := N17_2Step.firstTime_spec htB
    exact hB h2 (hmap h1) (h3.trans (hφ t h1).symm)
  rw [key s hs hsB, key t ht htB] at h
  exact (hm.lt_iff_lt ⟨hs, late s hsB⟩ ⟨ht, late t htB⟩).1 h

end IGBlueprint.Lib.N79_1RulPas
