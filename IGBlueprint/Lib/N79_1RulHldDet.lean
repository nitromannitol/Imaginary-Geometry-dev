import IGBlueprint.Lib.N79_1RulHldArm
import IGBlueprint.Lib.N29_5FinExp
import IGBlueprint.Lib.N79_1RulPts
import IGBlueprint.Lib.N7_3Fin
import IGBlueprint.Lib.N15_1Simple

/-!
# Step 1b of 79.1, `HoldStep`: the deterministic part

`Tame I A second`: the held line does not cross its next copy, and it does not meet the wrong parts of the left edge.
`hold_of_tame`: then the statement of `HoldStep` holds for `A`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N79_1RulHld

open IGBlueprint N29_1 N29_5Fin N79_1Rul
open IGBlueprint.Lib.N79_1Cross (ext)

/-- The heights of the left edge which the held line does not meet (but the first line starts at the driver). -/
def forbidden (I : AnnularCut) (second : Bool) : Set ℝ :=
  if second then Icc (I.force - fullTurn) I.force \ {I.driver}
  else Icc (I.force - fullTurn) I.driver ∪ Icc (I.driver + fullTurn) (I.force + fullTurn)

/-- The held line does not cross its next copy, and it misses the forbidden part of the left edge. -/
def Tame (I : AnnularCut) (A : Curve) (second : Bool) : Prop :=
  (I.extendedLine A).lower ((I.extendedLine A).translate 1) ∧
    ∀ y ∈ forbidden I second, pt ((y : ℂ) * Complex.I) ∉ A.trace

theorem up_congr {f g : ℝ → ℂ} (h : range f = range g) : upSet f = upSet g := by unfold upSet; rw [h]
theorem down_congr {f g : ℝ → ℂ} (h : range f = range g) : downSet f = downSet g := by unfold downSet; rw [h]

/-- The two pieces of the held line give a frame. -/
theorem frame_of {I : AnnularCut} {A₁ A₂ B C : Curve} {e e' Y Y' h h' s₀ s₀' H : ℝ} (P : Arm A₁ e I.modulus Y)
    (P' : Arm A₂ e' I.modulus Y') (hb : Below (ext A₁) (ext A₂)) (hY : Y < Y')
    (hs : s₀ ∈ Icc (0 : ℝ) 1) (hs' : s₀' ∈ Icc (0 : ℝ) 1)
    (hh : A₁.run s₀ = pt ((h : ℂ) * Complex.I)) (hh' : A₂.run s₀' = pt ((h' : ℂ) * Complex.I))
    (h1 : e ≤ h) (h2 : h < H) (h3 : H < h') (h4 : h' ≤ e')
    (hoff : ∀ s ∈ Icc (0 : ℝ) 1, s₀ < s → ∀ y ∈ uIcc h H, A₁.run s ≠ pt ((y : ℂ) * Complex.I))
    (hoff' : ∀ s ∈ Icc (0 : ℝ) 1, s₀' < s → ∀ y ∈ uIcc h' H, A₂.run s ≠ pt ((y : ℂ) * Complex.I))
    (hB : ∀ x, x ∈ B.trace ↔ (∃ y ∈ uIcc h H, x = pt ((y : ℂ) * Complex.I)) ∨ ∃ s ∈ Icc s₀ 1, A₁.run s = x)
    (hC : ∀ x, x ∈ C.trace ↔ (∃ y ∈ uIcc h' H, x = pt ((y : ℂ) * Complex.I)) ∨ ∃ s ∈ Icc s₀' 1, A₂.run s = x)
    (hside : s₀ = 0 ∨ ∀ y ∈ Icc h H, pt ((y : ℂ) * Complex.I) ∉ A₂.trace) :
    Frame I B C (ext A₁) (ext A₂) e e' s₀ s₀' H Y Y' := by
  obtain ⟨D, him⟩ := P.dev hs hh h2.ne hoff
  obtain ⟨D', him'⟩ := P'.dev hs' hh' h3.ne' hoff'
  refine ⟨⟨D, D', him ▸ h1, him ▸ h2, him' ▸ h3, him' ▸ h4, hb, ?_, P.wide, hs.2, hs'.2, fun t ht => P.re_lt ht,
    fun t ht => P'.re_lt ht, fun t ht => P.ext_right ht, fun t ht => P'.ext_right ht, hY⟩, P.reads hs D him hB, P'.reads hs' D' him' hC⟩
  have S := side_dev D P.wide hs.2 (fun t ht => P.re_lt ht) (fun t ht => P.ext_right ht)
  refine below_of_up D.dev_proper D'.dev_proper (above_dev D D' (him ▸ h1) (him ▸ h2) (him' ▸ h3) hb ?_ ⟨1, hs'.2, ?_⟩)
  · refine hside.imp id fun hside s hs1 hre hmem => ?_
    rw [him] at hmem
    refine hside _ hmem ?_
    rcases le_total s 1 with h5 | h5
    · have hI : s ∈ Icc (0 : ℝ) 1 := ⟨hs'.1.trans hs1, h5⟩
      refine ⟨s, hI, ?_⟩
      rw [P'.run_pt hI, ← Arm.ext_mid hI]; exact congrArg pt (eq_im hre)
    · rw [P'.ext_right h5] at hre; simp at hre; linarith [P.wide]
  · refine D.dev_proper.mem_upSet_of_ray ?_
    rintro t ht ⟨u, hu⟩
    rw [P'.ext_right le_rfl] at hu
    have h5 : (dev (ext A₁) s₀ H u).re = I.modulus := by rw [hu]; simp
    have h6 := S.im_right (S.edge h5).ge
    rw [hu] at h6
    simp at h6
    linarith

/-- A line which lands is an arm. -/
theorem arm_of {I : AnnularCut} {A : Curve} {s : Bool} (hm : 0 < I.modulus) (h1 : A.Simple) (h2 : A.start = I.start s)
    (h3 : A.finish ∈ I.oneEdge) (h4 : A.firstTime I.oneEdge = 1) (h5 : A.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge) :
    Arm A (if s then I.force else I.driver) I.modulus (value A.finish).im := by
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z : ℂ, A.run t = pt z ∧ z.re ∈ Icc 0 I.modulus ∧ (z.re = I.modulus → t = 1) := by
    intro t ht
    have h6 : ∀ z : ℂ, A.run t = pt z → z.re = I.modulus → t = 1 := fun z hz hz' => edge_only h4 ht ⟨z, hz', hz.symm⟩
    rcases h5 ⟨t, ht, rfl⟩ with (⟨z, hz, he⟩ | ⟨z, hz, he⟩) | ⟨z, hz, he⟩
    · exact ⟨z, he.symm, ⟨hz.1.le, hz.2.le⟩, h6 z he.symm⟩
    · have hz : z.re = 0 := hz
      exact ⟨z, he.symm, by rw [hz]; exact ⟨le_rfl, hm.le⟩, h6 z he.symm⟩
    · have hz : z.re = I.modulus := hz
      exact ⟨z, he.symm, by rw [hz]; exact ⟨hm.le, le_rfl⟩, h6 z he.symm⟩
  refine ⟨h1, h2, ?_, ?_, ?_, ?_, hm⟩
  · obtain ⟨z, hz, he⟩ := h3
    have hz : z.re = I.modulus := hz
    rw [← he]
    refine congrArg pt (Complex.ext ?_ ?_)
    · simp [hz]
    · simp [value, pt]
  · rintro ⟨t, ht, he⟩
    obtain ⟨z, hz, -⟩ := key t ht
    exact OnePoint.coe_ne_infty z (hz.symm.trans he)
  · intro t ht
    obtain ⟨z, hz, h6, -⟩ := key t ht
    rw [hz]; exact h6
  · intro t ht hre
    obtain ⟨z, hz, -, h6⟩ := key t ht
    rw [hz] at hre; exact h6 hre

theorem run_image {A : Curve} (x : Sph) : x ∈ A.trace ↔ ∃ s ∈ Icc (0 : ℝ) 1, A.run s = x := Iff.rfl

variable {I : AnnularCut} {A : Curve}

/-- The first line is held. -/
theorem frame_first {Y : ℝ} (hs : I.separated) (P : Arm A I.driver I.modulus Y) (h : Tame I A true) :
    Frame I (I.pieces A true).1 (I.pieces A true).2 (ext A) (ext (AnnularCut.liftShift A 1)) I.driver (I.driver + fullTurn * (1 : ℤ))
      0 0 I.force Y (Y + fullTurn * (1 : ℤ)) := by
  have h2π : 0 < fullTurn := by unfold fullTurn; positivity
  have P' := P.shift 1
  have hr := P.range_shift 1
  have hb : Below (ext A) (ext (AnnularCut.liftShift A 1)) := by
    unfold Below; rw [up_congr hr, down_congr hr]; exact ⟨h.1.1, h.1.2.1⟩
  have h0 : I.driver < I.force := by have := hs.1; linarith
  have h1 : I.force < I.driver + fullTurn := by have := hs.2; linarith
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hoff := h.2
  simp only [forbidden, if_true] at hoff
  refine frame_of P P' hb (by push_cast; linarith) h01 h01 P.start P'.start le_rfl h0 (by push_cast; linarith) le_rfl
    ?_ ?_ ?_ ?_ (Or.inl rfl)
  · intro s hsI hs0 y hy he
    rw [uIcc_of_le h0.le] at hy
    by_cases hyd : y = I.driver
    · rw [hyd, ← P.start] at he
      exact hs0.ne' (P.simple hsI h01 he)
    · exact hoff y ⟨⟨by linarith [hy.1], hy.2⟩, hyd⟩ ⟨s, hsI, he⟩
  · intro s hsI hs0 y hy he
    push_cast at hy
    rw [uIcc_of_ge (by linarith)] at hy
    have h3 : pt ((y : ℂ) * Complex.I) ∈ (AnnularCut.liftShift A 1).trace := ⟨s, hsI, he⟩
    by_cases hyd : y = I.driver + fullTurn
    · have h4 := P'.start
      push_cast at h4
      rw [hyd] at he
      push_cast at he
      rw [mul_one] at h4
      exact hs0.ne' (P'.simple hsI h01 (he.trans h4.symm))
    · rw [shift_trace] at h3
      obtain ⟨x, hx, hx'⟩ := h3
      obtain ⟨w, rfl⟩ := exists_pt (fun h => P.pole (h ▸ hx) : x ≠ pole)
      have h5 : deck 1 w = (y : ℂ) * Complex.I := pt_emb.injective hx'
      have h6 : w = ((y - fullTurn : ℝ) : ℂ) * Complex.I := by
        have : w = deck 1 w - fullTurn * Complex.I := by simp [deck]
        rw [this, h5]; push_cast; ring
      refine hoff (y - fullTurn) ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, fun h => hyd ?_⟩ (h6 ▸ hx)
      have h : y - fullTurn = I.driver := h
      linarith
  · intro x
    have := line_spec I.force I.driver
    show x ∈ (((linePiece I.force I.driver).map _).join A).trace ↔ _
    rw [N7_3Fin.trace_join (this.2.1.trans P.start.symm), mem_union, line_trace, run_image]
  · intro x
    have := line_spec I.force (I.driver + fullTurn)
    have h4 := P'.start
    show x ∈ (((linePiece I.force (I.driver + fullTurn)).map _).join (AnnularCut.liftShift A 1)).trace ↔ _
    push_cast at h4 ⊢
    rw [mul_one] at h4 ⊢
    push_cast at this
    rw [N7_3Fin.trace_join (this.2.1.trans h4.symm), mem_union, line_trace, run_image]

/-- The trace of the piece from a point to the end. -/
theorem between_trace {A : Curve} (hA : A.Simple) (x p : Sph) :
    p ∈ (A.between x A.finish).trace ↔ ∃ s ∈ Icc (A.firstTime {x}) 1, A.run s = p := by
  have h := N15_3G1Cut.firstTime_mem A {x}
  show p ∈ (A.part _ (A.firstTime {A.finish})).trace ↔ _
  rw [N34_3.firstTime_finish hA, N15_1.trace_part A h.1 h.2 le_rfl]; rfl

/-- The second line is held. -/
theorem frame_second {Y : ℝ} (hs : I.separated) (P : Arm A I.force I.modulus Y) (h : Tame I A false) :
    ∃ s₀ s₀' : ℝ, Frame I (I.pieces A false).1 (I.pieces A false).2 (ext (AnnularCut.liftShift A (-1))) (ext A)
      (I.force + fullTurn * (-1 : ℤ)) I.force s₀ s₀' I.driver (Y + fullTurn * (-1 : ℤ)) Y := by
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
  refine ⟨A'.firstTime {pt ((u : ℂ) * Complex.I)}, A.firstTime {pt ((v : ℂ) * Complex.I)},
    frame_of P' P hb (by push_cast; linarith) su.1 sv.1 su.2 sv.2 (by push_cast; linarith [hu.1.1]) hu1 hv1 hv.1.2 ?_ ?_ ?_ ?_
      (Or.inr ?_)⟩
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

/-- **`HoldStep` for one held line**, from the two properties of `Tame`. -/
theorem hold_of_tame {second : Bool} (hm : 0 < I.modulus) (hs : I.separated) (h1 : A.Simple) (h2 : A.start = I.start (!second))
    (h3 : A.finish ∈ I.oneEdge) (h4 : A.firstTime I.oneEdge = 1) (h5 : A.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge) (h : Tame I A second) :
    (complete I A second).Countable ∧ ∃ D, IsLast I A second D ∧ pole ∉ closure D.U ∧ D.enter ∉ I.oneEdge := by
  have P := arm_of hm h1 h2 h3 h4 h5
  cases second
  · obtain ⟨s₀, s₀', F⟩ := frame_second hs P h
    have hG : I.gap A false = Gap (ext (AnnularCut.liftShift A (-1))) (ext A) := by
      unfold Gap; rw [up_congr (P.range_shift (-1))]; rfl
    have e : I.disks A false = chambers I (I.pieces A false).1 (I.pieces A false).2 (Gap (ext (AnnularCut.liftShift A (-1))) (ext A)) := by
      rw [← hG]; rfl
    unfold complete IsLast
    rw [e]
    obtain ⟨D, hD, h6, h7, h8⟩ := F.last
    exact ⟨F.countable, D, ⟨hD, h6⟩, h7, h8⟩
  · have F := frame_first hs P h
    have hG : I.gap A true = Gap (ext A) (ext (AnnularCut.liftShift A 1)) := by
      unfold Gap; rw [down_congr (P.range_shift 1)]; rfl
    have e : I.disks A true = chambers I (I.pieces A true).1 (I.pieces A true).2 (Gap (ext A) (ext (AnnularCut.liftShift A 1))) := by
      rw [← hG]; rfl
    unfold complete IsLast
    rw [e]
    obtain ⟨D, hD, h6, h7, h8⟩ := F.last
    exact ⟨F.countable, D, ⟨hD, h6⟩, h7, h8⟩

end IGBlueprint.Lib.N79_1RulHld
