import IGBlueprint.Lib.N79_1RulHldDet
import IGBlueprint.Lib.N79_1RulWalRai
import IGBlueprint.Lib.N79_1RulLevPts
import IGBlueprint.Lib.N15_8FinWalk

/-!
# `WallStep` (step 1b of 79.1): the frame of a held line, with all that the walls need

`Set2 I A second …`: the two lines next to the moving line, their new beginnings, and how they lie to the inner edge. `set_first` and
`set_second` give it for the two held lines. `gap_shift`: the region between a line and its next copy misses its own copies.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N79_1RulWal

open IGBlueprint N29_1 N29_2 N29_5Fin N79_1RulHld
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1Rul (rail baseRange line_spec between_spec)

/-! ### Copies -/

theorem up_chain {f : ℝ → ℂ} (hf : ProperLine f) (h : Below f (deck 1 ∘ f)) (n : ℕ) :
    upSet (deck (1 + (n : ℤ)) ∘ f) ⊆ upSet (deck 1 ∘ f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := (below_deck_succ hf h (1 + (n : ℤ))).2
    rw [show (1 + (n : ℤ) + 1) = 1 + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at h1
    exact h1.trans ih

theorem gap_shift {f : ℝ → ℂ} (hf : ProperLine f) (h : Below f (deck 1 ∘ f)) {z : ℂ} {n : ℤ} (hz : z ∈ Gap f (deck 1 ∘ f))
    (hn : deck n z ∈ Gap f (deck 1 ∘ f)) : n = 0 := by
  have key : ∀ (w : ℂ) (m : ℤ), 0 < m → w ∈ Gap f (deck 1 ∘ f) → deck m w ∉ Gap f (deck 1 ∘ f) := by
    intro w m hm hw hw'
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = 1 + (k : ℤ) := ⟨(m - 1).toNat, by omega⟩
    have h1 := (side_deck hf 0 (1 + (k : ℤ)) w).1.2 (by rw [deck_zero_comp]; exact hw.1)
    rw [zero_add] at h1
    exact Set.disjoint_left.1 (properLine_deck hf 1).sides.2.2.1 (up_chain hf h k h1) hw'.2
  rcases lt_trichotomy n 0 with h1 | h1 | h1
  · refine absurd ?_ (key _ (-n) (by omega) hn)
    have : deck (-n) (deck n z) = z := by simp only [deck]; push_cast; ring
    rwa [this]
  · exact h1
  · exact absurd hn (key _ n h1 hz)

variable {A : Curve} {e M Y H s₀ : ℝ}

/-- A point of the line on the left edge is a point of the curve. -/
theorem hit (P : Arm A e M Y) {s : ℝ} (h : (ext A s).re = 0) :
    s ∈ Icc (0:ℝ) 1 ∧ A.run s = pt (((ext A s).im : ℂ) * Complex.I) := by
  have hI : s ∈ Icc (0:ℝ) 1 := by
    constructor
    · by_contra hs
      rw [P.ext_left (not_le.1 hs).le] at h; simp at h; exact hs h.ge
    · by_contra hs
      rw [P.ext_right (not_le.1 hs).le] at h; simp at h; linarith [P.wide, not_le.1 hs]
  exact ⟨hI, by rw [P.run_pt hI, ← Arm.ext_mid hI]; exact congrArg pt (eq_im h)⟩

theorem joint_of (P : Arm A e M Y) {h : ℝ} (hs : s₀ ∈ Icc (0:ℝ) 1) (hh : A.run s₀ = pt ((h : ℂ) * Complex.I))
    (hn : ∀ y ∈ uIcc h H, pt ((y : ℂ) * Complex.I) ∈ A.trace → y = h) :
    ∀ s, (ext A s).re = 0 → (ext A s).im ∈ uIcc h H → s = s₀ := by
  intro s h1 h2
  obtain ⟨h3, h4⟩ := hit P h1
  rw [hn _ h2 ⟨s, h3, h4⟩, ← hh] at h4
  exact P.simple h3 hs h4

theorem run_im (hs : s₀ ∈ Icc (0:ℝ) 1) {h : ℝ} (hh : A.run s₀ = pt ((h : ℂ) * Complex.I)) : (ext A s₀).im = h := by
  rw [Arm.ext_mid hs, hh]; show ((h : ℂ) * Complex.I).im = h; simp

theorem rep_self (P : Arm A e M Y) : Rep (ext A) (ext A) id :=
  ⟨P.proper, fun _ => rfl, continuous_id, strictMono_id, rfl, rfl⟩

theorem rep_shift (P : Arm A e M Y) (j : ℤ) : ∃ φ, Rep (ext (AnnularCut.liftShift A j)) (deck j ∘ ext A) φ := by
  have P' := P.shift j
  refine exists_rep P'.proper (properLine_deck P.proper j) (P.range_shift j).ge ?_ ?_
  · show deck j (ext A 0) = _
    rw [P'.ext_left le_rfl, P.ext_left le_rfl]; simp only [deck]; push_cast; ring
  · show deck j (ext A 1) = _
    rw [P'.ext_right le_rfl, P.ext_right le_rfl]; simp only [deck]; push_cast; ring

theorem join_start {a b : Curve} (h : a.finish = b.start) : (a.join b).start = a.start := by
  rw [N1_1J.join_eq, N79_1PosLan.start_ofFun (N1_1J.continuous_joinF h), N15_6P.joinF_lo (by norm_num), mul_zero]; rfl

/-! ### The setup -/

structure Set2 (I : AnnularCut) (A : Curve) (second : Bool) (l l' : ℝ → ℂ) (φ φ' : ℝ → ℝ) (e e' s₀ s₀' H Y Y' : ℝ) : Prop where
  P : N79_1RulHld.Frame I (I.pieces A second).1 (I.pieces A second).2 l l' e e' s₀ s₀' H Y Y'
  start : (I.pieces A second).1.start = pt ((H : ℂ) * Complex.I)
  height : second = false → H = I.driver
  joint : ∀ s, (l s).re = 0 → (l s).im ∈ uIcc (l s₀).im H → s = s₀
  joint' : ∀ s, (l' s).re = 0 → (l' s).im ∈ uIcc (l' s₀').im H → s = s₀'
  gap : I.gap A second = Gap l l'
  rep : Rep l (rail I A second .right) φ
  rep' : Rep l' (rail I A second .left) φ'
  base : Ioo (l s₀).im H ⊆ baseRange I second .right
  base' : Ioo H (l' s₀').im ⊆ baseRange I second .left
  miss : second = false → ∀ s, (l' s).re = 0 → (l' s).im ∉ Icc (l s₀).im H
  miss' : second = false → ∀ s, (l s).re = 0 → (l s).im ∉ Icc H (l' s₀').im
  near : second = false → I.nearestBase A .right = (l s₀).im ∧ I.nearestBase A .left = (l' s₀').im
  sep : ∀ z ∈ Gap l l', ∀ n : ℤ, deck n z ∈ Gap l l' → n = 0

variable {I : AnnularCut}

/-- A copy on the left edge. -/
theorem copy_mem (P : Arm A e M Y) (j : ℤ) {y : ℝ} (h : pt ((y : ℂ) * Complex.I) ∈ (AnnularCut.liftShift A j).trace) :
    pt (((y - fullTurn * j : ℝ) : ℂ) * Complex.I) ∈ A.trace := by
  rw [N79_1Rul.shift_trace] at h
  obtain ⟨x, hx, hx'⟩ := h
  obtain ⟨w, rfl⟩ := exists_pt (fun h => P.pole (h ▸ hx) : x ≠ pole)
  have h5 : deck j w = (y : ℂ) * Complex.I := pt_emb.injective hx'
  have h6 : w = ((y - fullTurn * j : ℝ) : ℂ) * Complex.I := by
    have : w = deck j w - fullTurn * j * Complex.I := by simp [deck]
    rw [this, h5]; push_cast; ring
  exact h6 ▸ hx

theorem set_first (hs : I.separated) (P : Arm A I.driver I.modulus Y) (h : Tame I A true) :
    ∃ φ φ', Set2 I A true (ext A) (ext (AnnularCut.liftShift A 1)) φ φ' I.driver (I.driver + fullTurn * (1 : ℤ)) 0 0 I.force
      Y (Y + fullTurn * (1 : ℤ)) := by
  have h2π : 0 < fullTurn := by unfold fullTurn; positivity
  have P' := P.shift 1
  have hr := P.range_shift 1
  have hb : Below (ext A) (deck 1 ∘ ext A) := ⟨h.1.1, h.1.2.1⟩
  have h0 : I.driver < I.force := by have := hs.1; linarith
  have h1 : I.force < I.driver + fullTurn := by have := hs.2; linarith
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hoff := h.2
  simp only [forbidden, if_true] at hoff
  obtain ⟨φ', hφ'⟩ := rep_shift P 1
  have i1 : (ext A 0).im = I.driver := run_im h01 P.start
  have i2 : (ext (AnnularCut.liftShift A 1) 0).im = I.driver + fullTurn * (1 : ℤ) := run_im h01 P'.start
  have hG : I.gap A true = Gap (ext A) (ext (AnnularCut.liftShift A 1)) := by
    unfold Gap; rw [down_congr hr]; rfl
  refine ⟨id, φ', frame_first hs P h, ?_, by simp, ?_, ?_, hG, rep_self P, hφ', ?_, ?_, by simp, by simp, by simp, ?_⟩
  · have := line_spec I.force I.driver
    exact (join_start (this.2.1.trans P.start.symm)).trans this.1
  · rw [i1]
    refine joint_of P h01 P.start fun y hy hyA => ?_
    rw [uIcc_of_le h0.le] at hy
    by_contra hne
    exact hoff y ⟨⟨by linarith [hy.1], hy.2⟩, hne⟩ hyA
  · rw [i2]
    refine joint_of P' h01 P'.start fun y hy hyA => ?_
    rw [uIcc_of_ge (by push_cast; linarith)] at hy
    by_contra hne
    have h3 := copy_mem P 1 hyA
    push_cast at hy h3 hne
    rw [mul_one] at hy h3 hne
    have h3' : pt (((y - fullTurn : ℝ) : ℂ) * Complex.I) ∈ A.trace := by push_cast; exact h3
    exact hoff (y - fullTurn) ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, fun h => hne (by have h : y - fullTurn = I.driver := h; linarith)⟩ h3'
  · rw [i1]; exact Subset.rfl
  · rw [i2]; intro y hy; push_cast at hy; rw [mul_one] at hy; exact hy
  · intro z hz n hn
    have e1 : Gap (ext A) (ext (AnnularCut.liftShift A 1)) = Gap (ext A) (deck 1 ∘ ext A) := by unfold Gap; rw [down_congr hr]
    rw [e1] at hz hn
    exact gap_shift P.proper hb hz hn

end IGBlueprint.Lib.N79_1RulWal
