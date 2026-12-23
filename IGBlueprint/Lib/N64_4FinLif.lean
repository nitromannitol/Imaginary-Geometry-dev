import IGBlueprint.Lib.N64_4FinAng
import IGBlueprint.Lib.N62_7FinWrd

/-!
# Node 64.4: the lift of the completed curve

`V Λ j`: the lift of the copy `j`, `mm a j` its sheet. `trace_iff`: the bank is the union of the lift of the stem and of these curves.
`contact`: its genuine points in the angle of the outer boundary.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N64_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N59_2Fin
open IGBlueprint.Lib.N60_3Fin (cat)

variable {a : Arrival} {Z : Curve} {K : ℝ} {s e : Side} {Λ : ℂ → ℂ}

/-- The left end and the right end of the outer boundary. -/
abbrev yR (a : Arrival) : ℝ := yc a.seam a.port .right
abbrev yL (a : Arrival) : ℝ := yc a.seam a.port .left

/-- The logarithm of the slit chart, as in `exists_angle`. -/
structure Ang (a : Arrival) (Λ : ℂ → ℂ) : Prop where
  cont : ContinuousOn Λ Hc
  exp : ∀ y ∈ Hc, Complex.exp (Λ y) = ph a.stem a.z a.seam y
  zero : Λ 0 = 0
  mono : StrictMonoOn (fun y : ℝ => (Λ y).im) (Icc (yR a) (yL a))
  turn : Λ (yL a) = Λ (yR a) + 2 * π * Complex.I
  re : ∀ y ∈ Icc (yR a) (yL a), (Λ (y : ℂ)).re = 0

/-- The sheet of the copy `j`. -/
def mm (a : Arrival) (j : ℕ) : ℤ := a.chosen.select ((a.turns : ℤ) - j) ((j : ℤ) - a.turns)

/-- The place of the chord `j` before the slit chart. -/
def en (a : Arrival) (j : ℕ) (s : ℝ) : Sph := a.entry a.chosen ((slitChord a j).run s)

/-- The lift of the copy `j`. -/
def V (a : Arrival) (Λ : ℂ → ℂ) (j : ℕ) (s : ℝ) : Sph := up (Λ (yo a.seam (en a j s)) + mm a j * (2 * π * Complex.I))

theorem cover_any {z : ℂ} (hz : z ∈ H) {T : ℂ} {q : Sph} (hq : q ∈ closure half) (h : Complex.exp T = bb z q) : coverOut (-z⁻¹) (up T) = q := by
  induction q using OnePoint.rec with
  | infty => exact coverOut_of_eq (dual_seed hz).1 (up_ne T) (by rw [ex_up, h]; rfl)
  | coe w => exact cover_up hz (closure_half_im hq) h

theorem entry_zero (a : Arrival) (s : Side) : a.entry s (pt 0) = realPt (a.port s) := by
  have := entry_real a s 0
  rw [mul_zero, add_zero] at this
  rw [← this]; unfold realPt; rw [Complex.ofReal_zero]

theorem entry_far (a : Arrival) (s : Side) : a.entry s (realPt (-a.width)) = realPt (a.port s.opp) := by
  rw [entry_real]; congr 1
  cases s
  · show a.corners.1 + -1 * -(a.corners.2 - a.corners.1) = a.corners.2; ring
  · show a.corners.2 + 1 * -(a.corners.2 - a.corners.1) = a.corners.1; ring

theorem entry_pole (a : Arrival) (s : Side) : a.entry s pole = pole := by cases s <;> rfl

theorem entry_seam (a : Arrival) : a.entry a.chosen (realPt (nearEnd a)) = realPt a.seam := by
  rw [entry_real]; congr 1; unfold nearEnd; rw [sign_cancel]; ring

section Pieces

variable (h : Known K s e a Z) (A : Ang a Λ)
include h

theorem en_mem {j : ℕ} (hj : j ≤ a.turns) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : en a j s ∈ closure half :=
  (turn_entry a a.chosen).maps' (h.sub j hj ⟨s, hs, rfl⟩)

theorem en_ne {j : ℕ} (hj : j ≤ a.turns) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : en a j s ≠ realPt a.seam := fun e => by
  unfold en at e
  rw [← entry_seam a] at e
  exact h.seam j hj ⟨s, hs, (turn_entry a a.chosen).inj e⟩

theorem en_zero {j : ℕ} (hj : j ≤ a.turns) : en a j 0 = realPt (a.port a.chosen) := by
  unfold en; rw [show (slitChord a j).run 0 = pt 0 from h.start j hj, entry_zero]

theorem en_one {j : ℕ} (hj : j ≤ a.turns) : en a j 1 = if j < a.turns then realPt (a.port a.chosen.opp) else pole := by
  unfold en; rw [show (slitChord a j).run 1 = _ from h.finish j hj]
  split_ifs
  · exact entry_far a _
  · exact entry_pole a _

theorem yo_port (s : Side) : yo a.seam (realPt (a.port s)) = (yc a.seam a.port s : ℂ) := by
  rw [yo_real (h.slit.corner_ne s)]; rfl

include A

theorem V_exp {j : ℕ} (hj : j ≤ a.turns) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    Complex.exp (Λ (yo a.seam (en a j s)) + mm a j * (2 * π * Complex.I)) = bb a.z (a.stem.hydroChart (en a j s)) := by
  rw [exp_sheet, A.exp _ (yo_mem (en_mem h hj hs) (en_ne h hj hs))]
  unfold ph; rw [qm_yo (en_ne h hj hs)]

theorem V_proj {j : ℕ} (hj : j ≤ a.turns) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    coverOut (-a.z⁻¹) (V a Λ j s) = a.place a.chosen ((slitChord a j).run s) :=
  cover_any h.slit.seed (h.slit.mapsTo (en_mem h hj hs)) (V_exp h A hj hs)

theorem V_lft {j : ℕ} (hj : j ≤ a.turns) :
    Lft a.z (N62_7Fin.copy N43_3Fin.flip N47_2Fin.jointGraph a j) (V a Λ j) := by
  have h1 : ContinuousOn (slitChord a j).run (Icc 0 1) := (continuous_run _).continuousOn
  have h2 : ContinuousOn (en a j) (Icc 0 1) := (turn_entry a a.chosen).cont.comp_continuousOn h1
  have h3 : ContinuousOn (fun s => a.place a.chosen ((slitChord a j).run s)) (Icc 0 1) :=
    (place_facts h.slit a.chosen).1.comp h1 fun s hs => h.sub j hj ⟨s, hs, rfl⟩
  refine ⟨?_, h3.congr fun s hs => V_proj h A hj hs, ?_, fun s _ => up_ne _⟩
  · exact up_cont.comp_continuousOn ((A.cont.comp (yo_cont h2 fun s hs => en_ne h hj hs) fun s hs =>
      yo_mem (en_mem h hj hs) (en_ne h hj hs)).add continuousOn_const)
  · exact ofFun_congr (h3.congr fun s hs => V_proj h A hj hs) fun s hs => V_proj h A hj hs

/-- The end of the lift before the copy `n`. -/
def Ed (a : Arrival) (Λ : ℂ → ℂ) (n : ℕ) : Sph := if n ≤ a.turns then V a Λ n 0 else pole

theorem V_glue {j : ℕ} (hj : j ≤ a.turns) : V a Λ j 1 = Ed a Λ (j+1) := by
  unfold Ed
  rcases hj.eq_or_lt with h1 | h1
  · rw [ite_eq_right (by omega)]
    unfold V
    rw [en_one h hj, ite_eq_right (by omega), yo_pole, A.zero, h1]
    have : mm a a.turns = 0 := by unfold mm; cases a.chosen <;> simp [Side.select]
    rw [this]; simp [up, N59_2Fin.exchange_zero]
  · rw [ite_eq_left (by omega)]
    unfold V
    rw [en_one h hj, ite_eq_left h1, en_zero h (by omega), yo_port h, yo_port h]
    congr 1
    have h2 := A.turn
    unfold mm
    unfold yL yR at h2
    rcases hc : a.chosen with _ | _
    · simp only [Side.select, Side.opp, ite_true]
      rw [h2]; push_cast; ring
    · simp only [Side.select, Side.opp, reduceCtorEq, ite_false]
      rw [h2]; push_cast; ring

/-- The lift of the stem which fits. -/
theorem stem_lft {T : ℝ → ℂ} (hT : LogLift a.z a.stem T) : ∃ m, Lft a.z a.stem (lm T m) ∧ lm T m 1 = Ed a Λ 0 := by
  have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have e1 : Complex.exp (T 1) = Complex.exp (Λ (yo a.seam (en a 0 0)) + mm a 0 * (2 * π * Complex.I)) := by
    rw [hT.exp 1 ⟨one_pos, le_rfl⟩, V_exp h A (Nat.zero_le _) h00, h.slit.run_one, en_zero h (Nat.zero_le _),
      (h.slit.corner _).2 (by cases a.chosen; exacts [.inl rfl, .inr rfl])]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e1
  refine ⟨-n, ⟨lm_cont h.slit hT _, ?_, ?_, fun s hs => by rw [lm_pos _ hs.1]; exact up_ne _⟩, ?_⟩
  · exact (continuous_run a.stem).continuousOn.congr fun s hs => lm_cover h.slit hT _ hs
  · conv_lhs => rw [← ofFun_run a.stem]
    exact ofFun_congr ((continuous_run a.stem).continuousOn.congr fun s hs => lm_cover h.slit hT _ hs) fun s hs => lm_cover h.slit hT _ hs
  · unfold Ed
    rw [lm_pos _ one_pos, ite_eq_left (Nat.zero_le _), hn]
    unfold V; congr 1; push_cast; ring

/-- The lift of the first copies. -/
theorem comp_lft {T : ℝ → ℂ} {m : ℤ} (hT : Lft a.z a.stem (lm T m)) (hm : lm T m 1 = Ed a Λ 0) : ∀ n ≤ a.turns + 1, ∃ F : ℝ → Sph,
    Lft a.z (((List.range n).map (N62_7Fin.copy N43_3Fin.flip N47_2Fin.jointGraph a)).foldl Curve.join a.stem) F ∧ F 1 = Ed a Λ n ∧
      F '' Icc 0 1 = lm T m '' Icc 0 1 ∪ {q | ∃ j < n, q ∈ V a Λ j '' Icc 0 1} := by
  intro n
  induction n with
  | zero => intro _; exact ⟨_, hT, hm, by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨F, h1, h2, h3⟩ := ih (by omega)
    have hn' : n ≤ a.turns := by omega
    have e1 : F 1 = V a Λ n 0 := by rw [h2]; exact ite_eq_left hn'
    refine ⟨cat F (V a Λ n), ?_, by rw [cat_one]; exact V_glue h A hn', ?_⟩
    · rw [List.range_succ, List.map_append, List.foldl_append]
      exact h1.join (V_lft h A hn') e1
    · rw [cat_image _ _ e1, h3, union_assoc]
      congr 1
      ext q
      constructor
      · rintro (⟨j, hj, hq⟩ | hq)
        · exact ⟨j, by omega, hq⟩
        · exact ⟨n, by omega, hq⟩
      · rintro ⟨j, hj, hq⟩
        rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with h4 | h4
        · exact .inr (h4 ▸ hq)
        · exact .inl ⟨j, h4, hq⟩

/-- **The bank is made of the lifts.** -/
theorem trace_iff : ∃ (T : ℝ → ℂ) (m : ℤ), LogLift a.z a.stem T ∧ lm T m 1 = V a Λ 0 0 ∧
    ∀ q, q ∈ Z.trace ↔ q ∈ lm T m '' Icc 0 1 ∨ ∃ j ≤ a.turns, q ∈ V a Λ j '' Icc 0 1 := by
  obtain ⟨T, hT⟩ := h.lift
  obtain ⟨m, h1, h2⟩ := stem_lft h A hT
  obtain ⟨F, h3, h4, h5⟩ := comp_lft h A h1 h2 _ le_rfl
  have h6 : Lft a.z (Z.map (coverOut (-a.z⁻¹))) Z.run := ⟨(continuous_run Z).continuousOn, h.proj, rfl, fun t ht e => by
    have := h.arm.simple ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h.arm.start.symm)
    exact ht.1.ne' this⟩
  rw [h.comp] at h6
  have h7 : Z.run 1 = F 1 := by
    rw [h4]; unfold Ed; rw [ite_eq_right (by omega)]; exact h.arm.finish
  have h8 : Z.trace = F '' Icc 0 1 := h6.unique h.slit.seed h3 h7
  refine ⟨T, m, hT, h2.trans (ite_eq_left (Nat.zero_le _)), fun q => ?_⟩
  rw [h8, h5]
  exact or_congr Iff.rfl ⟨fun ⟨j, hj, hq⟩ => ⟨j, by omega, hq⟩, fun ⟨j, hj, hq⟩ => ⟨j, by omega, hq⟩⟩

/-- **The genuine points of the bank.** -/
theorem contact {v : ℝ} (hv : v ≠ 0) (hvZ : realPt v ∈ Z.trace) : ∃ j ≤ a.turns, ∃ s ∈ Icc (0:ℝ) 1, ∃ y ∈ Icc (yR a) (yL a),
    yo a.seam (en a j s) = (y : ℂ) ∧ -v⁻¹ = (Λ (y:ℂ)).im + mm a j * (2 * π) := by
  obtain ⟨T, m, hT, hm, htr⟩ := trace_iff h A
  have hv0 : realPt v ≠ pt 0 := fun e => hv (by have := pt_inj e; exact_mod_cast this)
  obtain ⟨j, hj, s, hs, hsv⟩ : ∃ j ≤ a.turns, ∃ s ∈ Icc (0:ℝ) 1, V a Λ j s = realPt v := by
    rcases (htr _).1 hvZ with ⟨s, hs, h1⟩ | h1
    · rcases hs.1.eq_or_lt with h2 | h2
      · rw [← h2, lm_zero] at h1; exact absurd h1.symm hv0
      · rcases hs.2.eq_or_lt with h3 | h3
        · exact ⟨0, Nat.zero_le _, 0, ⟨le_rfl, zero_le_one⟩, by rw [← hm, ← h3]; exact h1⟩
        · exact absurd (h1 ▸ lm_half h.slit hT m ⟨h2, h3⟩) (Slit.real_notMem_half v)
    · obtain ⟨j, hj, s, hs, h2⟩ := h1
      exact ⟨j, hj, s, hs, h2⟩
  have h1 : Λ (yo a.seam (en a j s)) + mm a j * (2 * π * Complex.I) = ((-v⁻¹ : ℝ) : ℂ) * Complex.I := by
    have h2 := congrArg lg hsv
    unfold V at h2
    rw [lg_up] at h2
    rw [h2]; unfold lg
    rw [show realPt v = pt (v:ℂ) from rfl, wc_pt (Complex.ofReal_ne_zero.2 hv)]
    push_cast; ring
  have hq := en_mem h hj hs
  have h2 : ‖bb a.z (a.stem.hydroChart (en a j s))‖ = 1 := by
    rw [← V_exp h A hj hs, h1, Complex.norm_exp_ofReal_mul_I]
  have h3 : a.stem.hydroChart (en a j s) ∈ frontier half := by
    rw [N17_2Far.isOpen_half.frontier_eq]
    refine ⟨h.slit.mapsTo hq, ?_⟩
    rintro ⟨w, hw, h4⟩
    rw [← h4] at h2
    exact (bb_norm_lt h.slit.seed hw).ne h2
  obtain ⟨y, hy, hyo⟩ : ∃ y ∈ Icc (yR a) (yL a), yo a.seam (en a j s) = (y : ℂ) := by
    have h5 := yc_sign h.slit
    rcases real_class h.slit hq h3 (en_ne h hj hs) with h4 | ⟨v', h4, h6⟩
    · exact ⟨0, ⟨h5.1.le, h5.2.le⟩, by rw [h4, yo_pole]; simp⟩
    · rw [h4]
      rcases h6 with h6 | h6
      · obtain ⟨h7, h8⟩ := (yo_outer h.slit).1 h6
        exact ⟨_, ⟨(h5.1.trans h8.1).le, h8.2⟩, yo_real h7⟩
      · obtain ⟨h7, h8⟩ := (yo_outer h.slit).2 h6
        exact ⟨_, ⟨h8.1, (h8.2.trans h5.2).le⟩, yo_real h7⟩
  refine ⟨j, hj, s, hs, y, hy, hyo, ?_⟩
  rw [hyo] at h1
  have := congrArg Complex.im h1
  simpa using this.symm

/-- The other direction, for the last chord. -/
theorem contact' {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) {y : ℝ} (hy : y ∈ Icc (yR a) (yL a)) (hyo : yo a.seam (en a a.turns s) = (y : ℂ)) (h0 : (Λ (y:ℂ)).im ≠ 0) :
    V a Λ a.turns s = realPt (-((Λ (y:ℂ)).im)⁻¹) ∧ realPt (-((Λ (y:ℂ)).im)⁻¹) ∈ Z.trace := by
  obtain ⟨T, m, hT, hm, htr⟩ := trace_iff h A
  have h1 : V a Λ a.turns s = realPt (-((Λ (y:ℂ)).im)⁻¹) := by
    unfold V
    have h2 : mm a a.turns = 0 := by unfold mm; cases a.chosen <;> simp [Side.select]
    have h3 : Λ (y:ℂ) = ((Λ (y:ℂ)).im : ℂ) * Complex.I := Complex.ext (by simp [A.re y hy]) (by simp)
    rw [hyo, h2, Int.cast_zero, zero_mul, add_zero, h3]
    unfold up
    rw [show -Complex.I * (((Λ (y:ℂ)).im : ℂ) * Complex.I) = ((Λ (y:ℂ)).im : ℂ) by linear_combination -((Λ (y:ℂ)).im : ℂ) * Complex.I_sq,
      exchange_of_ne (Complex.ofReal_ne_zero.2 h0)]
    show pt _ = pt _
    congr 1; push_cast
    congr 2
    simp
  exact ⟨h1, (htr _).2 (.inr ⟨a.turns, le_rfl, s, hs, h1⟩)⟩

end Pieces

end IGBlueprint.Lib.N64_4Fin
