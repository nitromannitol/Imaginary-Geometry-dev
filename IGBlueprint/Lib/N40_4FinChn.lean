import IGBlueprint.Lib.N40_4FinTwn
import IGBlueprint.Lib.N40_4FinSqt

/-!
# Node 40.4: the chart of the own state and the tail of the ray, along the pieces

`acc`: the chart and the derivative argument after `m` pieces. `chain`: if the past of the switched path after each piece is the part of
the crossing `Z` up to the time `σ j`, then the rest of the crossing is read in this chart. `acc_same`: the chart is a function of the record.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N42_1Fin (Reg Geo)
open IGBlueprint.Lib.N42_4Fin

variable {k : ℝ} {ps : ℕ → Switch} {g g' : HField} {m : ℕ} {I : Set ℝ} {Z : ℝ → ℂ} {W : ℝ≥0 → ℝ} {σ : ℕ → ℝ}

/-- The strand of the piece `j` and its cut time. -/
abbrev sd (k : ℝ) (ps : ℕ → Switch) (g : HField) (j : ℕ) : Stage := (sta k ps g j).strand k (ps j).1
abbrev ct (k : ℝ) (ps : ℕ → Switch) (g : HField) (j : ℕ) : ℝ≥0 := (cta k (sta k ps g j) (ps j)).toNNReal

/-- The chart and the derivative argument after `m` pieces. -/
def acc (k : ℝ) (ps : ℕ → Switch) (g : HField) : ℕ → (ℂ → ℂ) × (ℂ → ℝ)
  | 0 => (id, fun _ => 0)
  | m + 1 => ((acc k ps g m).1 ∘ (sd k ps g m).unzip (ct k ps g m),
      fun z => (acc k ps g m).2 ((sd k ps g m).unzip (ct k ps g m) z) + lg (sd k ps g m) (ct k ps g m) z)

/-- The times after the first `j` changes. -/
def aft (I : Set ℝ) (σ : ℕ → ℝ) (j : ℕ) : Set ℝ := {t | t ∈ I ∧ ∀ r < j, σ r < t}

theorem aft_succ (j : ℕ) : aft I σ (j + 1) = aft I σ j ∩ Ioi (σ j) := by
  ext t
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun r hr => h2 r (by omega)⟩, h2 j (by omega)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun r hr => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h | rfl
    · exact h2 r h
    · exact h3

theorem aft_zero : aft I σ 0 = I := by ext t; exact ⟨fun h => h.1, fun h => ⟨h, fun r hr => absurd hr (Nat.not_lt_zero _)⟩⟩

/-- The pasts are the parts of the crossing. -/
structure Pcs (k : ℝ) (ps : ℕ → Switch) (g : HField) (m : ℕ) (I : Set ℝ) (Z : ℝ → ℂ) (σ : ℕ → ℝ) : Prop where
  fair : Fair k ps g
  live : (sta k ps g m).done = false
  run : Run I Z
  mem : ∀ j < m, σ j ∈ I
  mono : ∀ j < m, ∀ r < j, σ r < σ j
  past : ∀ j < m, (sta k ps g (j + 1)).past.trace = insert (pt 0) ((fun r => pt (Z r)) '' (I ∩ Iic (σ j)))

theorem Pcs.past_le (H : Pcs k ps g m I Z σ) {j : ℕ} (hj : j ≤ m) {t : ℝ} (ht : t ∈ aft I σ j) : pt (Z t) ∉ (sta k ps g j).past.trace := by
  have h0 : pt (Z t) ≠ pt 0 := fun h => (H.run.mem t ht.1).2 (OnePoint.coe_injective h)
  cases j with
  | zero =>
    have e : (sta k ps g 0).past.trace = {pt 0} := by
      show (Curve.const (realPt 0)).trace = _
      rw [const_trace]; simp [realPt]
    rw [e]; exact h0
  | succ j =>
    rw [H.past j hj]
    rintro (h | ⟨r, ⟨h1, h2⟩, h3⟩)
    · exact h0 h
    · have := H.run.inj h1 ht.1 (OnePoint.coe_injective h3)
      exact absurd (ht.2 j (Nat.lt_succ_self j)) (not_lt.2 (this ▸ h2))

theorem Pcs.past_next (H : Pcs k ps g m I Z σ) {j : ℕ} (hj : j < m) :
    (sta k ps g (j + 1)).past.trace = (sta k ps g j).past.trace ∪ (fun r => pt (Z r)) '' (aft I σ j ∩ Iic (σ j)) := by
  have h0 : pt 0 ∈ (sta k ps g j).past.trace := by
    cases j with
    | zero => 
      show pt 0 ∈ (Curve.const (realPt 0)).trace
      rw [const_trace]; simp [realPt]
    | succ j => rw [H.past j (by omega)]; exact Or.inl rfl
  rw [H.past j hj]
  apply subset_antisymm
  · rintro _ (rfl | ⟨r, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl h0
    · by_cases h3 : r ∈ aft I σ j
      · exact Or.inr ⟨r, ⟨h3, h2⟩, rfl⟩
      · left
        have h4 : ∃ v < j, r ≤ σ v := by
          by_contra h
          push Not at h
          exact h3 ⟨h1, h⟩
        obtain ⟨v, hv, hv'⟩ := h4
        cases j with
        | zero => exact absurd hv (Nat.not_lt_zero _)
        | succ j =>
          rw [H.past j (by omega)]
          refine Or.inr ⟨r, ⟨h1, hv'.trans ?_⟩, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h | rfl
          · exact (H.mono j (by omega) v h).le
          · exact le_rfl
  · rintro _ (h | ⟨r, ⟨h1, h2⟩, rfl⟩)
    · cases j with
      | zero =>
        have : _ ∈ (Curve.const (realPt 0)).trace := h
        rw [const_trace] at this
        rw [this]; exact Or.inl (by simp [realPt])
      | succ j =>
        rw [H.past j (by omega)] at h
        rcases h with h | ⟨r, ⟨h1, h2⟩, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨r, ⟨h1, le_trans h2 (H.mono (j + 1) hj j (Nat.lt_succ_self j)).le⟩, rfl⟩
    · exact Or.inr ⟨r, ⟨h1.1, h2⟩, rfl⟩

theorem Pcs.pos (H : Pcs k ps g m I Z σ) {j : ℕ} (hj : j < m) :
    0 < ct k ps g j ∧ (ct k ps g j : ℝ≥0∞) < (sd k ps g j).life ∧ cta k (sta k ps g j) (ps j) = ct k ps g j ∧
      Reg ((sta k ps g j).turn k (ps j).1) (sd k ps g j) ∧ (sta k ps g (j+1)) = N40_1Fin.cut (sta k ps g j) k (ps j) ∧
      (sta k ps g (j + 1)).past.trace = (sta k ps g j).past.trace ∪ pnt k (sta k ps g j) (ps j).1 '' Iic (ct k ps g j) := by
  have l := live_le (Nat.succ_le_of_lt hj) H.live
  have l' := live_prev l
  have hs := H.fair.sound l'
  rw [sta_succ] at l
  obtain ⟨hr, hl, e, ht⟩ := live_step hs l
  have g1 := (hs.2 hr).ok
  have e1 : cta k (sta k ps g j) (ps j) = ct k ps g j := (ENNReal.coe_toNNReal hl.ne_top).symm
  refine ⟨?_, by rwa [← e1], e1, g1.reg, by rw [sta_succ]; exact e, by rw [sta_succ]; exact ht⟩
  by_contra h0
  have h0 : ct k ps g j = 0 := le_antisymm (not_lt.1 h0) zero_le
  have h1 : pt (Z (σ j)) ∈ (sta k ps g (j + 1)).past.trace := by
    rw [H.past j hj]; exact Or.inr ⟨σ j, ⟨H.mem j hj, le_refl (σ j)⟩, rfl⟩
  rw [sta_succ, ht] at h1
  have h2 := H.past_le hj.le (t := σ j) ⟨H.mem j hj, H.mono j hj⟩
  rcases h1 with h1 | ⟨r, hr', h1⟩
  · exact h2 h1
  · have hr' : r ≤ ct k ps g j := hr'
    rw [h0] at hr'
    have : r = 0 := le_antisymm hr' zero_le
    rw [this] at h1
    apply h2
    rw [← h1]
    show (sta k ps g j).chart (pt ((sd k ps g j).η 0)) ∈ _
    rw [show (sd k ps g j).η 0 = 0 from g1.reg.gen.1.1, hs.1.tip]
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- **The tail of the crossing in the own chart.** -/
theorem chain (H : Pcs k ps g m I Z σ) (hW : (runPath I Z).driven W) : ∀ j ≤ m,
    Ow k g (sta k ps g j) (acc k ps g j).1 (acc k ps g j).2 ∧ Fro (acc k ps g j).1 (sta k ps g j).past.trace ∧
      ∃ Z', Tlw (sta k ps g j) (acc k ps g j).1 (acc k ps g j).2 I Z W (aft I σ j) Z' := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨Ow.start k _ g, fro_id _, Z, by rw [aft_zero]; exact Tlw.start k _ g H.run hW⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2, Z', h3⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := H.pos hj
    have hs := H.fair.sound (live_le (Nat.le_of_succ_le hj) H.live)
    have hc : (sta k ps g (j + 1)).chart = (sta k ps g j).chart ∘ (sd k ps g j).zipChart (ct k ps g j) := by rw [a5]; rfl
    refine ⟨h1.cut a4 a2.le hc (by rw [a5]; rfl), h2.cut h1.conf h1.f a4 a2.le (by rw [a6]; exact subset_union_left)
      (fun r hr => by rw [a6]; exact Or.inr ⟨r, hr, rfl⟩), ?_⟩
    rw [aft_succ]
    exact h3.next hs.1 a4 a1 a2.le ⟨H.mem j hj, H.mono j hj⟩ (fun r hr => H.past_le (Nat.le_of_succ_le hj) hr)
      (by rw [← H.past_next hj, a6]; rfl) hc

theorem unzip_same {w w' : Word} {a b : Stage} {t : ℝ≥0} (ha : Reg w a) (hb : Reg w' b) (h : a.readAt t = b.readAt t) :
    a.unzip t = b.unzip t ∧ lg a t = lg b t := by
  obtain ⟨a', g, gW, -⟩ := reg_full ha
  obtain ⟨b', f, fW, -⟩ := reg_full hb
  have h1 : EqOn a'.toDrive.realDriver b'.toDrive.realDriver (Icc 0 t) := fun r hr => by
    have := congrFun (congrArg Prod.fst h) r.toNNReal
    have e : min t r.toNNReal = r.toNNReal := min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr.2)
    have : a.W (min t r.toNNReal) = b.W (min t r.toNNReal) := this
    unfold Drive.realDriver
    rwa [gW, fW, ← e]
  have e1 : a'.toDrive.realDriver = a.toDrive.realDriver := by unfold Drive.realDriver; rw [gW]
  have e2 : b'.toDrive.realDriver = b.toDrive.realDriver := by unfold Drive.realDriver; rw [fW]
  have h2 : a.unzip t = b.unzip t := by
    funext y
    have := unzip_congr h1 g f y
    unfold Stage.unzip at this ⊢
    rwa [e1, e2] at this
  refine ⟨h2, ?_⟩
  have h3 := log_congr h1
  rw [e1, e2] at h3
  funext z
  unfold lg
  rw [h2, h3]

/-- **The chart is a function of the record.** -/
theorem acc_same (hF : Fair k ps g) (hF' : Fair k ps g') (h : (sta k ps g m).done = false) (h' : (sta k ps g' m).done = false)
    (hr : (sta k ps g m).record = (sta k ps g' m).record) : ∀ j ≤ m, acc k ps g j = acc k ps g' j := by
  intro j
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    intro hj
    obtain ⟨-, h2⟩ := eqs_rec hF hF' h h' hr j (Nat.le_of_succ_le hj)
    obtain ⟨h3, h4⟩ := h2 hj
    have r : ∀ {g}, Fair k ps g → (sta k ps g m).done = false → ∃ w, Reg w (sd k ps g j) := fun hF h => by
      have l := live_le hj h
      rw [sta_succ] at l
      exact ⟨_, ((hF.sound (live_le (Nat.le_of_succ_le hj) h)).2 (step_live l).1).ok.reg⟩
    obtain ⟨w, r1⟩ := r hF h
    obtain ⟨w', r2⟩ := r hF' h'
    have e : ct k ps g j = ct k ps g' j := by unfold ct; rw [h3]
    obtain ⟨u1, u2⟩ := unzip_same r1 r2 h4
    have u1 : (sd k ps g j).unzip (ct k ps g j) = (sd k ps g' j).unzip (ct k ps g' j) := by rw [← e]; exact u1
    have u2 : lg (sd k ps g j) (ct k ps g j) = lg (sd k ps g' j) (ct k ps g' j) := by rw [← e]; exact u2
    show (_, _) = (_, _)
    rw [ih (Nat.le_of_succ_le hj), u1, u2]

end IGBlueprint.Lib.N40_4Fin
