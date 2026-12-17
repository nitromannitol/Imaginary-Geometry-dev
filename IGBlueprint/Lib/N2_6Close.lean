import IGBlueprint.Lib.N2_6NoLeft
import IGBlueprint.Lib.N2_5Every
import IGBlueprint.Lib.N2_5NoDefect

/-!
# Node 2.6: closing the case without a left mark

IG.tex 1010 and 1015-1016: with no left mark the outer left mark is the zero-weight seed at `0⁻`.
The seed coordinate is available on an evolution whose path conditions hold at every point
(`N2_5.seedLeftEvery`, from the checked `N2_5.seedNoDefect`), so the argument runs on the good set
of `OnGood` and the clock bound is carried back to the full space.

* `clockBound_of_onG`: a clock bound on the good set gives one on the whole space;
* `clockBound_seed`: the clock bound from an evolution with a seed coordinate as left mark;
* `n2_6_noLeft`, `n2_6_full`: node 2.6.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_6

open IGBlueprint

open Classical in
/-- A companion on the good set, extended by `0`. -/
def extG {Ω : Type} (G : Set Ω) (VM : G → ℝ≥0 → ℝ) (ω : Ω) : ℝ≥0 → ℝ :=
  if h : ω ∈ G then VM ⟨ω, h⟩ else fun _ => 0

theorem extG_val {Ω : Type} {G : Set Ω} (VM : G → ℝ≥0 → ℝ) (x : G) :
    extG G VM x.1 = VM x := by
  unfold extG
  exact dif_pos x.2

/-- **The clock bound passes from the good set to the whole space.** -/
theorem clockBound_of_onG {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Set Ω}
    (hG : MeasurableSet G) (hP : ∀ᵐ ω ∂P, ω ∈ G) {X : Ω → Stage} {i : ℕ}
    (h : ClockBound (OnGood.onG P G) (fun x : G => X x.1) i) : ClockBound P X i := by
  obtain ⟨VM, C, hVM, hC⟩ := h
  refine ⟨extG G VM, C, ?_, fun ε hε T M hM => ?_⟩
  · refine (OnGood.ae_onG_iff hG hP (p := fun ω => (X ω).life = ⊤ →
      Continuous (extG G VM ω) ∧ Antitone (extG G VM ω) ∧
        ∀ t, extG G VM ω t ≤ (X ω).W t)).1 ?_
    filter_upwards [hVM] with x hx
    show (X x.1).life = ⊤ → Continuous (extG G VM x.1) ∧ Antitone (extG G VM x.1) ∧
        ∀ t, extG G VM x.1 t ≤ (X x.1).W t
    rw [extG_val]
    exact hx
  · set S : Set Ω := {ω | (X ω).life = ⊤ ∧
      clockEvent (X ω).W ((X ω).V .right i) (extG G VM ω) ε T M} with hS
    have hdiff : P (S \ G) = 0 :=
      measure_mono_null (fun ω hω => hω.2) (ae_iff.1 hP)
    have hinter : P (S ∩ G) = OnGood.onG P G (Subtype.val ⁻¹' S) := by
      rw [OnGood.onG, (MeasurableEmbedding.subtype_coe hG).comap_apply,
        Subtype.image_preimage_coe, inter_comm]
    have hpre : Subtype.val ⁻¹' S = {x : G | (X x.1).life = ⊤ ∧
        clockEvent (X x.1).W ((X x.1).V .right i) (VM x) ε T M} := by
      ext x
      simp only [hS, mem_preimage, mem_setOf_eq, extG_val]
    calc P S ≤ P (S ∩ G) + P (S \ G) := measure_le_inter_add_diff P S G
      _ = OnGood.onG P G {x : G | (X x.1).life = ⊤ ∧
          clockEvent (X x.1).W ((X x.1).V .right i) (VM x) ε T M} := by
        rw [hdiff, add_zero, hinter, hpre]
      _ ≤ ENNReal.ofReal (C / M) := hC ε hε T M hM

/-- **The clock bound from a seed coordinate** as the zero-weight left mark of a word without
left marks. -/
theorem clockBound_seed {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {q : ℝ} {w : Word} {X : Ω → Stage}
    {B : ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → ℝ}
    (hE : InteractingSLE.IsIntegratedSLEEvolution q
      (Fin.cons (0 : ℝ) w.xL : Fin (w.left.length + 1) → ℝ) w.xR
      (Fin.cons (0 : ℝ) w.ρL : Fin (w.left.length + 1) → ℝ) w.ρR P F (fun t ω => (X ω).W t)
      (Fin.cons V (fun i t ω => (X ω).left w i t) : Fin (w.left.length + 1) → ℝ≥0 → Ω → ℝ)
      (fun i t ω => (X ω).right w i t) B (fun ω => (X ω).life))
    (hq : 0 < q) (hw : w.ready) (hc : 2 * (2 + ∑ i, w.ρR i) < q) (hL : w.left = [])
    (i iP : Fin w.right.length) (hiP : ∀ j, j ≤ iP)
    (hright : ∀ᵐ ω ∂P, (X ω).life = ⊤ → (X ω).V .right i = (X ω).V .right iP) :
    ClockBound P X i := by
  have h0 : w.left.length = 0 := by rw [hL]; rfl
  have hz : ∀ j : Fin (w.left.length + 1), j = 0 := fun j =>
    Fin.ext (by have := j.isLt; rw [Fin.val_zero]; omega)
  have hE2 : InteractingSLE.IsIntegratedSLEEvolution (seedProc q w X B V).q
      (seedProc q w X B V).xL (seedProc q w X B V).xR (seedProc q w X B V).ρL
      (seedProc q w X B V).ρR P F (seedProc q w X B V).W (seedProc q w X B V).VL
      (seedProc q w X B V).VR (seedProc q w X B V).B (seedProc q w X B V).ζ := hE
  have hxL0 : ∀ j, (seedProc q w X B V).xL j = 0 := fun j => by
    rw [hz j]
    rfl
  have hρL0 : ∀ j, (seedProc q w X B V).ρL j = 0 := fun j => by
    rw [hz j]
    rfl
  have hord : InteractingSLE.IsOrderedForceWord (seedProc q w X B V).xL
      (seedProc q w X B V).xR :=
    ⟨fun a b _ => le_of_eq (by rw [hxL0 a, hxL0 b]), fun j => (hxL0 j).le, hw.1.2.2.1,
      hw.1.2.2.2⟩
  have hthr : ¬ InteractingSLE.ForceWord.ThresholdCondition (seedProc q w X B V).ρL
      (seedProc q w X B V).ρR 0 (seedProc q w X B V).xL (seedProc q w X B V).xR := by
    rintro (h | h)
    · have hs : ∑ j ∈ Finset.univ.filter (fun j => (seedProc q w X B V).xL j = 0),
          (seedProc q w X B V).ρL j = 0 :=
        Finset.sum_eq_zero fun j _ => hρL0 j
      linarith
    · exact hw.2 (Or.inr h)
  have ho : -2 < ∑ j, (seedProc q w X B V).ρL j := by
    have hs : ∑ j, (seedProc q w X B V).ρL j = 0 := Finset.sum_eq_zero fun j _ => hρL0 j
    rw [hs]
    norm_num
  obtain ⟨C, f, hfm, hmom, hlim⟩ := exit_moment_ev (seedProc q w X B V) hE2 hord hthr hq hc ho
    iP hiP 0 (fun j => le_of_eq (hz j))
  refine clockBound_of_seq (fun ω t => (seedProc q w X B V).VL 0 t ω) C ?_ f hfm hmom ?_
  · filter_upwards [hE2.2.2.2.2] with ω hp hl
    have hpath : (seedProc q w X B V).Path ω := hp
    have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < (seedProc q w X B V).ζ ω := fun t => by
      show (t : ℝ≥0∞) < (X ω).life
      rw [hl]; exact ENNReal.coe_lt_top
    refine ⟨?_, fun s t hst => Proc.VL_anti hpath 0 hst (hlt t), fun t => ?_⟩
    · obtain ⟨-, -, -, -, hvLc, -⟩ := hpath
      exact continuousOn_univ.1 ((hvLc 0).mono fun t _ => hlt t)
    · obtain ⟨-, -, -, -, -, -, -, hLw, -⟩ := hpath
      exact hLw t (hlt t) 0
  · intro ε hε T M
    filter_upwards [hlim ε hε T M, hright] with ω h1 h2 hl hev
    rw [h2 hl] at hev
    exact h1 hl hev

/-- **Node 2.6 when the word has no left mark.** -/
theorem n2_6_noLeft (q : ℝ) (w : Word) (hq : 0 < q) (hw : w.ready)
    (hr : w.total .right < avoid q) (x : ℝ) (hx : IsGreatest (w.sites .right) x)
    (hL : w.left = []) :
    ∀ᵐ a ∂stageLaw q w, x = 0 ∨ (∃ t, a.toDrive.swallows x t) ∨
      (a.life < ⊤ ∧ a.toDrive.exposed x a.life.toNNReal) := by
  have hc : 2 * (2 + ∑ i, w.ρR i) < q := by
    rw [total_right] at hr
    unfold avoid at hr
    linarith
  have h0 : w.left.length = 0 := by rw [hL]; rfl
  refine n2_6_of_clockBound q w hq hw x hx fun i hxi _ e X hR => ?_
  have hiPlt : w.right.length - 1 < w.right.length := by
    have := i.isLt
    omega
  have hiP : ∀ j : Fin w.right.length, j ≤ ⟨w.right.length - 1, hiPlt⟩ := fun j =>
    Fin.le_iff_val_le_val.2 (Nat.le_sub_one_of_lt j.isLt)
  have hmem : w.xR ⟨w.right.length - 1, hiPlt⟩ ∈ w.sites .right :=
    ⟨w.ρR ⟨w.right.length - 1, hiPlt⟩, List.mem_iff_get.2 ⟨⟨w.right.length - 1, hiPlt⟩, rfl⟩⟩
  have hle : w.xR ⟨w.right.length - 1, hiPlt⟩ ≤ w.xR i := by
    rw [hxi]
    exact hx.2 hmem
  have heq : w.xR i = w.xR ⟨w.right.length - 1, hiPlt⟩ :=
    le_antisymm (hw.1.2.2.1 (hiP i)) hle
  have hright := ae_right_eq hR i ⟨w.right.length - 1, hiPlt⟩ (hiP i) heq
  obtain ⟨F, B, hPm, hE⟩ := hR.2.1
  haveI := hPm
  obtain ⟨G, hG, hPG, hGp⟩ := OnGood.exists_good hE.2.2.2.2
  haveI := OnGood.isProbabilityMeasure_onG hG hPG
  have hEG := OnGood.evolution_onG hG hPG hE
  have hneg : ∀ j : Fin w.left.length, w.xL j < 0 := fun j => absurd j.isLt (by omega)
  obtain ⟨V, hE'⟩ := N2_5.seedLeftEvery N2_5.seedNoDefect q hq w.xL w.xR w.ρL w.ρR hw.1 hneg
    (OnGood.onG e.law G) (OnGood.filt F G) _ _ _ _ _ hEG (fun y => hGp y.1 y.2)
  have hrightG : ∀ᵐ y ∂OnGood.onG e.law G, (X y.1).life = ⊤ →
      (X y.1).V .right i = (X y.1).V .right (⟨w.right.length - 1, hiPlt⟩ : Fin w.right.length) :=
    (OnGood.ae_onG_iff hG hPG (p := fun ω => (X ω).life = ⊤ →
      (X ω).V .right i = (X ω).V .right (⟨w.right.length - 1, hiPlt⟩ : Fin w.right.length))).2
      hright
  exact clockBound_of_onG hG hPG (clockBound_seed (X := fun y : G => X y.1)
    (B := fun t y => B t y.1) (V := V) hE' hq hw hc hL i ⟨w.right.length - 1, hiPlt⟩ hiP hrightG)

/-- **Node 2.6.** -/
theorem n2_6_full (q : ℝ) (w : Word) (hq : 0 < q) (hw : w.ready)
    (hr : w.total .right < avoid q) (hl : -2 < w.total .left)
    (x : ℝ) (hx : IsGreatest (w.sites .right) x) :
    ∀ᵐ a ∂stageLaw q w, x = 0 ∨ (∃ t, a.toDrive.swallows x t) ∨
      (a.life < ⊤ ∧ a.toDrive.exposed x a.life.toNNReal) := by
  by_cases hL : w.left = []
  · exact n2_6_noLeft q w hq hw hr x hx hL
  · exact n2_6_of_left q w hq hw hr hl x hx hL

end IGBlueprint.Lib.N2_6
