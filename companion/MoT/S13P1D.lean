import MoT.S13P1C
import MoT.S13P1A

/-!
# 13.P1, part D: the pieces on one side of one cut bead form a regular chain, seen from the outer side

`one_bead`: one bead with regular area and length, infinite length on the side `s`, and a chord of 12.G whose contacts have no length. Then the list
of the pieces on the side `s` has the properties `Base` and `RayReg` for the outer bank `s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S12G
open scoped NNReal ENNReal Real Classical

namespace MoT.S13P1

open MoT.S13R3 (Ent tsum_ent)
open IGBlueprint.Lib.N5_3Fin (Good)
open MoT.S15B2 (On on_order on_apart on_runs)

variable {γ w : ℝ} {h : HField} {W : Curve} {s : Side} {p : Piece} {k : ℝ} {ws : Side → ℝ} {d : CutData}

/-- Disjoint sets inside `S` have total mass at most the mass of `S`. -/
theorem sum_le {ι α : Type} [Countable ι] [MeasurableSpace α] (μ : Measure α) (D : ι → Set α) (P : ι → Prop) (hm : ∀ i, MeasurableSet (D i))
    (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j)) {S : Set α} (hS : ∀ i, P i → D i ⊆ S) : ∑' i, (if P i then μ (D i) else 0) ≤ μ S := by
  have h1 : ∀ i, (if P i then μ (D i) else 0) = μ (if P i then D i else ∅) := fun i => by split_ifs <;> simp
  simp only [h1]
  rw [← measure_iUnion]
  · refine measure_mono (iUnion_subset fun i => ?_)
    split_ifs with hi
    exacts [hS i hi, empty_subset _]
  · intro i j hij
    show Disjoint (if P i then D i else ∅) (if P j then D j else ∅)
    split_ifs
    exacts [hd i j hij, disjoint_empty _, empty_disjoint _, disjoint_empty _]
  · intro i; split_ifs
    exacts [hm i, MeasurableSet.empty]

/-- A list of the pieces on the side `s` of the chord `W` in one bead with the field `h`. -/
structure List1 (γ : ℝ) (h : HField) (W : Curve) (s : Side) (d : CutData) : Prop where
  on : ∀ m, (d.out m).isSome → On W s (d.piece m) ∧ fieldAt d.out m = chg γ hWin (localCoord (d.piece m).F) h
  inj : ∀ m m', (d.out m).isSome → (d.out m').isSome → (d.piece m).U = (d.piece m').U → m = m'
  all : ∀ p, On W s p → ∃ m, (d.out m).isSome ∧ (d.piece m).U = p.U
  ord : ∀ m m', (d.out m).isSome → (d.out m').isSome → (lab d.out m < lab d.out m' ↔ (d.piece m).a .left < (d.piece m').a .left)

theorem list1 {q : RawChain (Dec hWin 1)} {l : ℝ} {c : Fin 1 → Curve} (hq : q 0 = some (l, h, c)) (h1 : ∀ i, (q i).isSome → i = 0)
    (hd : d.Of γ half (walls (sideOf s)) q) : List1 γ h (c 0) s d := by
  obtain ⟨a1, a2, a3, a4⟩ := hd
  have hcc : (fun _ : Fin 1 => c 0) = c := by funext j; rw [Subsingleton.elim j 0]
  have key : ∀ m, (d.out m).isSome → d.idx m = 0 ∧ On (c 0) s (d.piece m) ∧ fieldAt d.out m = chg γ hWin (localCoord (d.piece m).F) h := by
    intro m hm
    obtain ⟨⟨l', g⟩, e⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l1, h2, c1, e1, e2, e3⟩ := a1 m l' g e
    have h0 := h1 _ (by rw [e1]; rfl)
    rw [h0, hq] at e1
    simp only [Option.some.injEq, Prod.mk.injEq] at e1
    obtain ⟨-, rfl, rfl⟩ := e1
    refine ⟨h0, ?_, by simp [fieldAt, e, e3]⟩
    show IsPiece half (walls (sideOf s) fun _ : Fin 1 => c 0) _
    rw [hcc]; exact e2
  refine ⟨fun m hm => (key m hm).2, fun m m' hm hm' hU => a2 m m' hm hm' ((key m hm).1.trans (key m' hm').1.symm) hU, fun p hp => ?_, fun m m' hm hm' => ?_⟩
  · obtain ⟨m, hm, -, hU⟩ := a3 0 l h c hq p (by have := hp; unfold On at this; rwa [hcc] at this)
    exact ⟨m, hm, hU⟩
  · rw [a4 m m' hm hm', (key m hm).1, (key m' hm').1]
    simp

namespace List1

variable (H : List1 γ h W s d) (hc : Good W)
include H hc

theorem earlier {m m' : ℕ} (hm : (d.out m).isSome) (hm' : (d.out m').isSome) (hl : lab d.out m < lab d.out m') :
    (d.piece m).b s.opp ≤ (d.piece m').a s.opp := by
  have h1 := (on_order hc (H.on m hm).1 (H.on m' hm').1 .left).1 ((H.ord m m' hm hm').1 hl)
  have hU : (d.piece m).U ≠ (d.piece m').U := fun hU => by rw [H.inj m m' hm hm' hU] at hl; exact lt_irrefl _ hl
  rcases on_apart hc (H.on m hm).1 (H.on m' hm').1 hU with h2 | h2
  · exact h2
  · have h3 := (on_runs (H.on m' hm').1 s.opp).2.1
    linarith

theorem labels : S13C0.Labelled d.out := by
  intro m m' hm hm' e
  by_contra hne
  have hU : (d.piece m).U ≠ (d.piece m').U := fun hU => hne (H.inj m m' hm hm' hU)
  have n1 : ¬ (d.piece m).a s.opp < (d.piece m').a s.opp := fun h1 =>
    ((H.ord m m' hm hm').2 ((on_order hc (H.on m hm).1 (H.on m' hm').1 .left).2 h1)).ne e
  have n2 : ¬ (d.piece m').a s.opp < (d.piece m).a s.opp := fun h1 =>
    ((H.ord m' m hm' hm).2 ((on_order hc (H.on m' hm').1 (H.on m hm).1 .left).2 h1)).ne e.symm
  have h3 := (on_runs (H.on m hm).1 s.opp).2.1
  have h4 := (on_runs (H.on m' hm').1 s.opp).2.1
  rcases on_apart hc (H.on m hm).1 (H.on m' hm').1 hU with h2 | h2 <;> linarith

omit hc in
theorem area_eq (HA : AreaReadings γ h) {m : ℕ} (hm : (d.out m).isSome) : qArea γ (fieldAt d.out m) univ = qArea γ h (pt ⁻¹' (d.piece m).U) := by
  obtain ⟨h1, h2⟩ := H.on m hm
  rw [h2, area_conf HA (S13O.piece_fin (c := fun _ => W) h1).1 MeasurableSet.univ, univ_inter, image_dom h1]

omit hc in
theorem len_eq (HL : LengthReadings γ h) {m : ℕ} (hm : (d.out m).isSome) :
    qLenOn γ s.ray (fieldAt d.out m) s.ray = qLen γ h (outerImage (d.piece m).F s (Ioi 0)) := by
  obtain ⟨h1, h2⟩ := H.on m hm
  have h3 := (S13O.piece_length (c := fun _ => W) HL h1).2 _ Subset.rfl measurableSet_Ioi
  rw [image_Ioi] at h3
  rw [h2, h3]

omit H hc in
/-- The outer bank points at distance at most `R`. -/
theorem outer_len (hf : ∀ t x, bankLen γ h t (Ioc 0 x) < ⊤) {R : ℝ} {S : Set ℝ} (hS : ∀ v ∈ S, v ∈ s.ray ∧ |v| ≤ R) :
    ∃ T, S ⊆ T ∧ qLen γ h T < ⊤ := by
  have hB : Ioc (0 : ℝ) R ⊆ Ioi 0 := fun x hx => hx.1
  refine ⟨(fun x => s.sign * x) '' Ioc 0 R, fun v hv => ⟨s.sign * v, ⟨(hS v hv).1, ?_⟩, S13O.sign_mul_self s v⟩, ?_⟩
  · have := (hS v hv).2
    rw [← abs_of_pos (show 0 < s.sign * v from (hS v hv).1), abs_mul, Lib.N14_1.abs_sign, one_mul]; exact this
  · rw [← S13O.bankLen_apply γ h s hB measurableSet_Ioc]; exact hf s R

/-- Sums of areas and outer lengths of pieces in one ball. -/
theorem sums (HA : AreaReadings γ h) (hb : ∀ x, qArea γ h (Metric.ball 0 x) < ⊤) (HL : LengthReadings γ h)
    (hf : ∀ t x, bankLen γ h t (Ioc 0 x) < ⊤) (P : ℕ → Prop) {R : ℝ}
    (hR : ∀ m, (d.out m).isSome → P m → closure (pt ⁻¹' (d.piece m).U) ⊆ Metric.closedBall 0 R) :
    (∑' j, if (d.out j).isSome ∧ P j then qArea γ (fieldAt d.out j) univ else 0) < ⊤ ∧
      (∑' j, if (d.out j).isSome ∧ P j then qLenOn γ s.ray (fieldAt d.out j) s.ray else 0) < ⊤ := by
  have hU : ∀ i j : Ent d.out, i ≠ j → (d.piece i).U ≠ (d.piece j).U := fun i j hij e => hij (Subtype.ext (H.inj _ _ i.2 j.2 e))
  rw [tsum_ent d.out P, tsum_ent d.out P]
  constructor
  · simp only [fun j : Ent d.out => H.area_eq HA j.2]
    refine (sum_le (qArea γ h) (fun j : Ent d.out => pt ⁻¹' (d.piece j).U) (fun j => P j) (fun j => (dom_open (H.on j j.2).1).measurableSet)
      (fun i j hij => (dom_disjoint (H.on i i.2).1 (H.on j j.2).1 (hU i j hij)).preimage _)
      (S := Metric.ball 0 (R + 1)) fun j hj => ?_).trans_lt (hb _)
    exact subset_closure.trans ((hR j j.2 hj).trans (Metric.closedBall_subset_ball (by linarith)))
  · simp only [fun j : Ent d.out => H.len_eq HL j.2]
    obtain ⟨T, hT, hT'⟩ := outer_len (s := s) hf (R := R) (S := ⋃ j : Ent d.out, ⋃ _ : P j, outerImage (d.piece j).F s (Ioi 0)) (by
      intro v hv
      simp only [mem_iUnion] at hv
      obtain ⟨j, hj, hv⟩ := hv
      refine ⟨outer_ray_sub (H.on j j.2).1 hv, ?_⟩
      have := hR j j.2 hj (outer_closure (H.on j j.2).1 hv)
      rwa [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs] at this)
    refine (sum_le (qLen γ h) (fun j : Ent d.out => outerImage (d.piece j).F s (Ioi 0)) (fun j => P j) (fun j => outer_measurable (H.on j j.2).1)
      (fun i j hij => outer_disjoint hc (H.on i i.2).1 (H.on j j.2).1 (hU i j hij)) (S := T) fun j hj => ?_).trans_lt hT'
    exact (subset_iUnion₂ (s := fun (j : Ent d.out) (_ : P j) => outerImage (d.piece j).F s (Ioi 0)) j hj).trans hT

end List1

end MoT.S13P1
