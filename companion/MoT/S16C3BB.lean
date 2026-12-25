import MoT.S16C3BA
import MoT.GEN

/-!
# 16.C3b, 16.C3c, part B: the lengths of the beads, and dilations

`Bankable ν`: a measure on `(0,∞)` without atoms, with full support, finite near the opening. `ClockChain γ r`: every bead has such lengths on both banks, the
lengths of the earlier beads are finite, the whole banks are infinite. `ae_clockChain`, from 4.S1 (`SrfOpen`: `GEN.ae_wedge_area_length`, `GEN.ae_thick_bank`, `GEN.ae_thin`).
`bankLen_dil`: a dilation of a bead dilates the lengths of its banks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S16C3B

variable {γ : ℝ}

/-- A length on a bank `(0,∞)`: no atoms, full support, finite near the opening. -/
structure Bankable (ν : Measure ℝ) : Prop where
  off : ν (Ioi 0)ᶜ = 0
  atom : ∀ x, ν {x} = 0
  pos : ∀ B ⊆ Ioi (0 : ℝ), IsOpen B → B.Nonempty → 0 < ν B
  fin : ∀ x, ν (Ioc 0 x) < ⊤

theorem bankLen_apply (h : HField) (s : Side) {B : Set ℝ} (hB : MeasurableSet B) :
    bankLen γ h s B = qLen γ h ((fun x => s.sign * x) ⁻¹' (B ∩ Ioi 0)) := by
  rw [bankLen, Measure.restrict_apply hB, Measure.map_apply (measurable_const_mul _) (hB.inter measurableSet_Ioi)]

theorem sign_ne (s : Side) : s.sign ≠ 0 := by cases s <;> simp [Side.sign]

theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

theorem pre_sub (s : Side) (B : Set ℝ) : (fun x => s.sign * x) ⁻¹' (B ∩ Ioi 0) ⊆ {0}ᶜ := fun x hx h0 => by
  have h1 : 0 < s.sign * x := hx.2
  rw [h0, mul_zero] at h1
  exact lt_irrefl _ h1

theorem bankable {h : HField} (H : LengthReadings γ h) (hf : ∀ s x, bankLen γ h s (Ioc 0 x) < ⊤) (s : Side) : Bankable (bankLen γ h s) where
  off := by rw [bankLen_apply h s measurableSet_Ioi.compl, compl_inter_self, preimage_empty, measure_empty]
  atom x := by
    rw [bankLen_apply h s (measurableSet_singleton x)]
    refine measure_mono_null (fun y hy => ?_) (H.diffuse.1 (s.sign * x))
    show y = s.sign * x
    rw [← show s.sign * y = x from hy.1, ← mul_assoc, sign_sq, one_mul]
  pos B hB ho hne := by
    rw [bankLen_apply h s ho.measurableSet]
    refine H.diffuse.2 _ (pre_sub s B) ((ho.inter isOpen_Ioi).preimage (continuous_const_mul _)) ?_
    obtain ⟨x, hx⟩ := hne
    have e : s.sign * (s.sign * x) = x := by rw [← mul_assoc, sign_sq, one_mul]
    exact ⟨s.sign * x, by rw [mem_preimage, e]; exact ⟨hx, hB hx⟩⟩
  fin := hf s

/-- The dilation `z ↦ a z` as a chart which carries the two rays. -/
theorem edgeChart_mul {a : ℝ} (ha : 0 < a) : EdgeChart (mulChart a) hWin hWin {0}ᶜ {0}ᶜ fun x => a * x := by
  refine ⟨conf_mul_half ha, ⟨isOpen_compl_singleton, fun x _ => ⟨1, one_pos, by ext z; exact and_comm⟩⟩, fun x hx => ⟨mul_ne_zero ha.ne' hx, ?_⟩⟩
  have h1 : Continuous (mulChart a) := continuous_const.mul continuous_id
  have h2 := (h1.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := points hWin))
  simpa [mulChart] using h2

theorem bankLen_dil' {h : HField} {a : ℝ} (ha : 0 < a) (H : ∀ B ⊆ ({0}ᶜ : Set ℝ), MeasurableSet B →
    qLenOn γ {0}ᶜ (chg γ hWin (mulChart a) h) B = qLen γ h ((fun x => a * x) '' B)) (s : Side) :
    bankLen γ (chg γ hWin (mulChart a) h) s = (bankLen γ h s).map fun x => a⁻¹ * x := by
  ext B hB
  have hm : Measurable fun x : ℝ => a⁻¹ * x := measurable_const_mul _
  rw [Measure.map_apply hm hB, bankLen_apply _ s hB, bankLen_apply _ s (hm hB)]
  have h1 := H _ (pre_sub s B)
    ((measurable_const_mul s.sign) (hB.inter measurableSet_Ioi))
  refine h1.trans (congrArg _ ?_)
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · show a⁻¹ * (s.sign * (a * x)) ∈ B
      rwa [show a⁻¹ * (s.sign * (a * x)) = s.sign * x by field_simp]
    · show 0 < s.sign * (a * x)
      rw [show s.sign * (a * x) = a * (s.sign * x) by ring]; exact mul_pos ha hx'
  · rintro ⟨hy, hy'⟩
    have hy'' : 0 < s.sign * y := hy'
    refine ⟨a⁻¹ * y, ⟨?_, ?_⟩, mul_inv_cancel_left₀ ha.ne' y⟩
    · show s.sign * (a⁻¹ * y) ∈ B
      rw [show s.sign * (a⁻¹ * y) = a⁻¹ * (s.sign * y) by ring]; exact hy
    · show 0 < s.sign * (a⁻¹ * y)
      rw [show s.sign * (a⁻¹ * y) = a⁻¹ * (s.sign * y) by ring]; positivity

theorem bankLen_dil {h : HField} (H : LengthReadings γ h) {a : ℝ} (ha : 0 < a) (s : Side) :
    bankLen γ (chg γ hWin (mulChart a) h) s = (bankLen γ h s).map fun x => a⁻¹ * x :=
  bankLen_dil' ha (H.chart _ (conf_mul_half ha) {0}ᶜ isOpen_compl_singleton (fun x => a * x) (edgeChart_mul ha).2.2) s

theorem Bankable.dil {ν : Measure ℝ} (H : Bankable ν) {a : ℝ} (ha : 0 < a) : Bankable (ν.map fun x => a * x) := by
  have hm : Measurable fun x : ℝ => a * x := measurable_const_mul _
  have hc : Continuous fun x : ℝ => a * x := continuous_const_mul _
  refine ⟨?_, fun x => ?_, fun B hB ho hne => ?_, fun x => ?_⟩
  · rw [Measure.map_apply hm measurableSet_Ioi.compl]
    exact measure_mono_null (fun x hx h0 => hx (mul_pos ha h0)) H.off
  · rw [Measure.map_apply hm (measurableSet_singleton x)]
    refine measure_mono_null (fun y hy => ?_) (H.atom (a⁻¹ * x))
    show y = a⁻¹ * x
    rw [← show a * y = x from hy, inv_mul_cancel_left₀ ha.ne']
  · rw [Measure.map_apply hm ho.measurableSet]
    obtain ⟨x, hx⟩ := hne
    refine H.pos _ (fun y hy => pos_of_mul_pos_right (show 0 < a * y from hB hy) ha.le) (ho.preimage hc) ⟨a⁻¹ * x, ?_⟩
    rw [mem_preimage, mul_inv_cancel_left₀ ha.ne']; exact hx
  · rw [Measure.map_apply hm measurableSet_Ioc]
    refine (measure_mono fun y hy => ?_).trans_lt (H.fin (a⁻¹ * x))
    exact ⟨pos_of_mul_pos_right (show 0 < a * y from hy.1) ha.le, by rw [le_inv_mul_iff₀ ha]; exact hy.2⟩

/-! ## The chain -/

/-- The lengths of the beads of a wedge. -/
structure ClockChain (γ : ℝ) (r : RawChain HField) : Prop where
  bead : ∀ m s, (r m).isSome → Bankable (bankLen γ (fieldAt r m) s)
  pre : ∀ m s, (r m).isSome → prefixLen γ r s m < ⊤
  tot : ∀ s, (∑' m, if (r m).isSome then bankTotal γ (fieldAt r m) s else 0) = ⊤

theorem fieldAt_eq {r : RawChain HField} {m : ℕ} {l : ℝ} {h : HField} (e : r m = some (l, h)) : fieldAt r m = h := by simp [fieldAt, e]

theorem ae_clockChain {W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    ∀ᵐ r ∂rawWedge γ W, ClockChain γ r ∧ ∀ i l h, r i = some (l, h) → LengthReadings γ h := by
  have h0 := MoT.GEN.ae_wedge_area_length hγ hW
  have key : (∀ᵐ r ∂rawWedge γ W, (∀ m s, (r m).isSome → prefixLen γ r s m < ⊤) ∧
      ∀ s, (∑' m, if (r m).isSome then bankTotal γ (fieldAt r m) s else 0) = ⊤) := by
    unfold rawWedge
    split_ifs with h1
    · have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
      have : StandardBorelSpace (Option (ℝ × HField)) := Lib.N79_1Std.option_standard
      filter_upwards [ae_map_exists (RawChain.measurable_single (X := HField)) (MoT.GEN.ae_thick_bank hγ h1)] with r ⟨h, hh, hr⟩
      have hs : ∀ m, (r m).isSome → m = 0 := fun m hm => by
        by_contra hn; rw [← hr] at hm; simp [RawChain.single, hn] at hm
      have h00 : r 0 = some (0, h) := by rw [← hr]; simp [RawChain.single]
      refine ⟨fun m s hm => ?_, fun s => ?_⟩
      · have e : prefixLen γ r s m = 0 := by
          refine ENNReal.tsum_eq_zero.2 fun j => ite_eq_right fun hj => ?_
          rw [hs m hm, hs j hj.1] at hj
          exact lt_irrefl _ hj.2
        rw [e]; exact ENNReal.zero_lt_top
      · refine top_le_iff.1 ?_
        refine le_trans ?_ (ENNReal.le_tsum 0)
        rw [ite_eq_left (by rw [h00]; rfl), fieldAt_eq h00, hh.2 s]
    · filter_upwards [MoT.GEN.ae_thin hγ hW (not_le.1 h1)] with r h3
      have h2 := h3.2.2.2
      refine ⟨fun m s _ => ((ENNReal.tsum_le_tsum fun j => ?_).trans_lt ((h2 s).1 (lab r m))), fun s => (h2 s).2⟩
      by_cases hj : (r j).isSome ∧ lab r j < lab r m
      · rw [ite_eq_left hj, ite_eq_left ⟨hj.1, hj.2.le⟩]
      · rw [ite_eq_right hj]; exact zero_le
  filter_upwards [h0, key] with r a b
  refine ⟨⟨fun m s hm => ?_, b.1, b.2⟩, fun i l h e => (a i l h e).2.1⟩
  obtain ⟨⟨l, h⟩, e⟩ := Option.isSome_iff_exists.1 hm
  rw [fieldAt_eq e]
  exact bankable (a m l h e).2.1 (a m l h e).2.2.2 s

/-- The lengths do not depend on the labels and charts. -/
theorem ClockChain.congr {r r' : RawChain HField} (H : ClockChain γ r) (hr : ∀ i l h, r i = some (l, h) → LengthReadings γ h)
    (h : SameBeads γ r r') : ClockChain γ r' := by
  obtain ⟨e, h1, h2⟩ := h
  have hl : ∀ m : {m // (r m).isSome}, LengthReadings γ (fieldAt r m) := fun m => by
    obtain ⟨⟨l, h⟩, e1⟩ := Option.isSome_iff_exists.1 m.2
    rw [fieldAt_eq e1]; exact hr _ _ _ e1
  have ht : ∀ m s, bankTotal γ (fieldAt r' (e m)) s = bankTotal γ (fieldAt r m) s := fun m s => by
    obtain ⟨a, ha, h3⟩ := h1 m
    rw [bankTotal, h3, bankLen_dil (hl m) ha s, Measure.map_apply (measurable_const_mul _) MeasurableSet.univ]; rfl
  -- a sum over the entries of `r'` is a sum over the entries of `r`
  have hsum : ∀ (q : ℕ → Prop) (p : ℕ → Prop) (s : Side), (∀ m : {m // (r m).isSome}, p m ↔ q (e m)) →
      (∑' j, if (r' j).isSome ∧ q j then bankTotal γ (fieldAt r' j) s else 0) =
        ∑' j, if (r j).isSome ∧ p j then bankTotal γ (fieldAt r j) s else 0 := by
    intro q p s hpq
    have aux : ∀ (u : RawChain HField) (p : ℕ → Prop), (∑' j, if (u j).isSome ∧ p j then bankTotal γ (fieldAt u j) s else 0) =
        ∑' j : {m // (u m).isSome}, if p j then bankTotal γ (fieldAt u j) s else 0 := fun u p => by
      rw [← tsum_subtype_eq_of_support_subset (s := {m | (u m).isSome}) (fun j hj => by
        by_contra hn; exact hj (ite_eq_right fun h => hn h.1))]
      refine tsum_congr fun j => ?_
      by_cases hj : p j
      · rw [ite_eq_left hj, ite_eq_left ⟨j.2, hj⟩]
      · rw [ite_eq_right hj, ite_eq_right fun h => hj h.2]
    rw [aux r', aux r, ← e.tsum_eq]
    refine tsum_congr fun m => ?_
    rw [ht]
    by_cases hj : p m
    · rw [ite_eq_left hj, ite_eq_left ((hpq m).1 hj)]
    · rw [ite_eq_right hj, ite_eq_right fun h => hj ((hpq m).2 h)]
  refine ⟨fun m s hm => ?_, fun m s hm => ?_, fun s => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ n, m = (e n : ℕ) := ⟨e.symm ⟨m, hm⟩, by simp⟩
    obtain ⟨a, ha, h3⟩ := h1 m
    rw [h3, bankLen_dil (hl m) ha s]
    exact (H.bead m s m.2).dil (inv_pos.2 ha)
  · obtain ⟨m, rfl⟩ : ∃ n, m = (e n : ℕ) := ⟨e.symm ⟨m, hm⟩, by simp⟩
    rw [prefixLen, hsum _ (fun j => lab r j < lab r m) s fun j => h2 j m]
    exact H.pre m s m.2
  · have h3 := hsum (fun _ => True) (fun _ => True) s fun _ => Iff.rfl
    simp only [and_true] at h3
    rw [h3, H.tot s]

end MoT.S16C3B
