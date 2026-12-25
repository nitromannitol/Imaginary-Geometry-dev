import MoT.S13VB

/-!
# 13.V, part C: the length on the chord is the same from both sides, in every bead

From the matching of the two inner banks alone: `beadTime` and `start` do not depend on the side (`time_eq`, `start_side`), and different beads have
different labels (`labelled`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S13C0 MoT.S12E1
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal Classical

namespace MoT.S13V

variable {γ : ℝ} {r : RawChain (Dec hWin 1)} {d : Side → CutData} {s : Side}

theorem times_of_dom {c : Curve} (hc : Good c) {p p' : Piece} (hp : PieceOn c s p) (hp' : PieceOn c s p') (h : p.U = p'.U) :
    p.a s.opp = p'.a s.opp ∧ p.b s.opp = p'.b s.opp := by
  obtain ⟨q, hq, -, hU1, h3, h3'⟩ := S13C1.piece_pocket_times hc hp
  obtain ⟨q', hq', -, hU2, h4, h4'⟩ := S13C1.piece_pocket_times hc hp'
  have := (S12G.same_pocket hc hq hq' (dom_eq (hU1.trans (h.trans hU2.symm)))).2
  rw [h3, h4, h3', h4'] at this
  exact this

/-- The two lists of a chain in which the inner banks match. -/
structure Seamed (γ : ℝ) (r : RawChain (Dec hWin 1)) (d : Side → CutData) : Prop where
  list : ∀ s, Listed r s (d s)
  seam : Matched γ (d .left) .right (d .right) .left
  diff : ∀ s m, ((d s).out m).isSome → diffuseSupport (Ioi 0) (bankLen γ (fieldAt (d s).out m) s.opp)

theorem fieldAt_eq {q : RawChain HField} {m : ℕ} {l : ℝ} {g : HField} (h : q m = some (l, g)) : fieldAt q m = g := by simp [fieldAt, h]

theorem some_eq {q : RawChain HField} {m : ℕ} (h : (q m).isSome) : ∃ l, q m = some (l, fieldAt q m) := by
  obtain ⟨⟨l, g⟩, e⟩ := Option.isSome_iff_exists.1 h
  exact ⟨l, by rw [fieldAt_eq e, e]⟩

theorem seamed (hg : ∀ i, (r i).isSome → Good (crv r i) ∧ volume (crv r i).realTrace = 0) (h : IsCut γ r d)
    (hs : Sk13.SeamOK γ (d .left) (d .right)) : Seamed γ r d := by
  refine ⟨fun s => listed hg (h s), hs.1, fun s m hm => ?_⟩
  obtain ⟨l, e⟩ := some_eq hm
  cases s
  exacts [hs.2.1 m l _ e, hs.2.2 m l _ e]

/-- The time `t` in the bead `i` is under a bank point of a listed piece. -/
theorem Listed.at {e : CutData} (hL : Listed r s e) {i : ℕ} (hi : (r i).isSome) {t : ℝ} (ht : t ∈ Off s (crv r i)) :
    ∃ m x, (e.out m).isSome ∧ e.idx m = i ∧ 0 < x ∧ (e.piece m).u s.opp x = t := by
  have hc := (hL.good i hi).1
  obtain ⟨p, hp, htp⟩ := off_piece hc ht
  obtain ⟨m, hm, rfl, hU⟩ := hL.all i hi p hp
  have hq := (hL.piece m hm).2
  obtain ⟨h1, h2⟩ := times_of_dom hc hq hp hU
  rw [← h1, ← h2, ← (runs_in hq).2.2.2.2.2.1] at htp
  obtain ⟨x, hx, e⟩ := htp
  exact ⟨m, x, hm, rfl, hx, e⟩

theorem beadTime_compl {e : CutData} (hL : Listed r s e) (i : ℕ) {A : Set ℝ} (hA : MeasurableSet A)
    (h : ∀ m, (e.out m).isSome → e.idx m = i → Disjoint A (Ioo ((e.piece m).a s.opp) ((e.piece m).b s.opp))) : beadTime γ e s i A = 0 := by
  rw [beadTime_apply hL hA]
  refine ENNReal.tsum_eq_zero.2 fun m => ?_
  split_ifs with hm
  · exact bankTime_compl (hL.piece m hm.1).2 hA (h m hm.1 hm.2)
  · rfl

/-- The mass is on the times in `(0, 1)`. -/
theorem beadTime_out {e : CutData} (hL : Listed r s e) (i : ℕ) : beadTime γ e s i (Ioo 0 1)ᶜ = 0 := by
  refine beadTime_compl hL i measurableSet_Ioo.compl fun m hm _ => disjoint_left.2 fun t ht ht' => ht ?_
  obtain ⟨h0, -, h1⟩ := times (hL.piece m hm).2 s.opp
  exact ⟨h0.trans_lt ht'.1, ht'.2.trans_le h1⟩

theorem beadTime_zero {e : CutData} (hL : Listed r s e) (i : ℕ) : beadTime γ e s i (Iic 0) = 0 :=
  measure_mono_null (t := (Ioo (0 : ℝ) 1)ᶜ) (fun _ ht h => not_lt.2 (show _ ≤ (0 : ℝ) from ht) h.1) (beadTime_out hL i)

/-- The mass of the contacts with the ray `s` is zero, seen from the side `s`. -/
theorem beadTime_contacts {e : CutData} (hL : Listed r s e) {i : ℕ} (hi : (r i).isSome) : beadTime γ e s i (Off s (crv r i))ᶜ = 0 := by
  refine beadTime_compl hL i (isOpen_off s _).measurableSet.compl fun m hm h => disjoint_left.2 fun t ht ht' => ht ?_
  subst h
  exact piece_off (hL.good _ hi).1 (hL.piece m hm).2 ht'

section

variable (hS : Seamed γ r d) {i : ℕ} (hi : (r i).isSome)
include hS

/-- The position of the time `t` in the bead `i`, seen from the side `s`. -/
def pos (γ : ℝ) (r : RawChain (Dec hWin 1)) (d : Side → CutData) (s : Side) (i : ℕ) (t : ℝ) : ℝ≥0∞ :=
  start γ r (d s) s i + beadTime γ (d s) s i (Iic t)

include hi

theorem pos_off (s : Side) {t : ℝ} (ht : t ∈ Off s (crv r i)) : pos γ r d s i t < ⊤ := by
  obtain ⟨m, x, hm, rfl, hx, rfl⟩ := (hS.list s).at hi ht
  rw [pos, ← bankPos_eq (hS.list s) hm hx]
  cases s
  exacts [hS.seam.1 m x hm hx, hS.seam.2.1 m x hm hx]

theorem pos_both {t : ℝ} (ht : ∀ s, t ∈ Off s (crv r i)) : pos γ r d .left i t = pos γ r d .right i t := by
  obtain ⟨m, x, hm, h1, hx, e1⟩ := (hS.list .left).at hi (ht .left)
  obtain ⟨m', y, hm', h2, hy, e2⟩ := (hS.list .right).at hi (ht .right)
  have := (hS.seam.2.2 m m' x y hm hm' hx hy).1 ⟨h1.trans h2.symm, e1.trans e2.symm⟩
  have h3 := bankPos_eq (γ := γ) (hS.list .left) hm hx
  have h4 := bankPos_eq (γ := γ) (hS.list .right) hm' hy
  rw [h1, e1] at h3; rw [h2, e2] at h4
  exact h3.symm.trans (this.trans h4)

theorem pos_fin (s : Side) {t : ℝ} (ht : t < 1) : pos γ r d s i t < ⊤ := by
  obtain ⟨hc, h0⟩ := (hS.list s).good i hi
  obtain ⟨v, hv, hv'⟩ := off_both hc h0 (le_max_right t 0) (max_lt ht one_pos) le_rfl
  refine lt_of_le_of_lt ?_ (pos_off hS hi s (hv' s))
  exact add_le_add_right (measure_mono (Iic_subset_Iic.2 ((le_max_left _ _).trans hv.1.le))) _

theorem start_fin (s : Side) : start γ r (d s) s i < ⊤ := le_self_add.trans_lt (pos_fin hS hi s one_pos)

theorem time_fin (s : Side) {t : ℝ} (ht : t < 1) : beadTime γ (d s) s i (Iic t) < ⊤ := le_add_self.trans_lt (pos_fin hS hi s ht)

/-- The two sides give the same position at every time. -/
theorem pos_side {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : pos γ r d .left i t = pos γ r d .right i t := by
  obtain ⟨hc, hz⟩ := (hS.list .left).good i hi
  have hv : ∀ n : ℕ, ∃ v ∈ Ioo t (t + (1 - t) / (n + 1)), ∀ s, v ∈ Off s (crv r i) := fun n => by
    have hn : (0 : ℝ) < (1 - t) / (n + 1) := div_pos (by linarith) (by positivity)
    refine off_both hc hz h0 (by linarith) ?_
    have : (1 - t) / ((n : ℝ) + 1) ≤ 1 - t := div_le_self (by linarith) (by have := n.cast_nonneg (α := ℝ); linarith)
    linarith
  choose v hv1 hv2 using hv
  have hlim : Tendsto v atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => (hv1 n).1.le) (fun n => (hv1 n).2.le)
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 - t)).comp (tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds (x := t) |>.add this
  have key : ∀ s, Tendsto (fun n => pos γ r d s i (v n)) atTop (𝓝 (pos γ r d s i t)) := fun s => by
    have hw : Tendsto (fun a => beadTime γ (d s) s i (Iic a)) (𝓝[>] t) (𝓝 (beadTime γ (d s) s i (Iic t))) := by
      obtain ⟨w, hw⟩ := nonempty_Ioo.2 h1
      have := tendsto_measure_biInter_gt (μ := beadTime γ (d s) s i) (s := Iic) (a := t) (fun _ _ => measurableSet_Iic.nullMeasurableSet)
        (fun _ _ _ h => Iic_subset_Iic.2 h) ⟨w, hw.1, (time_fin hS hi s hw.2).ne⟩
      rwa [show (⋂ a > t, Iic a) = Iic t from Subset.antisymm
        (fun x hx => le_of_forall_gt_imp_ge_of_dense fun a ha => mem_iInter₂.1 hx a ha) (fun x hx => mem_iInter₂.2 fun a ha => (show x ≤ t from hx).trans (le_of_lt ha))] at this
    exact tendsto_const_nhds.add (hw.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun n => (hv1 n).1⟩))
  exact tendsto_nhds_unique (key .left) ((key .right).congr fun n => (pos_both hS hi (hv2 n)).symm)

theorem start_side : start γ r (d .left) .left i = start γ r (d .right) .right i := by
  have := pos_side hS hi le_rfl one_pos
  rwa [pos, pos, beadTime_zero (hS.list _), beadTime_zero (hS.list _), add_zero, add_zero] at this

/-- **The length on the chord of a bead is the same from both sides**, as a measure. -/
theorem time_eq : beadTime γ (d .left) .left i = beadTime γ (d .right) .right i := by
  have h1 : ∀ t < (1 : ℝ), beadTime γ (d .left) .left i (Iic t) = beadTime γ (d .right) .right i (Iic t) := fun t ht => by
    rcases le_or_gt 0 t with h0 | h0
    · have := pos_side hS hi h0 ht
      rw [pos, pos, start_side hS hi] at this
      exact (ENNReal.add_right_inj (start_fin hS hi .right).ne).1 this
    · rw [measure_mono_null (Iic_subset_Iic.2 h0.le) (beadTime_zero (hS.list _) i), measure_mono_null (Iic_subset_Iic.2 h0.le) (beadTime_zero (hS.list _) i)]
  have hT : ∀ n : ℕ, (1 : ℝ) - 1 / ((n : ℝ) + 1) < 1 := fun n => sub_lt_self _ (by positivity)
  have h2 : ∀ n : ℕ, (beadTime γ (d .left) .left i).restrict (Iic (1 - 1 / ((n : ℝ) + 1))) =
      (beadTime γ (d .right) .right i).restrict (Iic (1 - 1 / ((n : ℝ) + 1))) := fun n => by
    have : IsFiniteMeasure ((beadTime γ (d .left) .left i).restrict (Iic (1 - 1 / ((n : ℝ) + 1)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact time_fin hS hi .left (hT n)⟩
    refine Measure.ext_of_Iic _ _ fun a => ?_
    rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic]
    exact h1 _ ((min_le_right _ _).trans_lt (hT n))
  have h3 := Measure.restrict_iUnion_congr.2 h2
  have hsub : Ioo (0 : ℝ) 1 ⊆ ⋃ n : ℕ, Iic (1 - 1 / ((n : ℝ) + 1)) := fun t ht => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht.2)
    exact mem_iUnion.2 ⟨n, show t ≤ 1 - 1 / ((n : ℝ) + 1) by linarith⟩
  have h4 : ∀ s, (beadTime γ (d s) s i).restrict (⋃ n : ℕ, Iic (1 - 1 / ((n : ℝ) + 1))) = beadTime γ (d s) s i := fun s =>
    Measure.restrict_eq_self_of_ae_mem (measure_mono_null (compl_subset_compl.2 hsub) (beadTime_out (hS.list s) i))
  rwa [h4 .left, h4 .right] at h3

end

end MoT.S13V
