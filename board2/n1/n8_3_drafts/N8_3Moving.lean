import IGBlueprint.Lib.N8_1StageAlign
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Node 8.3, Module 1: `Word.lastLeft` algebra, moving-marks exact-infinity coupling, and gluing

100% strict (`[propext, Classical.choice, Quot.sound]` only) and 100% `S07`/`S08`-acyclic.

Provides:
1. Exact `S08.lean`-defeq definitions `lastLeft`, `Beyond`, `CommonCut`.
2. Algebraic properties of `lastLeft (v n) (L n)` under `Moving w v`, `∀ s, -2 < w.total s`,
   `Tendsto L atTop atTop`, and `∀ n, Beyond (v n) (L n)`:
   `lastLeft_ordered`, `lastLeft_ready`, `lastLeft_total_left`, `lastLeft_total_right`,
   `lastLeft_cum_of_lt`, `lastLeft_cum_of_ge`.
3. `couple_moving_exact_inf`: for `ordinary k`, `Moving w v`, `∀ x, ¬ SplitAt w v x`, constructs
   couplings `J₁ n` of `stageLaw k w` and `stageLaw k (v n)` and `ε n → 0` with:
   - `HighProb J₁ (fun n p => p.1.life < ⊤ → Align (ε n) p.1 p.2)`
   - `HighProb J₁ (fun n p => p.1.life = ⊤ → p.1 = p.2)`!
4. `glue_couplings`: exact standard Borel disintegration gluing of two couplings with a common
   intermediate probability marginal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_3Moving

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_1StageAlign

/-! ### 0. Exact `S08.lean`-defeq predicate copies -/

def lastLeft (w : Word) (L : ℝ) : Word :=
  ⟨w.left ++ [(-L, -2 - w.total .left)], w.right⟩

def Beyond (w : Word) (B : ℝ) : Prop := ∀ x ∈ w.marks, |x| < B

def CommonCut (B L : ℝ) (a b : Stage) : Prop :=
  ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < b.life ∧
    (∀ u, u ≤ t → a.η u = b.η u ∧ a.W u = b.W u) ∧
    (∀ u : ℝ≥0, t ≤ u → B < ‖a.η u‖ ∧ B < ‖b.η u‖) ∧
    (b.life < ⊤ → ∃ x : ℝ, x ≤ -L ∧ b.endPoint = realPt x)

/-! ### 1. Algebra of `lastLeft` and `Moving` -/

theorem total_eq_of_moving {w : Word} {v : ℕ → Word} (hw : Moving w v) (n : ℕ) (s : Side) :
    (v n).total s = w.total s := by
  unfold Word.total
  have h1 : ∀ l : Marks, (∑ i : Fin l.length, (l.get i).2) = (l.map Prod.snd).sum := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem, List.getElem_cons_zero,
        List.getElem_cons_succ, List.map_cons, List.sum_cons]
      rw [← ih]; rfl
  rw [h1, h1, hw.2.2.1 n s]

theorem marks_mem_left {w : Word} (i : Fin w.left.length) : w.xL i ∈ w.marks :=
  Or.inl ⟨i, rfl⟩

theorem marks_mem_right {w : Word} (j : Fin w.right.length) : w.xR j ∈ w.marks :=
  Or.inr ⟨j, rfl⟩

theorem lastLeft_ordered {w : Word} (hw : w.ordered) {L : ℝ} (hL : 0 < L) (hb : Beyond w L) :
    (lastLeft w L).ordered := by
  refine ⟨?_, ?_, hw.2.2.1, hw.2.2.2⟩
  · intro i j hij
    show ((w.left ++ [(-L, -2 - w.total .left)]).get j).1 ≤
      ((w.left ++ [(-L, -2 - w.total .left)]).get i).1
    have hlen : (w.left ++ [(-L, -2 - w.total .left)]).length = w.left.length + 1 := by simp
    simp only [List.get_eq_getElem]
    by_cases hj : j.1 < w.left.length
    · have hi : i.1 < w.left.length := lt_of_le_of_lt hij hj
      rw [List.getElem_append_left hi, List.getElem_append_left hj]
      exact hw.1 (show (⟨i.1, hi⟩ : Fin w.left.length) ≤ ⟨j.1, hj⟩ from hij)
    · have hj_eq : j.1 = w.left.length := by have := j.2; omega
      rw [List.getElem_append_right (by omega)]
      simp only [hj_eq, Nat.sub_self, List.getElem_cons_zero]
      by_cases hi : i.1 < w.left.length
      · rw [List.getElem_append_left hi]
        have hbi : |w.xL ⟨i.1, hi⟩| < L := hb _ (marks_mem_left ⟨i.1, hi⟩)
        have hle : w.xL ⟨i.1, hi⟩ ≤ 0 := hw.2.1 ⟨i.1, hi⟩
        have habs : |w.xL ⟨i.1, hi⟩| = -w.xL ⟨i.1, hi⟩ := abs_of_nonpos hle
        show -L ≤ (w.left[i.1]'hi).1
        have : w.xL ⟨i.1, hi⟩ = (w.left[i.1]'hi).1 := by simp [Word.xL, List.get_eq_getElem]
        linarith
      · have hi_eq : i.1 = w.left.length := by have := i.2; omega
        rw [List.getElem_append_right (by omega)]
        simp [hi_eq]
  · intro i
    show ((w.left ++ [(-L, -2 - w.total .left)]).get i).1 ≤ 0
    simp only [List.get_eq_getElem]
    by_cases hi : i.1 < w.left.length
    · rw [List.getElem_append_left hi]
      exact hw.2.1 ⟨i.1, hi⟩
    · have hi_eq : i.1 = w.left.length := by have := i.2; simp at this; omega
      rw [List.getElem_append_right (by omega)]
      simp only [hi_eq, Nat.sub_self, List.getElem_cons_zero]
      linarith

theorem lastLeft_ready {w : Word} (hw : w.ready) {L : ℝ} (hL : 0 < L) (hb : Beyond w L) :
    (lastLeft w L).ready := by
  refine ⟨lastLeft_ordered hw.1 hL hb, ?_⟩
  intro hthr
  apply hw.2
  simp only [InteractingSLE.ForceWord.ThresholdCondition] at hthr ⊢
  rcases hthr with hLsum | hRsum
  · left
    have heq : (∑ i ∈ Finset.univ.filter (fun i : Fin (lastLeft w L).left.length => (lastLeft w L).xL i = 0),
          (lastLeft w L).ρL i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin w.left.length => w.xL i = 0), w.ρL i := by
      rw [Finset.sum_filter, Finset.sum_filter]
      have hlen : (lastLeft w L).left.length = w.left.length + 1 := by simp [lastLeft]
      rw [Fintype.sum_equiv (finCongr hlen) _ (fun i : Fin (w.left.length + 1) =>
          if (lastLeft w L).xL (Fin.cast hlen.symm i) = 0 then (lastLeft w L).ρL (Fin.cast hlen.symm i) else 0)
          (fun _ => by simp)]
      rw [Fin.sum_univ_castSucc]
      have hlast : (lastLeft w L).xL (Fin.cast hlen.symm (Fin.last w.left.length)) = -L := by
        simp [lastLeft, Word.xL, List.get_eq_getElem, List.getElem_append_right le_rfl]
      rw [hlast, if_neg (by linarith), add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hx : (lastLeft w L).xL (Fin.cast hlen.symm i.castSucc) = w.xL i := by
        simp [lastLeft, Word.xL, List.get_eq_getElem, List.getElem_append_left i.2]
      have hρ : (lastLeft w L).ρL (Fin.cast hlen.symm i.castSucc) = w.ρL i := by
        simp [lastLeft, Word.ρL, List.get_eq_getElem, List.getElem_append_left i.2]
      rw [hx, hρ]
    rwa [heq] at hLsum
  · right; exact hRsum

theorem lastLeft_cum_left (w : Word) {L : ℝ} (hL : 0 < L) (r : ℝ) :
    (lastLeft w L).cum .left r = w.cum .left r + if L ≤ r then (-2 - w.total .left) else 0 := by
  unfold Word.cum
  have hlen : (lastLeft w L).left.length = w.left.length + 1 := by simp [lastLeft]
  show (∑ i : Fin (lastLeft w L).left.length,
      if |((lastLeft w L).left.get i).1| ≤ r then ((lastLeft w L).left.get i).2 else 0) = _
  rw [Fintype.sum_equiv (finCongr hlen) _ (fun i : Fin (w.left.length + 1) =>
      if |((lastLeft w L).left.get (Fin.cast hlen.symm i)).1| ≤ r then
        ((lastLeft w L).left.get (Fin.cast hlen.symm i)).2 else 0)
      (fun _ => by simp)]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [lastLeft, Word.atSide, Side.select, List.get_eq_getElem, List.getElem_append_left i.2]
  · simp [lastLeft, List.get_eq_getElem, List.getElem_append_right le_rfl, abs_of_pos hL]

theorem lastLeft_cum_right (w : Word) (L r : ℝ) :
    (lastLeft w L).cum .right r = w.cum .right r := rfl

theorem lastLeft_total_left (w : Word) (L : ℝ) :
    (lastLeft w L).total .left = -2 := by
  unfold Word.total
  have hlen : (lastLeft w L).left.length = w.left.length + 1 := by simp [lastLeft]
  show (∑ i : Fin (lastLeft w L).left.length, ((lastLeft w L).left.get i).2) = -2
  rw [Fintype.sum_equiv (finCongr hlen) _ (fun i : Fin (w.left.length + 1) =>
      ((lastLeft w L).left.get (Fin.cast hlen.symm i)).2) (fun _ => by simp)]
  rw [Fin.sum_univ_castSucc]
  have h1 : (∑ i : Fin w.left.length,
      ((lastLeft w L).left.get (Fin.cast hlen.symm i.castSucc)).2) = w.total .left := by
    unfold Word.total
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [lastLeft, Word.atSide, Side.select, List.get_eq_getElem, List.getElem_append_left i.2]
  have h2 : ((lastLeft w L).left.get (Fin.cast hlen.symm (Fin.last w.left.length))).2 =
      -2 - w.total .left := by
    simp [lastLeft, List.get_eq_getElem, List.getElem_append_right le_rfl]
  rw [h1, h2]; ring

theorem lastLeft_total_right (w : Word) (L : ℝ) :
    (lastLeft w L).total .right = w.total .right := rfl

theorem cum_eq_total_of_beyond {w : Word} {B : ℝ} (hb : Beyond w B) (s : Side) {r : ℝ} (hr : B ≤ r) :
    w.cum s r = w.total s := by
  unfold Word.cum Word.total
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmem : ((w.atSide s).get i).1 ∈ w.marks := by
    cases s
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  rw [if_pos ((hb _ hmem).le.trans hr)]

theorem eventually_beyond_of_moving {w : Word} {v : ℕ → Word} (hw : Moving w v)
    {B : ℝ} (hB : Beyond w B) : ∀ᶠ n in atTop, Beyond (v n) B := by
  have hlen : ∀ n s, ((v n).atSide s).length = (w.atSide s).length := fun n s => by
    have := congrArg List.length (hw.2.2.1 n s); simpa using this
  have hside : ∀ s : Side, ∀ i : Fin (w.atSide s).length,
      ∀ᶠ n in atTop, |position (v n) s i.1| < B := fun s i => by
    have hlt : |position w s i.1| < B := by
      have hmem : position w s i.1 ∈ w.marks := by
        unfold position
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2, Option.getD_some]
        cases s
        · exact Or.inl ⟨i, by simp [Word.xL, Word.atSide, Side.select, List.get_eq_getElem]⟩
        · exact Or.inr ⟨i, by simp [Word.xR, Word.atSide, Side.select, List.get_eq_getElem]⟩
      exact hB _ hmem
    exact (continuous_abs.tendsto _ |>.comp (hw.2.2.2.2 s i.1)).eventually (Iio_mem_nhds hlt)
  have hL : ∀ᶠ n in atTop, ∀ i : Fin w.left.length, |position (v n) .left i.1| < B :=
    eventually_all.2 (hside .left)
  have hR : ∀ᶠ n in atTop, ∀ j : Fin w.right.length, |position (v n) .right j.1| < B :=
    eventually_all.2 (hside .right)
  filter_upwards [hL, hR] with n hLn hRn x hx
  rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · have hi : i.1 < w.left.length := by have := i.2; rw [show (v n).left.length = w.left.length from hlen n .left] at this; exact this
    have := hLn ⟨i.1, hi⟩
    simpa [position, Word.xL, Word.atSide, Side.select, List.get_eq_getElem,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2] using this
  · have hj : j.1 < w.right.length := by have := j.2; rw [show (v n).right.length = w.right.length from hlen n .right] at this; exact this
    have := hRn ⟨j.1, hj⟩
    simpa [position, Word.xR, Word.atSide, Side.select, List.get_eq_getElem,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2] using this

/-! ### 2. Exact-infinity moving coupling (`w` ↔ `v n`) -/

/-- Exact path-and-driver agreement on infinite lifetime (`d = 1`!). -/
def ExactInfEq (a b : Stage) : Prop :=
  a.life = ⊤ ∧ b.life = ⊤ ∧ ∀ t : ℝ≥0, a.η t = b.η t ∧ a.W t = b.W t

theorem life_top_iff_finish_pole {a : Stage} (hg : a.generated) :
    a.life = ⊤ ↔ a.path.finish = pole := by
  rw [N62_4.finish_eq_endpoint hg, Stage.endPoint]
  by_cases h : a.life = ⊤
  · simp [h]
  · simp [h, pt, pole]

theorem ae_life_top_iff_finish_pole {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) :
    ∀ᵐ a ∂stageLaw k w, a.life = ⊤ ↔ a.path.finish = pole := by
  obtain ⟨G, hGm, hGmap, hGae⟩ := N4_5ObservableMean.exists_stage_reader hk hw
  rw [← hGmap]
  exact ae_map_of_ae hGm.aemeasurable (hGae.mono fun _ hc => life_top_iff_finish_pole hc.2.2.1)

/-- For `ordinary k`, `Moving w v`, and `∀ x, ¬ SplitAt w v x`, there exist couplings `J n` of
`stageLaw k w` and `stageLaw k (v n)` and `ε n → 0` such that:
- on `{p.1.life < ⊤}`, `Align (ε n) p.1 p.2` holds with probability tending to `1`;
- on `{p.1.life = ⊤}`, **`ExactInfEq p.1 p.2`** holds with probability tending to `1`! -/
theorem couple_moving_exact_inf {k : ℝ} (hk : ordinary k) {w : Word} {v : ℕ → Word}
    (hw : Moving w v) (hd : ∀ x, ¬ SplitAt w v x) :
    ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
      JoinedStages k w v J ∧ Tendsto ε atTop (𝓝 0) ∧
      HighProb J (fun n p => p.1.life < ⊤ → Align (ε n) p.1 p.2) ∧
      HighProb J (fun n p => p.1.life = ⊤ → ExactInfEq p.1 p.2) := by
  have has : AllowedSplits k w v := fun x hx => absurd hx (hd x)
  obtain ⟨J_fin, ε, hJfin, hε, hHP_fin⟩ := n8_1_clause1 hk hw has
  haveI : IsProbabilityMeasure (stageLaw k w) :=
    StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk.1 hw.1.1)
  haveI : ∀ n, IsProbabilityMeasure (stageLaw k (v n)) := fun n =>
    StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk.1 (hw.2.1 n).1)
  haveI : IsProbabilityMeasure (chordal k w) :=
    (Measure.isProbabilityMeasure_map_iff (PathMeasurable.aemeasurable_path hk.1 hw.1.1)).2 inferInstance
  haveI : ∀ n, IsProbabilityMeasure (chordal k (v n)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (PathMeasurable.aemeasurable_path hk.1 (hw.2.1 n).1)).2 inferInstance
  -- Define `E_inf := {a : Stage | a.life = ⊤}` (measurable!) and `E_fin := E_infᶜ = {a | a.life < ⊤}`.
  let E_inf : Set Stage := {a : Stage | a.life = ⊤}
  have hEinf_m : MeasurableSet E_inf :=
    measurableSet_eq_fun PathMeasurable.measurable_life measurable_const
  let C_inf : Set Curve := {c : Curve | c.finish = pole}
  have hCinf_m : MeasurableSet C_inf :=
    isClosed_singleton.measurableSet.preimage
      ((continuous_eval_const (1 : unitInterval)).measurable.comp CurveRepMeasurable.measurable_rep)
  -- Uniform `limited N B` bound for `w` and all `v n`
  let N : ℕ := w.left.length + w.right.length
  let B : ℝ := 1 + (w.left.map (fun m => |m.2|) ++ w.right.map (fun m => |m.2|)).foldr max 0
  have hBpos : 0 < B := by
    have : 0 ≤ (w.left.map (fun m => |m.2|) ++ w.right.map (fun m => |m.2|)).foldr max 0 := by
      clear N B
      induction (w.left.map (fun m => |m.2|) ++ w.right.map (fun m => |m.2|)) with
      | nil => exact le_rfl
      | cons a l ih => exact le_trans ih (le_max_right a _)
    linarith
  have hw_lim : w.limited N B := by
    refine ⟨le_rfl, fun s m hm_mem => ?_⟩
    have hmem_all : |m.2| ∈ w.left.map (fun m => |m.2|) ++ w.right.map (fun m => |m.2|) := by
      cases s
      · exact List.mem_append_left _ (List.mem_map.2 ⟨m, hm_mem, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨m, hm_mem, rfl⟩)
    have hle_fold : ∀ {a : ℝ} {l : List ℝ}, a ∈ l → a ≤ l.foldr max 0 := by
      intro a l; induction l with
      | nil => intro h; cases h
      | cons b t ih =>
        intro h; rcases List.mem_cons.1 h with rfl | ht
        · exact le_max_left _ _
        · exact (ih ht).trans (le_max_right _ _)
    linarith [hle_fold hmem_all]
  have hlen : ∀ n s, ((v n).atSide s).length = (w.atSide s).length := fun n s => by
    have := congrArg List.length (hw.2.2.1 n s); simpa using this
  have hv_lim : ∀ n, (v n).limited N B := fun n => by
    refine ⟨by rw [show (v n).left.length = w.left.length from hlen n .left,
                   show (v n).right.length = w.right.length from hlen n .right], fun s m hm_mem => ?_⟩
    have hm_snd : m.2 ∈ ((v n).atSide s).map Prod.snd := List.mem_map.2 ⟨m, hm_mem, rfl⟩
    rw [hw.2.2.1 n s, List.mem_map] at hm_snd
    obtain ⟨m₀, hm₀, hm_eq⟩ := hm_snd
    rw [← hm_eq]; exact hw_lim.2 s m₀ hm₀
  obtain ⟨K_dist, -, hK_dist⟩ := IGBlueprint.Lib.Koebe.norm_ratio_sub_one_le
  obtain ⟨C, hCpos, h61⟩ := (IGBlueprint.Lib.N6_1.n6_1_of_distortion k hk.1 hK_dist).2 N B hBpos
  -- Finite list `xs` of distinct nonzero marks of `w`
  let S_nz : Finset ℝ := (w.left.map Prod.fst ++ w.right.map Prod.fst).toFinset.erase 0
  have hmem_S_nz : ∀ x : ℝ, x ∈ S_nz ↔ x ∈ w.marks ∧ x ≠ 0 := fun x => by
    simp only [S_nz, Finset.mem_erase, List.mem_toFinset, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨hx0, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩⟩
      · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hp
        exact ⟨Or.inl ⟨i, by show (w.left.get i).1 = p.1; rw [hi]⟩, hx0⟩
      · obtain ⟨j, hj⟩ := List.mem_iff_get.1 hp
        exact ⟨Or.inr ⟨j, by show (w.right.get j).1 = p.1; rw [hj]⟩, hx0⟩
    · rintro ⟨⟨i, rfl⟩ | ⟨j, rfl⟩, hx0⟩
      · exact ⟨hx0, Or.inl ⟨w.left.get i, List.get_mem _ _, rfl⟩⟩
      · exact ⟨hx0, Or.inr ⟨w.right.get j, List.get_mem _ _, rfl⟩⟩
  let xs : List ℝ := S_nz.toList
  have hxs_nodup : xs.Nodup := Finset.nodup_toList S_nz
  have hxs_mem : ∀ x, x ∈ xs ↔ x ∈ w.marks ∧ x ≠ 0 := fun x =>
    (Finset.mem_toList).trans (hmem_S_nz x)
  -- Positive clearance `r0 > 0` for disjoint boxes around `xs`
  have hr0_ex : ∃ r0 : ℝ, 0 < r0 ∧ (∀ x ∈ xs, r0 < |x|) ∧
      (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 2 * r0 < |x - y|) := by
    let P_set : Finset ℝ := S_nz.image (fun x => |x|) ∪
      (S_nz.product S_nz).filter (fun p => p.1 ≠ p.2) |>.image (fun p => |p.1 - p.2| / 2)
    by_cases hP : P_set.Nonempty
    · refine ⟨P_set.min' hP / 2, ?_, ?_, ?_⟩
      · have hpos : ∀ a ∈ P_set, 0 < a := by
          intro a ha
          rcases Finset.mem_union.1 ha with h1 | h2
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h1
            exact abs_pos.2 ((hmem_S_nz x).1 hx).2
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h2
            exact div_pos (abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hp).2)) two_pos
        exact half_pos (hpos _ (Finset.min'_mem P_set hP))
      · intro x hx
        have hmem : |x| ∈ P_set := Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, Finset.mem_toList.1 hx, rfl⟩)
        have hle := Finset.min'_le P_set |x| hmem
        have hpos : 0 < |x| := abs_pos.2 ((hxs_mem x).1 hx).2
        linarith
      · intro x hx y hy hxy
        have hmem : |x - y| / 2 ∈ P_set := Finset.mem_union_right _ (Finset.mem_image.2
          ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_toList.1 hx, Finset.mem_toList.1 hy⟩, hxy⟩, rfl⟩)
        have hle := Finset.min'_le P_set (|x - y| / 2) hmem
        have hpos : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxy)
        linarith
    · refine ⟨1, one_pos, fun x hx => ?_, fun x hx => ?_⟩
      · exfalso; exact hP ⟨|x|, Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, Finset.mem_toList.1 hx, rfl⟩)⟩
      · exfalso; exact hP ⟨|x|, Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, Finset.mem_toList.1 hx, rfl⟩)⟩
  obtain ⟨r0, hr0_pos, hr0_abs, hr0_sep⟩ := hr0_ex
  -- Stage readers `G_w`, `G_v n` recovering the exact `Stage` from its `Curve` a.e.!
  obtain ⟨G_w, hGw_m, hGw_map, hGw_ae⟩ := N4_5ObservableMean.exists_stage_reader hk hw.1
  have hGv_ex : ∀ n, ∃ G : Curve → Stage, Measurable G ∧ (chordal k (v n)).map G = stageLaw k (v n) ∧
      ∀ᵐ c ∂chordal k (v n), (G c).path = c ∧ (G c).toDrive.frozen (v n) ∧ (G c).generated ∧
        N2_8.SimpleStage (G c) ∧ (G c).W 0 = 0 := fun n =>
    let ⟨G, hm, hmap, hae⟩ := N4_5ObservableMean.exists_stage_reader hk (hw.2.1 n)
    ⟨G, hm, hmap, hae.mono fun c hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩⟩
  choose G_v hGv_m hGv_map hGv_ae using hGv_ex
  -- For each tolerance `1 / (m + 1)`, find a box radius `r_seq m` and cutoff `N_raw m` such that
  -- on `A_m := C_inf ∩ Miss (boxesOfList xs (r_seq m))`, `chordal k w (C_inf \ Miss) ≤ 1 / (2*(m+1))`
  -- and `L_m.comparison w (v n) (δ_seq m)` holds for all `n ≥ N_raw m` with `C * δ_seq m ≤ 1 / (2*(m+1))`!
  have hmiss_lim : Tendsto (fun m : ℕ => chordal k w (C_inf \ N6_3Box.Miss (boxesOfList xs (r0 / ((m : ℝ) + 1)))))
      atTop (𝓝 0) := by
    have hdec : Antitone fun m : ℕ => C_inf \ N6_3Box.Miss (boxesOfList xs (r0 / ((m : ℝ) + 1))) := by
      intro m₁ m₂ hm c ⟨hcC, hcHit⟩
      refine ⟨hcC, fun hmiss => hcHit ?_⟩
      refine hmiss.mono_right ?_
      rintro p ⟨hp1, hp2, i, hi⟩
      refine ⟨hp1, hp2, i, hi.trans ?_⟩
      exact div_le_div_of_nonneg_left hr0_pos.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hmeas : ∀ m : ℕ, MeasurableSet (C_inf \ N6_3Box.Miss (boxesOfList xs (r0 / ((m : ℝ) + 1)))) :=
      fun m => hCinf_m.diff (N6_3Box.measurableSet_miss _)
    have hinter_zero : chordal k w (⋂ m : ℕ, (C_inf \ N6_3Box.Miss (boxesOfList xs (r0 / ((m : ℝ) + 1))))) = 0 := by
      have hpm := PathMeasurable.aemeasurable_path hk.1 hw.1.1
      rw [show chordal k w = (stageLaw k w).map Stage.path from rfl,
        Measure.map_apply_of_aemeasurable hpm (MeasurableSet.iInter hmeas).nullMeasurableSet]
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_separated_hit_only_at_endPoint hk hw.1,
        ae_life_top_iff_finish_pole hk hw.1] with a hsep hlife_iff hmem
      have haC : a.path.finish = pole := (mem_iInter.1 hmem 0).1
      have halife : a.life = ⊤ := hlife_iff.2 haC
      have hno_mark : ∀ x ∈ xs, realPt x ∉ a.path.trace := fun x hx htr => by
        obtain ⟨hxm, hx0⟩ := (hxs_mem x).1 hx
        exact (hsep x hxm hx0 htr).1.ne halife
      have hnot_mem_i : ∀ i : Fin xs.length, ∃ m : ℕ,
          ∀ p ∈ a.path.trace, p ≠ pole → r0 / ((m : ℝ) + 1) < ‖value p - (xs.get i : ℂ)‖ := fun i => by
        have hcl : IsClosed a.path.trace :=
          (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run a.path)).isClosed
        have hopen : IsOpen (a.path.trace)ᶜ := hcl.isOpen_compl
        have hmem_c : realPt (xs.get i) ∈ (a.path.trace)ᶜ := hno_mark _ (List.get_mem _ _)
        have hopen_C : IsOpen (pt ⁻¹' (a.path.trace)ᶜ) := hopen.preimage OnePoint.continuous_coe
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen_C (xs.get i : ℂ) hmem_c
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos hδ hr0_pos)
        refine ⟨m, fun p hp hne => ?_⟩
        have hr_lt : r0 / ((m : ℝ) + 1) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have := (lt_div_iff₀ hr0_pos).1 hm
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at this
          nlinarith
        by_contra hle; push_neg at hle
        have hmem_b : value p ∈ Metric.ball (xs.get i : ℂ) δ := by
          rw [Metric.mem_ball, dist_eq_norm]; exact hle.trans_lt hr_lt
        exact hball hmem_b (by rwa [mem_preimage, N17_2Chart.pt_value hne])
      choose m_of hm_of using hnot_mem_i
      let M : ℕ := Finset.univ.sup m_of
      have hdisj : Disjoint a.path.trace (boxesOfList xs (r0 / ((M : ℝ) + 1))).union := by
        rw [Set.disjoint_left]
        rintro p hp ⟨_, hpne, i, hi⟩
        have h1 := hm_of i p hp hpne
        have hle_M : m_of i ≤ M := Finset.le_sup (f := m_of) (Finset.mem_univ i)
        have hdiv : r0 / ((M : ℝ) + 1) ≤ r0 / ((m_of i : ℝ) + 1) :=
          div_le_div_of_nonneg_left hr0_pos.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle_M 1)
        linarith
      exact (mem_iInter.1 hmem M).2 hdisj
    rw [← hinter_zero]
    exact tendsto_measure_iInter_atTop (fun m => (hmeas m).nullMeasurableSet) hdec ⟨0, measure_ne_top _ _⟩
  have hstep_m : ∀ m : ℕ, ∃ (r : ℝ) (δ : ℝ) (N₀ : ℕ),
      0 < r ∧ r ≤ r0 ∧ 0 < δ ∧ δ ≤ 1 / 4 ∧
      (chordal k w (C_inf \ N6_3Box.Miss (boxesOfList xs r))).toReal ≤ 1 / (2 * ((m : ℝ) + 1)) ∧
      C * δ ≤ 1 / (2 * ((m : ℝ) + 1)) ∧
      ∀ n ≥ N₀, (boxesOfList xs r).comparison w (v n) δ := fun m => by
    obtain ⟨m₀, hm₀⟩ := (ENNReal.tendsto_nhds_zero.1 hmiss_lim)
      (ENNReal.ofReal (1 / (2 * ((m : ℝ) + 1)))) (ENNReal.ofReal_pos.2 (by positivity))
    let r : ℝ := r0 / ((m₀ : ℝ) + 1)
    have hr_pos : 0 < r := div_pos hr0_pos (by positivity)
    have hr_le : r ≤ r0 := div_le_self hr0_pos.le (by norm_cast; omega)
    let L : Boxes := boxesOfList xs r
    have hL_val : L.valid := boxesOfList_valid xs r hxs_nodup hr_pos
      (fun x hx => lt_of_le_of_lt hr_le (hr0_abs x hx))
      (fun x hx y hy hxy => lt_of_le_of_lt (by linarith) (hr0_sep x hx y hy hxy))
    have hmiss_small : (chordal k w (C_inf \ N6_3Box.Miss L)).toReal ≤ 1 / (2 * ((m : ℝ) + 1)) := by
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hm₀ m₀ le_rfl)
      rwa [ENNReal.toReal_ofReal (by positivity)] at h2
    let δ : ℝ := min (1 / 4) (1 / (2 * C * ((m : ℝ) + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
    have hCδ : C * δ ≤ 1 / (2 * ((m : ℝ) + 1)) := by
      calc C * δ ≤ C * (1 / (2 * C * ((m : ℝ) + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hCpos.le
        _ = 1 / (2 * ((m : ℝ) + 1)) := by field_simp [hCpos.ne']
    have hev_comp : ∀ᶠ n in atTop, L.comparison w (v n) δ := by
      have hpos_ev : ∀ s : Side, ∀ i : Fin (w.atSide s).length,
          ∀ᶠ n in atTop, |position (v n) s i.1 - position w s i.1| ≤ δ * r := fun s i => by
        obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 (hw.2.2.2.2 s i.1)) (δ * r) (mul_pos hδ_pos hr_pos)
        exact eventually_atTop.2 ⟨N₀, fun n hn => by rw [← Real.dist_eq]; exact (hN₀ n hn).le⟩
      have hL_ev := eventually_all.2 (hpos_ev .left)
      have hR_ev := eventually_all.2 (hpos_ev .right)
      filter_upwards [hL_ev, hR_ev] with n hLn hRn
      refine ⟨hL_val, hδ_pos.le, hδ_le, hw.1, hw.2.1 n, ?_, ?_, ?_, ?_⟩
      · intro x hx i hxi
        by_cases hx0 : x = 0
        · exfalso; rw [hx0, zero_sub, abs_neg] at hxi; linarith [hL_val.1 i]
        · have heq : x = xs.get i := by
            by_contra hne
            have hsep := hr0_sep x ((hxs_mem x).2 ⟨hx, hx0⟩) (xs.get i) (List.get_mem _ _) hne
            linarith
          rw [show L.x i = xs.get i from rfl, heq, sub_self, abs_zero]
          exact mul_nonneg hδ_pos.le hr_pos.le
      · intro y hy i hyi
        have hclose : ∃ x ∈ w.marks, x ≠ 0 ∧ |y - x| ≤ δ * r := by
          rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · have hj : j.1 < w.left.length := by have := j.2; rw [show (v n).left.length = w.left.length from hlen n .left] at this; exact this
            have hdist := hLn ⟨j.1, hj⟩
            have hy_eq : position (v n) .left j.1 = (v n).xL j := by
              simp [position, Word.xL, Word.atSide, Side.select, List.get_eq_getElem,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2]
            have hx_eq : position w .left j.1 = w.xL ⟨j.1, hj⟩ := by
              simp [position, Word.xL, Word.atSide, Side.select, List.get_eq_getElem,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
            have hne0 : position w .left j.1 ≠ 0 := fun h0 => by
              have hv0 := (hw.2.2.2.1 n .left j.1).1 h0
              rw [hy_eq] at hv0; rw [hv0, zero_sub, abs_neg] at hyi; linarith [hL_val.1 i]
            rw [hy_eq, hx_eq] at hdist
            exact ⟨w.xL ⟨j.1, hj⟩, marks_mem_left _, hx_eq ▸ hne0, hdist⟩
          · have hj : j.1 < w.right.length := by have := j.2; rw [show (v n).right.length = w.right.length from hlen n .right] at this; exact this
            have hdist := hRn ⟨j.1, hj⟩
            have hy_eq : position (v n) .right j.1 = (v n).xR j := by
              simp [position, Word.xR, Word.atSide, Side.select, List.get_eq_getElem,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2]
            have hx_eq : position w .right j.1 = w.xR ⟨j.1, hj⟩ := by
              simp [position, Word.xR, Word.atSide, Side.select, List.get_eq_getElem,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
            have hne0 : position w .right j.1 ≠ 0 := fun h0 => by
              have hv0 := (hw.2.2.2.1 n .right j.1).1 h0
              rw [hy_eq] at hv0; rw [hv0, zero_sub, abs_neg] at hyi; linarith [hL_val.1 i]
            rw [hy_eq, hx_eq] at hdist
            exact ⟨w.xR ⟨j.1, hj⟩, marks_mem_right _, hx_eq ▸ hne0, hdist⟩
        obtain ⟨x, hxm, hx0, hdyx⟩ := hclose
        have heq : x = xs.get i := by
          by_contra hne
          have hsep := hr0_sep x ((hxs_mem x).2 ⟨hxm, hx0⟩) (xs.get i) (List.get_mem _ _) hne
          have htri : |x - xs.get i| ≤ |y - x| + |y - xs.get i| := by
            have := abs_sub_le x y (xs.get i); rw [abs_sub_comm x y] at this; exact this
          have hLri : L.r i = r := rfl
          have hLxi : L.x i = xs.get i := rfl
          rw [hLxi, hLri] at hyi
          nlinarith
        simpa [L, boxesOfList, heq] using hdyx
      · intro s
        unfold Word.cum
        refine Finset.sum_equiv (Fin.castOrderIso (hlen n s).symm).toEquiv (fun _ => by simp) fun i _ => ?_
        have hρ : (((v n).atSide s).get (Fin.cast (hlen n s).symm i)).2 = ((w.atSide s).get i).2 := by
          have := congrArg (fun l => l.getD i.1 0) (hw.2.2.1 n s)
          simpa [List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2,
            List.getElem?_eq_getElem ((hlen n s).symm ▸ i.2)] using this
        have h0_iff : |((w.atSide s).get i).1| ≤ 0 ↔
            |(((v n).atSide s).get (Fin.cast (hlen n s).symm i)).1| ≤ 0 := by
          simp only [abs_nonpos_iff]
          have h1 := hw.2.2.2.1 n s i.1
          simpa [position, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2,
            List.getElem?_eq_getElem ((hlen n s).symm ▸ i.2)] using h1
        simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, hρ, h0_iff]
      · intro s x hx hnotL
        have hnot_box : ∀ i : Fin xs.length, r < |x - xs.get i| := fun i => by
          by_contra hle; push_neg at hle
          exact hnotL ⟨N4_5J.realPt_mem_closure x, OnePoint.coe_ne_infty _, i, by
            show ‖value (realPt x) - (xs.get i : ℂ)‖ ≤ r
            simpa [realPt, value, Complex.norm_real, Real.norm_eq_abs] using hle⟩
        unfold Word.cum
        refine Finset.sum_equiv (Fin.castOrderIso (hlen n s).symm).toEquiv (fun _ => by simp) fun i _ => ?_
        have hρ : (((v n).atSide s).get (Fin.cast (hlen n s).symm i)).2 = ((w.atSide s).get i).2 := by
          have := congrArg (fun l => l.getD i.1 0) (hw.2.2.1 n s)
          simpa [List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2,
            List.getElem?_eq_getElem ((hlen n s).symm ▸ i.2)] using this
        have hle_iff : |((w.atSide s).get i).1| ≤ |x| ↔
            |(((v n).atSide s).get (Fin.cast (hlen n s).symm i)).1| ≤ |x| := by
          by_cases h0 : ((w.atSide s).get i).1 = 0
          · have hv0 : (((v n).atSide s).get (Fin.cast (hlen n s).symm i)).1 = 0 := by
              have h1 := (hw.2.2.2.1 n s i.1).1
              simpa [position, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2,
                List.getElem?_eq_getElem ((hlen n s).symm ▸ i.2)] using h1 h0
            simp [h0, hv0]
          · have hm : ((w.atSide s).get i).1 ∈ xs := (hxs_mem _).2 ⟨by
              cases s
              · exact Or.inl ⟨i, rfl⟩
              · exact Or.inr ⟨i, rfl⟩, h0⟩
            obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 hm
            have hfar : r < |x - ((w.atSide s).get i).1| := hidx ▸ hnot_box idx
            have hclose : |(((v n).atSide s).get (Fin.cast (hlen n s).symm i)).1 - ((w.atSide s).get i).1| ≤ δ * r := by
              cases s
              · simpa [position, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2,
                  List.getElem?_eq_getElem ((hlen n .left).symm ▸ i.2)] using hLn i
              · simpa [position, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2,
                  List.getElem?_eq_getElem ((hlen n .right).symm ▸ i.2)] using hRn i
            have hsgn_x : 0 < s.sign * x := hx
            have hsgn_w : 0 ≤ s.sign * ((w.atSide s).get i).1 := by
              cases s
              · have := hw.1.2.1 i; simp [Side.sign, Word.atSide, Side.select] at *; linarith
              · have := hw.1.2.2.2 i; simp [Side.sign, Word.atSide, Side.select] at *; linarith
            have hsgn_v : 0 ≤ s.sign * (((v n).atSide s).get (Fin.cast (hlen n s).symm i)).1 := by
              cases s
              · have := (hw.2.1 n).1.2.1 (Fin.cast (hlen n .left).symm i)
                simp [Side.sign, Word.atSide, Side.select] at *; linarith
              · have := (hw.2.1 n).1.2.2.2 (Fin.cast (hlen n .right).symm i)
                simp [Side.sign, Word.atSide, Side.select] at *; linarith
            have habs_x : |x| = s.sign * x := by
              cases s <;> simp [Side.sign] at hsgn_x ⊢
              · rw [abs_of_neg (by linarith)]
              · rw [abs_of_pos (by linarith)]
            have habs_w : |((w.atSide s).get i).1| = s.sign * ((w.atSide s).get i).1 := by
              cases s <;> simp [Side.sign] at hsgn_w ⊢
              · rw [abs_of_nonpos (by linarith)]
              · rw [abs_of_nonneg (by linarith)]
            have habs_v : |(((v n).atSide s).get (Fin.cast (hlen n s).symm i)).1| =
                s.sign * (((v n).atSide s).get (Fin.cast (hlen n s).symm i)).1 := by
              cases s <;> simp [Side.sign] at hsgn_v ⊢
              · rw [abs_of_nonpos (by linarith)]
              · rw [abs_of_nonneg (by linarith)]
            have hdiff_abs : ||x| - |((w.atSide s).get i).1|| = |x - ((w.atSide s).get i).1| := by
              rw [habs_x, habs_w, ← mul_sub, abs_mul, Side.abs_sign, one_mul]
            have hclose_abs : ||(((v n).atSide s).get (Fin.cast (hlen n s).symm i)).1| - |((w.atSide s).get i).1|| ≤ δ * r := by
              rw [habs_v, habs_w, ← mul_sub, abs_mul, Side.abs_sign, one_mul]; exact hclose
            rw [← hdiff_abs] at hfar
            rcases abs_cases (|x| - |((w.atSide s).get i).1|) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              rcases abs_cases (|(((v n).atSide s).get (Fin.cast (hlen n s).symm i)).1| - |((w.atSide s).get i).1|) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
              constructor <;> intro h <;> nlinarith
        simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, hρ, hle_iff]
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev_comp
    exact ⟨r, δ, N₀, hr_pos, hr_le, hδ_pos, hδ_le, hmiss_small, hCδ, hN₀⟩
  choose r_seq δ_seq N_raw hr_pos hr_le hδ_pos hδ_le hmiss_bd hCδ_bd hcomp_raw using hstep_m
  -- Strictly monotone schedule `N_seq m` so every `n ≥ N_seq 0` has a maximal `mOf n` with `N_seq (mOf n) ≤ n`!
  let N_seq : ℕ → ℕ := Nat.rec (N_raw 0) fun m prev => max (prev + 1) (N_raw (m + 1))
  have hN_mono : StrictMono N_seq := strictMono_nat_of_lt_succ fun m =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_ge : ∀ m, N_raw m ≤ N_seq m := fun m => by
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  let mOf : ℕ → ℕ := fun n =>
    if h : N_seq 0 ≤ n then
      (Finset.range (n + 1)).filter (fun m => N_seq m ≤ n) |>.max' ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.zero_lt_succ n), h⟩⟩
    else 0
  have hmOf_le : ∀ n, N_seq 0 ≤ n → N_seq (mOf n) ≤ n := fun n hn => by
    simp only [mOf, hn, ↓reduceDIte]
    exact (Finset.mem_filter.1 (Finset.max'_mem _ _)).2
  have hmOf_ge : ∀ m n, N_seq m ≤ n → m ≤ mOf n := fun m n hn => by
    have hn0 : N_seq 0 ≤ n := (hN_mono.monotone (Nat.zero_le m)).trans hn
    simp only [mOf, hn0, ↓reduceDIte]
    have hm_lt : m < n + 1 := Nat.lt_succ_of_le ((hN_mono.id_le m).trans hn)
    exact Finset.le_max' _ m (Finset.mem_filter.2 ⟨Finset.mem_range.2 hm_lt, hn⟩)
  -- Define the infinite-lifetime sub-coupling `J_inf n` via `infMeasure` on `C_inf ∩ Miss L` lifted by `(G_w, G_v n)`!
  let A_of : ℕ → Set Curve := fun n => C_inf ∩ N6_3Box.Miss (boxesOfList xs (r_seq (mOf n)))
  have hA_m : ∀ n, MeasurableSet (A_of n) := fun n => hCinf_m.inter (N6_3Box.measurableSet_miss _)
  let subC : ℕ → Measure Curve := fun n =>
    if N_seq 0 ≤ n then infMeasure ((chordal k w).restrict (A_of n)) ((chordal k (v n)).restrict (A_of n))
    else 0
  let Φ : ℕ → Curve → Stage × Stage := fun n c => (G_w c, G_v n c)
  have hΦ_m : ∀ n, Measurable (Φ n) := fun n => hGw_m.prodMk (hGv_m n)
  let J_inf : ℕ → Measure (Stage × Stage) := fun n => (subC n).map (Φ n)
  -- Helper: `((chordal k w').restrict C_inf).map G ≤ (stageLaw k w').restrict E_inf` whenever `G` is a stage reader!
  have hlift_le : ∀ (w' : Word) (hw' : w'.ready) (G : Curve → Stage) (hGm : Measurable G)
      (hGmap : (chordal k w').map G = stageLaw k w')
      (hGae : ∀ᵐ c ∂chordal k w', (G c).path = c)
      (A : Set Curve), A ⊆ C_inf →
      ((chordal k w').restrict A).map G ≤ (stageLaw k w').restrict E_inf := by
    intro w' hw' G hGm hGmap hGae A hA S hS
    rw [Measure.map_apply hGm hS, Measure.restrict_apply hS, ← hGmap,
      Measure.map_apply hGm (hS.inter hEinf_m)]
    have hlife_c : ∀ᵐ c ∂chordal k w', (G c).life = ⊤ ↔ c.finish = pole := by
      have h1 := ae_of_ae_map hGm.aemeasurable (hGmap.symm ▸ ae_life_top_iff_finish_pole hk hw')
      filter_upwards [h1, hGae] with c hc hpc
      rwa [hpc] at hc
    calc (chordal k w').restrict A (G ⁻¹' S)
        ≤ (chordal k w') (G ⁻¹' S ∩ C_inf) := by
          rw [Measure.restrict_apply (hGm hS)]
          exact measure_mono (inter_subset_inter_right _ hA)
      _ = (chordal k w') (G ⁻¹' (S ∩ E_inf)) := by
          refine measure_congr (Filter.eventuallyEq_set.2 ?_)
          filter_upwards [hlife_c] with c hc
          simp only [mem_inter_iff, mem_preimage, C_inf, E_inf, mem_setOf_eq, hc]
  -- Combine `J_inf n` (on `E_inf × E_inf`) with `(J_fin n).restrict (E_infᶜ ×ˢ E_infᶜ)`!
  let J_sub : ℕ → Measure (Stage × Stage) := fun n =>
    J_inf n + (J_fin n).restrict (E_infᶜ ×ˢ E_infᶜ)
  have hJsub_1 : ∀ n, (J_sub n).map Prod.fst ≤ stageLaw k w := fun n => by
    rw [Measure.map_add measurable_fst]
    have h1 : (J_inf n).map Prod.fst ≤ (stageLaw k w).restrict E_inf := by
      rw [Measure.map_map measurable_fst (hΦ_m n)]
      show (subC n).map G_w ≤ _
      by_cases hn0 : N_seq 0 ≤ n
      · simp only [subC, hn0, ↓reduceIte]
        exact (Measure.map_mono infMeasure_le_left).trans
          (hlift_le w hw.1 G_w hGw_m hGw_map (hGw_ae.mono fun _ h => h.1) (A_of n) inter_subset_left)
      · simp [subC, hn0]
    have h2 : ((J_fin n).restrict (E_infᶜ ×ˢ E_infᶜ)).map Prod.fst ≤ (stageLaw k w).restrict E_infᶜ := by
      intro S hS
      rw [Measure.map_apply measurable_fst hS, Measure.restrict_apply (measurable_fst hS),
          Measure.restrict_apply hS, ← (hJfin n).2.1, Measure.map_apply measurable_fst (hS.inter hEinf_m.compl)]
      exact measure_mono fun p ⟨hp1, hp2, _⟩ => ⟨hp1, hp2⟩
    have hadd : (stageLaw k w).restrict E_inf + (stageLaw k w).restrict E_infᶜ = stageLaw k w :=
      Measure.restrict_add_restrict_compl hEinf_m
    exact (add_le_add h1 h2).trans_eq hadd
  have hJsub_2 : ∀ n, (J_sub n).map Prod.snd ≤ stageLaw k (v n) := fun n => by
    rw [Measure.map_add measurable_snd]
    have h1 : (J_inf n).map Prod.snd ≤ (stageLaw k (v n)).restrict E_inf := by
      rw [Measure.map_map measurable_snd (hΦ_m n)]
      show (subC n).map (G_v n) ≤ _
      by_cases hn0 : N_seq 0 ≤ n
      · simp only [subC, hn0, ↓reduceIte]
        exact (Measure.map_mono infMeasure_le_right).trans
          (hlift_le (v n) (hw.2.1 n) (G_v n) (hGv_m n) (hGv_map n) ((hGv_ae n).mono fun _ h => h.1) (A_of n) inter_subset_left)
      · simp [subC, hn0]
    have h2 : ((J_fin n).restrict (E_infᶜ ×ˢ E_infᶜ)).map Prod.snd ≤ (stageLaw k (v n)).restrict E_infᶜ := by
      intro S hS
      rw [Measure.map_apply measurable_snd hS, Measure.restrict_apply (measurable_snd hS),
          Measure.restrict_apply hS, ← (hJfin n).2.2, Measure.map_apply measurable_snd (hS.inter hEinf_m.compl)]
      exact measure_mono fun p ⟨hp1, _, hp2⟩ => ⟨hp1, hp2⟩
    have hadd : (stageLaw k (v n)).restrict E_inf + (stageLaw k (v n)).restrict E_infᶜ = stageLaw k (v n) :=
      Measure.restrict_add_restrict_compl hEinf_m
    exact (add_le_add h1 h2).trans_eq hadd
  -- Extend `J_sub n` to exact couplings `J n` of `stageLaw k w` and `stageLaw k (v n)`!
  choose J hJc hJle hJerr using fun n => exists_coupling_extending (hJsub_1 n) (hJsub_2 n)
  -- Show `1 - J_sub n univ → 0`!
  have hmass_inf : Tendsto (fun n => (chordal k w C_inf).toReal - (J_inf n univ).toReal) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
    refine ⟨N_seq m, fun n hn => ?_⟩
    have hn0 : N_seq 0 ≤ n := (hN_mono.monotone (Nat.zero_le m)).trans hn
    have hm_le : m ≤ mOf n := hmOf_ge m n hn
    set m' := mOf n
    have hcomp := hcomp_raw m' n ((hN_ge m').trans (hmOf_le n hn0))
    have hJinf_u : J_inf n univ = subC n univ := by
      rw [Measure.map_apply (hΦ_m n) MeasurableSet.univ, preimage_univ]
    have hsub_le_C : subC n univ ≤ chordal k w C_inf := by
      simp only [subC, hn0, ↓reduceIte]
      calc infMeasure ((chordal k w).restrict (A_of n)) ((chordal k (v n)).restrict (A_of n)) univ
          ≤ (chordal k w).restrict (A_of n) univ := infMeasure_le_left _
        _ = chordal k w (A_of n) := by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
        _ ≤ chordal k w C_inf := measure_mono inter_subset_left
    have hnn : 0 ≤ (chordal k w C_inf).toReal - (J_inf n univ).toReal := by
      rw [hJinf_u]; linarith [ENNReal.toReal_mono (measure_ne_top _ _) hsub_le_C]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, hJinf_u]
    have hsplit : (chordal k w C_inf).toReal = (chordal k w (A_of n)).toReal +
        (chordal k w (C_inf \ N6_3Box.Miss (boxesOfList xs (r_seq m')))).toReal := by
      have h := measure_inter_add_diff C_inf (N6_3Box.measurableSet_miss (boxesOfList xs (r_seq m'))) (μ := chordal k w)
      have := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
      exact this.symm
    have htv_bd : (chordal k w (A_of n)).toReal - (subC n univ).toReal ≤ C * δ_seq m' := by
      simp only [subC, hn0, ↓reduceIte]
      have h1 := sub_infMeasure_univ_le_tv (μ := (chordal k w).restrict (A_of n))
        (ν := (chordal k (v n)).restrict (A_of n))
      have hu : ((chordal k w).restrict (A_of n) univ).toReal = (chordal k w (A_of n)).toReal := by
        rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      have h2 : tv ((chordal k w).restrict (A_of n)) ((chordal k (v n)).restrict (A_of n)) ≤
          tv ((boxesOfList xs (r_seq m')).stopped k w) ((boxesOfList xs (r_seq m')).stopped k (v n)) := by
        have hEq1 : (chordal k w).restrict (A_of n) =
            (((boxesOfList xs (r_seq m')).stopped k w).restrict (N6_3Box.Miss (boxesOfList xs (r_seq m')))).restrict C_inf := by
          rw [N6_3Box.stopped_restrict, Measure.restrict_restrict hCinf_m]
        have hEq2 : (chordal k (v n)).restrict (A_of n) =
            (((boxesOfList xs (r_seq m')).stopped k (v n)).restrict (N6_3Box.Miss (boxesOfList xs (r_seq m')))).restrict C_inf := by
          rw [N6_3Box.stopped_restrict, Measure.restrict_restrict hCinf_m]
        rw [hEq1, hEq2]
        exact (tv_restrict_le hCinf_m).trans (tv_restrict_le (N6_3Box.measurableSet_miss _))
      exact (hu ▸ h1).trans (h2.trans (h61 _ w (v n) (δ_seq m') hcomp hw_lim (hv_lim n)))
    have hm_inv : 1 / ((m' : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hm_le 1)
    linarith [hmiss_bd m', hCδ_bd m']
  have hEinf_eq_Cinf : stageLaw k w E_inf = chordal k w C_inf := by
    have hpm := PathMeasurable.aemeasurable_path hk.1 hw.1.1
    rw [show chordal k w = (stageLaw k w).map Stage.path from rfl,
      Measure.map_apply_of_aemeasurable hpm hCinf_m.nullMeasurableSet]
    refine measure_congr (Filter.eventuallyEq_set.2 ?_)
    filter_upwards [ae_life_top_iff_finish_pole hk hw.1] with a ha
    exact ha
  -- Show `J_inf n` is supported on `ExactInfEq`, and `(J_fin n).restrict (E_infᶜ ×ˢ E_infᶜ)` has error ≤ `J_fin n {¬ Align}`!
  have hJinf_good : ∀ n, J_inf n {p | ¬ (p.1.life = ⊤ → ExactInfEq p.1 p.2)} = 0 := fun n => by
    by_cases hn0 : N_seq 0 ≤ n
    · refine le_antisymm ((Measure.le_map_apply (hΦ_m n).aemeasurable _).trans ?_) (zero_le _)
      have hae1 : ∀ᵐ c ∂subC n, (G_w c).path = c ∧ (G_w c).generated ∧ N2_8.SimpleStage (G_w c) ∧
          Continuous (G_w c).W ∧ (G_w c).W 0 = 0 ∧ ((G_w c).life = ⊤ ↔ c.finish = pole) := by
        have hlife_c : ∀ᵐ c ∂chordal k w, (G_w c).life = ⊤ ↔ c.finish = pole := by
          have h1 := ae_of_ae_map hGw_m.aemeasurable (hGw_map.symm ▸ ae_life_top_iff_finish_pole hk hw.1)
          filter_upwards [h1, hGw_ae] with c hc hG; rwa [hG.1] at hc
        refine Measure.ae_mono (by simp only [subC, hn0, ↓reduceIte]; exact infMeasure_le_left.trans Measure.restrict_le_self) ?_
        filter_upwards [hGw_ae, hlife_c] with c hG hl
        exact ⟨hG.1, hG.2.2.1, hG.2.2.2.1, hG.2.1.1, hG.2.2.2.2.1, hl⟩
      have hae2 : ∀ᵐ c ∂subC n, (G_v n c).path = c ∧ (G_v n c).generated ∧ N2_8.SimpleStage (G_v n c) ∧
          Continuous (G_v n c).W ∧ (G_v n c).W 0 = 0 := by
        refine Measure.ae_mono (by simp only [subC, hn0, ↓reduceIte]; exact infMeasure_le_right.trans Measure.restrict_le_self) ?_
        filter_upwards [hGv_ae n] with c hG
        exact ⟨hG.1, hG.2.2.1, hG.2.2.2.1, hG.2.1.1, hG.2.2.2.2⟩
      have haeA : ∀ᵐ c ∂subC n, c.finish = pole := by
        refine Measure.ae_mono (by simp only [subC, hn0, ↓reduceIte]; exact infMeasure_le_left) ?_
        exact (ae_restrict_mem (hA_m n)).mono fun _ h => h.1
      have hgood : ∀ᵐ c ∂subC n, ExactInfEq (Φ n c).1 (Φ n c).2 := by
        filter_upwards [hae1, hae2, haeA] with c h1 h2 hfin
        obtain ⟨hl0, hηW0⟩ := align_of_same_path_sdil_explicit h1.2.1 h2.2.1 h1.2.2.1 h2.2.2.1
          h1.2.2.2.1 h2.2.2.2.1 h1.2.2.2.2.1 h2.2.2.2.2 (h1.1.trans h2.1.symm) (d := 1) one_pos
        have hsdil1 : N61_1.sdil ((1 : ℝ≥0)⁻¹ ^ 2) (G_v n c) = G_v n c := by
          cases G_v n c with
          | mk toDrive η =>
            cases toDrive
            simp [N61_1.sdil, N61_1.cdil, InteractingSLE.Sec7.Dilation.dilPath]
        rw [hsdil1] at hl0 hηW0
        have hl1 : (G_w c).life = ⊤ := h1.2.2.2.2.2.2 hfin
        have hl2 : (G_v n c).life = ⊤ := by simpa [hl1] using hl0
        refine ⟨hl1, hl2, fun t => ?_⟩
        have ht := hηW0 t (by rw [hl1]; exact le_top)
        simpa using ⟨ht.1.symm, ht.2.symm⟩
      exact (ae_iff.1 (hgood.mono fun c hc _ => hc)).le
    · simp [J_inf, subC, hn0]
  have hJinf_fin_zero : ∀ n, J_inf n {p | p.1.life < ⊤} = 0 := fun n => by
    refine le_antisymm ?_ (zero_le _)
    have h1 : J_inf n {p | p.1.life < ⊤} ≤ (J_inf n).map Prod.fst E_infᶜ := by
      have hmeas_lt : MeasurableSet {a : Stage | a.life < ⊤} :=
        measurableSet_lt PathMeasurable.measurable_life measurable_const
      rw [Measure.map_apply measurable_fst hEinf_m.compl]
      exact measure_mono fun p hp => ne_of_lt hp
    have h2 : (J_inf n).map Prod.fst E_infᶜ ≤ (stageLaw k w).restrict E_inf E_infᶜ := by
      by_cases hn0 : N_seq 0 ≤ n
      · rw [Measure.map_map measurable_fst (hΦ_m n)]
        show (subC n).map G_w E_infᶜ ≤ _
        simp only [subC, hn0, ↓reduceIte]
        exact ((Measure.map_mono infMeasure_le_left).trans
          (hlift_le w hw.1 G_w hGw_m hGw_map (hGw_ae.mono fun _ h => h.1) (A_of n) inter_subset_left)) E_infᶜ
      · simp [J_inf, subC, hn0]
    rw [Measure.restrict_apply hEinf_m.compl, compl_inter_self, measure_empty] at h2
    exact h1.trans h2
  -- Show `1 - J_sub n univ → 0`!
  have hrem_lim : Tendsto (fun n => 1 - J_sub n univ) atTop (𝓝 0) := by
    have hfin_ge : ∀ n, stageLaw k w E_infᶜ ≤ J_fin n (E_infᶜ ×ˢ E_infᶜ) + J_fin n {p | ¬ Align (ε n) p.1 p.2} := fun n => by
      have h1 : stageLaw k w E_infᶜ = J_fin n (E_infᶜ ×ˢ univ) := by
        rw [← (hJfin n).2.1, Measure.map_apply measurable_fst hEinf_m.compl]; rfl
      rw [h1]
      refine (measure_mono ?_).trans (measure_union_le _ _)
      rintro ⟨a, b⟩ ⟨ha, _⟩
      by_cases hAl : Align (ε n) a b
      · left; refine ⟨ha, fun hb => ha ?_⟩
        obtain ⟨d, hd, _, hlife, _⟩ := hAl
        have hd0 : (d : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero 2 (ENNReal.coe_ne_zero.2 hd.ne')
        have hdt : (d : ℝ≥0∞) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
        by_contra hlt
        have hfin_a : a.life ≠ ⊤ := hlt
        have hfin_b : b.life ≠ ⊤ := by rw [hlife]; exact ENNReal.mul_ne_top hdt hfin_a
        exact hfin_b hb
      · right; exact hAl
    have hsub_ge : ∀ n, 1 - J_sub n univ ≤ (stageLaw k w E_inf - J_inf n univ) + J_fin n {p | ¬ Align (ε n) p.1 p.2} := fun n => by
      have hJsu : J_sub n univ = J_inf n univ + J_fin n (E_infᶜ ×ˢ E_infᶜ) := by
        simp [J_sub, Measure.restrict_apply MeasurableSet.univ]
      have hsplit1 : (1 : ℝ≥0∞) = stageLaw k w E_inf + stageLaw k w E_infᶜ := by
        rw [← measure_univ (μ := stageLaw k w), ← measure_add_measure_compl hEinf_m]
      rw [hJsu, hsplit1]
      have hinf_le : J_inf n univ ≤ stageLaw k w E_inf := by
        rw [hEinf_eq_Cinf]
        by_cases hn0 : N_seq 0 ≤ n
        · rw [Measure.map_apply (hΦ_m n) MeasurableSet.univ, preimage_univ]
          simp only [subC, hn0, ↓reduceIte]
          exact (infMeasure_le_left _).trans (by
            rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact measure_mono inter_subset_left)
        · simp [J_inf, subC, hn0]
      have h1 : stageLaw k w E_inf + stageLaw k w E_infᶜ ≤
          (J_inf n univ + (stageLaw k w E_inf - J_inf n univ)) +
          (J_fin n (E_infᶜ ×ˢ E_infᶜ) + J_fin n {p | ¬ Align (ε n) p.1 p.2}) := by
        rw [add_tsub_cancel_of_le hinf_le]; exact add_le_add_left (hfin_ge n) _
      exact tsub_le_iff_left.2 (by calc stageLaw k w E_inf + stageLaw k w E_infᶜ
          ≤ _ := h1
        _ = (J_inf n univ + J_fin n (E_infᶜ ×ˢ E_infᶜ)) +
            ((stageLaw k w E_inf - J_inf n univ) + J_fin n {p | ¬ Align (ε n) p.1 p.2}) := by ac_rfl)
    have hinf_enn : Tendsto (fun n => stageLaw k w E_inf - J_inf n univ) atTop (𝓝 0) := by
      have heq : ∀ n, stageLaw k w E_inf - J_inf n univ =
          ENNReal.ofReal ((chordal k w C_inf).toReal - (J_inf n univ).toReal) := fun n => by
        rw [hEinf_eq_Cinf, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp_rw [heq]
      simpa using (ENNReal.continuous_ofReal.tendsto 0).comp hmass_inf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hinf_enn.add hHP_fin) (fun _ => zero_le _) hsub_ge
  -- Conclude BOTH `HighProb` clauses for `J`!
  refine ⟨J, ε, hJc, hε, ?_, ?_⟩
  · -- Clause A: `p.1.life < ⊤ → Align (ε n) p.1 p.2`
    have hbd : ∀ n, J n {p | ¬ (p.1.life < ⊤ → Align (ε n) p.1 p.2)} ≤
        J_fin n {p | ¬ Align (ε n) p.1 p.2} + (1 - J_sub n univ) := fun n => by
      have hJ_split : J n {p | ¬ (p.1.life < ⊤ → Align (ε n) p.1 p.2)} ≤
          J_sub n {p | ¬ (p.1.life < ⊤ → Align (ε n) p.1 p.2)} + (1 - J_sub n univ) := by
        have hle_tot : J n univ = 1 := measure_univ
        have hsub_le_J := hJle n
        have hdiff : J n {p | ¬ (p.1.life < ⊤ → Align (ε n) p.1 p.2)} ≤
            J_sub n {p | ¬ (p.1.life < ⊤ → Align (ε n) p.1 p.2)} + (J n - J_sub n) univ := by
          have hdecomp : J n = J_sub n + (J n - J_sub n) := (Measure.add_sub_cancel_of_le hsub_le_J).symm
          conv_lhs => rw [hdecomp]
          rw [Measure.add_apply]
          exact add_le_add_left (measure_mono (subset_univ _)) _
        rwa [Measure.sub_apply MeasurableSet.univ hsub_le_J, hle_tot] at hdiff
      refine hJ_split.trans (add_le_add_right ?_ _)
      simp only [J_sub, Measure.add_apply]
      have h1 : J_inf n {p | ¬ (p.1.life < ⊤ → Align (ε n) p.1 p.2)} = 0 :=
        le_antisymm ((measure_mono fun p hp => by by_contra h; exact hp fun hlt => absurd hlt h).trans_eq (hJinf_fin_zero n)) (zero_le _)
      have h2 : (J_fin n).restrict (E_infᶜ ×ˢ E_infᶜ) {p | ¬ (p.1.life < ⊤ → Align (ε n) p.1 p.2)} ≤
          J_fin n {p | ¬ Align (ε n) p.1 p.2} :=
        (Measure.restrict_le_self _).trans (measure_mono fun p hp hAl => hp fun _ => hAl)
      rw [h1, zero_add]; exact h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hHP_fin.add hrem_lim) (fun _ => zero_le _) hbd
  · -- Clause B: `p.1.life = ⊤ → ExactInfEq p.1 p.2`
    have hbd : ∀ n, J n {p | ¬ (p.1.life = ⊤ → ExactInfEq p.1 p.2)} ≤ 1 - J_sub n univ := fun n => by
      refine hJerr n {p | p.1.life = ⊤ → ExactInfEq p.1 p.2} ?_
      change J_sub n {p | ¬ (p.1.life = ⊤ → ExactInfEq p.1 p.2)} = 0
      simp only [J_sub, Measure.add_apply, hJinf_good n, zero_add]
      rw [Measure.restrict_apply' (hEinf_m.compl.prod hEinf_m.compl)]
      have hemp : {p : Stage × Stage | ¬ (p.1.life = ⊤ → ExactInfEq p.1 p.2)} ∩ (E_infᶜ ×ˢ E_infᶜ) = ∅ := by
        ext ⟨a, b⟩; simp only [mem_inter_iff, mem_setOf_eq, mem_prod, mem_compl_iff, E_inf, mem_empty_iff_false, iff_false]
        rintro ⟨hnot, ha, _⟩; exact hnot fun h => absurd h ha
      rw [hemp, measure_empty]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrem_lim (fun _ => zero_le _) hbd

/-! ### 3. Disintegration gluing of two couplings along a common marginal -/

/-- Gluing of two couplings `Coupling J₁ μ ν` and `Coupling J₂ ν ρ` on standard Borel spaces
along their common intermediate probability marginal `ν`. -/
theorem glue_couplings {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {J₁ : Measure (X × Y)} {J₂ : Measure (Y × Z)}
    (hJ₁ : Coupling J₁ μ ν) (hJ₂ : Coupling J₂ ν ρ) :
    ∃ (T : Measure (X × Y × Z)),
      IsProbabilityMeasure T ∧
      T.map (fun t => (t.1, t.2.1)) = J₁ ∧
      T.map (fun t => (t.2.1, t.2.2)) = J₂ ∧
      Coupling (T.map (fun t => (t.1, t.2.2))) μ ρ := by
  haveI : IsProbabilityMeasure J₁ := hJ₁.1
  haveI : IsProbabilityMeasure J₂ := hJ₂.1
  have hJ₁_swap_fst : (J₁.map Prod.swap).fst = ν := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; exact hJ₁.2.2
  have hJ₂_fst : J₂.fst = ν := hJ₂.2.1
  let κ₁ : Kernel Y X := (J₁.map Prod.swap).condKernel
  let κ₂ : Kernel Y Z := J₂.condKernel
  -- Build the triple law `T` on `X × Y × Z` as the pushforward of `ν ⊗ₘ (κ₁ ×ₖ κ₂)` under `(y, (x, z)) ↦ (x, y, z)`!
  let κ : Kernel Y (X × Z) := κ₁ ×ₖ κ₂
  let M : Measure (Y × (X × Z)) := ν ⊗ₘ κ
  let reorder : Y × (X × Z) → X × Y × Z := fun p => (p.2.1, p.1, p.2.2)
  have hre_m : Measurable reorder :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  let T : Measure (X × Y × Z) := M.map reorder
  haveI : IsProbabilityMeasure M := inferInstance
  haveI : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hre_m.aemeasurable).2 inferInstance
  have h12 : T.map (fun t => (t.1, t.2.1)) = J₁ := by
    rw [Measure.map_map (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hre_m]
    have hcomp : (fun t : X × Y × Z => (t.1, t.2.1)) ∘ reorder = Prod.swap ∘ (fun p : Y × (X × Z) => (p.1, p.2.1)) := rfl
    rw [hcomp, ← Measure.map_map measurable_swap (measurable_fst.prodMk (measurable_fst.comp measurable_snd))]
    have hM1 : M.map (fun p : Y × (X × Z) => (p.1, p.2.1)) = J₁.map Prod.swap := by
      ext S hS
      rw [Measure.map_apply (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hS]
      have hpre : (fun p : Y × (X × Z) => (p.1, p.2.1)) ⁻¹' S =
          {p : Y × (X × Z) | (p.1, p.2.1) ∈ S} := rfl
      rw [hpre, Measure.compProd_apply ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hS)]
      have hdis := (J₁.map Prod.swap).disintegrate (J₁.map Prod.swap).condKernel
      rw [← hdis, Measure.compProd_apply hS, hJ₁_swap_fst]
      refine lintegral_congr fun y => ?_
      have hsec : Prod.mk y ⁻¹' {p : Y × (X × Z) | (p.1, p.2.1) ∈ S} = (Prod.mk y ⁻¹' S) ×ˢ Set.univ := by
        ext ⟨x, z⟩; simp
      rw [hsec, Kernel.prod_apply_prod, measure_univ, mul_one]
    rw [hM1, Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  have h23 : T.map (fun t => (t.2.1, t.2.2)) = J₂ := by
    rw [Measure.map_map ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)) hre_m]
    ext S hS
    rw [Measure.map_apply (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hS]
    have hpre : (fun p : Y × (X × Z) => (p.1, p.2.2)) ⁻¹' S =
        {p : Y × (X × Z) | (p.1, p.2.2) ∈ S} := rfl
    rw [hpre, Measure.compProd_apply ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hS)]
    have hdis := J₂.disintegrate J₂.condKernel
    rw [← hdis, Measure.compProd_apply hS, hJ₂_fst]
    refine lintegral_congr fun y => ?_
    have hsec : Prod.mk y ⁻¹' {p : Y × (X × Z) | (p.1, p.2.2) ∈ S} = Set.univ ×ˢ (Prod.mk y ⁻¹' S) := by
      ext ⟨x, z⟩; simp
    rw [hsec, Kernel.prod_apply_prod, measure_univ, one_mul]
  have h13 : Coupling (T.map (fun t => (t.1, t.2.2))) μ ρ := by
    have hm13 : Measurable (fun t : X × Y × Z => (t.1, t.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    refine ⟨(Measure.isProbabilityMeasure_map_iff hm13.aemeasurable).2 inferInstance, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hm13]
      have h1 : (T.map (fun t => (t.1, t.2.1))).map Prod.fst = μ := by rw [h12]; exact hJ₁.2.1
      rwa [Measure.map_map measurable_fst (measurable_fst.prodMk (measurable_fst.comp measurable_snd))] at h1
    · rw [Measure.map_map measurable_snd hm13]
      have h2 : (T.map (fun t => (t.2.1, t.2.2))).map Prod.snd = ρ := by rw [h23]; exact hJ₂.2.2
      rwa [Measure.map_map measurable_snd ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))] at h2
  exact ⟨T, inferInstance, h12, h23, h13⟩

end IGBlueprint.Lib.N8_3Moving
