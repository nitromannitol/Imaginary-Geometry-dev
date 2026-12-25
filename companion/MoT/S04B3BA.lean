import IGBlueprint.S76QuantumData
import MoT.S04L2A

/-!
# B3b, part A: a path seen from its first hit of a level

`sg r e` is the first hit of the level `r`; `sh1 r e` is the path from this time on, stopped at its first zero; `Q r e` is this path with its first zero.
For an excursion `e` (`Good`: positive exactly on `(0,ζ)`) one has `Q r e → (e, ζ)` as `r ↓ 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S04B3B

/-- First hit of the level `r`. -/
def sg (r : ℝ) (e : HalfPath) : ℝ≥0 := sInf {t | e t = r}

/-- The paths which visit `r`. -/
def Hit (r : ℝ) : Set HalfPath := {e | ∃ t, e t = r}

/-- The path stopped at its first zero. -/
def kl (x : HalfPath) : HalfPath := S04L2.stopT (Lev.hitZero x, x)

/-- The path from its first hit of `r` on, until its first zero. -/
def sh1 (r : ℝ) (e : HalfPath) : HalfPath := kl (S04L2.fwdT 0 (sg r e, e))

/-- The same with its first zero. -/
def Q (r : ℝ) (e : HalfPath) : HalfPath × ℝ≥0 := (sh1 r e, Lev.hitZero (sh1 r e))

theorem kl_apply (x : HalfPath) (t : ℝ≥0) : kl x t = x (min t (Lev.hitZero x)) := rfl

theorem fwd_apply (s : ℝ≥0) (e : HalfPath) (t : ℝ≥0) : S04L2.fwdT 0 (s, e) t = e (s + t) := sub_zero _

theorem sg_mem {r : ℝ} {e : HalfPath} (h : e ∈ Hit r) : e (sg r e) = r :=
  (isClosed_eq e.continuous continuous_const : IsClosed {t | e t = r}).csInf_mem h (OrderBot.bddBelow _)

theorem sg_eq {r : ℝ} {e : HalfPath} {t : ℝ≥0} (h : IsLeast {t | e t = r} t) : sg r e = t := h.csInf_eq

theorem hitZero_eq {x : ℝ≥0 → ℝ} {t : ℝ≥0} (h : IsLeast {t | x t = 0} t) : Lev.hitZero x = t := h.csInf_eq

theorem measurable_sg (r : ℝ) : Measurable (sg r) := by
  have h : sg r = (fun w : HalfPath => Lev.hitZero w) ∘ fun e : HalfPath => e - ContinuousMap.const ℝ≥0 r := by
    funext e
    show sInf _ = sInf _
    congr 1; ext t
    exact sub_eq_zero.symm
  rw [h]
  exact S04L2.measurable_hitZero.comp (continuous_id.sub continuous_const).measurable

theorem measurableSet_hit (r : ℝ) : MeasurableSet (Hit r) := by
  have h : Hit r = {e | e (sg r e) = r} := by
    ext e; exact ⟨sg_mem, fun h => ⟨_, h⟩⟩
  rw [h]
  exact measurableSet_eq_fun (measurable_eval_path.comp (measurable_id.prodMk (measurable_sg r))) measurable_const

theorem measurable_kl : Measurable kl :=
  S04L2.continuous_stopT.measurable.comp (S04L2.measurable_hitZero.prodMk measurable_id)

theorem measurable_sh1 (r : ℝ) : Measurable (sh1 r) :=
  measurable_kl.comp ((S04L2.continuous_fwdT 0).measurable.comp ((measurable_sg r).prodMk measurable_id))

theorem measurable_Q (r : ℝ) : Measurable (Q r) :=
  (measurable_sh1 r).prodMk (S04L2.measurable_hitZero.comp (measurable_sh1 r))

theorem sh1_val (r : ℝ) (e : HalfPath) (u : ℝ≥0) : ∃ u', sh1 r e u = e u' := ⟨_, by rw [sh1, kl_apply, fwd_apply]⟩

/-- An excursion with its lifetime. -/
structure Good (e : HalfPath) (ζ : ℝ≥0) : Prop where
  zero : e 0 = 0
  pos : 0 < ζ
  mid : ∀ t, 0 < t → t < ζ → 0 < e t
  aft : ∀ t, ζ ≤ t → e t = 0

/-- A path which vanishes from its first zero `z` on is not changed by stopping. -/
theorem kl_self {x : HalfPath} {z : ℝ≥0} (h1 : ∀ t < z, x t ≠ 0) (h2 : ∀ t, z ≤ t → x t = 0) : Lev.hitZero x = z ∧ kl x = x := by
  have h : Lev.hitZero x = z := hitZero_eq ⟨h2 z le_rfl, fun t ht => not_lt.1 fun hc => h1 t hc ht⟩
  refine ⟨h, ?_⟩
  ext t
  rw [kl_apply, h]
  rcases le_total t z with ht | ht
  · rw [min_eq_left ht]
  · rw [min_eq_right ht, h2 z le_rfl, h2 t ht]

theorem Good.sg_le {e : HalfPath} {ζ : ℝ≥0} (h : Good e ζ) {r : ℝ} (hr : 0 < r) {t : ℝ≥0} (ht : r ≤ e t) : e ∈ Hit r ∧ sg r e ≤ t := by
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc (zero_le (a := t)) e.continuous.continuousOn (show r ∈ Icc (e 0) (e t) from ⟨by rw [h.zero]; exact hr.le, ht⟩)
  have h1 : sg r e ≤ s := csInf_le (OrderBot.bddBelow _) (show s ∈ {t | e t = r} from hs')
  exact ⟨⟨s, hs'⟩, h1.trans hs.2⟩

theorem Good.sh1_eq {e : HalfPath} {ζ : ℝ≥0} (h : Good e ζ) {r : ℝ} (hr : 0 < r) (he : e ∈ Hit r) :
    sg r e < ζ ∧ Q r e = (S04L2.fwdT 0 (sg r e, e), ζ - sg r e) := by
  have h1 := sg_mem he
  have h2 : sg r e < ζ := by
    by_contra hc
    rw [h.aft _ (not_lt.1 hc)] at h1; exact hr.ne h1
  have h0 : 0 < sg r e := by
    rw [pos_iff_ne_zero]; intro h3; rw [h3, h.zero] at h1; exact hr.ne h1
  obtain ⟨k1, k2⟩ := kl_self (x := S04L2.fwdT 0 (sg r e, e)) (z := ζ - sg r e)
    (fun t ht => by rw [fwd_apply]; exact (h.mid _ (h0.trans_le le_self_add) (by rw [add_comm]; exact lt_tsub_iff_right.1 ht)).ne')
    (fun t ht => by rw [fwd_apply]; exact h.aft _ (by rw [add_comm]; exact tsub_le_iff_right.1 ht))
  refine ⟨h2, ?_⟩
  rw [Q, sh1, k2, k1]

/-- The levels `1/(k+1)`. -/
def lv (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem lv_pos (k : ℕ) : 0 < lv k := by unfold lv; positivity

theorem tendsto_lv : Tendsto lv atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem Good.tendsto {e : HalfPath} {ζ : ℝ≥0} (h : Good e ζ) : Tendsto (fun k => Q (lv k) e) atTop (𝓝 (e, ζ)) := by
  have hs : Tendsto (fun k => sg (lv k) e) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun b hb => absurd hb not_lt_zero, fun b hb => ?_⟩
    obtain ⟨t, h1, h2⟩ := exists_between (lt_min hb h.pos)
    filter_upwards [tendsto_lv.eventually (gt_mem_nhds (h.mid t h1 (h2.trans_le (min_le_right _ _))))] with k hk
    exact (h.sg_le (lv_pos k) hk.le).2.trans_lt (h2.trans_le (min_le_left _ _))
  have hH : ∀ᶠ k in atTop, e ∈ Hit (lv k) := by
    obtain ⟨t, h1, h2⟩ := exists_between h.pos
    filter_upwards [tendsto_lv.eventually (gt_mem_nhds (h.mid t h1 h2))] with k hk
    exact (h.sg_le (lv_pos k) hk.le).1
  have h1 : Tendsto (fun k => S04L2.fwdT 0 (sg (lv k) e, e)) atTop (𝓝 e) := by
    have h2 : S04L2.fwdT 0 (0, e) = e := by ext t; rw [fwd_apply, zero_add]
    have h3 := ((S04L2.continuous_fwdT 0).tendsto (0, e)).comp (hs.prodMk_nhds (tendsto_const_nhds (x := e)))
    rwa [h2] at h3
  have h2 : Tendsto (fun k => ζ - sg (lv k) e) atTop (𝓝 ζ) := by
    have h3 : Continuous fun s : ℝ≥0 => ζ - s := by fun_prop
    have h4 := (h3.tendsto 0).comp hs
    rwa [tsub_zero] at h4
  refine (h1.prodMk_nhds h2).congr' ?_
  filter_upwards [hH] with k hk
  exact (h.sh1_eq (lv_pos k) hk).2.symm

/-- The Borel set of pairs which are limits of what is seen from small levels. -/
def D : Set (HalfPath × ℝ≥0) := {q | q.1 0 = 0} ∩ {q | ∃ u, 0 < q.1 u} ∩ {q | Tendsto (fun k => Q (lv k) q.1) atTop (𝓝 q)}

/-- The paths which exceed `s`. -/
def Ov (s : ℝ) : Set HalfPath := {e | ∃ u, s < e u}

theorem isOpen_Ov (s : ℝ) : IsOpen (Ov s) := by
  have h : Ov s = ⋃ u, {e : HalfPath | s < e u} := by ext e; simp [Ov]
  rw [h]
  exact isOpen_iUnion fun u => isOpen_lt continuous_const (continuous_eval_const u)

theorem measurableSet_D : MeasurableSet D := by
  refine (MeasurableSet.inter ?_ ?_).inter ?_
  · exact measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_fst) measurable_const
  · exact measurable_fst (isOpen_Ov 0).measurableSet
  · exact measurableSet_tendsto_fun (fun k => (measurable_Q _).comp measurable_fst) measurable_id

theorem Good.mem_D {e : HalfPath} {ζ : ℝ≥0} (h : Good e ζ) : (e, ζ) ∈ D := by
  obtain ⟨t, h1, h2⟩ := exists_between h.pos
  exact ⟨⟨h.zero, t, h.mid t h1 h2⟩, h.tendsto⟩

theorem hit_subset_Ov {s r : ℝ} (h : s < r) : Hit r ⊆ Ov s := fun _ ⟨t, ht⟩ => ⟨t, h.trans_eq ht.symm⟩

theorem Ov_hit {s r : ℝ} (hr : 0 < r) (h : r ≤ s) {e : HalfPath} (h0 : e 0 = 0) (he : e ∈ Ov s) : e ∈ Hit r := by
  obtain ⟨t, ht⟩ := he
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc (zero_le (a := t)) e.continuous.continuousOn
    (show r ∈ Icc (e 0) (e t) from ⟨by rw [h0]; exact hr.le, h.trans ht.le⟩)
  exact ⟨u, hu⟩

end MoT.S04B3B
