import IGBlueprint.Lib.N57_2FinLat
import IGBlueprint.Lib.N57_2FinTai

/-!
# Node 57.2: the clock of the lifted path

`Kap r κ`: the time `κ t` of the curve `liftC r` belongs to the capacity `t`. `Rcut r t`: the time `t` separates the past and the future of the
radial path. `Kap.cut`: then `κ t` is a cut of the lift. `Kap.shift`: the parts of the lifts after a cut correspond to each other.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverTip_exp)
open IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N47_2Fin (Whole pathF path_def)
open IGBlueprint.Lib.N57_1Fin (Cut)

/-- The clock of the lifted path. -/
structure Kap (r : Radial) (κ : ℝ≥0 → ℝ) : Prop where
  mono : StrictMono κ
  zero : κ 0 = 0
  lt : ∀ t, κ t < 1
  surj : ∀ x ∈ Ico (0:ℝ) 1, ∃ t, κ t = x
  run : ∀ t, (liftC r).run (κ t) = wp (lc r t)
  part : ∀ T, (liftC r).part (κ T) 1 = Curve.ofFun fun s => liftF r (rs T s)

theorem exists_kap {r : Radial} (h : Whole r) (hA : AllGen r.W) : ∃ κ, Kap r κ := by
  have hF := liftF_cont h hA
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  let q : ℝ≥0 → ℝ := fun t => t / (1 + t)
  have hq : ∀ t, q t ∈ Ico (0:ℝ) 1 := fun t => ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  have hq' : ∀ t, q t ∈ Icc (0:ℝ) 1 := fun t => ⟨(hq t).1, (hq t).2.le⟩
  have hqm : StrictMono q := fun s t hst => by
    have : (s:ℝ) < t := hst
    show (s:ℝ) / (1 + s) < t / (1 + t)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have hql : ∀ t, liftF r (q t) = wp (lc r t) := fun t => by
    unfold liftF
    rw [ite_eq_left (hq t).2, show q t / (1 - q t) = t by show (t:ℝ) / (1+t) / (1 - t/(1+t)) = t; field_simp; ring, Real.toNNReal_coe]
  have hqs : ∀ x ∈ Ico (0:ℝ) 1, ∃ t, q t = x := fun x hx => by
    have h1 : 0 < 1 - x := by linarith [hx.2]
    refine ⟨⟨x / (1 - x), div_nonneg hx.1 h1.le⟩, ?_⟩
    show x / (1 - x) / (1 + x / (1 - x)) = x
    field_simp; ring
  -- the lift does not rest
  have hsm : StrictMonoOn φ (Icc 0 1) := hφ.strict fun a b ha hab hb => by
    have ha1 : a < 1 := hab.trans_le hb
    obtain ⟨m, hm1, hm2⟩ := exists_between hab
    obtain ⟨t, rfl⟩ := hqs a ⟨ha, ha1⟩
    obtain ⟨u, rfl⟩ := hqs m ⟨ha.trans hm1.le, hm2.trans_le hb⟩
    obtain ⟨x, hx, hne⟩ := h.moves (hqm.lt_iff_lt.1 hm1)
    refine ⟨q x, ⟨hqm.monotone hx.1, (hqm.monotone hx.2).trans hm2.le⟩, fun e => hne ?_⟩
    rw [hql, hql] at e
    have h1 := wp_inj e
    unfold lc at h1
    show radialTip r.W x = radialTip r.W t
    rw [← radialCoverTip_exp hA.cont (hA.gen0 x), ← radialCoverTip_exp hA.cont (hA.gen0 t), sub_left_injective h1]
  have hm : ∀ t, φ (q t) ∈ Icc (0:ℝ) 1 := fun t => hφ.maps (hq' t)
  refine ⟨fun t => φ (q t), fun s t hst => hsm (hq' s) (hq' t) (hqm hst), ?_, fun t => ?_, fun x hx => ?_, fun t => (hφ.run _ (hq' t)).trans (hql t), fun T => ?_⟩
  · show φ ((0:ℝ≥0) / (1 + (0:ℝ≥0)) : ℝ) = 0
    simp [hφ.zero]
  · show φ (q t) < 1
    rw [← hφ.one]; exact hsm (hq' t) ⟨zero_le_one, le_rfl⟩ (hq t).2
  · obtain ⟨y, hy, rfl⟩ := hφ.surj ⟨hx.1, hx.2.le⟩
    have hy1 : y < 1 := hy.2.lt_of_ne fun e => by rw [e, hφ.one] at hx; exact lt_irrefl _ hx.2
    obtain ⟨t, rfl⟩ := hqs y ⟨hy.1, hy1⟩
    exact ⟨t, rfl⟩
  · have hT := T.coe_nonneg
    have h2 := N47_2Fin.part_of (d := liftC r) (G := fun s => liftF r (rs T s)) (σ := fun s => φ (rs T s)) (a := 0) (b := 1) zero_le_one
      (hφ.cont.comp (rs_cont hT) fun s hs => rs_mem hT hs) (fun x hx y hy hxy => hφ.mono (rs_mem hT hx) (rs_mem hT hy) (rs_mono hT hx hy hxy))
      fun s hs => hφ.run _ (rs_mem hT hs)
    have e1 : rs T 0 = q T := by unfold rs; simp [q]
    rw [rs_one, hφ.one, e1] at h2
    refine h2.trans ?_
    congr 1; funext s; simp

/-- **A separating time of the radial path.** -/
def Rcut (r : Radial) (t : ℝ≥0) : Prop := 0 < t ∧ ∀ s ≤ t, ∀ u, t ≤ u → r.tip s = r.tip u → s = t ∧ u = t

/-- Equal lifted tips have equal tips; more generally tips which differ by turns. -/
theorem tip_of {r : Radial} (hA : AllGen r.W) {s u : ℝ≥0} {j : ℤ} (h : lc r s = lc r u + 2 * π * j) : r.tip s = r.tip u := by
  unfold lc at h
  show radialTip r.W s = radialTip r.W u
  rw [← radialCoverTip_exp hA.cont (hA.gen0 s), ← radialCoverTip_exp hA.cont (hA.gen0 u)]
  have : radialCoverTip r.W s = radialCoverTip r.W u + 2 * π * j := by linear_combination h
  rw [this, show Complex.I * (radialCoverTip r.W u + 2 * π * j) = Complex.I * radialCoverTip r.W u + (j : ℂ) * (2 * π * Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

section

variable {r r' : Radial} {κ κ' : ℝ≥0 → ℝ} {t T : ℝ≥0} (hA : AllGen r.W)
include hA

/-- A cut from its lifted form. -/
theorem Kap.cut_of (k : Kap r κ) (ht : 0 < t) (h : ∀ s ≤ t, ∀ u, t ≤ u → lc r s = lc r u → s = t ∧ u = t) (hw : Whole r) : Cut (liftC r).run (κ t) := by
  have h1 : (liftC r).run 1 = pt 0 := by
    obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (liftF_cont hw hA)
    exact hφ.finish.trans liftF_one
  refine ⟨⟨by rw [← k.zero]; exact k.mono ht, k.lt t⟩, fun x hx y hy e => ?_⟩
  obtain ⟨s, rfl⟩ := k.surj x ⟨hx.1, hx.2.trans_lt (k.lt t)⟩
  rw [k.run] at e
  rcases hy.2.lt_or_eq with h2 | rfl
  · obtain ⟨u, rfl⟩ := k.surj y ⟨(by rw [← k.zero]; exact k.mono.monotone bot_le : (0:ℝ) ≤ κ t).trans hy.1, h2⟩
    rw [k.run] at e
    obtain ⟨e1, e2⟩ := h s (k.mono.le_iff_le.1 hx.2) u (k.mono.le_iff_le.1 hy.1) (wp_inj e)
    exact ⟨by rw [e1], by rw [e2]⟩
  · rw [h1] at e; exact absurd e (wp_ne _)

/-- **A separating time of the radial path is a cut of the lift.** -/
theorem Kap.cut (k : Kap r κ) (hw : Whole r) (h : Rcut r t) : Cut (liftC r).run (κ t) :=
  k.cut_of hA h.1 (fun s hs u hu e => h.2 s hs u hu (tip_of hA (j := 0) (by simpa using e))) hw

/-- The lift ends at the target. -/
theorem lift_end (hw : Whole r) : (liftC r).run 1 = pt 0 := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (liftF_cont hw hA)
  exact hφ.finish.trans liftF_one

/-- The start of the lift is not visited again. -/
theorem Kap.leave (k : Kap r κ) (hw : Whole r) (hc : ∀ ε > 0, ∃ t < ε, Rcut r t) : (liftC r).times (liftC r).start = {0} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨le_rfl, zero_le_one⟩, rfl⟩)
  rintro x ⟨hx, e⟩
  have e' : (liftC r).run 0 = (liftC r).run x := e.symm
  by_contra hn
  have hx0 : 0 < x := hx.1.lt_of_ne fun h => hn h.symm
  obtain ⟨t, h1, h2⟩ : ∃ t, κ t ≤ x ∧ Rcut r t := by
    rcases hx.2.lt_or_eq with h | h
    · obtain ⟨u, rfl⟩ := k.surj x ⟨hx.1, h⟩
      have hu : 0 < u := by rw [← k.zero] at hx0; exact k.mono.lt_iff_lt.1 hx0
      obtain ⟨t, h3, h4⟩ := hc u hu
      exact ⟨t, k.mono.monotone h3.le, h4⟩
    · obtain ⟨t, -, h4⟩ := hc 1 one_pos
      exact ⟨t, by rw [h]; exact (k.lt t).le, h4⟩
  have h3 := k.cut hA hw h2
  exact h3.1.1.ne (h3.2 0 ⟨le_rfl, h3.1.1.le⟩ x ⟨h1, hx.2⟩ e').1

omit hA in
theorem rs_rs {T t s : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) (hs : s ∈ Icc (0:ℝ) 1) : rs T (rs t s) = rs (T + t) s := by
  have h1 := rs_mem ht hs
  have e1 := rs_sub hT h1.2
  have e2 := rs_sub ht hs.2
  have e3 := rs_sub (add_nonneg hT ht) hs.2
  have h2 := rs_den ht hs.2
  have h3 := rs_den (add_nonneg hT ht) hs.2
  have : 1 - rs T (rs t s) = 1 - rs (T + t) s := by
    rw [e1, e2, e3]
    have h4 : 1 + t * (1 - s) + T * (1 - s) ≠ 0 := by have := h3.ne'; intro h; apply this; linarith
    have h5 : 1 + (T + t) * (1 - s) ≠ 0 := h3.ne'
    have h6 : 1 + t * (1 - s) ≠ 0 := h2.ne'
    rw [show 1 + T * ((1 - s) / (1 + t * (1 - s))) = (1 + t * (1 - s) + T * (1 - s)) / (1 + t * (1 - s)) by
      rw [eq_div_iff h6, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h6]]
    rw [div_div_div_cancel_right₀ h6]
    congr 1; ring
  linarith

/-- **The parts of the two lifts after a cut.** -/
theorem Kap.shift (hA' : AllGen r'.W) (hL : Later r r' T) (k : Kap r κ) (k' : Kap r' κ') (hw' : Whole r') (t : ℝ≥0) :
    (liftC r).part (κ (T + t)) 1 = ((liftC r').part (κ' t) 1).map (Ph r.W T) := by
  rw [k.part, k'.part]
  have h1 : ContinuousOn (fun s => liftF r' (rs t s)) (Icc 0 1) := (liftF_cont hw' hA').comp (rs_cont t.coe_nonneg) fun s hs => rs_mem t.coe_nonneg hs
  have h2 : ContinuousOn (fun s => Ph r.W T (liftF r' (rs t s))) (Icc 0 1) := (Ph_cont hA).comp h1 fun s _ => liftF_mem hA' _
  rw [N62_7Fin.map_ofFun h1 h2]
  refine N62_7Fin.ofFun_congr h2 fun s hs => ?_
  rw [later_liftF hA hA' hL (rs_mem t.coe_nonneg hs), rs_rs T.coe_nonneg t.coe_nonneg hs]; push_cast; rfl

/-- A cut of the first lift is a cut of the second one. -/
theorem Kap.cut_later (hA' : AllGen r'.W) (hL : Later r r' T) (k' : Kap r' κ') (hw' : Whole r') (ht : 0 < t) (h : Rcut r (T + t)) :
    Cut (liftC r').run (κ' t) :=
  k'.cut_of hA' ht (fun s hs u hu e => by
    have e1 : lc r (T + s) = lc r (T + u) := by rw [later hA hA' hL, later hA hA' hL, e]
    obtain ⟨e2, e3⟩ := h.2 (T + s) (add_le_add_right hs T) (T + u) (add_le_add_right hu T) (tip_of hA (j := 0) (by simpa using e1))
    exact ⟨add_left_cancel e2, add_left_cancel e3⟩) hw'

/-- **The later path misses the past path.** -/
theorem Kap.free (hA' : AllGen r'.W) (hL : Later r r' T) (k' : Kap r' κ') (hw' : Whole r') (ht : 0 < t) (h : Rcut r (T + t)) {w : Sph}
    (hx : w ∈ ((liftC r').part (κ' t) 1).trace) (hx0 : w ≠ pt 0) : ph r.W T (N59_2Fin.wc w) ∉ Str r.W T := by
  have h0 : 0 ≤ κ' t := by rw [← k'.zero]; exact k'.mono.monotone bot_le
  rw [N15_1.trace_part _ h0 (k'.lt t).le le_rfl] at hx
  obtain ⟨x, hx, rfl⟩ := hx
  have hx1 : x < 1 := hx.2.lt_of_ne fun e => hx0 (by rw [e]; exact lift_end hA' hw')
  obtain ⟨u, rfl⟩ := k'.surj x ⟨h0.trans hx.1, hx1⟩
  rw [k'.run, wc_wp, ← later hA hA' hL]
  rintro ⟨s, hs, j, e⟩
  have e1 : r.tip s = r.tip (T + u) := (tip_of hA (j := j) e).symm
  have h1 := (h.2 s (hs.trans (self_le_add_right T t)) (T + u) (add_le_add_right (k'.mono.le_iff_le.1 hx.1) T) e1).1
  rw [h1] at hs
  exact absurd hs (not_le.2 (lt_add_of_pos_right T ht))

end

end IGBlueprint.Lib.N57_2Fin
