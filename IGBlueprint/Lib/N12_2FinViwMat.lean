import IGBlueprint.Lib.N12_2FinLocDefs
import IGBlueprint.Lib.N46_2FinRcA
import IGBlueprint.Lib.N6_1Curve
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N10_10FinView

/-!
# Node 12.2: curves which match off a band

* `first_iso`: first visits correspond under the matching; `point_mat`: the point of the first visit of a set off the band is the same.
* `through_mat`: the part up to the exit from a set off the band is the same.
* `part_mat`: parts between corresponding times match, in either order of the times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N6_5Fin (Par par_part share Share)
open IGBlueprint.Lib.N12_1Fin (Mat)

local notation "I" => unitInterval

/-- The first visit as a point of the interval. -/
def fst' (c : Curve) (Z : Set Sph) : I := ⟨c.firstTime Z, N15_4Fin.ft_mem Z c⟩

theorem fst_run (c : Curve) (Z : Set Sph) : c.run (c.firstTime Z) = c.rep (fst' c Z) := N1_2.run_eq_rep c (fst' c Z)

theorem fst_hit {c : Curve} {Z : Set Sph} (hZ : IsClosed Z) : c.rep (fst' c Z) ∈ Z ∨ fst' c Z = 1 := by
  by_cases h : ∃ t : I, c.rep t ∈ Z
  · exact Or.inl (N15_4Fin.rep_ft hZ h)
  · push Not at h
    exact Or.inr (Subtype.ext (N2_9.firstTime_eq_one h))

theorem fst_before {c : Curve} {Z : Set Sph} {t : I} (h : t < fst' c Z) : c.rep t ∉ Z := fun h1 =>
  absurd (N15_4Fin.ft_le h1) (not_le.2 h)

/-- First visits correspond. -/
theorem first_iso {c d : Curve} {Z : Set Sph} (hZ : IsClosed Z) (e : I ≃o I) (h : ∀ t, c.rep t ∈ Z ↔ d.rep (e t) ∈ Z) :
    fst' d Z = e (fst' c Z) := by
  refine Subtype.ext (N6_1.firstTime_eq_of (fun w hw hwZ => ?_) ?_)
  · have h1 : e.symm w < fst' c Z := by rwa [← e.lt_iff_lt, e.apply_symm_apply]
    exact fst_before h1 ((h _).2 (by rwa [e.apply_symm_apply]))
  · rcases fst_hit (c := c) hZ with h1 | h1
    · exact Or.inl ((h _).1 h1)
    · right; rw [h1]; exact e.map_top

/-- The matching `e` is exact off the band. -/
def MatE (H : ℝ) (c d : Curve) (e : I ≃o I) : Prop :=
  ∀ t, c.rep t = d.rep (e t) ∨ (c.rep t ∈ band 0 |H| ∧ d.rep (e t) ∈ band 0 |H|)

variable {H : ℝ} {c d : Curve} {e : I ≃o I}

theorem MatE.iff_off (h : MatE H c d e) {Z : Set Sph} (hZ : Disjoint Z (band 0 |H|)) (t : I) : c.rep t ∈ Z ↔ d.rep (e t) ∈ Z := by
  rcases h t with h1 | ⟨h1, h2⟩
  · rw [h1]
  · exact iff_of_false (fun h3 => disjoint_left.1 hZ h3 h1) fun h3 => disjoint_left.1 hZ h3 h2

theorem MatE.iff_on (h : MatE H c d e) {Z : Set Sph} (hZ : band 0 |H| ⊆ Z) (t : I) : c.rep t ∈ Z ↔ d.rep (e t) ∈ Z := by
  rcases h t with h1 | ⟨h1, h2⟩
  · rw [h1]
  · exact iff_of_true (hZ h1) (hZ h2)

theorem MatE.eq_off (h : MatE H c d e) {t : I} (ht : c.rep t ∉ band 0 |H|) : c.rep t = d.rep (e t) :=
  (h t).resolve_right fun h1 => ht h1.1

/-- The point of the first visit of a set off the band. -/
theorem point_mat (h : MatE H c d e) {Z : Set Sph} (hc : IsClosed Z) (hZ : Disjoint Z (band 0 |H|)) (h1 : c.finish ∉ band 0 |H|) :
    c.run (c.firstTime Z) = d.run (d.firstTime Z) := by
  rw [fst_run, fst_run, first_iso hc e (h.iff_off hZ)]
  refine h.eq_off ?_
  rcases fst_hit (c := c) hc with h2 | h2
  · exact disjoint_left.1 hZ h2
  · rw [h2]
    have h3 : c.finish = c.rep 1 := N1_2.run_eq_rep c 1
    rwa [h3] at h1

/-- Parts on which the matching is exact. -/
theorem part_same (hc : c.Simple) (hd : d.Simple) (e : I ≃o I) {T : I} (hT : 0 < T) (h : ∀ t ≤ T, c.rep t = d.rep (e t)) :
    c.part 0 T = d.part 0 (e T) := by
  let θ : ℝ → ℝ := fun u => e (projIcc 0 1 zero_le_one u)
  have hθ : ∀ t : I, θ t = e t := fun t => by show ((e _ : I) : ℝ) = _; rw [projIcc_val]
  have e0 : e 0 = 0 := e.map_bot
  have hS : Share c d 0 T 0 (e T) θ := by
    have lift : ∀ u ∈ Icc (0 : ℝ) T, ∃ t : I, (t : ℝ) = u ∧ t ≤ T := fun u hu => ⟨⟨u, hu.1, hu.2.trans T.2.2⟩, rfl, hu.2⟩
    refine ⟨?_, hθ T, fun u hu v hv huv => ?_, fun u hu => ?_, fun u hu => ?_, fun v hv => ?_⟩
    · have := hθ 0; rw [e0] at this; exact this
    · obtain ⟨t, rfl, -⟩ := lift u hu
      obtain ⟨s, rfl, -⟩ := lift v hv
      rw [hθ, hθ]; exact e.strictMono huv
    · obtain ⟨t, rfl, ht⟩ := lift u hu
      rw [hθ]; exact ⟨(e t).2.1, e.monotone ht⟩
    · obtain ⟨t, rfl, ht⟩ := lift u hu
      rw [hθ, N1_2.run_eq_rep, N1_2.run_eq_rep]; exact (h t ht).symm
    · let w : I := ⟨v, hv.1, hv.2.trans (e T).2.2⟩
      have h1 : e.symm w ≤ T := by rw [← e.le_iff_le, e.apply_symm_apply]; exact hv.2
      exact ⟨e.symm w, ⟨(e.symm w).2.1, h1⟩, by rw [hθ, e.apply_symm_apply]⟩
  have h2 := hS.part hc hd le_rfl T.2.2 le_rfl (e T).2.2 (u := 0) (v := T) ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT
  rwa [hS.left, hS.right] at h2

/-- **The parts before the exit from a set off the band agree.** -/
theorem through_mat (hc : c.Simple) (hd : d.Simple) (h : MatE H c d e) {K : Set Sph} (hK : IsClosed K) (hb : band 0 |H| ⊆ K)
    (h0 : c.start ∉ K) : c.through K = d.through K := by
  set T := fst' c K with hTdef
  have h0' : c.rep 0 ∉ K := by rwa [show c.start = c.rep 0 from N1_2.run_eq_rep c 0] at h0
  have hT : 0 < T := by
    refine lt_of_le_of_ne T.2.1 fun h1 => ?_
    rcases fst_hit (c := c) hK with h2 | h2
    · exact h0' (by rwa [← hTdef, ← h1] at h2)
    · exact zero_ne_one (h1.trans h2)
  have hcl : IsClosed {t : I | c.rep t = d.rep (e t)} := isClosed_eq c.rep.continuous (d.rep.continuous.comp e.continuous)
  have hsub : Iio T ⊆ {t : I | c.rep t = d.rep (e t)} := fun t ht => h.eq_off fun h1 => fst_before ht (hb h1)
  have h2 : Iic T ⊆ {t : I | c.rep t = d.rep (e t)} := by
    rw [← closure_Iio' (a := T) ⟨0, hT⟩]; exact closure_minimal hsub hcl
  have h3 : d.firstTime K = e T := congrArg Subtype.val (first_iso hK e (h.iff_on hb))
  show c.part 0 T = d.part 0 (d.firstTime K)
  rw [h3]
  exact part_same hc hd e hT fun t ht => h2 ht

/-- Reversal of a part. -/
theorem rev_part (c : Curve) (s t : ℝ) : (c.part s t).rev = c.part t s := by
  rw [N4_5B.part_eq, N4_5B.part_eq, N17_2Rev.rev_ofRaw]
  congr 1
  refine ContinuousMap.ext fun u => ?_
  show c.run (s + (t - s) * (unitInterval.symm u : ℝ)) = c.run (t + (s - t) * u)
  rw [unitInterval.coe_symm_eq]
  congr 1; ring

theorem part_simple (hc : c.Simple) {s t : I} (hst : s ≠ t) : (c.part s t).Simple := by
  rcases lt_or_gt_of_ne hst with h | h
  · exact N4_5B.simple_part hc s.2.1 h t.2.2
  · rw [← rev_part]; exact N14_1.simple_rev (N4_5B.simple_part hc t.2.1 h s.2.2)

theorem part_mat_lt (hc : c.Simple) (hd : d.Simple) (h : MatE H c d e) {s t : I} (hst : s < t) :
    Mat H (c.part s t) (d.part (e s) (e t)) := by
  have hst' : e s < e t := e.strictMono hst
  obtain ⟨φ, hφ⟩ := par_part hc s.2.1 hst t.2.2
  obtain ⟨ψ, hψ⟩ := par_part hd (e s).2.1 hst' (e t).2.2
  obtain ⟨a, ha⟩ := N12_1Fin.iso_of hφ.mem hφ.mono hφ.surj
  obtain ⟨b, hb⟩ := N12_1Fin.iso_of hψ.mem hψ.mono hψ.surj
  have p1 : (0 : ℝ) < t - s := sub_pos.2 hst
  have p2 : (0 : ℝ) < e t - e s := sub_pos.2 hst'
  have hm : ∀ u : I, (s : ℝ) + (t - s) * u ∈ Icc (s : ℝ) t := fun u => by
    have h1 := mul_nonneg p1.le u.2.1
    have h2 := mul_le_mul_of_nonneg_left u.2.2 p1.le
    exact ⟨by linarith, by linarith⟩
  let q : I → I := fun u => ⟨(s : ℝ) + ((t : ℝ) - s) * u, s.2.1.trans (hm u).1, (hm u).2.trans t.2.2⟩
  have q1 : ∀ u, s ≤ q u := fun u => (hm u).1
  have q2 : ∀ u, q u ≤ t := fun u => (hm u).2
  let f : I → I := fun u => ⟨((e (q u) : ℝ) - e s) / ((e t : ℝ) - e s), div_nonneg (sub_nonneg.2 (e.monotone (q1 u))) p2.le,
    (div_le_one p2).2 (sub_le_sub_right (show (e (q u) : ℝ) ≤ e t from e.monotone (q2 u)) _)⟩
  have f1 : StrictMono f := fun u v huv => by
    have h1 : q u < q v := by
      show (s : ℝ) + (t - s) * u < s + (t - s) * v
      have : (t - s : ℝ) * u < (t - s) * v := mul_lt_mul_of_pos_left huv p1
      linarith
    have h2 : (e (q u) : ℝ) < e (q v) := e.strictMono h1
    exact div_lt_div_of_pos_right (sub_lt_sub_right h2 _) p2
  have fe : ∀ u, (e s : ℝ) + (e t - e s) * f u = e (q u) := fun u => by
    show (e s : ℝ) + (e t - e s) * ((e (q u) - e s) / (e t - e s)) = _
    rw [mul_div_cancel₀ _ p2.ne', add_sub_cancel]
  have f2 : Function.Surjective f := fun v => by
    have h1 := mul_nonneg p2.le v.2.1
    have h2 := mul_le_mul_of_nonneg_left v.2.2 p2.le
    let w : I := ⟨(e s : ℝ) + ((e t : ℝ) - e s) * v, by linarith [(e s).2.1], by linarith [(e t).2.2]⟩
    have w1 : s ≤ e.symm w := by rw [← e.le_iff_le, e.apply_symm_apply]; show (e s : ℝ) ≤ e s + _; linarith
    have w2 : e.symm w ≤ t := by rw [← e.le_iff_le, e.apply_symm_apply]; show (e s : ℝ) + _ ≤ e t; linarith
    have w1' : (s : ℝ) ≤ e.symm w := w1
    have w2' : (e.symm w : ℝ) ≤ t := w2
    let u : I := ⟨((e.symm w : ℝ) - s) / ((t : ℝ) - s), div_nonneg (sub_nonneg.2 w1') p1.le, (div_le_one p1).2 (sub_le_sub_right w2' _)⟩
    have hq : q u = e.symm w := Subtype.ext (by
      show (s : ℝ) + (t - s) * ((e.symm w - s) / (t - s)) = _
      rw [mul_div_cancel₀ _ p1.ne', add_sub_cancel])
    refine ⟨u, Subtype.ext ?_⟩
    have h3 := fe u
    rw [hq, e.apply_symm_apply] at h3
    have h4 : (e s : ℝ) + (e t - e s) * f u = e s + (e t - e s) * v := h3
    exact mul_left_cancel₀ p2.ne' (add_left_cancel h4)
  let g : I ≃o I := f1.orderIsoOfSurjective f f2
  refine ⟨(a.symm.trans g).trans b, fun u => ?_⟩
  have e1 : (c.part s t).rep u = c.rep (q (a.symm u)) := by
    have h1 := hφ.run (a.symm u) (a.symm u).2
    rw [← ha, a.apply_symm_apply, N1_2.run_eq_rep] at h1
    exact h1.trans (N1_2.run_eq_rep c (q (a.symm u)))
  have e2 : (d.part (e s) (e t)).rep (((a.symm.trans g).trans b) u) = d.rep (e (q (a.symm u))) := by
    show (d.part (e s) (e t)).rep (b (f (a.symm u))) = _
    have h1 := hψ.run (f (a.symm u)) (f (a.symm u)).2
    simp only [fe] at h1
    rwa [← hb, N1_2.run_eq_rep, N1_2.run_eq_rep] at h1
  rw [e1, e2]
  exact h _

/-- **Parts between corresponding times match.** -/
theorem part_mat (hc : c.Simple) (hd : d.Simple) (h : MatE H c d e) {s t : I} (hst : s ≠ t) :
    Mat H (c.part s t) (d.part (e s) (e t)) := by
  rcases lt_or_gt_of_ne hst with h1 | h1
  · exact part_mat_lt hc hd h h1
  · rw [← rev_part c, ← rev_part d]
    exact (part_mat_lt hc hd h h1).rev (N4_5B.simple_part hc t.2.1 h1 s.2.2)
      (N4_5B.simple_part hd (e t).2.1 (e.strictMono h1) (e s).2.2)

end IGBlueprint.Lib.N12_2Fin
