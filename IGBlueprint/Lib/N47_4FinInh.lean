import IGBlueprint.Lib.N47_4FinTcl
import IGBlueprint.Lib.N47_4FinMen
import IGBlueprint.Lib.N49_5FinPrI

/-!
# Node 47.4, the last cell: the inherited data

`inh_mk`: data with the walls and the inherited values are inherited. `exists_data`: the data of the last cell of the limit, from the data of the last cell of
one late candidate. `same_val`: the values agree along the change of the chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_5Fin (value_bd fill_of_bd cum_wall chordal_wall ray_ne)

variable {K : ℝ} {w : Word} {u : ℂ}

/-- **Data with walls and inherited values are inherited.** -/
theorem inh_mk (hK : 0 < K) {d : RoundCell} (hv : d.b.valid) (h1 : frontier (d.genuine u) ⊆ (d.b.changes : Set ℝ))
    (h2 : ∀ x ∈ d.genuine u, ∀ y, d.chart u (realPt x) = realPt y → (y ∈ (w.outerSteps K).changes → x ∈ d.b.changes) ∧
      (x ∉ d.b.changes → d.b.value x = (w.outerSteps K).value y))
    (h3 : ∀ s : Side, ∀ x ∈ s.ray, x ∉ d.b.changes → x ∉ d.genuine u → d.b.value x = -s.sign * lam K)
    (h4 : ∀ s : Side, ∀ x ∈ s.ray, x ∉ d.b.changes → -(lam K * (crit K + 3)) < s.sign * d.b.value x ∧ s.sign * d.b.value x ≤ -lam K) :
    d.inherits K w u := by
  obtain ⟨k1, k2⟩ := fill_of_bd hK hv h4
  refine ⟨hv, k1, k2, h1, h2, fun s x hx hn hj => ⟨h3 s x hx hn hj, cum_wall hK hv hx hn (h3 s x hx hn hj)⟩, fun hj => ?_⟩
  refine chordal_wall hK hv fun s x hx hn => h3 s x hx hn ?_
  have hj' : d.genuine u = ∅ := hj
  rw [hj']; exact notMem_empty x

/-- An injective continuous function on an open set of the line is open. -/
theorem open_image {g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hc : ContinuousOn g U) (hi : InjOn g U) : IsOpen (g '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hU x hx
  have hI : Icc (x - δ / 2) (x + δ / 2) ⊆ U := fun y hy => hsub (by
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hc' := hc.mono hI
  have hle : x - δ / 2 ≤ x + δ / 2 := by linarith
  have m1 : x - δ / 2 ∈ Icc (x - δ / 2) (x + δ / 2) := left_mem_Icc.2 hle
  have m2 : x + δ / 2 ∈ Icc (x - δ / 2) (x + δ / 2) := right_mem_Icc.2 hle
  have m0 : x ∈ Icc (x - δ / 2) (x + δ / 2) := ⟨by linarith, by linarith⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hle hc' (hi.mono hI) with h | h
  · refine mem_of_superset (Icc_mem_nhds (h m1 m0 (by linarith)) (h m0 m2 (by linarith))) ?_
    exact (intermediate_value_Icc hle hc').trans (image_mono hI)
  · refine mem_of_superset (Icc_mem_nhds (h m0 m2 (by linarith)) (h m1 m0 (by linarith))) ?_
    exact (intermediate_value_Icc' hle hc').trans (image_mono hI)

/-- One late cell: the chart of `R` is the chart of `R'` after the change `φ`, off the half-disc of radius `ρ`; no point of the boundary of the half-plane is
within the half-disc. -/
structure Tail (R R' : RoundCell) (u : ℂ) (φ : ℂ → ℂ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  tr : Trans φ ρ
  inj : InjOn (R.chart u) (closure half)
  fac : ∀ z ∈ Ann ρ, R.chart u (pt z) = R'.chart u (pt (φ z))
  sgn : ∀ s : Side, ∀ x ∈ s.ray, ρ < |x| → (φ x).re ∈ s.ray

/-- The points off the half-disc. -/
def Out (ρ : ℝ) : Set ℝ := {x | ρ < |x|}

theorem out_open (ρ : ℝ) : IsOpen (Out ρ) := isOpen_lt continuous_const continuous_abs

namespace Tail

variable {R R' : RoundCell} {φ : ℂ → ℂ} {ρ : ℝ} (h : Tail R R' u φ ρ)
include h

omit h in
theorem ann {x : ℝ} (hx : x ∈ Out ρ) : (x : ℂ) ∈ Ann ρ :=
  ⟨clH.2 (by simp), by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx⟩

theorem re {x : ℝ} (hx : x ∈ Out ρ) : φ x = (((φ x).re : ℝ) : ℂ) := Complex.ext rfl (h.tr.real x hx)

theorem chart {x : ℝ} (hx : x ∈ Out ρ) : R.chart u (realPt x) = R'.chart u (realPt (φ x).re) := by
  have h1 := h.fac x (ann hx)
  rwa [h.re hx] at h1

theorem cont : ContinuousOn (fun x : ℝ => (φ x).re) (Out ρ) :=
  Complex.continuous_re.comp_continuousOn (h.tr.cont.comp Complex.continuous_ofReal.continuousOn fun _ hx => ann hx)

theorem injr : InjOn (fun x : ℝ => (φ x).re) (Out ρ) := fun x hx y hy e => by
  have e' : (φ x).re = (φ y).re := e
  have h1 : R.chart u (realPt x) = R.chart u (realPt y) := by rw [h.chart hx, h.chart hy, e']
  have h2 := h.inj (N47_2Fin.real_cl x) (N47_2Fin.real_cl y) h1
  exact Complex.ofReal_injective (OnePoint.coe_injective h2)

theorem gen {x : ℝ} (hx : x ∈ Out ρ) : x ∈ R.genuine u ↔ (φ x).re ∈ R'.genuine u := by
  constructor
  · intro h1
    have hU : IsOpen (R.genuine u ∩ Out ρ) := isOpen_interior.inter (out_open ρ)
    have h2 := open_image hU (h.cont.mono inter_subset_right) (h.injr.mono inter_subset_right)
    refine mem_interior.2 ⟨_, ?_, h2, ⟨x, ⟨h1, hx⟩, rfl⟩⟩
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    have h3 : R.chart u (realPt y) ∈ frontier half := interior_subset (s := {x : ℝ | R.chart u (realPt x) ∈ frontier half}) hy
    rw [h.chart hy'] at h3
    exact h3
  · intro h1
    have h2 := h.cont.isOpen_inter_preimage (out_open ρ) (isOpen_interior (s := {x : ℝ | R'.chart u (realPt x) ∈ frontier half}))
    refine mem_interior.2 ⟨_, ?_, h2, ⟨hx, h1⟩⟩
    rintro y ⟨hy, hy'⟩
    show R.chart u (realPt y) ∈ frontier half
    rw [h.chart hy]
    exact interior_subset (s := {x : ℝ | R'.chart u (realPt x) ∈ frontier half}) hy'

theorem front {x : ℝ} (hx : x ∈ Out ρ) (h1 : x ∈ frontier (R.genuine u)) : (φ x).re ∈ frontier (R'.genuine u) := by
  have hO : ∀ R : RoundCell, IsOpen (R.genuine u) := fun R => isOpen_interior
  rw [frontier, (hO _).interior_eq] at h1 ⊢
  refine ⟨?_, fun h2 => h1.2 ((h.gen hx).2 h2)⟩
  have h3 : x ∈ closure (R.genuine u ∩ Out ρ) := (out_open ρ).closure_inter ⟨h1.1, hx⟩
  have h4 : ContinuousWithinAt (fun x : ℝ => (φ x).re) (R.genuine u ∩ Out ρ) x := (h.cont x hx).mono inter_subset_right
  have h5 : (fun x : ℝ => (φ x).re) '' (R.genuine u ∩ Out ρ) ⊆ R'.genuine u := by
    rintro _ ⟨y, hy, rfl⟩; exact (h.gen hy.2).1 hy.1
  exact closure_mono h5 (h4.mem_closure_image h3)

/-- **The values agree along the change of the chart.** -/
theorem same_val (hi : R.inherits K w u) (hi' : R'.inherits K w u) {x : ℝ} (hx : x ∈ Out ρ) (h1 : x ∉ R.b.changes) (h2 : (φ x).re ∉ R'.b.changes)
    (hp : R.chart u (realPt x) ≠ pole) : R'.b.value (φ x).re = R.b.value x := by
  have h0 : x ≠ 0 := fun e => by
    have := lt_trans h.pos hx
    rw [e, abs_zero] at this; exact lt_irrefl _ this
  by_cases hj : x ∈ R.genuine u
  · have h3 : R.chart u (realPt x) ∈ frontier half := interior_subset (s := {x : ℝ | R.chart u (realPt x) ∈ frontier half}) hj
    obtain ⟨y, hy⟩ : ∃ y : ℝ, R.chart u (realPt x) = realPt y := by
      rcases N17_2Far.frontier_half_cases h3 with e | ⟨t, e⟩
      · exact absurd e hp
      · exact ⟨t, e⟩
    rw [(hi.2.2.2.2.1 x hj y hy).2 h1, (hi'.2.2.2.2.1 _ ((h.gen hx).1 hj) y ((h.chart hx).symm.trans hy)).2 h2]
  · obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.ray := N9_3Fin.sign_pos_or h0
    rw [(hi.2.2.2.2.2.1 s x hs h1 hj).1, (hi'.2.2.2.2.2.1 s _ (h.sgn s x hs hx) h2 fun hh => hj ((h.gen hx).2 hh)).1]

/-- **The data of the limiting cell.** -/
theorem exists_data (hK4 : 4 < K) (hi' : R'.inherits K w u) (hin : ∀ x : ℝ, |x| ≤ 2 * ρ → R.chart u (realPt x) ∉ frontier half) :
    ∃ b : Steps, (⟨R.f, R.turn, b⟩ : RoundCell).inherits K w u := by
  classical
  have hK : 0 < K := by linarith
  have hfin : {x : ℝ | x ∈ Out ρ ∧ (φ x).re ∈ R'.b.changes}.Finite := by
    refine Set.Finite.of_finite_image (f := fun x : ℝ => (φ x).re) (R'.b.changes.finite_toSet.subset ?_) (h.injr.mono fun x hx => hx.1)
    rintro _ ⟨x, hx, rfl⟩; exact hx.2
  let b : Steps := ⟨fun x => if ρ < |x| then R'.b.value (φ x).re else if 0 < x then -lam K else lam K,
    insert 0 (insert ρ (insert (-ρ) hfin.toFinset))⟩
  have hoff : ∀ {x : ℝ}, x ∉ b.changes → x ≠ 0 ∧ |x| ≠ ρ ∧ (ρ < |x| → (φ x).re ∉ R'.b.changes) := fun {x} hx => by
    simp only [b, Finset.mem_insert, Finite.mem_toFinset, mem_ofPred_eq, not_or, not_and] at hx
    refine ⟨hx.1, fun e => ?_, hx.2.2.2⟩
    rcases abs_choice x with h1 | h1
    · exact hx.2.1 (h1.symm.trans e)
    · exact hx.2.2.1 (by linarith)
  have b1 : ∀ {x : ℝ}, ρ < |x| → b.value x = R'.b.value (φ x).re := fun hx => ite_eq_left hx
  have b2 : ∀ {s : Side} {x : ℝ}, x ∈ s.ray → |x| < ρ → b.value x = -s.sign * lam K := fun {s x} hs hx => by
    show (if ρ < |x| then _ else _) = _
    rw [ite_eq_right (not_lt.2 hx.le)]
    have hs' : 0 < s.sign * x := hs
    cases s
    · have : x < 0 := by have h1 : 0 < (-1 : ℝ) * x := hs'; linarith
      rw [ite_eq_right (not_lt.2 this.le)]
      show lam K = -(-1 : ℝ) * lam K; ring
    · have : 0 < x := by have h1 : 0 < (1 : ℝ) * x := hs'; linarith
      rw [ite_eq_left this]
      show -lam K = -(1 : ℝ) * lam K; ring
  have hv : b.valid := fun x hx => by
    obtain ⟨h0, h1, h2⟩ := hoff (fun hh => hx (Finset.mem_coe.2 hh))
    rcases lt_or_gt_of_ne h1 with h3 | h3
    · obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.ray := N9_3Fin.sign_pos_or h0
      have ho : IsOpen {y : ℝ | y ∈ s.ray ∧ |y| < ρ} := (isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter
        (isOpen_lt continuous_abs continuous_const)
      filter_upwards [ho.mem_nhds ⟨hs, h3⟩] with y hy
      rw [b2 hy.1 hy.2, b2 hs h3]
    · have h4 := hi'.1 (φ x).re fun hh => h2 h3 (Finset.mem_coe.1 hh)
      have h5 : ContinuousAt (fun x : ℝ => (φ x).re) x := h.cont.continuousAt ((out_open ρ).mem_nhds h3)
      filter_upwards [h5.eventually h4, (out_open ρ).mem_nhds h3] with y hy hy'
      rw [b1 hy', b1 h3]; exact hy
  let R₀ : RoundCell := ⟨R.f, R.turn, b⟩
  have h₀ : Tail R₀ R' u φ ρ := ⟨h.pos, h.tr, h.inj, h.fac, h.sgn⟩
  have hgn : ∀ {x : ℝ}, x ∈ closure (R₀.genuine u) → 2 * ρ ≤ |x| := fun {x} hx => by
    by_contra hh
    push Not at hh
    obtain ⟨y, hy1, hy2⟩ := _root_.mem_closure_iff.1 hx {y | |y| < 2 * ρ} (isOpen_lt continuous_abs continuous_const) hh
    have hy1' : |y| < 2 * ρ := hy1
    exact hin y hy1'.le (interior_subset (s := {x : ℝ | R.chart u (realPt x) ∈ frontier half}) hy2)
  have hgo : ∀ {x : ℝ}, x ∈ closure (R₀.genuine u) → ρ < |x| := fun hx => by linarith [hgn hx, h.pos]
  refine ⟨b, inh_mk hK (d := R₀) hv (fun x hx => ?_) (fun x hx y hy => ?_) (fun s x hs hn hj => ?_) (fun s x hs hn => ?_)⟩
  · have h1 := hgo (frontier_subset_closure hx)
    have h2 := hi'.2.2.2.1 (h₀.front h1 hx)
    simp only [R₀, b, Finset.coe_insert, mem_insert_iff, Finite.coe_toFinset, mem_ofPred_eq]
    exact Or.inr (Or.inr (Or.inr ⟨h1, Finset.mem_coe.1 h2⟩))
  · have h1 := hgo (subset_closure hx)
    obtain ⟨a1, a2⟩ := hi'.2.2.2.2.1 _ ((h₀.gen h1).1 hx) y ((h₀.chart h1).symm.trans hy)
    refine ⟨fun h3 => ?_, fun h3 => ?_⟩
    · simp only [R₀, b, Finset.mem_insert, Finite.mem_toFinset, mem_ofPred_eq]
      exact Or.inr (Or.inr (Or.inr ⟨h1, a1 h3⟩))
    · exact (b1 h1).trans (a2 ((hoff h3).2.2 h1))
  · obtain ⟨-, h1, h2⟩ := hoff hn
    rcases lt_or_gt_of_ne h1 with h3 | h3
    · exact b2 hs h3
    · exact (b1 h3).trans (hi'.2.2.2.2.2.1 s _ (h.sgn s x hs h3) (h2 h3) fun hh => hj ((h₀.gen h3).2 hh)).1
  · have hl : 0 < lam K := N17_1Fin.lam_pos hK
    obtain ⟨-, h1, h2⟩ := hoff hn
    show _ < s.sign * b.value x ∧ s.sign * b.value x ≤ _
    rcases lt_or_gt_of_ne h1 with h3 | h3
    · have hc : 1 < crit K + 3 := by unfold crit; linarith
      have e : s.sign * b.value x = -lam K := by
        rw [b2 hs h3, ← mul_assoc, mul_neg, N47_2FinLaw.sign_sq]; ring
      rw [e]
      exact ⟨by nlinarith, le_rfl⟩
    · rw [b1 h3]
      exact value_bd hK hi'.1 hi'.2.1 hi'.2.2.1 (h.sgn s x hs h3) (h2 h3)

end Tail

end IGBlueprint.Lib.N47_4Fin
