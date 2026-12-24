import IGBlueprint.Lib.N69_3FinDefs
import IGBlueprint.Lib.N69_2FinCht
import IGBlueprint.Lib.N69_4FinCon
import IGBlueprint.Lib.N69_2FinInj
import IGBlueprint.Lib.N49_5FinAsm
import IGBlueprint.Lib.N27_4FinSides
import InteractingSLE.Spec.RealContact.TermOrder

/-!
# Nodes 69.3 and 69.4: the closures of two copies (`SepStep` of 69.3)

`gm S`: the stem in the coordinate `-1/x`, run backwards: a proper curve in the half-plane from a real point to infinity. The cell between the stem and its translate
and all translates of this cell miss this curve; those with a positive number are on its right, the others on its left (`cell_left`, `cell_right`). So the closures of two
translates meet only on the stems between them (`cell_meet`), and there only on the near banks, as the seam is the last common point (`cell_banks`). **`sepStep`**.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N69_2Fin (StemGood Unfold)
open IGBlueprint.Lib.N47_2Fin (run_mem)
open InteractingSLE (seedRayClosure closedLeftSide)
open InteractingSLE.Supp9B (IsProperCurve leftSide rightSide closedRightSide)

local notation "I" => unitInterval

variable {u : ℂ} {a : Arrival} {S : Curve} {l : ℝ} {Ψ : SphereMap}

/-! ### The coordinate -/

theorem ex_wc {x : Sph} (hx : x ≠ pt 0) : exchange x = pt (wc x) := N59_2Fin.exchange_eq hx

theorem shift_ne {x : Sph} (hx : x ≠ pt 0) (m : ℤ) : coverShift m x ≠ pt 0 := fun h => hx (N59_2Fin.shift_inj m (h.trans (N59_2Fin.coverShift_zero m).symm))

theorem wc_shift {x : Sph} (hx : x ≠ pt 0) (m : ℤ) : wc (coverShift m x) = wc x + (fullTurn * m : ℝ) := by
  have h := ex_wc (shift_ne hx m)
  have h2 : exchange (coverShift m x) = pt (wc x + (fullTurn * m : ℝ)) := by
    show exchange (exchange (translate _ (exchange x))) = _
    rw [N3_2.exchange_exchange, ex_wc hx]
    show pt (wc x + _) = _
    congr 2; push_cast; ring
  exact OnePoint.coe_injective (h.symm.trans h2)

theorem wc_lap (t : ℝ) : wc (lapAt t) = ((fullTurn * t : ℝ) : ℂ) :=
  OnePoint.coe_injective ((ex_wc (lap_nz t)).symm.trans (N3_2.exchange_exchange _))

theorem wc_half {x : Sph} (hx : x ∈ half) : wc x ∈ H := by
  obtain ⟨v, hv, rfl⟩ := hx
  have h0 : v ≠ 0 := N59_2Fin.ne_zero_of_H hv
  have h := ex_wc (x := pt v) fun h => h0 (OnePoint.coe_injective h)
  rw [N33_1Fin.exchange_pt h0] at h
  rw [← OnePoint.coe_injective h]; exact N57_2Fin.neg_inv_mem hv

/-! ### The stem as a proper curve -/

/-- The stem in the coordinate `-1/x`, run backwards. -/
def gm (S : Curve) (t : ℝ≥0) : ℂ := wc (S.run (1 / (1 + (t:ℝ))))

theorem tm_mem (t : ℝ≥0) : 1 / (1 + (t:ℝ)) ∈ Ioc (0:ℝ) 1 :=
  ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [t.2, show (0:ℝ) ≤ t from t.2]⟩

section Stem

variable (h : StemGood u a S l)
include h

theorem stem_zero : S.run 0 = pt 0 := h.start
theorem stem_one : S.run 1 = lapAt l := h.finish
theorem stem_ne {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : S.run t ≠ pt 0 := fun e =>
  ht.1.ne' (h.simple ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h.start.symm))
theorem stem_in {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : S.run t ∈ half := h.inner ⟨t, ht, rfl⟩

theorem gm_zero : gm S 0 = ((fullTurn * l : ℝ) : ℂ) := by
  unfold gm; rw [NNReal.coe_zero, add_zero, div_one, stem_one h, wc_lap]

theorem gm_H {t : ℝ≥0} (ht : t ≠ 0) : gm S t ∈ H := by
  refine wc_half (stem_in h ⟨(tm_mem t).1, ?_⟩)
  have : (0:ℝ) < t := lt_of_le_of_ne t.2 fun e => ht (NNReal.coe_eq_zero.1 e.symm)
  rw [div_lt_one (by positivity)]; linarith

theorem gm_proper : IsProperCurve (gm S) := by
  have hc : Continuous fun t : ℝ≥0 => 1 / (1 + (t:ℝ)) := continuous_const.div (by fun_prop) fun t => by positivity
  refine ⟨continuous_iff_continuousAt.2 fun t => ?_, fun t t' e => ?_, fun t => ?_, ?_⟩
  · exact (N59_2Fin.continuousAt_wc (stem_ne h (tm_mem t))).comp (f := fun t : ℝ≥0 => S.run (1 / (1 + (t:ℝ))))
      (((N17_2Window.continuous_run S).comp hc).continuousAt)
  · have h1 := h.simple ⟨(tm_mem t).1.le, (tm_mem t).2⟩ ⟨(tm_mem t').1.le, (tm_mem t').2⟩ (N59_2Fin.wc_inj (stem_ne h (tm_mem t)) (stem_ne h (tm_mem t')) e)
    rw [one_div, one_div, inv_inj, add_right_inj] at h1
    exact NNReal.coe_injective h1
  · by_cases ht : t = 0
    · rw [ht, gm_zero h, Complex.ofReal_im]
    · exact (show 0 < (gm S t).im from gm_H h ht).le
  · have h1 : Tendsto (fun t : ℝ≥0 => 1 / (1 + (t:ℝ))) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => (tm_mem t).1⟩
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 (NNReal.tendsto_coe_atTop.2 tendsto_id))
    have h2 : Tendsto S.run (𝓝[>] 0) (𝓝[≠] (pt 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto S.run (𝓝 0) (𝓝 (S.run 0)) := (N17_2Window.continuous_run S).tendsto 0
        rw [stem_zero h] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with s hs
        exact stem_ne h ⟨hs.1, hs.2.le⟩
    exact (N57_2Fin.wc_far.comp h2).comp h1

/-- A point over the curve is on the stem. -/
theorem of_gm {x : Sph} (hx : x ≠ pt 0) (h1 : wc x ∈ range (gm S)) : x ∈ S.trace := by
  obtain ⟨t, e⟩ := h1
  rw [← N59_2Fin.wc_inj (stem_ne h (tm_mem t)) hx e]
  exact run_mem S ⟨(tm_mem t).1.le, (tm_mem t).2⟩

/-- The curve has only one real point. -/
theorem gm_real {r : ℝ} (h1 : (r : ℂ) ∈ range (gm S)) : r = fullTurn * l := by
  obtain ⟨t, e⟩ := h1
  by_cases ht : t = 0
  · rw [ht, gm_zero h] at e; exact_mod_cast e.symm
  · have := gm_H h ht
    rw [e] at this
    exact absurd (show 0 < (r : ℂ).im from this) (by simp)

theorem stem_out (hu : u ∈ H) {x : Sph} (hx : x ∈ S.trace) : coverOut u x ∈ a.stem.trace := by
  rw [← h.image, N67_1Fin.trace_map' (c := S) (F := coverOut u) ((N49_5Fin.toOut_cont hu).comp_continuousOn h.cont)]
  exact ⟨x, hx, rfl⟩

/-! ### The cell and its translates -/

variable (hU : Unfold u a S l Ψ)
include hU

/-- The translate of the cell with the number `m`, in the coordinate. -/
def cel (Ψ : SphereMap) (m : ℤ) : Set ℂ := (fun q => wc (Ψ q) + (fullTurn * m : ℝ)) '' half

theorem psi_nz {q : Sph} (hq : q ∈ half) : Ψ q ≠ pt 0 := N57_2Fin.half_ne (hU.sub ⟨q, hq, rfl⟩)

theorem cel_cont {q : Sph} (hq : q ∈ closure half) (h0 : Ψ q ≠ pt 0) (m : ℤ) :
    ContinuousWithinAt (fun q => wc (Ψ q) + (fullTurn * m : ℝ)) (closure half) q :=
  (ContinuousAt.comp_continuousWithinAt (g := wc) (N59_2Fin.continuousAt_wc h0) (hU.chart.2 q hq)).add continuousWithinAt_const

theorem cel_closure {q : Sph} (hq : q ∈ closure half) (h0 : Ψ q ≠ pt 0) (m : ℤ) : wc (Ψ q) + (fullTurn * m : ℝ) ∈ closure (cel Ψ m) :=
  ((cel_cont h hU hq h0 m).mono subset_closure).mem_closure_image hq

theorem cel_conn (m : ℤ) : IsPreconnected (cel Ψ m) :=
  N11_1FinSta.half_pre.image _ fun _ hq => (cel_cont h hU (subset_closure hq) (psi_nz h hU hq) m).mono subset_closure

/-- The translates of the cell miss the curve. -/
theorem cel_off (hu : u ∈ H) (m : ℤ) : cel Ψ m ⊆ (seedRayClosure (gm S))ᶜ := by
  rintro _ ⟨q, hq, rfl⟩ (h1 | h1)
  · have h0 := psi_nz h hU hq
    change wc (Ψ q) + (fullTurn * m : ℝ) ∈ _ at h1
    rw [← wc_shift h0 m] at h1
    have h2 := stem_out h hu (of_gm h (shift_ne h0 m) h1)
    rw [N69_2Fin.coverOut_shift] at h2
    have h3 : a.stem.hydroChart q ∈ a.stem.trace := by rw [← hU.cover (subset_closure hq)]; exact h2
    obtain ⟨s, θ, -, e⟩ := N69_2Fin.off_bank h.slit (subset_closure hq) h3
    have h4 := N47_2Fin.realPt_front (N69_2Fin.bk a.seam a.port s θ)
    rw [← e, N1_1.isOpen_half.frontier_eq] at h4
    exact h4.2 hq
  · have h2 : 0 < (wc (Ψ q)).im := wc_half (hU.sub ⟨q, hq, rfl⟩)
    have h3 : (wc (Ψ q) + ((fullTurn * m : ℝ) : ℂ)).im ≤ (gm S 0).im := h1.2
    rw [gm_zero h, Complex.add_im, Complex.ofReal_im, Complex.ofReal_im] at h3
    linarith

/-- A real point on the boundary of a translate. -/
theorem cel_real (m : ℤ) : ((fullTurn * (l + 1/2 + m) : ℝ) : ℂ) ∈ closure (cel Ψ m) := by
  have h1 : lapAt (l + 1/2) ∈ Ψ '' insert pole (realPt '' (Icc (a.port .left) (a.port .right))ᶜ) := by
    rw [hU.free]; exact ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨q, hq, e⟩ := h1
  have hq' : q ∈ closure half := by
    refine frontier_subset_closure ?_
    rcases hq with rfl | ⟨v, -, rfl⟩
    · exact N17_2Far.pole_mem_frontier
    · exact N47_2Fin.realPt_front _
  have h2 := cel_closure h hU hq' (e ▸ lap_nz _) m
  rw [e, wc_lap] at h2
  convert h2 using 1
  push_cast; ring

theorem cel_side (hu : u ∈ H) (m : ℤ) : cel Ψ m ⊆ leftSide (gm S) ∨ cel Ψ m ⊆ rightSide (gm S) := by
  obtain ⟨z, hz⟩ : (cel Ψ m).Nonempty := by
    obtain ⟨q, hq⟩ : half.Nonempty := ⟨pt Complex.I, Complex.I, by show 0 < Complex.I.im; simp, rfl⟩
    exact ⟨_, q, hq, rfl⟩
  have h1 := (cel_conn h hU m).subset_connectedComponentIn hz (cel_off h hU hu m)
  rcases N27_4Fin.cover_sides (gm_proper h) (by rw [gm_zero h, Complex.ofReal_im]) z with h2 | h2 | h2
  · left; unfold leftSide at h2 ⊢; rwa [connectedComponentIn_eq h2]
  · right; unfold rightSide at h2 ⊢; rwa [connectedComponentIn_eq h2]
  · exact absurd h2 (cel_off h hU hu m hz)

theorem gm_im : (gm S 0).im = 0 := by rw [gm_zero h, Complex.ofReal_im]

theorem cell_right (hu : u ∈ H) {m : ℤ} (hm : 0 ≤ m) : closure (cel Ψ m) ⊆ closedRightSide (gm S) := by
  have hp := gm_proper h
  have hF := InteractingSLE.Supp9B.isClosed_seedRayClosure hp
  have hR : IsClosed (closedRightSide (gm S)) := InteractingSLE.RealContact.Term.isClosed_closedRightSide hp (gm_im h hU)
  refine closure_minimal ?_ hR
  rcases cel_side h hU hu m with h1 | h1
  · exfalso
    have h2 := closure_minimal (h1.trans subset_union_left) (InteractingSLE.Theorem15D5.isClosed_closedLeftSide hF) (cel_real h hU m)
    have hm' : (0:ℝ) ≤ m := by exact_mod_cast hm
    have hf : 0 < fullTurn := by unfold fullTurn; positivity
    have h3 := gm_real h (InteractingSLE.RealContact.Term.mem_range_of_mem_closedLeftSide hp (gm_im h hU) (by
      rw [gm_zero h, Complex.ofReal_re]; nlinarith) h2)
    nlinarith
  · exact h1.trans subset_union_left

theorem cell_left (hu : u ∈ H) {m : ℤ} (hm : m < 0) : closure (cel Ψ m) ⊆ closedLeftSide (gm S) := by
  have hp := gm_proper h
  have hF := InteractingSLE.Supp9B.isClosed_seedRayClosure hp
  refine closure_minimal ?_ (InteractingSLE.Theorem15D5.isClosed_closedLeftSide hF)
  rcases cel_side h hU hu m with h1 | h1
  · exact h1.trans subset_union_left
  · exfalso
    have h2 := closure_minimal (h1.trans subset_union_left) (InteractingSLE.RealContact.Term.isClosed_closedRightSide hp (gm_im h hU)) (cel_real h hU m)
    have hm' : (m:ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    have hf : 0 < fullTurn := by unfold fullTurn; positivity
    have h3 := gm_real h (InteractingSLE.RealContact.Term.mem_range_of_mem_closedRightSide hp (gm_im h hU) (by
      rw [gm_zero h, Complex.ofReal_re]; nlinarith) h2)
    nlinarith

/-- **The closures of two translates of the cell meet only on the stems between them.** -/
theorem cell_meet (hu : u ∈ H) {p q : Sph} (hp : p ∈ closure half) (hq : q ∈ closure half) {n : ℤ} (hn : 0 < n) (e : Ψ p = coverShift n (Ψ q)) {m : ℤ}
    (hm : m ∈ Icc 1 n) : coverShift (-m) (Ψ p) ∈ S.trace := by
  by_cases h0 : Ψ p = pt 0
  · rw [h0, N59_2Fin.coverShift_zero, ← stem_zero h]; exact run_mem S ⟨le_rfl, zero_le_one⟩
  have h1 : Ψ q ≠ pt 0 := fun h1 => h0 (by rw [e, h1, N59_2Fin.coverShift_zero])
  have a1 := cell_left h hU hu (show -m < 0 by linarith [hm.1]) (cel_closure h hU hp h0 (-m))
  have a2 := cell_right h hU hu (show 0 ≤ n - m by linarith [hm.2]) (cel_closure h hU hq h1 (n - m))
  have e2 : wc (Ψ q) + ((fullTurn * (n - m : ℤ) : ℝ) : ℂ) = wc (Ψ p) + ((fullTurn * (-m : ℤ) : ℝ) : ℂ) := by
    rw [e, wc_shift h1]; push_cast; ring
  rw [e2] at a2
  refine of_gm h (shift_ne h0 _) ?_
  rw [wc_shift h0]
  refine N27_4Fin.mem_range_of_sides (gm_proper h) (gm_im h hU) a1 a2 ?_
  rw [Complex.add_im, Complex.ofReal_im, add_zero]
  refine N57_2Fin.wc_im h0 ?_
  exact closure_mono hU.sub (hU.chart.2.image_closure ⟨p, hp, rfl⟩)

/-! ### The banks -/

omit h hU in
/-- A point of a final part which precedes the first point of this part is this point. -/
theorem first_of {R : Curve} (hR : R.Simple) {x y : Sph} (hx : x ∈ (R.between y (R.run 1)).trace) (hp : R.precedes x y) : x = y := by
  have h1I : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨-, ⟨t, ht, rfl⟩, h3⟩ := hp
  unfold Curve.between at hx
  rw [N15_1.firstTime_run hR ht, N15_1.firstTime_run hR h1I, N15_1.trace_part R ht.1 ht.2 le_rfl] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  rw [N15_1.firstTime_run hR ht, N15_1.firstTime_run hR ⟨ht.1.trans hr.1, hr.2⟩] at h3
  rw [le_antisymm h3 hr.1]

theorem on_bank (hu : u ∈ H) {p : Sph} (hp : p ∈ closure half) (h1 : coverOut u (Ψ p) ∈ a.stem.trace) : ∃ s, p ∈ realPt '' uIcc a.seam (a.port s) := by
  have h3 : a.stem.hydroChart p ∈ a.stem.trace := by rw [← hU.cover hp]; exact h1
  obtain ⟨s, θ, hθ, e⟩ := N69_2Fin.off_bank h.slit hp h3
  refine ⟨s, _, ?_, e.symm⟩
  unfold N69_2Fin.bk
  rw [← segment_eq_uIcc]
  exact ⟨1 - θ, θ, by linarith [hθ.2], hθ.1, by ring, by simp only [smul_eq_mul]; ring⟩

theorem seam_cl (v : ℝ) : realPt v ∈ closure half := frontier_subset_closure (N47_2Fin.realPt_front v)

/-- A point which the chart takes to the translate of the stem is on the western bank. -/
theorem west_of (hu : u ∈ H) {p : Sph} (hp : p ∈ closure half) (h1 : Ψ p ∈ (S.map (coverShift 1)).trace) : p ∈ realPt '' uIcc a.seam (a.port .left) := by
  have h2 : coverOut u (Ψ p) ∈ a.stem.trace := by
    rw [N59_2Fin.map_shift_trace] at h1
    obtain ⟨x, hx, e⟩ := h1
    rw [← e, N69_2Fin.coverOut_shift]; exact stem_out h hu hx
  obtain ⟨s, h3⟩ := on_bank h hU hu hp h2
  cases s
  · exact h3
  have h4 : Ψ p ∈ (S.between (Ψ (realPt a.seam)) (S.run 1)).trace := by
    rw [stem_one h, ← hU.right, N69_2Fin.line_img hU]; exact ⟨p, h3, rfl⟩
  have h5 : Ψ p ∈ S.trace := by
    obtain ⟨-, ⟨t, ht, e⟩, -⟩ := (hU.last _ hU.common).1
    unfold Curve.between at h4
    rw [N15_1.trace_part S (N4_1.firstTime_mem _ _).1 (by rw [N15_1.firstTime_run h.simple ⟨zero_le_one, le_rfl⟩]; exact (N4_1.firstTime_mem _ _).2)
      (N4_1.firstTime_mem _ _).2] at h4
    obtain ⟨r, hr, e⟩ := h4
    exact ⟨r, ⟨(N4_1.firstTime_mem _ _).1.trans hr.1, hr.2.trans (N4_1.firstTime_mem _ _).2⟩, e⟩
  have h6 := first_of h.simple h4 (hU.last _ ⟨h5, h1⟩).1
  exact ⟨a.seam, left_mem_uIcc, (hU.inj hp (seam_cl h hU _) h6).symm⟩

/-- A point which the chart takes to the stem is on the eastern bank. -/
theorem east_of (hu : u ∈ H) {p : Sph} (hp : p ∈ closure half) (h1 : Ψ p ∈ S.trace) : p ∈ realPt '' uIcc a.seam (a.port .right) := by
  obtain ⟨s, h3⟩ := on_bank h hU hu hp (stem_out h hu h1)
  cases s
  swap
  · exact h3
  set R := S.map (coverShift 1) with eR
  have hR : R.Simple := N59_2Fin.simple_map' (N4_1.isCompact_trace S) h.simple Subset.rfl (N69_2Fin.mob_shift 1).cont.continuousOn (N59_2Fin.shift_inj 1).injOn
  have hR1 : R.run 1 = lapAt (l+1) := by
    show R.finish = _
    rw [eR, N59_2Fin.map_shift_finish, h.finish, N69_2Fin.shift_lap]; push_cast; rfl
  have h4 : Ψ p ∈ (R.between (Ψ (realPt a.seam)) (R.run 1)).trace := by
    rw [hR1, ← hU.left, N69_2Fin.line_img hU]; exact ⟨p, h3, rfl⟩
  have h5 : Ψ p ∈ R.trace := by
    unfold Curve.between at h4
    rw [N15_1.trace_part R (N4_1.firstTime_mem _ _).1 (by rw [N15_1.firstTime_run hR ⟨zero_le_one, le_rfl⟩]; exact (N4_1.firstTime_mem _ _).2)
      (N4_1.firstTime_mem _ _).2] at h4
    obtain ⟨r, hr, e⟩ := h4
    exact ⟨r, ⟨(N4_1.firstTime_mem _ _).1.trans hr.1, hr.2.trans (N4_1.firstTime_mem _ _).2⟩, e⟩
  have h6 := first_of hR h4 (hU.last _ ⟨h1, h5⟩).2
  exact ⟨a.seam, left_mem_uIcc, (hU.inj hp (seam_cl h hU _) h6).symm⟩

/-- **The closures of two translates of the cell meet only on the near banks**, and at a corner only if they are neighbours. -/
theorem cell_banks (hu : u ∈ H) {p q : Sph} (hp : p ∈ closure half) (hq : q ∈ closure half) {n : ℤ} (hn : 0 < n) (e : Ψ p = coverShift n (Ψ q)) :
    p ∈ realPt '' uIcc a.seam (a.port .left) ∧ q ∈ realPt '' uIcc a.seam (a.port .right) ∧
      (q = realPt (a.port .right) → p = realPt (a.port .left)) ∧ (p = realPt (a.port .left) → q = realPt (a.port .right)) := by
  have h1 := cell_meet h hU hu hp hq hn e (m := 1) ⟨le_rfl, hn⟩
  have h2 := cell_meet h hU hu hp hq hn e (m := n) ⟨hn, le_rfl⟩
  rw [e, N59_2Fin.coverShift_neg] at h2
  have h3 : Ψ p ∈ (S.map (coverShift 1)).trace := by
    rw [N59_2Fin.map_shift_trace]; exact ⟨_, h1, N59_2Fin.shift_neg' 1 _⟩
  -- a lap on the stem is its end
  have key : ∀ t, lapAt t ∈ S.trace → t = l := fun t ht => by
    have h4 := gm_real h (r := fullTurn * t) ?_
    · have hf : 0 < fullTurn := by unfold fullTurn; positivity
      exact mul_left_cancel₀ hf.ne' h4
    · obtain ⟨r, hr, e⟩ := ht
      have hr0 : 0 < r := hr.1.lt_of_ne fun h0 => lap_nz t (by rw [← e, ← h0]; exact stem_zero h)
      refine ⟨⟨1/r - 1, by rw [sub_nonneg, le_div_iff₀ hr0]; linarith [hr.2]⟩, ?_⟩
      unfold gm
      rw [← wc_lap, ← e]
      congr 2
      show 1 / (1 + (1/r - 1)) = r
      rw [add_sub_cancel, one_div_one_div]
  refine ⟨west_of h hU hu hp h3, east_of h hU hu hq h2, fun h4 => ?_, fun h4 => ?_⟩
  · refine hU.inj hp (seam_cl h hU _) ?_
    rw [h4, hU.east, N69_2Fin.shift_lap] at e
    rw [e, N69_2Fin.shift_lap] at h1
    have := key _ h1
    rw [e, hU.west]; congr 1; push_cast at this; linarith
  · refine hU.inj hq (seam_cl h hU _) ?_
    have h5 : Ψ q = lapAt (l + 1 + ((-n : ℤ):ℝ)) := by
      rw [← N69_2Fin.shift_lap, ← hU.west, ← h4, e, N59_2Fin.coverShift_neg]
    rw [h5] at h2
    rw [h5, key _ h2, hU.east]

end Stem

/-- **`SepStep` of 69.3.** -/
theorem sepStep : N69_3Fin.SepStep := by
  intro u a S l Ψ hu h hU i j hij hj x hx y hy e
  have hg : ∀ i, N69_2Fin.gapV a i ≠ 0 := fun i => N69_2Fin.gap_ne h.slit.mid
  have hx' : exchange x ∈ closure half := N17_2Raw.mapsTo_exchange hx
  have hp := (N69_2Fin.Rm_mob (hg i)).closed hx'
  have hq := (N69_2Fin.Rm_mob (hg j)).closed (N17_2Raw.mapsTo_exchange hy)
  have e' : coverShift (N69_2Fin.shfV a i) (Ψ (N69_2Fin.Rm a i (exchange x))) = coverShift (N69_2Fin.shfV a j) (Ψ (N69_2Fin.Rm a j (exchange y))) := e
  have hj0 : j ≠ 0 := by omega
  have hc : N69_2Fin.Rm a i (exchange x) = realPt (N69_2Fin.clsV a) → x = pt 0 := fun h1 => by
    rw [← N69_2Fin.Rm_pole ((hij.trans_le hj).ne)] at h1
    have h2 := (N69_2Fin.Rm_mob (hg i)).bij.1 h1
    rw [← N3_2.exchange_exchange x, h2, N17_2Ends.exchange_pole]
  have hs : N69_2Fin.srcV a j = a.port (if a.index < 0 then .right else .left) := by unfold N69_2Fin.srcV; rw [ite_eq_right hj0]
  by_cases ha : a.index < 0
  · have e2 : Ψ (N69_2Fin.Rm a i (exchange x)) = coverShift ((j:ℤ) - i) (Ψ (N69_2Fin.Rm a j (exchange y))) := by
      apply N59_2Fin.shift_inj (N69_2Fin.shfV a i)
      rw [e', N59_2Fin.coverShift_add]
      congr 1; unfold N69_2Fin.shfV; simp only [ite_eq_left ha]; ring
    obtain ⟨-, ⟨v, hv, h1⟩, h2, -⟩ := cell_banks h hU hu hp hq (by omega) e2
    rw [hs, ite_eq_left ha]
    refine ⟨v, hv, h1.symm, fun h3 => hc ?_⟩
    rw [h2 (by rw [← h1, h3])]; unfold N69_2Fin.clsV; rw [ite_eq_left ha]
  · have e2 : Ψ (N69_2Fin.Rm a j (exchange y)) = coverShift ((j:ℤ) - i) (Ψ (N69_2Fin.Rm a i (exchange x))) := by
      apply N59_2Fin.shift_inj (N69_2Fin.shfV a j)
      rw [← e', N59_2Fin.coverShift_add]
      congr 1; unfold N69_2Fin.shfV; simp only [ite_eq_right ha]; ring
    obtain ⟨⟨v, hv, h1⟩, -, -, h2⟩ := cell_banks h hU hu hq hp (by omega) e2
    rw [hs, ite_eq_right ha]
    refine ⟨v, hv, h1.symm, fun h3 => hc ?_⟩
    rw [h2 (by rw [← h1, h3])]; unfold N69_2Fin.clsV; rw [ite_eq_right ha]

end IGBlueprint.Lib.N69_4Fin
