import IGBlueprint.Lib.N1_1Grow
import IGBlueprint.Lib.N1_1Access
import IGBlueprint.Lib.N1_1Stop

/-!
# Node 1.1, step 1C-b: reparametrizations and non-constancy

Tools for reading the restart statement at the clock-level stops (IG.tex 199-206).

* `rep_ofRaw`, `rep_ofRaw_Phi`: the constant-clock representative of `ofRaw p` is the clock
  reparametrization `q` of `p` (Lib/N4_3Rep), so `(ofRaw p).rep (Phi p t) = p t`.
* `exists_lift_Phi`: a continuous map that is constant on the fibres of the normalized clock
  `Phi p` factors continuously through it (quotient map of a compact interval).
* `rep_ne_on_interval`, `cf_nonconst`: a curve of positive total clock is constant on no
  interval of its constant-clock representative; hence the path `cf c` is constant on no interval
  (the hypothesis `hnc` of `isDrivenCurve_of_nullLifts`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N1_1

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveRepMeasurable
  IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

/-! ### The representative of `ofRaw p` -/

theorem rep_ofRaw {p : RawCurve} (hL : 0 < Curve.clock p 1) : (Curve.ofRaw p).rep = q p hL := by
  have hq : q p hL ∈ CS := cs_iff.2 (clock_q p hL)
  have h1 : Curve.ofRaw (q p hL) = Curve.ofRaw p := by
    apply Quot.sound
    show matchCost (q p hL) p = 0
    rw [matchCost_comm]
    exact matchCost_q p hL
  exact injOn_ofRaw (rep_mem _) hq ((N1_2.ofRaw_rep (hasRep _)).trans h1.symm)

theorem rep_ofRaw_Phi {p : RawCurve} (hL : 0 < Curve.clock p 1) (t : I) :
    (Curve.ofRaw p).rep (Phi p t) = p t := by
  rw [rep_ofRaw hL]
  exact q_Phi p hL t

/-- A continuous map constant on the fibres of `Phi p` factors through `Phi p`. -/
theorem exists_lift_Phi {Y : Type*} [TopologicalSpace Y] {p : RawCurve}
    (hL : 0 < Curve.clock p 1) {Ψ : I → Y} (hΨ : Continuous Ψ)
    (hfib : ∀ a b, Phi p a = Phi p b → Ψ a = Ψ b) :
    ∃ Ψ' : I → Y, Continuous Ψ' ∧ ∀ t, Ψ' (Phi p t) = Ψ t := by
  have hQ := Topology.IsQuotientMap.of_surjective_continuous (Phi_surj p hL) (Phi_continuous p)
  have e : (fun s => Ψ (sec p hL s)) ∘ Phi p = Ψ :=
    funext fun t => hfib _ _ (Phi_sec p hL (Phi p t))
  refine ⟨fun s => Ψ (sec p hL s), hQ.continuous_iff.2 (by rw [e]; exact hΨ), fun t => ?_⟩
  exact congrFun e t

/-- On a fibre of `Phi p` the curve `p` is constant. -/
theorem const_of_Phi_eq {p : RawCurve} (hL : 0 < Curve.clock p 1) {a b : I} (hab : a ≤ b)
    (h : Phi p a = Phi p b) {t : I} (ht : a ≤ t ∧ t ≤ b) : p t = p a := by
  have h1 := Phi_mono p ht.1
  have h2 := Phi_mono p ht.2
  have : Phi p t = Phi p a := le_antisymm (h ▸ h2) h1
  exact eq_of_Phi_eq p hL this

/-! ### Constant pieces have zero clock -/

theorem tvSet_sub_of_const (p : RawCurve) {a b : I} (hab : a ≤ b)
    (hc : ∀ t : I, a ≤ t → t ≤ b → p t = p a) (δ : ℝ) : tvSet p b δ ⊆ tvSet p a δ := by
  rintro r ⟨n, u, hu, h0, hn, rfl⟩
  refine ⟨n, fun i => min (u i) a, fun i j hij => min_le_min_right _ (hu hij), ?_, ?_, ?_⟩
  · show min (u 0) a = 0
    rw [h0]
    exact min_eq_left (I_le.2 a.2.1)
  · show min (u n) a = a
    rw [hn]
    exact min_eq_right hab
  · have hpv : ∀ i ≤ n, p (min (u i) a) = p (u i) := fun i hi => by
      rcases le_total (u i) a with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h]
        have : u i ≤ b := by rw [← hn]; exact hu hi
        exact (hc (u i) h this).symm
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [hpv i hi'.le, hpv (i+1) hi']

theorem clock_eq_of_const (p : RawCurve) {a b : I} (hab : a ≤ b)
    (hc : ∀ t : I, a ≤ t → t ≤ b → p t = p a) : Curve.clock p a = Curve.clock p b := by
  refine clock_eq_of_tv fun n => le_antisymm (tv_mono p hab (dn_pos n)) ?_
  unfold N4_3Rep.tv
  rw [tv_eq, tv_eq]
  exact csSup_le_csSup (tvSet_bdd p a (dn_pos n)) (tvSet_nonempty p b _)
    (tvSet_sub_of_const p hab hc _)

/-- **A curve of positive clock is constant on no interval of its representative.** -/
theorem rep_ne_on_interval (c : Curve) (hL : 0 < Lc c) {a b : I} (hab : a < b) :
    ∃ t : I, a ≤ t ∧ t ≤ b ∧ c.rep t ≠ c.rep a := by
  by_contra hno
  push_neg at hno
  have h := clock_eq_of_const c.rep hab.le hno
  rw [cs_iff.1 (rep_mem c) a, cs_iff.1 (rep_mem c) b] at h
  have : (a : ℝ) = b := mul_right_cancel₀ hL.ne' h
  exact absurd this (ne_of_lt hab)

theorem Lc_pos_of_ne {c : Curve} (h : c.start ≠ c.finish) : 0 < Lc c := by
  rcases (Lc_nonneg c).lt_or_eq with hL | hL
  · exact hL
  · exfalso
    apply h
    have h1 := const_of_cs (rep_mem c) hL.symm 1
    show c.run ((0 : I) : ℝ) = c.run ((1 : I) : ℝ)
    rw [N1_2.run_eq_rep, N1_2.run_eq_rep, h1]

/-- **`cf c` is constant on no interval** (the hypothesis `hnc` of `isDrivenCurve_of_nullLifts`). -/
theorem cf_nonconst {c : Curve} (hc : IsChord half (pt 0) pole c) (hfirst : c.times pole = {1})
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r < t) : ∃ u ∈ Icc r t, cf c u ≠ cf c r := by
  have hL : 0 < Lc c := Lc_pos_of_ne (by
    rw [show c.start = pt 0 from hc.1, show c.finish = pole from hc.2.1]
    exact OnePoint.coe_ne_infty 0)
  have hne : ∀ v ∈ Ico (0 : ℝ) 1, c.run v ≠ pole := fun v hv h => by
    have : v ∈ c.times pole := ⟨⟨hv.1, hv.2.le⟩, h⟩
    rw [hfirst] at this
    exact absurd (mem_singleton_iff.1 this) hv.2.ne
  have hpt : ∀ v ∈ Ico (0 : ℝ) 1, pt (value (c.run v)) = c.run v := fun v hv => by
    obtain ⟨w, h⟩ := OnePoint.ne_infty_iff_exists.1 (hne v hv)
    rw [← h]
    rfl
  have ht0 : 0 ≤ t := hr.trans hrt.le
  set a : I := ⟨r / (1 + r), (stretch_mem hr).1, (stretch_mem hr).2.le⟩
  set b : I := ⟨t / (1 + t), (stretch_mem ht0).1, (stretch_mem ht0).2.le⟩
  have hab : a < b := by
    show r / (1 + r) < t / (1 + t)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  obtain ⟨s, has, hsb, hs⟩ := rep_ne_on_interval c hL hab
  -- the time `u` of `cf` with `u / (1 + u) = s`
  have hs1 : (s : ℝ) < 1 := lt_of_le_of_lt hsb (stretch_mem ht0).2
  have h1s : 0 < 1 - (s : ℝ) := by linarith
  set u := (s : ℝ) / (1 - s)
  have hu : u / (1 + u) = s := by
    have : 1 + u = 1 / (1 - s) := by
      simp only [u]
      field_simp
      ring
    rw [this]
    simp only [u]
    field_simp
  have hu_mono : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x / (1 + x) ≤ y / (1 + y) → x ≤ y := by
    intro x y hx hy h
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at h
    nlinarith
  have hu0 : 0 ≤ u := div_nonneg s.2.1 h1s.le
  have hru : r ≤ u := hu_mono hr hu0 (by rw [hu]; exact has)
  have hut : u ≤ t := hu_mono hu0 ht0 (by rw [hu]; exact hsb)
  refine ⟨u, ⟨hru, hut⟩, fun h => hs ?_⟩
  have e1 : c.run (u / (1 + u)) = c.rep s := by
    rw [hu]
    exact N1_2.run_eq_rep c s
  have e2 : c.run (r / (1 + r)) = c.rep a := N1_2.run_eq_rep c a
  have hv1 := hpt _ (stretch_mem hu0)
  have hv2 := hpt _ (stretch_mem hr)
  rw [← e1, ← e2, ← hv1, ← hv2]
  exact congrArg pt h

end IGBlueprint.Lib.N1_1
