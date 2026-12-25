import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N28_2FinCo
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N5_2P

/-! # A segment of a reparametrized piece of a line is a time change of the line -/

open Set Function
open scoped unitInterval

set_option autoImplicit false

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_3Rep (eq_of_clock_eq clock_mono)
open IGBlueprint.Lib.N28_2Fin (Fol)

/-- The clock of the path increases strictly: the path never pauses. -/
def Strict (p : RawCurve) : Prop := StrictMono (Curve.clock p)

/-- A path which is injective near every inner time never pauses. -/
theorem strict_of_locInj {p : RawCurve}
    (h : ∀ m : I, (0 : ℝ) < m → (m : ℝ) < 1 → ∃ δ > (0 : ℝ), InjOn p {u : I | |(u : ℝ) - m| < δ}) : Strict p := by
  intro a b hab
  have hab' : (a : ℝ) < b := hab
  refine (clock_mono p hab.le).lt_of_ne fun he => ?_
  have ha0 : (0 : ℝ) ≤ a := a.2.1
  have hb1 : (b : ℝ) ≤ 1 := b.2.2
  set m : I := ⟨((a : ℝ) + b) / 2, by constructor <;> linarith⟩ with hm
  have hmv : (m : ℝ) = ((a : ℝ) + b) / 2 := rfl
  obtain ⟨δ, hδ, hi⟩ := h m (by linarith) (by linarith)
  set ε := min δ ((b : ℝ) - a) / 4 with hε
  have hε0 : 0 < ε := by have := lt_min hδ (sub_pos.2 hab'); positivity
  have hεδ : ε < δ := by have := min_le_left δ ((b : ℝ) - a); linarith
  have hεb : ε ≤ ((b : ℝ) - a) / 4 := by have := min_le_right δ ((b : ℝ) - a); linarith
  set c : I := ⟨(m : ℝ) + ε, by constructor <;> linarith⟩ with hc
  have hcv : (c : ℝ) = (m : ℝ) + ε := rfl
  have hconst : ∀ x : I, a ≤ x → x ≤ b → p x = p a := fun x h1 h2 => by
    have e : Curve.clock p a = Curve.clock p x :=
      le_antisymm (clock_mono p h1) ((clock_mono p h2).trans he.ge)
    exact (eq_of_clock_eq p h1 e).symm
  have h1 : p m = p c := by
    rw [hconst m (show (a : ℝ) ≤ m by linarith) (show (m : ℝ) ≤ b by linarith),
      hconst c (show (a : ℝ) ≤ c by linarith) (show (c : ℝ) ≤ b by linarith)]
  have h2 := hi (show |(m : ℝ) - m| < δ by simpa using hδ)
    (show |(c : ℝ) - m| < δ by rw [hcv, add_sub_cancel_left, abs_of_pos hε0]; exact hεδ) h1
  have h3 : (m : ℝ) = c := congrArg Subtype.val h2
  linarith

/-- Two paths without pauses which are the same curve differ by a change of time. -/
theorem exists_time_change {p q : RawCurve} (hm : matchCost p q = 0) (hp : Strict p) (hq : Strict q) :
    ∃ e : I ≃o I, ∀ u, p u = q (e u) := by
  have h1 : ∀ t : I, ∃ s : I, p t = q s ∧ Curve.clock p t = Curve.clock q s := fun t => by
    obtain ⟨s, h, ht, -⟩ := CurveRepMeasurable.exists_match_point hm t
    exact ⟨s, h, CurveRepMeasurable.clock_eq_of_tv ht⟩
  choose f hf1 hf2 using h1
  have hmono : StrictMono f := fun a b hab => by
    have h := hp hab
    rw [hf2 a, hf2 b] at h
    exact lt_of_not_ge fun h' => h.not_ge (clock_mono q h')
  have hsurj : Surjective f := fun s => by
    obtain ⟨t, -, ht, -⟩ := CurveRepMeasurable.exists_match_point (p := q) (q := p)
      (by rwa [CurveBorel.matchCost_comm] ) s
    refine ⟨t, hq.injective ?_⟩
    rw [← hf2 t, CurveRepMeasurable.clock_eq_of_tv ht]
  refine ⟨StrictMono.orderIsoOfSurjective f hmono hsurj, fun u => ?_⟩
  rw [StrictMono.coe_orderIsoOfSurjective]
  exact hf1 u

/-- The constant speed representative of a curve without pauses is a change of time of the path. -/
theorem exists_rep_change {q : RawCurve} (hq : Strict q) :
    ∃ e : I ≃o I, ∀ u, (Curve.ofRaw q).rep u = q (e u) := by
  set c := Curve.ofRaw q with hc
  have hsp := Classical.epsilon_spec (N4_3Rep.hasRep c)
  have h1 : Curve.ofRaw c.rep = c := N1_2.ofRaw_rep (N4_3Rep.hasRep c)
  have hm : matchCost c.rep q = 0 :=
    CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact (h1.trans hc))
  have hL : 0 < Curve.clock c.rep 1 := by
    obtain ⟨s, -, ht, hs⟩ := CurveRepMeasurable.exists_match_point (p := q) (q := c.rep)
      (by rwa [CurveBorel.matchCost_comm]) 1
    have e := CurveRepMeasurable.clock_eq_of_tv ht
    rw [hs rfl] at e
    rw [← e]
    exact (N4_3Rep.clock_nonneg q 0).trans_lt (hq (show (0 : I) < 1 by
      exact (show (0 : ℝ) < 1 from one_pos)))
  refine exists_time_change hm (fun a b hab => ?_) hq
  have h2 : ∀ t : I, Curve.clock c.rep t = (t : ℝ) * Curve.clock c.rep 1 := hsp.2
  rw [h2 a, h2 b]
  exact mul_lt_mul_of_pos_right (show (a : ℝ) < b from hab) hL

/-- A time segment of a piece of a translated curve is a time change of the line which the curve records. -/
theorem fol_of_part {A L : ℝ → ℂ} {z' : ℂ} {T : ℝ} {rC : RawCurve}
    (hr : ∀ u : I, (0 : ℝ) < u → rC u = pt (L (T + Real.log u) - z')) (hr0 : rC 0 = pt 0)
    (hLc : Continuous L) (hLi : ∀ t : ℝ, ∃ d > (0 : ℝ), InjOn L (Icc (t - d) (t + d)))
    (hAc : Continuous A) (hAi : ∀ t > (0 : ℝ), ∃ d > (0 : ℝ), InjOn A (Icc (t - d) (t + d)))
    {s r i j : ℝ} (hs : 0 < s) (hsr : s < r) (hi : 0 < i) (hij : i < j) (hj : j < 1)
    (he : Curve.ofFun (fun u => pt (A (s + (r - s) * u)))
      = ((Curve.ofRaw rC).map (translate z')).part i j) :
    ∃ τ, Fol A L s r τ := by
  -- the translated path of the line
  have hr2c : Continuous (fun u : I => translate z' (rC u)) := (N5_2.continuous_translate z').comp rC.continuous
  set r2 : RawCurve := ⟨_, hr2c⟩ with hr2
  have h2 : ∀ u : I, (0 : ℝ) < u → r2 u = pt (L (T + Real.log u)) := fun u hu => by
    show translate z' (rC u) = _
    rw [hr u hu]
    show pt (L (T + Real.log u) - z' + z') = _
    rw [sub_add_cancel]
  -- it has no pauses, and neither has `rC`
  have hinj : ∀ (q : RawCurve) (w : ℂ), (∀ u : I, (0 : ℝ) < u → q u = pt (L (T + Real.log u) - w)) → Strict q := by
    intro q w hq
    refine strict_of_locInj fun m hm0 _ => ?_
    obtain ⟨d, hd, hid⟩ := hLi (T + Real.log m)
    have hc : ContinuousAt (fun x : ℝ => T + Real.log x) m :=
      continuousAt_const.add (Real.continuousAt_log hm0.ne')
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.1 hc d hd
    refine ⟨min δ m, lt_min hδ hm0, fun a ha b hb' hab => ?_⟩
    have hpos : ∀ x : I, |(x : ℝ) - m| < min δ m → (0 : ℝ) < x ∧ T + Real.log x ∈
        Icc (T + Real.log m - d) (T + Real.log m + d) := fun x hx => by
      have h1 := abs_lt.1 (hx.trans_le (min_le_right _ _))
      refine ⟨by linarith [h1.1], ?_⟩
      have h3 := hb (x := (x : ℝ)) (by rw [Real.dist_eq]; exact hx.trans_le (min_le_left _ _))
      rw [Real.dist_eq, abs_lt] at h3
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    obtain ⟨a0, a1⟩ := hpos a ha
    obtain ⟨b0, b1⟩ := hpos b hb'
    rw [hq a a0, hq b b0] at hab
    have h4 := hid a1 b1 (sub_left_inj.1 (OnePoint.coe_injective hab))
    exact Subtype.ext (Real.log_injOn_pos a0 b0 (by linarith))
  have hsC : Strict rC := hinj rC z' hr
  have hs2 : Strict r2 := hinj r2 0 (fun u hu => by rw [sub_zero]; exact h2 u hu)
  obtain ⟨e1, he1⟩ := exists_rep_change hsC
  have hrun : ∀ u : I, (Curve.ofRaw rC).run u = rC (e1 u) := fun u => by
    rw [Curve.run, dif_pos u.2]; exact he1 u
  -- the translated curve
  have hM : (Curve.ofRaw rC).map (translate z') = Curve.ofRaw r2 := by
    have hc : Continuous (fun u : I => r2 (e1 u)) := r2.continuous.comp e1.continuous
    have h1 : (Curve.ofRaw rC).map (translate z') = Curve.ofRaw ⟨_, hc⟩ :=
      N17_2Chart.ofFun_eq fun u => by
        show translate z' (rC (e1 u)) = translate z' ((Curve.ofRaw rC).run u)
        rw [hrun]
    rw [h1]
    refine Quot.sound (show matchCost _ _ = 0 from ?_)
    have h0 : e1 0 = 0 := le_antisymm
      (by simpa using e1.monotone (show e1.symm 0 ≥ 0 from (e1.symm 0).2.1)) (e1 0).2.1
    have h9 : e1 1 = 1 := le_antisymm (e1 1).2.2
      (by simpa using e1.monotone (show e1.symm 1 ≤ 1 from (e1.symm 1).2.2))
    exact N5_2.matchCost_comp_zero r2 e1.continuous e1.monotone h0 h9
  obtain ⟨e2, he2⟩ := exists_rep_change hs2
  -- the piece
  have hlin : ∀ u : I, i + (j - i) * u ∈ unitInterval := fun u => by
    have h0 := u.2.1
    have h1 := u.2.2
    constructor
    · have := mul_nonneg (sub_pos.2 hij).le h0; linarith
    · have := mul_le_mul_of_nonneg_left h1 (sub_pos.2 hij).le; linarith
  set φ : I → I := fun u => e2 ⟨_, hlin u⟩ with hφ
  have hφm : StrictMono φ := fun a b hab => e2.strictMono (show i + (j - i) * a < i + (j - i) * b by
    have := mul_lt_mul_of_pos_left (show (a : ℝ) < b from hab) (sub_pos.2 hij); linarith)
  have hφc : Continuous φ := e2.continuous.comp (by fun_prop)
  have hφ0 : ∀ u, (0 : ℝ) < φ u := fun u => by
    have h1 : (0 : I) < ⟨_, hlin u⟩ := show (0 : ℝ) < i + (j - i) * u by
      have := mul_nonneg (sub_pos.2 hij).le u.2.1; linarith
    have h3 := e2.strictMono h1
    exact lt_of_le_of_lt (e2 0).2.1 h3
  set p2 : RawCurve := ⟨fun u => r2 (φ u), r2.continuous.comp hφc⟩ with hp2
  have hpart : (Curve.ofRaw r2).part i j = Curve.ofRaw p2 :=
    N17_2Chart.ofFun_eq fun u => by
      show r2 (φ u) = (Curve.ofRaw r2).run (i + (j - i) * u)
      rw [Curve.run, dif_pos (hlin u)]
      exact (he2 ⟨_, hlin u⟩).symm
  have hmem : ∀ u : I, s + (r - s) * u ∈ Icc s r := fun u => by
    have h0 := u.2.1
    have h1 := u.2.2
    constructor
    · have := mul_nonneg (sub_pos.2 hsr).le h0; linarith
    · have := mul_le_mul_of_nonneg_left h1 (sub_pos.2 hsr).le; linarith
  have hp1c : Continuous (fun u : I => pt (A (s + (r - s) * u))) :=
    OnePoint.continuous_coe.comp (hAc.comp (by fun_prop))
  set p1 : RawCurve := ⟨_, hp1c⟩ with hp1
  have h1 : Curve.ofFun (fun u => pt (A (s + (r - s) * u))) = Curve.ofRaw p1 :=
    N17_2Chart.ofFun_eq fun _ => rfl
  have hs1 : Strict p1 := by
    refine strict_of_locInj fun m hm0 _ => ?_
    have hm' : 0 < s + (r - s) * m := by have := mul_pos (sub_pos.2 hsr) hm0; linarith
    obtain ⟨d, hd, hid⟩ := hAi _ hm'
    refine ⟨d / (r - s), div_pos hd (sub_pos.2 hsr), fun a ha b hb hab => ?_⟩
    have hmm : ∀ x : I, |(x : ℝ) - m| < d / (r - s) → s + (r - s) * x ∈
        Icc (s + (r - s) * m - d) (s + (r - s) * m + d) := fun x hx => by
      have h3 := (lt_div_iff₀ (sub_pos.2 hsr)).1 hx
      have h4 : |(r - s) * ((x : ℝ) - m)| < d := by
        rw [abs_mul, abs_of_pos (sub_pos.2 hsr), mul_comm]; exact h3
      rw [abs_lt, mul_sub] at h4
      exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
    have h5 := hid (hmm a ha) (hmm b hb) (OnePoint.coe_injective hab)
    exact Subtype.ext (mul_left_cancel₀ (sub_pos.2 hsr).ne' (by linarith))
  have hp2s : Strict p2 := by
    refine strict_of_locInj fun m hm0 hm1 => ?_
    have hpos := hφ0 m
    obtain ⟨d, hd, hid⟩ := hLi (T + Real.log (φ m))
    have hc : ContinuousAt (fun x : I => T + Real.log (φ x)) m :=
      (continuous_const.add ((continuous_subtype_val.comp hφc).log fun x => (hφ0 x).ne')).continuousAt
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.1 hc d hd
    refine ⟨δ, hδ, fun a ha b hb' hab => ?_⟩
    have hmm : ∀ x : I, |(x : ℝ) - m| < δ → T + Real.log (φ x) ∈
        Icc (T + Real.log (φ m) - d) (T + Real.log (φ m) + d) := fun x hx => by
      have h3 := hb (x := x) (by rw [Subtype.dist_eq, Real.dist_eq]; exact hx)
      rw [Real.dist_eq, abs_lt] at h3
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    have hab' : pt (L (T + Real.log (φ a))) = pt (L (T + Real.log (φ b))) := by
      rw [← h2 _ (hφ0 a), ← h2 _ (hφ0 b)]; exact hab
    have h5 := hid (hmm a ha) (hmm b hb') (OnePoint.coe_injective hab')
    exact hφm.injective (Subtype.ext (Real.log_injOn_pos (hφ0 a) (hφ0 b) (by linarith)))
  have hm : matchCost p1 p2 = 0 :=
    CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact (show Curve.ofRaw p1 = Curve.ofRaw p2 by
      rw [← h1, he, hM, hpart]))
  obtain ⟨e3, he3⟩ := exists_time_change hm hs1 hp2s
  -- the change of time
  set c : ℝ → I := fun m => projIcc (0 : ℝ) 1 zero_le_one ((m - s) / (r - s)) with hc
  have hcc : Continuous c := continuous_projIcc.comp (by fun_prop)
  have hcv : ∀ m ∈ Icc s r, (c m : ℝ) = (m - s) / (r - s) := fun m hm => by
    have h1 : (m - s) / (r - s) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hm.1]) (sub_pos.2 hsr).le,
        (div_le_one (sub_pos.2 hsr)).2 (by linarith [hm.2])⟩
    simp only [hc, projIcc_of_mem zero_le_one h1]
  refine ⟨fun m => T + Real.log (φ (e3 (c m))), ?_, ?_, ?_⟩
  · refine (continuous_const.add (Continuous.log ?_ fun m => (hφ0 _).ne')).continuousOn
    exact continuous_subtype_val.comp (hφc.comp (e3.continuous.comp hcc))
  · intro a ha b hb hab
    have h1 : c a < c b := show (c a : ℝ) < c b by
      rw [hcv a ha, hcv b hb]
      exact div_lt_div_of_pos_right (by linarith) (sub_pos.2 hsr)
    have h3 : (φ (e3 (c a)) : ℝ) < φ (e3 (c b)) := hφm (e3.strictMono h1)
    have := Real.log_lt_log (hφ0 _) h3
    show T + _ < T + _
    linarith
  · intro m hm
    have h1 := he3 (c m)
    have h3 : pt (A m) = pt (L (T + Real.log (φ (e3 (c m))))) := by
      rw [← h2 _ (hφ0 _)]
      have h4 : s + (r - s) * (c m : ℝ) = m := by
        rw [hcv m hm, mul_div_cancel₀ _ (sub_pos.2 hsr).ne']; ring
      calc pt (A m) = p1 (c m) := by show _ = pt (A (s + (r - s) * (c m : ℝ))); rw [h4]
        _ = p2 (e3 (c m)) := h1
        _ = _ := rfl
    exact (OnePoint.coe_injective h3).symm

end IGBlueprint.PrintedIV.R4A
