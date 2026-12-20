import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N17_2Glue
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N6_2

/-!
# Node 1.1, item 3(a): the measurable reconstruction of a curve from a cut and its tail

* **`measurable_joinC`**: `joinC (a, b)`, the curve of the glued constant-clock representatives of
  `a` and `b`, is a Borel function of `(a, b)`. It is continuous on the closed set where the
  representatives match and on its complement.
* **`joinC_eq_join`**: when `a.finish = b.start`, `joinC (a, b) = Curve.join a b`.
* **`join_parts`**: the two halves of `Curve.join a b`, cut at the clock time of the junction, are
  `a` and `b`.
* **`join_part`**: `Curve.join (c.part 0 τ) (c.part τ 1) = c` for `τ ∈ (0,1)`, `0 < Lc c` and
  `c.run τ ≠ c.run 1` (Fréchet distance of pieces, `N17_2Glue.fd_le_of_pieces`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N1_1J

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N4_3Rep

attribute [local instance] sphMetric sph_secondCountable

local notation "I" => unitInterval

/-! ### The prefix at a clock time -/

/-- **The prefix of `ofFun F` up to the clock time `Φ(U)`** is `F` on `[0, U]`. -/
theorem part0_Phi {F : ℝ → Sph} (hF : ContinuousOn F I) (hL : 0 < Curve.clock (N5_2.rawOf F) 1)
    (U : I) (hs : 0 < (Phi (N5_2.rawOf F) U : ℝ)) :
    (Curve.ofFun F).part 0 (Phi (N5_2.rawOf F) U) = Curve.ofFun (fun x => F (U * x)) := by
  set s : ℝ := (Phi (N5_2.rawOf F) U : ℝ) with hs_def
  have hU0 := U.2.1
  have hU1 := U.2.2
  let w : ℝ → I := fun x => projIcc 0 1 zero_le_one ((U : ℝ) * x)
  have hw : ∀ x ∈ I, ((w x : I) : ℝ) = U * x := fun x hx => by
    show ((projIcc (0 : ℝ) 1 zero_le_one _ : I) : ℝ) = _
    rw [projIcc_of_mem]
    exact ⟨mul_nonneg hU0 hx.1, by nlinarith [hx.1, hx.2]⟩
  have hwU : ∀ x, x ≤ 1 → w x ≤ U := fun x hx => by
    have : projIcc (0 : ℝ) 1 zero_le_one (U : ℝ) = U := projIcc_val zero_le_one U
    rw [← this]
    exact monotone_projIcc zero_le_one (by nlinarith)
  let φ : ℝ → ℝ := fun x => (Phi (N5_2.rawOf F) (w x) : ℝ) / s
  have hwc : Continuous w := continuous_projIcc.comp (continuous_const.mul continuous_id)
  have hφc : Continuous φ :=
    (continuous_subtype_val.comp ((Phi_continuous _).comp hwc)).div_const _
  have hmap : ∀ x ∈ I, φ x ∈ I := fun x hx => by
    have a1 : (Phi (N5_2.rawOf F) (w x) : ℝ) ≤ s := Phi_mono _ (hwU x hx.2)
    exact ⟨div_nonneg (Phi _ _).2.1 hs.le, (div_le_one hs).2 a1⟩
  have hmono : MonotoneOn φ I := fun x _ y _ hxy => by
    have hwm : w x ≤ w y := monotone_projIcc zero_le_one (by nlinarith)
    have h' : (Phi (N5_2.rawOf F) (w x) : ℝ) ≤ Phi (N5_2.rawOf F) (w y) := Phi_mono _ hwm
    exact div_le_div_of_nonneg_right h' hs.le
  have h0 : φ 0 = 0 := by
    show (Phi (N5_2.rawOf F) (w 0) : ℝ) / s = 0
    have : w 0 = 0 := by
      show projIcc (0 : ℝ) 1 zero_le_one ((U : ℝ) * 0) = 0
      rw [mul_zero]
      exact Subtype.ext (by rw [projIcc_of_mem _ ⟨le_rfl, zero_le_one⟩]; rfl)
    rw [this, Phi_zero _ hL]
    simp
  have h1 : φ 1 = 1 := by
    show (Phi (N5_2.rawOf F) (w 1) : ℝ) / s = 1
    have : w 1 = U := by
      show projIcc (0 : ℝ) 1 zero_le_one ((U : ℝ) * 1) = U
      rw [mul_one, projIcc_val]
    rw [this]
    exact div_self hs.ne'
  have e1 : Curve.ofFun (fun x => F (U * x)) =
      Curve.ofFun ((fun x => (Curve.ofFun F).run (s * x)) ∘ φ) := by
    refine N5_2.ofFun_congr fun x hx => ?_
    show F _ = (Curve.ofFun F).run (s * φ x)
    have : s * φ x = Phi (N5_2.rawOf F) (w x) := by
      show s * ((Phi (N5_2.rawOf F) (w x) : ℝ) / s) = _
      field_simp
    rw [this, N5_2.run_Phi hF hL, hw x hx]
  have hGc : ContinuousOn (fun x => (Curve.ofFun F).run (s * x)) I :=
    ((N17_2Window.continuous_run _).comp (continuous_const.mul continuous_id)).continuousOn
  rw [e1, N5_2.ofFun_comp hGc hmap hφc.continuousOn hmono h0 h1]
  unfold Curve.part
  refine N5_2.ofFun_congr fun x _ => ?_
  simp only [sub_zero, zero_add]

/-! ### Gluing raw curves -/

/-- The glued function of two raw curves: `f` at double speed, then `g`. -/
def concF (f g : RawCurve) (t : I) : Sph :=
  if (t : ℝ) ≤ 1 / 2 then f (projIcc 0 1 zero_le_one (2 * t))
  else g (projIcc 0 1 zero_le_one (2 * t - 1))

theorem proj_one : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 :=
  Subtype.ext (by rw [projIcc_of_mem _ ⟨zero_le_one, le_rfl⟩]; rfl)

theorem proj_zero : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 :=
  Subtype.ext (by rw [projIcc_of_mem _ ⟨le_rfl, zero_le_one⟩]; rfl)

/-- The uncurried glued function is continuous on matching pairs. -/
theorem continuous_concF_uncurry :
    Continuous fun q : {p : RawCurve × RawCurve // p.1 1 = p.2 0} × I =>
      concF q.1.1.1 q.1.1.2 q.2 := by
  have hp1 : Continuous fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (2 * t) :=
    continuous_projIcc.comp (continuous_const.mul continuous_id)
  have hp2 : Continuous fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (2 * t - 1) :=
    continuous_projIcc.comp ((continuous_const.mul continuous_id).sub continuous_const)
  have ht : Continuous fun q : {p : RawCurve × RawCurve // p.1 1 = p.2 0} × I => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hf : Continuous fun q : {p : RawCurve × RawCurve // p.1 1 = p.2 0} × I =>
      q.1.1.1 (projIcc 0 1 zero_le_one (2 * q.2)) :=
    ContinuousEval.continuous_eval.comp
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk (hp1.comp ht))
  have hg : Continuous fun q : {p : RawCurve × RawCurve // p.1 1 = p.2 0} × I =>
      q.1.1.2 (projIcc 0 1 zero_le_one (2 * q.2 - 1)) :=
    ContinuousEval.continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk (hp2.comp ht))
  refine Continuous.if_le hf hg ht continuous_const fun q hq => ?_
  have h1 : (2 : ℝ) * q.2 = 1 := by rw [hq]; norm_num
  rw [h1, sub_self, proj_one, proj_zero]
  exact q.1.2

theorem continuous_concF {f g : RawCurve} (h : f 1 = g 0) : Continuous (concF f g) :=
  continuous_concF_uncurry.comp (Continuous.prodMk
    (continuous_const (y := (⟨(f, g), h⟩ : {p : RawCurve × RawCurve // p.1 1 = p.2 0})))
    continuous_id)

open Classical in
/-- The glued raw curve; `f` when the ends do not match. -/
def conc (p : RawCurve × RawCurve) : RawCurve :=
  if h : p.1 1 = p.2 0 then ⟨concF p.1 p.2, continuous_concF h⟩ else p.1

/-- The set of matching pairs. -/
def Match : Set (RawCurve × RawCurve) := {p | p.1 1 = p.2 0}

theorem isClosed_match : IsClosed Match :=
  isClosed_eq ((continuous_eval_const (1 : I)).comp continuous_fst)
    ((continuous_eval_const (0 : I)).comp continuous_snd)

theorem continuousOn_conc_match : ContinuousOn conc Match := by
  rw [continuousOn_iff_continuous_domRestrict]
  have e : Match.domRestrict conc = fun p : Match => (⟨concF p.1.1 p.1.2, continuous_concF p.2⟩ :
      RawCurve) := by
    funext p
    show conc (p : RawCurve × RawCurve) = _
    unfold conc
    rw [dif_pos (show (p : RawCurve × RawCurve).1 1 = (p : RawCurve × RawCurve).2 0 from p.2)]
  rw [e]
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact continuous_concF_uncurry

theorem continuousOn_conc_compl : ContinuousOn conc Matchᶜ := by
  refine continuous_fst.continuousOn.congr fun p hp => ?_
  simp only [conc, dif_neg (show ¬ p.1 1 = p.2 0 from hp)]

theorem measurable_conc : Measurable conc := by
  haveI : PolishSpace RawCurve := inferInstance
  classical
  have e : conc = Match.piecewise conc conc := (Set.piecewise_same _ _).symm
  rw [e]
  exact ContinuousOn.measurable_piecewise continuousOn_conc_match continuousOn_conc_compl
    isClosed_match.measurableSet

/-! ### The curve reconstruction -/

/-- **The reconstruction map**: the curve of the glued representatives. -/
def joinC (p : Curve × Curve) : Curve := Curve.ofRaw (conc (p.1.rep, p.2.rep))

theorem measurable_joinC : Measurable joinC := by
  haveI : PolishSpace RawCurve := inferInstance
  exact continuous_ofRaw.measurable.comp (measurable_conc.comp
    ((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
      (CurveRepMeasurable.measurable_rep.comp measurable_snd)))

/-- The function whose curve is `Curve.join a b`. -/
def joinF (a b : Curve) (t : ℝ) : Sph := if t ≤ 1 / 2 then a.run (2 * t) else b.run (2 * t - 1)

theorem join_eq (a b : Curve) : Curve.join a b = Curve.ofFun (joinF a b) := rfl

theorem joinC_eq_join {a b : Curve} (h : a.finish = b.start) : joinC (a, b) = Curve.join a b := by
  have h' : a.rep 1 = b.rep 0 := by
    have e1 : a.finish = a.rep 1 := N1_2.run_eq_rep a 1
    have e2 : b.start = b.rep 0 := N1_2.run_eq_rep b 0
    rw [← e1, ← e2]
    exact h
  unfold joinC
  simp only [conc, dif_pos h']
  rw [join_eq]
  refine (N1_2.ofFun_eq_ofRaw fun u => ?_).symm
  show concF a.rep b.rep u = joinF a b u
  unfold concF joinF
  rw [N17_2Window.run_eq, N17_2Window.run_eq]

theorem continuous_joinF {a b : Curve} (h : a.finish = b.start) : Continuous (joinF a b) := by
  refine Continuous.if_le ((N17_2Window.continuous_run a).comp
    (continuous_const.mul continuous_id)) ((N17_2Window.continuous_run b).comp
    ((continuous_const.mul continuous_id).sub continuous_const)) continuous_id
    continuous_const fun t ht => ?_
  have h1 : (2 : ℝ) * t = 1 := by rw [ht]; norm_num
  show a.run (2 * t) = b.run (2 * t - 1)
  rw [h1, sub_self]
  exact h

/-- **The halves of a join**, cut at the clock time of the junction. -/
theorem join_parts {a b : Curve} (hab : a.finish = b.start)
    (ha : ∃ x ∈ I, a.run x ≠ a.run 0) (hb : b.start ≠ b.finish) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ (Curve.join a b).part 0 θ = a ∧ (Curve.join a b).part θ 1 = b := by
  set F := joinF a b with hFdef
  have hFc : Continuous F := continuous_joinF hab
  have hF : ContinuousOn F I := hFc.continuousOn
  set R := N5_2.rawOf F with hRdef
  have hR : ∀ u : I, R u = F u := fun u => N1_2.ofFun_spec hF u
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hFa : ∀ x ∈ I, F (x / 2) = a.run x := fun x hx => by
    show (if x / 2 ≤ 1 / 2 then a.run (2 * (x / 2)) else _) = _
    rw [if_pos (by linarith [hx.2])]
    congr 1
    ring
  have hF0 : F 0 = a.run 0 := by simpa using hFa 0 ⟨le_rfl, zero_le_one⟩
  have hFh : F (1 / 2) = a.finish := by
    have := hFa 1 ⟨zero_le_one, le_rfl⟩
    rw [show (1 : ℝ) / 2 = 1 / 2 from rfl] at this
    exact this
  have hF1 : F 1 = b.finish := by
    show (if (1 : ℝ) ≤ 1 / 2 then _ else b.run (2 * 1 - 1)) = b.run 1
    rw [if_neg (by norm_num)]
    norm_num
  obtain ⟨x, hx, hxa⟩ := ha
  let xh : I := ⟨x / 2, by linarith [hx.1], by linarith [hx.2]⟩
  have hRx : R xh ≠ R 0 := by
    rw [hR, hR]
    show F (x / 2) ≠ F 0
    rw [hFa x hx, hF0]
    exact hxa
  have hL : 0 < Curve.clock R 1 := N6_3.clock_pos_of_ne hRx
  set θ := Phi R half with hθdef
  have hθ0 : 0 < (θ : ℝ) := by
    by_contra hneg
    have hθz : θ = 0 := Subtype.ext (le_antisymm (not_lt.1 hneg) θ.2.1)
    have hle : Phi R xh ≤ θ := Phi_mono R (show (x / 2 : ℝ) ≤ 1 / 2 by linarith [hx.2])
    have hz : Phi R xh = Phi R 0 := by
      rw [Phi_zero R hL]
      exact le_antisymm (hθz ▸ hle) (Phi R xh).2.1
    exact hRx (eq_of_Phi_eq R hL hz)
  have hθ1 : (θ : ℝ) < 1 := by
    by_contra hneg
    have hθo : θ = 1 := Subtype.ext (le_antisymm θ.2.2 (not_lt.1 hneg))
    have hz : Phi R half = Phi R 1 := by rw [Phi_one R hL]; exact hθo
    have := eq_of_Phi_eq R hL hz
    rw [hR, hR] at this
    have e1 : F half = F (1 / 2) := rfl
    have e2 : F (1 : I) = F 1 := rfl
    rw [e1, e2, hFh, hF1, hab] at this
    exact hb this
  refine ⟨θ, hθ0, hθ1, ?_, ?_⟩
  · rw [join_eq, part0_Phi hF hL half hθ0]
    have e : Curve.ofFun (fun x => F ((half : ℝ) * x)) = Curve.ofFun a.run := by
      refine N5_2.ofFun_congr fun y hy => ?_
      show F (1 / 2 * y) = a.run y
      rw [show (1 : ℝ) / 2 * y = y / 2 by ring, hFa y hy]
    rw [e]
    exact N1_2.ofFun_run (hasRep a)
  · rw [join_eq, N5_2.part_Phi hF hL half hθ1]
    have e : Curve.ofFun (fun x => F ((half : ℝ) + (1 - half) * x)) = Curve.ofFun b.run := by
      refine N5_2.ofFun_congr fun y hy => ?_
      show F (1 / 2 + (1 - 1 / 2) * y) = b.run y
      by_cases hy0 : y = 0
      · subst hy0
        rw [show (1 : ℝ) / 2 + (1 - 1 / 2) * 0 = 1 / 2 by ring, hFh, hab]
        rfl
      · have hpos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
        show (if 1 / 2 + (1 - 1 / 2) * y ≤ 1 / 2 then _ else b.run (2 * (1 / 2 + (1 - 1 / 2) * y) - 1))
          = b.run y
        rw [if_neg (by linarith)]
        congr 1
        ring
    rw [e]
    exact N1_2.ofFun_run (hasRep b)

/-! ### Reconstruction from a cut and its tail -/

/-- Two pieces `(0, θ)`, `(θ, 1)` of `[0,1]`. -/
def u2 (θ : ℝ) (i : ℕ) : ℝ := if i = 0 then 0 else θ

/-- Ends of the two pieces. -/
def v2 (θ : ℝ) (i : ℕ) : ℝ := if i = 0 then θ else 1

theorem data2 {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : N17_2Glue.Data {0, 1} (u2 θ) (v2 θ) := by
  refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_, fun a b ha hab hb => ?_⟩
  · rcases hi with rfl | rfl
    · simp [u2, v2, h0, h1.le]
    · simp [u2, v2, h0.le, h1]
  · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · left; simp [u2, v2]
    · right; simp [u2, v2]
    · exact absurd rfl hij
  · by_cases hθ : a < θ
    · refine ⟨0, Or.inl rfl, (a + min b θ) / 2, ⟨?_, ?_⟩, ?_, ?_⟩
      · have : a < min b θ := lt_min hab hθ
        linarith
      · have : min b θ ≤ b := min_le_left _ _
        have : a < min b θ := lt_min hab hθ
        linarith
      · show u2 θ 0 < _
        norm_num [u2]
        have : a < min b θ := lt_min hab hθ
        linarith
      · show _ < v2 θ 0
        norm_num [v2]
        have : min b θ ≤ θ := min_le_right _ _
        have : a < min b θ := lt_min hab hθ
        linarith
    · refine ⟨1, Or.inr rfl, (a + b) / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · show u2 θ 1 < _
        simp only [u2, one_ne_zero, ↓reduceIte]
        linarith [not_lt.1 hθ]
      · show _ < v2 θ 1
        simp only [v2, one_ne_zero, ↓reduceIte]
        linarith

theorem fd_self (a : Curve) : a.fd a = 0 := by
  rw [← dist_eq_fd]
  exact dist_self a

theorem part_start (c : Curve) (a b : ℝ) : (c.part a b).start = c.run a := by
  have hc : ContinuousOn (fun s => c.run (a + (b - a) * s)) I :=
    ((N17_2Window.continuous_run c).comp
      (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  unfold Curve.part
  rw [start_ofFun hc]
  simp

theorem part_finish (c : Curve) (a b : ℝ) : (c.part a b).finish = c.run b := by
  unfold Curve.part
  have hc : ContinuousOn (fun s => c.run (a + (b - a) * s)) I :=
    ((N17_2Window.continuous_run c).comp
      (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  show (Curve.ofRaw _).finish = _
  rw [finish_ofRaw]
  rw [N1_2.ofFun_spec hc 1]
  show c.run (a + (b - a) * 1) = c.run b
  ring_nf

/-- **A curve is the join of a cut and its tail.** -/
theorem join_part (c : Curve) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (hL : 0 < N1_1.Lc c)
    (h1 : c.run τ ≠ c.run 1) : Curve.join (c.part 0 τ) (c.part τ 1) = c := by
  have hτI : τ ∈ I := ⟨hτ.1.le, hτ.2.le⟩
  set a := c.part 0 τ with hadef
  set b := c.part τ 1 with hbdef
  have hab : a.finish = b.start := by rw [part_finish, part_start]
  have hb : b.start ≠ b.finish := by rw [part_start, part_finish]; exact h1
  have ha : ∃ x ∈ I, a.run x ≠ a.run 0 := by
    by_contra hcon
    push Not at hcon
    have hconst : ∀ u : I, u ≤ 1 → a.rep u = a.rep 0 := fun u _ => by
      rw [← N1_2.run_eq_rep, ← N1_2.run_eq_rep]
      exact hcon u u.2
    have hz : N1_1.Lc a = 0 := N6_2.clock_eq_zero_of_const hconst
    rw [hadef, N1_1.Lc_part c hτI] at hz
    rcases mul_eq_zero.1 hz with h | h
    · exact hτ.1.ne' h
    · exact hL.ne' h
  obtain ⟨θ, hθ0, hθ1, hpa, hpb⟩ := join_parts hab ha hb
  have hle : (Curve.join a b).fd c ≤ 0 := by
    refine N17_2Glue.fd_le_of_pieces (A := {0, 1}) (u := u2 θ) (v := v2 θ) (u' := u2 τ)
      (v' := v2 τ) (data2 hθ0 hθ1) (data2 hτ.1 hτ.2) (fun i hi j hj hij => ?_) fun i hi => ?_
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · simp [u2, v2]
      · simp [u2, v2]
      · exact absurd rfl hij
    · rcases hi with rfl | rfl
      · simp only [u2, v2, if_true]
        rw [hpa, fd_self]
      · simp only [u2, v2, one_ne_zero, ↓reduceIte]
        rw [hpb, fd_self]
  have hd : dist (Curve.join a b) c = 0 := le_antisymm (by rw [dist_eq_fd]; exact hle) dist_nonneg
  exact dist_eq_zero.1 hd

/-- **Item 3(a).** The reconstruction map recovers a curve from its cut and its tail. -/
theorem joinC_part (c : Curve) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (hL : 0 < N1_1.Lc c)
    (h1 : c.run τ ≠ c.run 1) : joinC (c.part 0 τ, c.part τ 1) = c := by
  rw [joinC_eq_join (by rw [part_finish, part_start]), join_part c hτ hL h1]

end IGBlueprint.Lib.N1_1J
