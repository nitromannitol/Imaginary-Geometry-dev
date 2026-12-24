import IGBlueprint.Lib.N78_MzqAna
import IGBlueprint.Lib.N78_MzqFun
import IGBlueprint.Lib.N78_MhdTrn
import IGBlueprint.Lib.N78_CrossPath

/-!
# Node 78.1, `SeenStep`: the two readings as Borel functions

`Seen`: the relation between (observation, line up to the stop) and (data, held crossing, prefix), for a fixed held path `X`, a fixed moving path `M` before the lens (up to its time
`ρ₀`), and given functions for the stub and the time. It is analytic (`seen_ana`) and has one value (`seen_uniq`), so it is a Borel function (`exists_V`).
`Rest`: the same for the rest of the moving crossing (`exists_T`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N78_Mzq
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.E3 IGBlueprint.Lib
open scoped IGBlueprint.Lib.N78_CcdFin
open IGBlueprint.Lib.N78_CcdFin (Pth pj fr)
open IGBlueprint.Lib.N78_CrossPath (mark)
open IGBlueprint.Lib.N77_1Fin (Ana)
open IGBlueprint.Lib.N79_1FedBev (run_meas)

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- The path `c` between two times. -/
def span (c : Curve) (a b t : ℝ) : Sph := c.run (a + (b - a) * t)

theorem span_cont (c : Curve) (a b : ℝ) : Continuous (span c a b) := (N17_2Window.continuous_run c).comp (by fun_prop)

/-- The point of the inner edge of colour `s`. -/
def mk (I : AnnularCut) (s : Bool) : ℂ := (mark I s : ℂ) * Complex.I

/-- The clauses which tie the codes `w` (two points of the base in the plane, the two lifts) to the values. -/
structure SeenAt (j : Bool) (X M : Curve) (ρ₀ : ℝ) (c : Prop) (st : OuterObservation × Curve → Curve) (lev : OuterObservation → ℝ)
    (y : OuterObservation × Curve) (v : (AnnularCut × Curve) × Curve) (w : (Sph × Sph) × (Pth × Pth)) : Prop where
  num : v.1.1.marked ∧ v.1.1.separated ∧ v.1.1.stubMark
  data : v.1.1.outer = y.1 ∧ v.1.1.stub = st y ∧ v.1.1.time = lev y.1
  held : v.1.1.logPoint (mk v.1.1 j) = w.1.1
  move : v.1.1.logPoint (mk v.1.1 (!j)) = w.1.2
  lift : Lft v.1.1 (span X (X.firstTime {w.1.1}) (X.firstTime {p | fr v.1.1 p = 0})) w.2.1
  start : w.2.1 0 = mk v.1.1 j
  land : v.1.1.edgeAngle (w.2.1 1).im - fullTurn * v.1.1.outer.offsets j ∈ v.1.1.outer.receivers j
  cross : v.1.2 = crv w.2.1
  start' : w.2.2 0 = mk v.1.1 (!j)
  lift' : (c ∨ ρ₀ ≤ M.firstTime {w.1.2}) ∧ (∀ t, w.2.2 t = w.2.2 0) ∨ ¬ (c ∨ ρ₀ ≤ M.firstTime {w.1.2}) ∧ Lft v.1.1 (span M (M.firstTime {w.1.2}) ρ₀) w.2.2
  pref : v.2 = crv w.2.2

variable {j : Bool} {X M : Curve} {ρ₀ : ℝ} {c : Prop} {st : OuterObservation × Curve → Curve} {lev : OuterObservation → ℝ}

def Seen (j : Bool) (X M : Curve) (ρ₀ : ℝ) (c : Prop) (st : OuterObservation × Curve → Curve) (lev : OuterObservation → ℝ)
    (z : (OuterObservation × Curve) × ((AnnularCut × Curve) × Curve)) : Prop := ∃ w, SeenAt j X M ρ₀ c st lev z.1 z.2 w

theorem ana_eq {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] {f g : Ω → Z} (hf : Measurable f) (hg : Measurable g) :
    Ana fun ω => f ω = g ω := by
  let _ := upgradeStandardBorel Z
  exact .of_meas (measurableSet_setOfPred.1 (measurableSet_eq_fun hf hg))

theorem mark_meas (s : Bool) : Measurable fun I : AnnularCut => mark I s := by
  cases s
  · exact Piece.measurable_driver
  · exact Piece.measurable_force

theorem time_meas : Measurable fun I : AnnularCut => I.time := by
  have h : Measurable fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force) := comap_measurable _
  exact h.snd.snd.fst

theorem seen_ana (hst : Measurable st) (hlev : Measurable lev) : Ana (Seen j X M ρ₀ c st lev) := by
  have s1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have s2 : StandardBorelSpace OuterObservation := Root802.outer_standard
  have s3 : StandardBorelSpace Pth := inferInstance
  have s4 : StandardBorelSpace Sph := inferInstance
  let Ω := ((OuterObservation × Curve) × ((AnnularCut × Curve) × Curve)) × ((Sph × Sph) × (Pth × Pth))
  have mI : Measurable fun z : Ω => z.1.2.1.1 := measurable_fst.snd.fst.fst
  have my : Measurable fun z : Ω => z.1.1 := measurable_fst.fst
  have q1 : Measurable fun z : Ω => z.2.1.1 := measurable_snd.fst.fst
  have q2 : Measurable fun z : Ω => z.2.1.2 := measurable_snd.fst.snd
  have b1 : Measurable fun z : Ω => z.2.2.1 := measurable_snd.snd.fst
  have b2 : Measurable fun z : Ω => z.2.2.2 := measurable_snd.snd.snd
  have mk' : ∀ s, Measurable fun z : Ω => mark z.1.2.1.1 s := fun s => (mark_meas s).comp mI
  have mkc : ∀ s, Measurable fun z : Ω => mk z.1.2.1.1 s := fun s => (Complex.measurable_ofReal.comp (mk' s)).mul_const _
  have ev0 : ∀ {b : Ω → Pth}, Measurable b → ∀ t : unitInterval, Measurable fun z => b z t := fun hb t => N78_CcdFin.ev_meas hb t
  have f1 : Measurable fun z : Ω => X.firstTime {z.2.1.1} := N78_CcdFin.ft_meas measurable_const q1
  have f2 : Measurable fun z : Ω => X.firstTime {p | fr z.1.2.1.1 p = 0} := N78_CcdFin.front_meas mI measurable_const
  have f3 : Measurable fun z : Ω => M.firstTime {z.2.1.2} := N78_CcdFin.ft_meas measurable_const q2
  have a1 := num_ana mI
  have a2 : Ana fun z : Ω => z.1.2.1.1.outer = z.1.1.1 ∧ z.1.2.1.1.stub = st z.1.1 ∧ z.1.2.1.1.time = lev z.1.1.1 :=
    (ana_eq (Piece.measurable_outer.comp mI) my.fst).and ((ana_eq (Piece.measurable_gc.comp mI) (hst.comp my)).and (ana_eq (time_meas.comp mI) (hlev.comp my.fst)))
  have a3 := pt_ana mI (mk' j) q1
  have a4 := pt_ana mI (mk' (!j)) q2
  have a5 := lft_ana mI (f := fun z : Ω => span X (X.firstTime {z.2.1.1}) (X.firstTime {p | fr z.1.2.1.1 p = 0})) (fun _ => span_cont _ _ _)
    (fun t => run_meas measurable_const (f1.add ((f2.sub f1).mul_const t))) b1
  have a6 := ana_eq (ev0 b1 0) (mkc j)
  have a7 := rcv_ana mI (Complex.measurable_im.comp (ev0 b1 1)) j
  have a8 := ana_eq (measurable_fst.snd.fst.snd : Measurable fun z : Ω => z.1.2.1.2) (crv_meas.comp b1)
  have a9 := ana_eq (ev0 b2 0) (mkc (!j))
  have hA : Measurable fun z : Ω => c ∨ ρ₀ ≤ M.firstTime {z.2.1.2} :=
    measurable_const.or (measurableSet_setOfPred.1 (measurableSet_le measurable_const f3))
  have hK : Measurable fun z : Ω => ∀ t, z.2.2.2 t = z.2.2.2 0 := by
    have h : MeasurableSet {z : Ω | ∀ t, dist (z.2.2.2 t) (z.2.2.2 0) ≤ 0} := N79_1FedBev.all_le
      (fun z => z.2.2.2.continuous.dist continuous_const) fun t => (ev0 b2 t).dist (ev0 b2 0)
    refine measurableSet_setOfPred.1 (h.congr ?_)
    ext z; exact forall_congr' fun t => dist_le_zero
  have a10 := lft_ana mI (f := fun z : Ω => span M (M.firstTime {z.2.1.2}) ρ₀) (fun _ => span_cont _ _ _)
    (fun t => run_meas measurable_const (f3.add ((measurable_const.sub f3).mul_const t))) b2
  have a11 := ana_or ((Ana.of_meas hA).and (.of_meas hK)) ((Ana.of_meas hA.not).and a10)
  have a12 := ana_eq (measurable_fst.snd.snd : Measurable fun z : Ω => z.1.2.2) (crv_meas.comp b2)
  refine (Ana.ex (P := fun z : Ω => SeenAt j X M ρ₀ c st lev z.1.1 z.1.2 z.2)
    ((a1.and (a2.and (a3.and (a4.and (a5.and (a6.and (a7.and (a8.and (a9.and (a11.and a12)))))))))).congr fun z => ?_)).congr fun z => Iff.rfl
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨h1, h2, h3.2, h4.2, h5.2, h6, h7.2, h8, h9, h10.imp id fun h => ⟨h.1, h.2.2⟩, h11⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨h1, h2, ⟨h1.1, h3⟩, ⟨h1.1, h4⟩, ⟨h1.1, h5⟩, h6, ⟨h1.1, h7⟩, h8, h9, h10.imp id fun h => ⟨h.1, h1.1, h.2⟩, h11⟩

/-- The numbers of a cut with given data, up to turns. -/
theorem cut_turn {I I' : AnnularCut} (n : Numbers I) (n' : Numbers I') (d : SameData I I') : ∃ k : ℤ, I' = turnCut I k := by
  have hm := modulusUnique I I' n n' d
  obtain ⟨k, hk⟩ := driverUnique I I' n n' d hm
  have hf : I'.force = (turnCut I k).force := forceUnique (turnCut I k) I' (numbers_turn n k) n' d hm hk
  refine ⟨k, ?_⟩
  obtain ⟨d1, d2, d3⟩ := d
  cases I'
  unfold turnCut at hf ⊢
  simp only at d1 d2 d3 hm hk hf
  rw [d1, d2, d3, hm, hk, hf]

theorem mk_turn (I : AnnularCut) (k : ℤ) (s : Bool) : mk (turnCut I k) s = mk I s + (k * fullTurn : ℝ) * Complex.I := by
  cases s
  · show ((I.driver + k * fullTurn : ℝ) : ℂ) * Complex.I = (I.driver : ℂ) * Complex.I + _
    push_cast; ring
  · show ((I.force + k * fullTurn : ℝ) : ℂ) * Complex.I = (I.force : ℂ) * Complex.I + _
    push_cast; ring

theorem turn_zero (I : AnnularCut) : turnCut I 0 = I := by unfold turnCut; simp

/-- **One value.** -/
theorem seen_uniq {y : OuterObservation × Curve} {v v' : (AnnularCut × Curve) × Curve} (h : Seen j X M ρ₀ c st lev (y, v)) (h' : Seen j X M ρ₀ c st lev (y, v')) :
    v = v' := by
  obtain ⟨⟨⟨q, r⟩, η, b⟩, H⟩ := h
  obtain ⟨⟨⟨q', r'⟩, η', b'⟩, H'⟩ := h'
  obtain ⟨⟨I, A⟩, B⟩ := v
  obtain ⟨⟨I', A'⟩, B'⟩ := v'
  obtain ⟨d1, d2, d3⟩ := H.data
  obtain ⟨d1', d2', d3'⟩ := H'.data
  obtain ⟨k, hk⟩ := cut_turn (I := I) (I' := I') H.num H'.num ⟨d1'.trans d1.symm, d2'.trans d2.symm, d3'.trans d3.symm⟩
  have hI : I.marked := H.num.1
  have hh := H.held; have hh' := H'.held; have hm := H.move; have hm' := H'.move
  have hl := H.lift; have hl' := H'.lift; have hs := H.start; have hs' := H'.start
  have hr := H.land; have hr' := H'.land
  dsimp only at hh hh' hm hm' hl hl' hs hs' hr hr' hk
  subst hk
  have e : ∀ s, (turnCut I k).logPoint (mk (turnCut I k) s) = I.logPoint (mk I s) := fun s => by
    rw [mk_turn]; exact N78_LshFin.logPoint_per I k _
  rw [e, hh] at hh'
  rw [e, hm] at hm'
  subst hh' hm'
  have hl'' : Lft I (span X (X.firstTime {q}) (X.firstTime {p | fr I p = 0})) η' := ⟨hl'.strip, hl'.read, hl'.dense⟩
  obtain ⟨n, hn⟩ := hl''.shift hI hl
  have hT := N78_LshFin.turn_pos
  have hnk : n = k := by
    have h1 := hn 0
    rw [hs, hs', mk_turn] at h1
    have h2 := congrArg Complex.im (add_left_cancel h1)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at h2
    exact (Int.cast_injective (mul_right_cancel₀ hT.ne' h2)).symm
  subst hnk
  have k0 : n = 0 := by
    refine no_turn hI hr ?_
    have h1 : (η' 1).im = (η 1).im + fullTurn * n := by rw [hn 1]; simp [mul_comm]
    rw [h1] at hr'; exact hr'
  subst k0
  rw [turn_zero] at H' ⊢
  have e1 : η' = η := ContinuousMap.ext fun t => by rw [hn t]; simp
  have hb : b' = b := by
    have h0 : b' 0 = b 0 := H'.start'.trans H.start'.symm
    rcases H.lift' with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases H'.lift' with ⟨a1', a2'⟩ | ⟨a1', a2'⟩
    · exact ContinuousMap.ext fun t => (a2' t).trans (h0.trans (a2 t).symm)
    · exact absurd a1 a1'
    · exact absurd a1' a1
    · exact Lft.same hI a2' a2 h0
  have c1 : A = crv η := H.cross
  have c2 : A' = crv η' := H'.cross
  have c3 : B = crv b := H.pref
  have c4 : B' = crv b' := H'.pref
  rw [c1, c2, c3, c4, e1, hb]

theorem value_std : StandardBorelSpace ((AnnularCut × Curve) × Curve) := by
  have s1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have s2 : StandardBorelSpace AnnularCut := IGBlueprint.Lib.N78_Mhd.cut_standard
  infer_instance

/-- **The reading `V`.** -/
theorem exists_V (j : Bool) (X M : Curve) (ρ₀ : ℝ) (c : Prop) (hst : Measurable st) (hlev : Measurable lev) :
    ∃ V : OuterObservation × Curve → (AnnularCut × Curve) × Curve,
    Measurable V ∧ ∀ y v, Seen j X M ρ₀ c st lev (y, v) → V y = v := by
  have s1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have s2 : StandardBorelSpace OuterObservation := Root802.outer_standard
  have := value_std
  have : Nonempty ((AnnularCut × Curve) × Curve) := by
    let o : OuterObservation := ⟨(Curve.const pole, Curve.const pole), fun _ => (0, 0), [], fun _ => 0, fun _ => 0, fun _ => (0, 0)⟩
    exact ⟨((⟨o, Curve.const pole, 0, 0, 0, 0⟩, Curve.const pole), Curve.const pole)⟩
  exact fn_of (seen_ana hst hlev) fun _ _ _ => seen_uniq

/-! ### The rest -/

/-- `b` is the lift of `c`, seen by `g`, which starts at the point `e`. -/
def Rest (g : Sph → Sph) (z : ((AnnularCut × Sph) × Curve) × Curve) : Prop :=
  ∃ β : Pth, (z.1.1.1.marked ∧ Lft z.1.1.1 (fun t => g (z.1.2.run t)) β) ∧ pt (β 0) = z.1.1.2 ∧ z.2 = crv β

theorem exists_T {g : Sph → Sph} (hg : Continuous g) : ∃ T : (AnnularCut × Sph) × Curve → Curve, Measurable T ∧ ∀ y b, Rest g (y, b) → T y = b := by
  have s1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have s2 : StandardBorelSpace AnnularCut := IGBlueprint.Lib.N78_Mhd.cut_standard
  have s3 : StandardBorelSpace Pth := inferInstance
  have s4 : StandardBorelSpace Sph := inferInstance
  have : Nonempty Curve := ⟨Curve.const pole⟩
  refine fn_of (R := Rest g) (.ex (P := fun z : (((AnnularCut × Sph) × Curve) × Curve) × Pth => (z.1.1.1.1.marked ∧ Lft z.1.1.1.1 (fun t => g (z.1.1.2.run t)) z.2) ∧
    pt (z.2 0) = z.1.1.1.2 ∧ z.1.2 = crv z.2) ?_) ?_
  · refine (lft_ana measurable_fst.fst.fst.fst (f := fun z : (((AnnularCut × Sph) × Curve) × Curve) × Pth => fun t => g (z.1.1.2.run t))
      (fun z => hg.comp (N17_2Window.continuous_run _)) (fun t => hg.measurable.comp (run_meas measurable_fst.fst.snd measurable_const)) measurable_snd).and
      ((ana_eq (Piece.GACross.continuous_pt.measurable.comp (N78_CcdFin.ev_meas measurable_snd 0)) measurable_fst.fst.fst.snd).and
        (ana_eq measurable_fst.snd (crv_meas.comp measurable_snd)))
  · rintro ⟨⟨I, e⟩, c⟩ b b' ⟨β, ⟨h1, h2⟩, h3, h4⟩ ⟨β', ⟨-, h2'⟩, h3', h4'⟩
    have h5 : β = β' := Lft.same h1 h2 h2' (OnePoint.coe_injective (h3.trans h3'.symm))
    exact h4.trans ((congrArg crv h5).trans h4'.symm)

end IGBlueprint.Lib.N78_Mzq
end
