import IGBlueprint.Lib.N76_4LChart
import IGBlueprint.Lib.N76_4Defs
import IGBlueprint.Lib.N76_4Geom
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.HydroBdry

/-!
# Node 76.4: from the welded chart to the diagonal weld

`assemble`: a welded chart with a removable seam gives the diagonal weld of the window. The seam is
rescaled so that it passes through `1` at its midpoint; the curve is its class, whose constant-clock
representative is the seam after an increasing change of time. The geometry of each bead comes from
the logarithm of its disc map. The window must have no first and no last bead (`hopen`): the walls
of a bead start and end strictly inside the time interval of the curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N76_4Rigid
open IGBlueprint.Lib.N76_4Geom (Wit sel path lo hi bk kp chart dom disk Geom bead geometry_of_geom)

namespace Assemble

local notation "I" => unitInterval

/-! ### The cumulative function of a measure with no atoms which charges open sets -/

theorem cdf_facts (ν : Measure ℝ) [IsFiniteMeasure ν] (hat : ∀ x, ν {x} = 0)
    (hop : ∀ B : Set ℝ, IsOpen B → B.Nonempty → 0 < ν B) (m : ℝ → ℝ)
    (hm : ∀ x, m x = ν.real (Iic x)) :
    Continuous m ∧ StrictMono m ∧ Tendsto m atBot (𝓝 0) ∧ Tendsto m atTop (𝓝 (ν.real univ)) ∧
    range m = Ioo 0 (ν.real univ) := by
  have hna : NullSingletonClass ν := ⟨hat⟩
  have hm' : m = fun x => ν.real (Iic x) := funext hm
  have hsm : StrictMono m := by
    intro x y h
    have e : ν.real (Iic y) = ν.real (Iic x) + ν.real (Ioc x y) := by
      rw [← measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
        Iic_union_Ioc_eq_Iic h.le]
    have hp : 0 < ν (Ioc x y) :=
      lt_of_lt_of_le (hop _ isOpen_Ioo (nonempty_Ioo.2 h)) (measure_mono Ioo_subset_Ioc_self)
    have : 0 < ν.real (Ioc x y) := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
    rw [hm, hm, e]
    linarith
  have hc : Continuous m := by
    have e : m = fun x => m 0 + ∫ _ in (0:ℝ)..x, (1:ℝ) ∂ν := by
      funext x
      rw [intervalIntegral.integral_const', smul_eq_mul, mul_one, hm, hm]
      rcases le_total 0 x with h | h
      · rw [Ioc_eq_empty_of_le h, measureReal_empty, sub_zero,
          ← measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, Iic_union_Ioc_eq_Iic h]
      · rw [Ioc_eq_empty_of_le h, measureReal_empty, zero_sub]
        have : ν.real (Iic 0) = ν.real (Iic x) + ν.real (Ioc x 0) := by
          rw [← measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
            Iic_union_Ioc_eq_Iic h]
        linarith
    rw [e]
    exact continuous_const.add (intervalIntegral.continuous_primitive
      (fun _ _ => intervalIntegrable_const) 0)
  have htop : Tendsto m atTop (𝓝 (ν.real univ)) := by
    rw [hm']
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Iic_atTop ν)
  have hbot : Tendsto m atBot (𝓝 0) := by
    rw [hm']
    have h := tendsto_measure_iInter_atBot (μ := ν) (s := fun x : ℝ => Iic x)
      (fun _ => measurableSet_Iic.nullMeasurableSet) (fun _ _ h => Iic_subset_Iic.2 h)
      ⟨0, measure_ne_top _ _⟩
    have e : (⋂ x : ℝ, Iic x) = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      have := mem_iInter.1 hy (y - 1)
      rw [mem_Iic] at this
      linarith
    rw [e, measure_empty] at h
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simpa [Function.comp_def, Measure.real] using this
  refine ⟨hc, hsm, hbot, htop, ?_⟩
  ext c
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨?_, ?_⟩
    · have h0 : 0 ≤ m (x - 1) := by rw [hm]; exact measureReal_nonneg
      exact lt_of_le_of_lt h0 (hsm (by linarith))
    · have h1 : m (x + 1) ≤ ν.real univ := by
        rw [hm]; exact measureReal_mono (subset_univ _)
      exact lt_of_lt_of_le (hsm (by linarith)) h1
  · intro h
    obtain ⟨x1, h1⟩ := (hbot.eventually (gt_mem_nhds h.1)).exists
    obtain ⟨x2, h2⟩ := (htop.eventually (lt_mem_nhds h.2)).exists
    exact intermediate_value_univ x1 x2 hc ⟨h1.le, h2.le⟩

theorem cdf_push (ν : Measure ℝ) [IsFiniteMeasure ν] (m : ℝ → ℝ)
    (hm : ∀ x, m x = ν.real (Iic x)) (hc : Continuous m) (hs : StrictMono m)
    (hr : range m = Ioo 0 (ν.real univ)) :
    ν.map m = volume.restrict (Ioo 0 (ν.real univ)) := by
  refine Measure.ext_of_Iic _ _ fun c => ?_
  rw [Measure.map_apply hc.measurable measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  have hmem : ∀ x, m x ∈ Ioo 0 (ν.real univ) := fun x => hr ▸ mem_range_self x
  rcases le_or_gt c 0 with h0 | h0
  · have e1 : m ⁻¹' Iic c = ∅ := eq_empty_of_forall_notMem fun x hx =>
      absurd (lt_of_lt_of_le (hmem x).1 (le_trans hx h0)) (lt_irrefl _)
    have e2 : Iic c ∩ Ioo 0 (ν.real univ) = ∅ := eq_empty_of_forall_notMem fun x hx =>
      absurd (lt_of_lt_of_le hx.2.1 (le_trans hx.1 h0)) (lt_irrefl _)
    rw [e1, e2, measure_empty, measure_empty]
  rcases lt_or_ge c (ν.real univ) with h1 | h1
  · obtain ⟨x, hx⟩ : c ∈ range m := by rw [hr]; exact ⟨h0, h1⟩
    have e1 : m ⁻¹' Iic c = Iic x := by
      ext y; rw [mem_preimage, mem_Iic, mem_Iic, ← hx, hs.le_iff_le]
    have e2 : Iic c ∩ Ioo 0 (ν.real univ) = Ioc 0 c := by
      ext y
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, lt_of_le_of_lt h.2 h1⟩⟩
    rw [e1, e2, Real.volume_Ioc, sub_zero, ← hx, hm, ofReal_measureReal]
  · have e1 : m ⁻¹' Iic c = univ := eq_univ_of_forall fun x => le_trans (hmem x).2.le h1
    have e2 : Iic c ∩ Ioo 0 (ν.real univ) = Ioo 0 (ν.real univ) :=
      inter_eq_right.2 fun y hy => le_trans hy.2.le h1
    rw [e1, e2, Real.volume_Ioo, sub_zero, ofReal_measureReal]

/-! ### Logarithms on the closed half plane -/

theorem T_closure_half :
    IGBlueprint.Lib.HydroBdry.T '' closure half = pt '' closedBall (0:ℂ) 1 := by
  rw [Homeomorph.image_closure, IGBlueprint.Lib.HydroBdry.T_image_half]
  have hcl : IsClosed (pt '' closedBall (0:ℂ) 1) :=
    ((isCompact_closedBall _ _).image pt_continuous).isClosed
  refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall) hcl) ?_
  rw [← closure_ball (0:ℂ) one_ne_zero]
  exact image_closure_subset_closure_image pt_continuous

theorem K_log (g : Sph → ℂ) (hg : ContinuousOn g (closure half))
    (h0 : ∀ x ∈ closure half, g x ≠ 0) (x0 : closure half) (e0 : ℂ)
    (he : Complex.exp e0 = g x0) :
    ∃ Λ : C(closure half, ℂ), Λ x0 = e0 ∧ ∀ x : closure half, Complex.exp (Λ x) = g x := by
  set S := IGBlueprint.Lib.HydroBdry.T
  have hmem : ∀ x ∈ closure half, ∃ w ∈ closedBall (0:ℂ) 1, pt w = S x := by
    intro x hx
    have : S x ∈ pt '' closedBall (0:ℂ) 1 := T_closure_half ▸ mem_image_of_mem S hx
    exact this
  have hinv : ∀ w ∈ closedBall (0:ℂ) 1, S.symm (pt w) ∈ closure half := by
    intro w hw
    have : pt w ∈ S '' closure half := T_closure_half ▸ mem_image_of_mem pt hw
    obtain ⟨x, hx, e⟩ := this
    rw [← e, S.symm_apply_apply]
    exact hx
  haveI := (convex_closedBall (0:ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  haveI := (convex_closedBall (0:ℂ) 1).locallyPathConnectedSpace
  have hgc : Continuous fun w : closedBall (0:ℂ) 1 => g (S.symm (pt w)) :=
    hg.comp_continuous (S.symm.continuous.comp (pt_continuous.comp continuous_subtype_val))
      fun w => hinv w w.2
  obtain ⟨w0, hw0, ew0⟩ := hmem x0 x0.2
  have hs0 : S.symm (pt w0) = x0 := by rw [ew0, S.symm_apply_apply]
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨_, hgc⟩ : C(closedBall (0:ℂ) 1, ℂ)) (a₀ := ⟨w0, hw0⟩) (e₀ := e0)
    (show Complex.exp e0 = g (S.symm (pt w0)) by rw [hs0]; exact he)
    (fun w => h0 _ (hinv w w.2))
  have hval : ∀ x ∈ closure half, pt (value (S x)) = S x ∧ value (S x) ∈ closedBall (0:ℂ) 1 := by
    intro x hx
    obtain ⟨w, hw, e⟩ := hmem x hx
    rw [← e, value_pt]
    exact ⟨rfl, hw⟩
  have hvc : Continuous fun x : closure half => value (S x) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.2 ?_
    have : ((↑) : ℂ → OnePoint ℂ) ∘ (fun x : closure half => value (S x))
        = fun x : closure half => S x := funext fun x => (hval x x.2).1
    rw [this]
    exact S.continuous.comp continuous_subtype_val
  refine ⟨⟨fun x => F ⟨value (S x), (hval x x.2).2⟩, F.continuous.comp
    (hvc.subtype_mk _)⟩, ?_, fun x => ?_⟩
  · have e : (⟨value (S x0), (hval x0 x0.2).2⟩ : closedBall (0:ℂ) 1) = ⟨w0, hw0⟩ :=
      Subtype.ext (by show value (S x0) = w0; rw [← ew0, value_pt])
    show F _ = e0
    rw [e]
    exact hF0
  · have := congrFun hF ⟨value (S x), (hval x x.2).2⟩
    refine this.trans ?_
    show g (S.symm (pt (value (S x)))) = g x
    rw [(hval x x.2).1, S.symm_apply_apply]

theorem holo_log {O : Set ℂ} (hO : IsOpen O) {Λ g : ℂ → ℂ} (hΛ : ContinuousOn Λ O)
    (hg : DifferentiableOn ℂ g O) (he : ∀ z ∈ O, Complex.exp (Λ z) = g z) :
    DifferentiableOn ℂ Λ O := by
  intro z1 hz1
  refine DifferentiableAt.differentiableWithinAt ?_
  have hΛc : ContinuousAt Λ z1 := hΛ.continuousAt (hO.mem_nhds hz1)
  have hgd : DifferentiableAt ℂ g z1 := hg.differentiableAt (hO.mem_nhds hz1)
  have hg0 : g z1 ≠ 0 := he z1 hz1 ▸ Complex.exp_ne_zero _
  have h1 : DifferentiableAt ℂ (fun z => Λ z1 + Complex.log (g z / g z1)) z1 := by
    refine (differentiableAt_const _).add ((hgd.div_const _).clog ?_)
    rw [div_self hg0]
    exact Complex.one_mem_slitPlane
  refine h1.congr_of_eventuallyEq ?_
  have him : ∀ᶠ z in 𝓝 z1, |(Λ z - Λ z1).im| < π := by
    have : Tendsto (fun z => |(Λ z - Λ z1).im|) (𝓝 z1) (𝓝 |(Λ z1 - Λ z1).im|) :=
      (Complex.continuous_im.continuousAt.comp (hΛc.sub continuousAt_const)).abs
    rw [sub_self, Complex.zero_im, abs_zero] at this
    exact this.eventually (gt_mem_nhds Real.pi_pos)
  filter_upwards [hO.mem_nhds hz1, him] with z hz h
  have e : g z / g z1 = Complex.exp (Λ z - Λ z1) := by
    rw [Complex.exp_sub, he z hz, he z1 hz1]
  rw [e, Complex.log_exp (abs_lt.1 h).1 (abs_lt.1 h).2.le]
  ring

/-- A continuous function with exponential `1` is constant. -/
theorem const_of_exp {f : ℝ → ℂ} (hf : Continuous f) (h : ∀ t, Complex.exp (f t) = 1)
    (t t' : ℝ) : f t = f t' := by
  have hc : (range fun n : ℤ => (n:ℂ) * (2 * π * Complex.I)).Countable := countable_range _
  have hsub : range f ⊆ range fun n : ℤ => (n:ℂ) * (2 * π * Complex.I) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h t)
    exact ⟨n, hn.symm⟩
  exact hc.isTotallyDisconnected _ hsub (isPreconnected_range hf) (mem_range_self t)
    (mem_range_self t')

/-! ### A pinch relation which moves the logarithm by one turn upwards -/

theorem no_turn {R : ℝ → ℝ → Prop} {S : Set ℝ} {f : ℝ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hf : InjOn f S) (hstep : ∀ x y, R x y → (x ∈ S ↔ y ∈ S) ∧ (x ∈ S → f y = f x + c))
    {v w : ℝ} (hv : v ∈ S) (h : Relation.EqvGen R v w) (hfw : f w = f v - c)
    (hsnd : ∀ x, ¬ R x v) : False := by
  set Q : ℝ → Prop := fun z => z ∈ S ∧ ∃ k : ℕ, f z = f v + k * c with hQ
  have key : ∀ x y, Relation.EqvGen R x y → (Q x ↔ Q y) := by
    intro x y hxy
    induction hxy with
    | rel x y r =>
      constructor
      · rintro ⟨hx, k, hk⟩
        refine ⟨(hstep x y r).1.1 hx, k+1, ?_⟩
        rw [(hstep x y r).2 hx, hk]
        push_cast
        ring
      · rintro ⟨hy, k, hk⟩
        have hx := (hstep x y r).1.2 hy
        have e := (hstep x y r).2 hx
        cases k with
        | zero =>
          rw [Nat.cast_zero, zero_mul, add_zero] at hk
          exact absurd (hf hy hv hk ▸ r) (hsnd x)
        | succ k =>
          refine ⟨hx, k, ?_⟩
          rw [hk] at e
          push_cast at e
          linear_combination -e
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  obtain ⟨_, k, hk⟩ := (key v w h).1 ⟨hv, 0, by simp⟩
  rw [hfw] at hk
  have : ((k:ℂ) + 1) * c = 0 := by linear_combination -hk
  rcases mul_eq_zero.1 this with h0 | h0
  · exact Nat.cast_add_one_ne_zero k h0
  · exact hc h0

theorem sel_pair {X : Type*} (f : Side → X) (s : Side) : sel (f .left, f .right) s = f s := by
  cases s <;> rfl

theorem geom_edge (s : Side) (x : ℝ) :
    IGBlueprint.Lib.N76_4Geom.edge s x = ((IGBlueprint.Lib.N76_4Rigid.edge s x : ℝ) : ℂ) := by
  unfold IGBlueprint.Lib.N76_4Geom.edge IGBlueprint.Lib.N76_4Rigid.edge sgn
  rw [Complex.exp_add]
  split
  · rw [Complex.exp_pi_mul_I]
    push_cast
    ring
  · push_cast
    simp

end Assemble

/-- In a welded wedge with positive distinct times there is no first bead: the walls of a first
bead start strictly above time `0`, so the clock of the shore would be constant there. -/
theorem no_first (γ : ℝ) (D : BeadSequence) (A : Curve) (hw : weldedSeam γ D A)
    (hgeo : ∀ n, (D n).2.geometry A) (hinj : Function.Injective fun n => (D n).1)
    (hpos : ∀ n, 0 < (D n).1) (n : ℕ) : ∃ k, (D k).1 < (D n).1 := by
  by_contra hcon
  push_neg at hcon
  have hbank : ∀ k s, Continuous ((D k).2.bank s) ∧
      ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ ∀ y, (D k).2.bank s y ∈ Ioo a b := by
    intro k s
    obtain ⟨-, p, a, b, U, F, -, -, -, hab, -, -, -, -, -, -, -, hu⟩ := hgeo k
    obtain ⟨u, hu1, -, hur, hub, -⟩ := hu s
    have e : (D k).2.bank s = fun y => u (if s = .left then -y else y) := funext hub
    refine ⟨?_, a s, b s, (hab s).1, (hab s).2.1, (hab s).2.2, fun y => ?_⟩
    · rw [e]
      refine hu1.comp ?_
      split_ifs
      exacts [continuous_neg, continuous_id]
    · rw [e]
      exact hur ▸ mem_range_self _
  obtain ⟨-, a, b, ha, hab, hb, hmem⟩ := hbank n .left
  have hzero : alongShore γ (fun k => (D k).2) .left (Icc 0 a) = 0 := by
    unfold alongShore
    rw [Measure.sum_apply _ measurableSet_Icc, ENNReal.tsum_eq_zero]
    intro k
    rw [Measure.map_apply (hbank k .left).1.measurable measurableSet_Icc]
    have : (D k).2.bank .left ⁻¹' Icc 0 a = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      have h1 : (D k).2.bank .left y ≤ a := hy.2
      rcases eq_or_ne k n with rfl | hkn
      · exact absurd (hmem y).1 (not_lt.2 h1)
      · have hlt : (D n).1 < (D k).1 := lt_of_le_of_ne (hcon k) fun e => hkn (hinj e.symm)
        have h2 := hw.2.2.1.2 n k (hpos n) (hpos k) hlt .left 0 y
        exact absurd ((hmem 0).1.trans h2) (not_lt.2 h1)
    rw [this, measure_empty]
  have h0 := (hw.1 .left).2.1
  have h1 := h0 (a := 0) (b := a) ⟨le_rfl, zero_lt_one⟩ ⟨ha.le, hab.trans hb⟩ ha
  rw [(hw.1 .left).2.2.1] at h1
  unfold shoreClock at h1
  rw [hzero] at h1
  exact lt_irrefl _ h1

/-- The window of two welded wedges which share a bead has no first and no last bead. -/
theorem window_open (γ T : ℝ) (D : BeadSequence) {t1 t2 : ℝ} (ht1 : t1 ∈ Ioo 0 T)
    (ht2 : t2 ∈ Ioo 0 T)
    (D1 : BeadSequence) (A1 : Curve) (hw1 : weldedSeam γ D1 A1)
    (hgeo1 : ∀ k, (D1 k).2.geometry A1) (hinj1 : Function.Injective fun n => (D1 n).1)
    (hpos1 : ∀ n, 0 < (D1 n).1)
    (hm1 : ∃ e : {n | (D n).1 ∈ Ioo 0 t1} ≃ {n | (D1 n).1 ∈ Ioo 0 t1},
      ∀ n : {n | (D n).1 ∈ Ioo 0 t1},
        (D1 (e n)).1 = (D n).1 ∧ ∀ s, (D1 (e n)).2.length γ s = (D n).2.length γ s)
    (D2 : BeadSequence) (A2 : Curve) (hw2 : weldedSeam γ D2 A2)
    (hgeo2 : ∀ k, (D2 k).2.geometry A2) (hinj2 : Function.Injective fun n => (D2 n).1)
    (hpos2 : ∀ n, 0 < (D2 n).1)
    (hm2 : ∃ e : {n | (revBeads T D n).1 ∈ Ioo 0 t2} ≃ {n | (D2 n).1 ∈ Ioo 0 t2},
      ∀ n : {n | (revBeads T D n).1 ∈ Ioo 0 t2},
        (D2 (e n)).1 = (revBeads T D n).1 ∧
          ∀ s, (D2 (e n)).2.length γ s = (revBeads T D n).2.length γ s)
    (n : ℕ) (hn : (D n).1 ∈ Ioo (T - t2) t1) :
    ∀ m, (D m).1 ∈ Ioo 0 T →
      (∃ k, (D k).1 ∈ Ioo 0 (D m).1) ∧ (∃ k, (D k).1 ∈ Ioo (D m).1 T) := by
  intro m hm
  have hn0 : 0 < (D n).1 := lt_trans (sub_pos.2 ht2.2) hn.1
  have hnT : (D n).1 < T := lt_trans hn.2 ht1.2
  constructor
  · rcases lt_or_ge (D m).1 t1 with h | h
    · obtain ⟨e, he⟩ := hm1
      have hmJ : m ∈ {n | (D n).1 ∈ Ioo 0 t1} := ⟨hm.1, h⟩
      have em := (he ⟨m, hmJ⟩).1
      obtain ⟨j, hj⟩ := no_first γ D1 A1 hw1 hgeo1 hinj1 hpos1 (e ⟨m, hmJ⟩)
      rw [em] at hj
      have hjJ : j ∈ {n | (D1 n).1 ∈ Ioo 0 t1} := ⟨hpos1 j, hj.trans h⟩
      set k := e.symm ⟨j, hjJ⟩ with hk
      have ek := (he k).1
      rw [hk, e.apply_symm_apply] at ek
      refine ⟨k, k.2.1, ?_⟩
      rw [hk, ← ek]
      exact hj
    · exact ⟨n, hn0, lt_of_lt_of_le hn.2 h⟩
  · rcases lt_or_ge (T - (D m).1) t2 with h | h
    · obtain ⟨e, he⟩ := hm2
      have hmJ : m ∈ {n | (revBeads T D n).1 ∈ Ioo 0 t2} := ⟨sub_pos.2 hm.2, h⟩
      have em : (D2 (e ⟨m, hmJ⟩)).1 = T - (D m).1 := (he ⟨m, hmJ⟩).1
      obtain ⟨j, hj⟩ := no_first γ D2 A2 hw2 hgeo2 hinj2 hpos2 (e ⟨m, hmJ⟩)
      rw [em] at hj
      have hjJ : j ∈ {n | (D2 n).1 ∈ Ioo 0 t2} := ⟨hpos2 j, hj.trans h⟩
      set k := e.symm ⟨j, hjJ⟩ with hk
      have ek : (D2 (e k)).1 = T - (D k).1 := (he k).1
      rw [hk, e.apply_symm_apply, ← hk] at ek
      have hkpos : 0 < T - (D k).1 := k.2.1
      refine ⟨k, ?_, sub_pos.1 hkpos⟩
      linarith
    · exact ⟨n, by linarith [hn.1], hnT⟩

open Assemble in
theorem assemble (γ T ℓ : ℝ) (hT : 0 < T) (hℓ : 0 < ℓ) (D : BeadSequence)
    (htimes : InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T})
    (hside : ∀ s, sideMass γ D s (Ioo 0 T) = ENNReal.ofReal ℓ)
    (hmarks : ∀ n, (D n).1 ∈ Ioo 0 T → (D n).2.goodMark γ)
    (hopen : ∀ n, (D n).1 ∈ Ioo 0 T →
      (∃ k, (D k).1 ∈ Ioo 0 (D n).1) ∧ (∃ k, (D k).1 ∈ Ioo (D n).1 T))
    (α : unitInterval → Sph) (G : ℕ → Sph → Sph) (h : LWeld γ D T ℓ α G)
    (hloc : LocRem (pt ⁻¹' range α)) :
    ∃ A, diagonalWeld γ ℓ D T A ∧ SeamRemovable A.trace := by
  have _ := hT
  have P := h.pearls
  have h01 : (0:ℝ) ≤ 1 := zero_le_one
  set J : Set ℕ := {n | (D n).1 ∈ Ioo 0 T} with hJ
  obtain ⟨p, hpc, hpi, hpe, hpt⟩ := h.lift
  -- the seam on the line
  set αr : ℝ → Sph := fun z => α (projIcc 0 1 h01 z) with hαr
  have hαr_cont : Continuous αr := P.curve.comp continuous_projIcc
  have hαr_coe : ∀ t : unitInterval, αr t = α t := fun t => by
    simp only [αr, projIcc_val]
  have hαr_in : ∀ z ∈ Ioo (0:ℝ) 1, αr z = pt (Complex.exp (p z)) := by
    intro z hz
    have e : projIcc 0 1 h01 z = ⟨z, Ioo_subset_Icc_self hz⟩ :=
      projIcc_of_mem h01 (Ioo_subset_Icc_self hz)
    simp only [αr, e]
    exact hpe _ hz
  set c0 : ℂ := p (1/2) with hc0
  set z0 : ℂ := Complex.exp c0 with hz0d
  have hz0 : z0 ≠ 0 := Complex.exp_ne_zero _
  have hhalf : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set S : Sph ≃ₜ Sph := IGBlueprint.Lib.HydroBdry.mulH z0⁻¹ (inv_ne_zero hz0) with hS
  have hSpt : ∀ z, S (pt z) = pt (z0⁻¹ * z) := fun z => rfl
  have hSpole : S pole = pole := rfl
  -- the raw curve and its change of time
  set q : RawCurve := ⟨fun t => S (α t), S.continuous.comp P.curve⟩ with hq
  have hq0 : q 0 = pt 0 := by
    show S (α 0) = pt 0
    rw [h.start, hSpt, mul_zero]
  have hq1 : q 1 = pole := by
    show S (α 1) = pole
    rw [h.finish, hSpole]
  have hL : 0 < Curve.clock q 1 := by
    refine lt_of_le_of_ne (IGBlueprint.Lib.N4_3Rep.clock_nonneg _ _) fun e => ?_
    have := IGBlueprint.Lib.N4_3Rep.eq_of_clock_eq q (a := 0) (b := 1) zero_le_one
      (by rw [IGBlueprint.Lib.N4_3Rep.clock_zero, ← e])
    rw [hq0, hq1] at this
    exact pt_ne_pole 0 this
  have hPhiI : Function.Injective (IGBlueprint.Lib.N4_3Rep.Phi q) := by
    have key : ∀ a b : unitInterval, a < b →
        IGBlueprint.Lib.N4_3Rep.Phi q a ≠ IGBlueprint.Lib.N4_3Rep.Phi q b := by
      intro a b hab e
      have hcon : ∀ s ∈ Ioo (a:ℝ) b, s ∈ Ioo (0:ℝ) 1 ∧ S (αr s) = q a := by
        intro s hs
        have hs01 : s ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_lt a.2.1 hs.1, lt_of_lt_of_le hs.2 b.2.2⟩
        refine ⟨hs01, ?_⟩
        have := IGBlueprint.Lib.N1_1.const_of_Phi_eq hL hab.le e
          (t := ⟨s, Ioo_subset_Icc_self hs01⟩) ⟨hs.1.le, hs.2.le⟩
        rw [← this]
        show S (αr s) = S (α _)
        rw [← hαr_coe]
      have hab' : (a:ℝ) < b := hab
      obtain ⟨s1, hs1⟩ := nonempty_Ioo.2 hab'
      have hmap : MapsTo p (Ioo (a:ℝ) b)
          (range fun n : ℤ => p s1 + n * (2 * π * Complex.I)) := by
        intro s hs
        have e1 := (hcon s hs).2.trans (hcon s1 hs1).2.symm
        have e2 := pt_injective (S.injective (show S (pt (Complex.exp (p s)))
          = S (pt (Complex.exp (p s1))) by
            rw [← hαr_in s (hcon s hs).1, ← hαr_in s1 (hcon s1 hs1).1]; exact e1))
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e2
        exact ⟨n, hn.symm⟩
      have := hmap.countable_of_injOn (hpi.mono fun s hs => (hcon s hs).1) (countable_range _)
      exact absurd (Cardinal.Real.Ioo_countable_iff.1 this) (not_le.2 hab')
    intro a b e
    rcases lt_trichotomy a b with h' | h' | h'
    · exact absurd e (key a b h')
    · exact h'
    · exact absurd e.symm (key b a h')
  have hPhiS : StrictMono (IGBlueprint.Lib.N4_3Rep.Phi q) :=
    (IGBlueprint.Lib.N4_3Rep.Phi_mono q).strictMono_of_injective hPhiI
  set e : unitInterval ≃o unitInterval :=
    hPhiS.orderIsoOfSurjective _ (IGBlueprint.Lib.N4_3Rep.Phi_surj q hL) with he
  have he_apply : ∀ t, e t = IGBlueprint.Lib.N4_3Rep.Phi q t := fun t => rfl
  have he0 : e 0 = 0 := by rw [he_apply]; exact IGBlueprint.Lib.N4_3Rep.Phi_zero q hL
  have he1 : e 1 = 1 := by rw [he_apply]; exact IGBlueprint.Lib.N4_3Rep.Phi_one q hL
  have hes0 : e.symm 0 = 0 := by rw [e.symm_apply_eq, he0]
  have hes1 : e.symm 1 = 1 := by rw [e.symm_apply_eq, he1]
  have hec : Continuous e := e.toHomeomorph.continuous
  have hesc : Continuous e.symm := e.toHomeomorph.symm.continuous
  set Fr : ℝ → ℝ := fun x => (e (projIcc 0 1 h01 x) : ℝ) with hFr
  set κ : ℝ → ℝ := fun t => (e.symm (projIcc 0 1 h01 t) : ℝ) with hκ
  have hFr_cont : Continuous Fr := continuous_subtype_val.comp (hec.comp continuous_projIcc)
  have hκ_cont : Continuous κ := continuous_subtype_val.comp (hesc.comp continuous_projIcc)
  have hproj : ∀ x ∈ Icc (0:ℝ) 1, (projIcc 0 1 h01 x : ℝ) = x := fun x hx => by
    rw [projIcc_of_mem h01 hx]
  have hproj0 : projIcc 0 1 h01 0 = (0:unitInterval) := projIcc_left h01
  have hproj1 : projIcc 0 1 h01 1 = (1:unitInterval) := projIcc_right h01
  have hFr_sm : StrictMonoOn Fr (Icc 0 1) := by
    intro x hx y hy hxy
    refine e.strictMono ?_
    show (projIcc 0 1 h01 x : ℝ) < projIcc 0 1 h01 y
    rwa [hproj x hx, hproj y hy]
  have hκ_sm : StrictMonoOn κ (Icc 0 1) := by
    intro x hx y hy hxy
    refine e.symm.strictMono ?_
    show (projIcc 0 1 h01 x : ℝ) < projIcc 0 1 h01 y
    rwa [hproj x hx, hproj y hy]
  have hFr0 : Fr 0 = 0 := by simp only [Fr, hproj0, he0]; rfl
  have hFr1 : Fr 1 = 1 := by simp only [Fr, hproj1, he1]; rfl
  have hκ0 : κ 0 = 0 := by simp only [κ, hproj0, hes0]; rfl
  have hκ1 : κ 1 = 1 := by simp only [κ, hproj1, hes1]; rfl
  have hFrI : ∀ x, Fr x ∈ Icc (0:ℝ) 1 := fun x => (e _).2
  have hκI : ∀ x, κ x ∈ Icc (0:ℝ) 1 := fun x => (e.symm _).2
  have hFrO : ∀ x ∈ Ioo (0:ℝ) 1, Fr x ∈ Ioo (0:ℝ) 1 := fun x hx =>
    ⟨hFr0 ▸ hFr_sm ⟨le_rfl, h01⟩ (Ioo_subset_Icc_self hx) hx.1,
      hFr1 ▸ hFr_sm (Ioo_subset_Icc_self hx) ⟨h01, le_rfl⟩ hx.2⟩
  have hκO : ∀ x ∈ Ioo (0:ℝ) 1, κ x ∈ Ioo (0:ℝ) 1 := fun x hx =>
    ⟨hκ0 ▸ hκ_sm ⟨le_rfl, h01⟩ (Ioo_subset_Icc_self hx) hx.1,
      hκ1 ▸ hκ_sm (Ioo_subset_Icc_self hx) ⟨h01, le_rfl⟩ hx.2⟩
  have hκFr : ∀ x ∈ Icc (0:ℝ) 1, κ (Fr x) = x := by
    intro x hx
    have : projIcc 0 1 h01 (Fr x) = e (projIcc 0 1 h01 x) := projIcc_val h01 _
    simp only [κ, this, e.symm_apply_apply]
    exact hproj x hx
  have hFrκ : ∀ x ∈ Icc (0:ℝ) 1, Fr (κ x) = x := by
    intro x hx
    have : projIcc 0 1 h01 (κ x) = e.symm (projIcc 0 1 h01 x) := projIcc_val h01 _
    simp only [Fr, this, e.apply_symm_apply]
    exact hproj x hx
  -- the curve
  set A : Curve := Curve.ofRaw q with hA
  have hrun : ∀ t : unitInterval, A.run t = S (α (e.symm t)) := by
    intro t
    have h1 : A.run t = A.rep t := by
      unfold Curve.run
      rw [dif_pos t.2]
    have h2 := IGBlueprint.Lib.N1_1.rep_ofRaw_Phi hL (e.symm t)
    rw [← he_apply, e.apply_symm_apply] at h2
    rw [h1]
    exact h2
  have hrunr : ∀ t ∈ Icc (0:ℝ) 1, A.run t = S (αr (κ t)) := by
    intro t ht
    have := hrun ⟨t, ht⟩
    have e1 : (e.symm ⟨t, ht⟩ : ℝ) = κ t := by simp only [κ, projIcc_of_mem h01 ht]
    rw [this, ← e1, hαr_coe]
  have hstart : A.start = pt 0 := by
    show A.run ((0:unitInterval):ℝ) = pt 0
    rw [hrun, hes0]
    exact hq0
  have hfinish : A.finish = pole := by
    show A.run ((1:unitInterval):ℝ) = pole
    rw [hrun, hes1]
    exact hq1
  have htrace : A.trace = S '' range α := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨_, mem_range_self _, (hrun ⟨t, ht⟩).symm⟩
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨e t, (e t).2, ?_⟩
      rw [hrun, e.symm_apply_apply]
  have hproper : A ∈ properCurves := by
    refine ⟨hstart, hfinish, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hb
    have hk := hκO t ht
    rw [hrunr t (Ioo_subset_Icc_self ht), hαr_in _ hk, hSpt] at hb
    rcases hb with hb | hb
    · exact (mul_ne_zero (inv_ne_zero hz0) (Complex.exp_ne_zero _)) (pt_injective hb)
    · exact pt_ne_pole _ hb
  have hbp : ∀ z, beadProjection A z = pt (Complex.exp z) := by
    intro z
    unfold beadProjection
    rw [if_neg (by rw [hstart]; exact pt_ne_pole 0)]
  -- the logarithm in the new time
  set Pt : ℝ → ℂ := fun t => p (κ t) - c0 with hPt
  have hPt_cont : ContinuousOn Pt (Ioo 0 1) :=
    (hpc.comp hκ_cont.continuousOn fun t ht => hκO t ht).sub continuousOn_const
  have hPt_inj : InjOn Pt (Ioo 0 1) := by
    intro t ht t' ht' hh
    have := hpi (hκO t ht) (hκO t' ht') (by simpa [Pt] using hh)
    exact hκ_sm.injOn (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht') this
  -- the masses
  set Lb : ℕ → Side → ℝ≥0∞ := fun n s => sideMass γ D s (Ioo 0 (D n).1) with hLb
  set ln : ℕ → Side → ℝ≥0∞ := fun n s => (D n).2.length γ s univ with hln
  have hgood : ∀ n ∈ J, ∀ s, (∀ x, (D n).2.length γ s {x} = 0) ∧
      (∀ B : Set ℝ, IsOpen B → B.Nonempty → 0 < (D n).2.length γ s B) ∧
      ln n s ∈ Ioo 0 ⊤ := by
    intro n hn s
    have H := ((hmarks n hn).2.2.2.2.2 s).2.2
    exact ⟨H.1.1, fun B hB hne => H.1.2 B (subset_univ _) hB hne, H.2⟩
  have hsplit : ∀ n ∈ J, ∀ s, sideMass γ D s (Ioc 0 (D n).1) = Lb n s + ln n s := by
    intro n hn s
    have key : ∀ k, (if (D k).1 ∈ Ioc 0 (D n).1 then (D k).2.length γ s univ else 0)
        = (if (D k).1 ∈ Ioo 0 (D n).1 then (D k).2.length γ s univ else 0)
          + (if k = n then ln n s else 0) := by
      intro k
      by_cases hk : k = n
      · subst hk
        have h1 : (D k).1 ∈ Ioc 0 (D k).1 := ⟨hn.1, le_rfl⟩
        have h2 : (D k).1 ∉ Ioo 0 (D k).1 := fun h => lt_irrefl _ h.2
        rw [if_pos h1, if_neg h2, if_pos rfl, zero_add]
      · rw [if_neg hk, add_zero]
        refine if_congr ⟨fun h1 => ⟨h1.1, lt_of_le_of_ne h1.2 fun e1 => hk ?_⟩,
          fun h1 => ⟨h1.1, h1.2.le⟩⟩ rfl rfl
        have hkJ : k ∈ J := ⟨h1.1, e1 ▸ hn.2⟩
        exact htimes hkJ hn e1
    have e1 : sideMass γ D s (Ioc 0 (D n).1) = ∑' k,
        ((if (D k).1 ∈ Ioo 0 (D n).1 then (D k).2.length γ s univ else 0)
          + (if k = n then ln n s else 0)) := by
      unfold sideMass
      exact tsum_congr fun k => by convert key k
    rw [e1, ENNReal.tsum_add, tsum_ite_eq]
    congr 1
    simp only [Lb, sideMass]
    exact tsum_congr fun k => by split_ifs <;> rfl
  have hmono : ∀ (s : Side) {X Y : Set ℝ}, X ⊆ Y → sideMass γ D s X ≤ sideMass γ D s Y := by
    intro s X Y hXY
    refine ENNReal.tsum_le_tsum fun k => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hXY h1) h2
    · exact zero_le
    · exact le_rfl
  have hfin : ∀ s (X : Set ℝ), X ⊆ Ioo 0 T → sideMass γ D s X ≠ ⊤ := fun s X hX =>
    ne_top_of_le_ne_top (hside s ▸ ENNReal.ofReal_ne_top) (hmono s hX)
  have hone : ∀ k s (X : Set ℝ), (D k).1 ∈ X → ln k s ≤ sideMass γ D s X := by
    intro k s X hk
    refine le_trans ?_ (ENNReal.le_tsum k)
    rw [if_pos hk]
  set An : ℕ → Side → ℝ := fun n s => (Lb n s).toReal with hAn
  set Ln : ℕ → Side → ℝ := fun n s => (ln n s).toReal with hLn
  have hsub : ∀ n ∈ J, Ioc 0 (D n).1 ⊆ Ioo 0 T := fun n hn t ht =>
    ⟨ht.1, lt_of_le_of_lt ht.2 hn.2⟩
  have hsub' : ∀ n ∈ J, Ioo 0 (D n).1 ⊆ Ioo 0 T := fun n hn =>
    Ioo_subset_Ioc_self.trans (hsub n hn)
  have hAL : ∀ n ∈ J, ∀ s, (sideMass γ D s (Ioc 0 (D n).1)).toReal = An n s + Ln n s := by
    intro n hn s
    rw [hsplit n hn, ENNReal.toReal_add (hfin s _ (hsub' n hn)) (hgood n hn s).2.2.2.ne]
  have hLpos : ∀ n ∈ J, ∀ s, 0 < Ln n s := fun n hn s =>
    ENNReal.toReal_pos (hgood n hn s).2.2.1.ne' (hgood n hn s).2.2.2.ne
  have hApos : ∀ n ∈ J, ∀ s, 0 < An n s := by
    intro n hn s
    obtain ⟨k, hk⟩ := (hopen n hn).1
    have hkJ : k ∈ J := hsub' n hn hk
    refine ENNReal.toReal_pos (ne_of_gt ?_) (hfin s _ (hsub' n hn))
    exact lt_of_lt_of_le (hgood k hkJ s).2.2.1 (hone k s _ hk)
  have htot : ∀ s, (sideMass γ D s (Ioo 0 T)).toReal = ℓ := fun s => by
    rw [hside, ENNReal.toReal_ofReal hℓ.le]
  have hbelow : ∀ n ∈ J, ∀ s, An n s + Ln n s < ℓ := by
    intro n hn s
    obtain ⟨k, hk⟩ := (hopen n hn).2
    have hkJ : k ∈ J := ⟨lt_trans hn.1 hk.1, hk.2⟩
    have h1 : sideMass γ D s (Ioc 0 (D n).1) + ln k s ≤ sideMass γ D s (Ioo 0 T) := by
      have h2 := hsplit k hkJ s
      have h3 : sideMass γ D s (Ioc 0 (D n).1) ≤ Lb k s :=
        hmono s fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hk.1⟩
      calc _ ≤ Lb k s + ln k s := add_le_add h3 le_rfl
        _ = sideMass γ D s (Ioc 0 (D k).1) := h2.symm
        _ ≤ _ := hmono s (hsub k hkJ)
    have h4 := ENNReal.toReal_mono (hfin s _ Subset.rfl) h1
    rw [ENNReal.toReal_add (hfin s _ (hsub n hn)) (hgood k hkJ s).2.2.2.ne, hAL n hn, htot] at h4
    have := hLpos k hkJ s
    linarith [show (ln k s).toReal = Ln k s from rfl]
  -- the length measure of a side in the coordinate of the half plane
  set ν : ℕ → Side → Measure ℝ := fun n s => ((D n).2.length γ s).map (sgn s) with hν
  have hsgnm : ∀ s, Measurable (sgn s) := fun s => (sgn_continuous s).measurable
  have hνuniv : ∀ n s, ν n s univ = ln n s := fun n s => by
    simp only [ν, ln, Measure.map_apply (hsgnm s) MeasurableSet.univ, preimage_univ]
  have hmfacts : ∀ n ∈ J, ∀ s, ∃ m : ℝ → ℝ, (∀ x, m x = (ν n s).real (Iic x)) ∧
      Continuous m ∧ StrictMono m ∧ Tendsto m atBot (𝓝 0) ∧ Tendsto m atTop (𝓝 (Ln n s)) ∧
      range m = Ioo 0 (Ln n s) ∧ (ν n s).map m = volume.restrict (Ioo 0 (Ln n s)) := by
    intro n hn s
    haveI : IsFiniteMeasure (ν n s) := ⟨hνuniv n s ▸ (hgood n hn s).2.2.2⟩
    have hr : (ν n s).real univ = Ln n s := by rw [Measure.real, hνuniv]
    have hat : ∀ x, ν n s {x} = 0 := by
      intro x
      have : sgn s ⁻¹' {x} = {sgn s x} := by
        ext y
        exact ⟨fun (h : sgn s y = x) => by rw [mem_singleton_iff, ← h, sgn_sgn],
          fun (h : y = sgn s x) => by rw [mem_preimage, h, sgn_sgn, mem_singleton_iff]⟩
      simp only [ν, Measure.map_apply (hsgnm s) (measurableSet_singleton x), this]
      exact (hgood n hn s).1 _
    have hop : ∀ B : Set ℝ, IsOpen B → B.Nonempty → 0 < ν n s B := by
      intro B hB ⟨x, hx⟩
      simp only [ν, Measure.map_apply (hsgnm s) hB.measurableSet]
      exact (hgood n hn s).2.1 _ (hB.preimage (sgn_continuous s))
        ⟨sgn s x, by rwa [mem_preimage, sgn_sgn]⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := cdf_facts (ν n s) hat hop _ (fun _ => rfl)
    have h6 := cdf_push (ν n s) _ (fun _ => rfl) h1 h2 h5
    rw [hr] at h4 h5 h6
    exact ⟨_, fun _ => rfl, h1, h2, h3, h4, h5, h6⟩
  choose! m hm hmc hms hmbot hmtop hmr hmpush using hmfacts
  have hmass : ∀ n ∈ J, ∀ s x, (massOn γ D (Ioo 0 T) n s x).toReal = An n s + m n s x := by
    intro n hn s x
    haveI : IsFiniteMeasure (ν n s) := ⟨hνuniv n s ▸ (hgood n hn s).2.2.2⟩
    have hlenx : (D n).2.length γ s {y | sgn s y ≤ x} = ν n s (Iic x) := by
      simp only [ν, Measure.map_apply (hsgnm s) measurableSet_Iic]
      rfl
    have key : ∀ k, (if (D k).1 ∈ Ioo 0 T then (D k).2.length γ s
          (if k = n then {y | sgn s y ≤ x} else if (D k).1 < (D n).1 then univ else ∅) else 0)
        = (if (D k).1 ∈ Ioo 0 (D n).1 then (D k).2.length γ s univ else 0)
          + (if k = n then ν n s (Iic x) else 0) := by
      intro k
      by_cases hk : k = n
      · subst hk
        have h2 : (D k).1 ∉ Ioo 0 (D k).1 := fun h => lt_irrefl _ h.2
        rw [if_pos (show (D k).1 ∈ Ioo 0 T from hn), if_pos rfl, if_neg h2, if_pos rfl,
          zero_add, hlenx]
      · rw [if_neg hk, if_neg hk, add_zero]
        by_cases h1 : (D k).1 ∈ Ioo 0 (D n).1
        · rw [if_pos h1, if_pos (hsub' n hn h1), if_pos h1.2]
        · rw [if_neg h1]
          split_ifs with h2 h3
          · exact absurd ⟨h2.1, h3⟩ h1
          · exact measure_empty
          · rfl
    have : massOn γ D (Ioo 0 T) n s x = Lb n s + ν n s (Iic x) := by
      have e1 : massOn γ D (Ioo 0 T) n s x = ∑' k,
          ((if (D k).1 ∈ Ioo 0 (D n).1 then (D k).2.length γ s univ else 0)
            + (if k = n then ν n s (Iic x) else 0)) := by
        unfold massOn
        exact tsum_congr fun k => by convert key k
      rw [e1, ENNReal.tsum_add, tsum_ite_eq]
      congr 1
      simp only [Lb, sideMass]
      exact tsum_congr fun k => by split_ifs <;> rfl
    rw [this, ENNReal.toReal_add (hfin s _ (hsub' n hn)) (measure_ne_top _ _), hm n hn]
    rfl
  -- boundary values of the disc maps
  set z : ℕ → Side → ℝ → ℝ := fun n s x => (An n s + m n s x) / ℓ with hz
  have hmI : ∀ n ∈ J, ∀ s x, m n s x ∈ Ioo 0 (Ln n s) := fun n hn s x =>
    hmr n hn s ▸ mem_range_self x
  have hzI : ∀ n ∈ J, ∀ s x, z n s x ∈ Ioo (An n s / ℓ) ((An n s + Ln n s) / ℓ) := by
    intro n hn s x
    have := hmI n hn s x
    exact ⟨div_lt_div_of_pos_right (by linarith [this.1]) hℓ,
      div_lt_div_of_pos_right (by linarith [this.2]) hℓ⟩
  have hz01 : ∀ n ∈ J, ∀ s, 0 < An n s / ℓ ∧ (An n s + Ln n s) / ℓ < 1 ∧
      An n s / ℓ < (An n s + Ln n s) / ℓ := by
    intro n hn s
    refine ⟨div_pos (hApos n hn s) hℓ, ?_, ?_⟩
    · rw [div_lt_one hℓ]
      exact hbelow n hn s
    · exact div_lt_div_of_pos_right (by linarith [hLpos n hn s]) hℓ
  have hzO : ∀ n ∈ J, ∀ s x, z n s x ∈ Ioo (0:ℝ) 1 := fun n hn s x =>
    ⟨(hz01 n hn s).1.trans (hzI n hn s x).1, (hzI n hn s x).2.trans (hz01 n hn s).2.1⟩
  have hzc : ∀ n ∈ J, ∀ s, Continuous (z n s) := fun n hn s =>
    (continuous_const.add (hmc n hn s)).div_const _
  have hbd : ∀ n ∈ J, ∀ s x, G n (pt (IGBlueprint.Lib.N76_4Rigid.edge s x)) = αr (z n s x) := by
    intro n hn s x
    obtain ⟨v, hv, hv'⟩ := h.bdry n hn s x
    rw [hv, ← hαr_coe]
    congr 1
    rw [hmass n hn] at hv'
    simp only [z]
    rw [eq_div_iff hℓ.ne', mul_comm]
    exact hv'
  have hedge0 : ∀ s, Tendsto (fun x => IGBlueprint.Lib.N76_4Rigid.edge s x) atBot (𝓝 0) := by
    intro s
    have := (sgn_continuous s).continuousAt.tendsto.comp Real.tendsto_exp_atBot
    have e0 : sgn s 0 = 0 := by unfold sgn; split <;> simp
    rw [e0] at this
    exact this
  have hinfty : ∀ s, Tendsto (fun x => pt (IGBlueprint.Lib.N76_4Rigid.edge s x)) atTop
      (𝓝 pole) := by
    intro s
    have h1 : Tendsto (fun x => (IGBlueprint.Lib.N76_4Rigid.edge s x : ℂ)) atTop
        (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have : (fun x => ‖(IGBlueprint.Lib.N76_4Rigid.edge s x : ℂ)‖) = Real.exp := by
        funext x
        unfold IGBlueprint.Lib.N76_4Rigid.edge sgn
        rw [Complex.norm_real]
        split <;> simp
      rw [this]
      exact Real.tendsto_exp_atTop
    have h3 : Tendsto (pt : ℂ → Sph) (coclosedCompact ℂ) (𝓝 pole) := OnePoint.tendsto_coe_infty
    rw [coclosedCompact_eq_cocompact] at h3
    exact h3.comp h1
  have hpin : ∀ n ∈ J, ∀ s x, pt (IGBlueprint.Lib.N76_4Rigid.edge s x : ℂ) ∈ closure half :=
    fun n _ s x => pt_closure_half (by simp)
  have h0mem : pt (0:ℂ) ∈ closure half := pt_closure_half (by simp)
  have hGa : ∀ n ∈ J, ∀ s, G n (pt 0) = αr (An n s / ℓ) := by
    intro n hn s
    have h1 : Tendsto (fun x => G n (pt (IGBlueprint.Lib.N76_4Rigid.edge s x))) atBot
        (𝓝 (G n (pt 0))) := by
      refine ((P.cont n hn) _ h0mem).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨?_, Eventually.of_forall fun x => hpin n hn s x⟩)
      exact (pt_continuous.tendsto _).comp
        ((Complex.continuous_ofReal.tendsto _).comp (hedge0 s))
    have h2 : Tendsto (fun x => αr (z n s x)) atBot (𝓝 (αr (An n s / ℓ))) := by
      refine (hαr_cont.tendsto _).comp ?_
      have := ((tendsto_const_nhds (x := An n s)).add (hmbot n hn s)).div_const ℓ
      rwa [add_zero] at this
    exact tendsto_nhds_unique h1 (h2.congr fun x => (hbd n hn s x).symm)
  have hGb : ∀ n ∈ J, ∀ s, G n pole = αr ((An n s + Ln n s) / ℓ) := by
    intro n hn s
    have h1 : Tendsto (fun x => G n (pt (IGBlueprint.Lib.N76_4Rigid.edge s x))) atTop
        (𝓝 (G n pole)) :=
      ((P.cont n hn) _ pole_closure_half).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hinfty s, Eventually.of_forall fun x => hpin n hn s x⟩)
    have h2 : Tendsto (fun x => αr (z n s x)) atTop (𝓝 (αr ((An n s + Ln n s) / ℓ))) := by
      refine (hαr_cont.tendsto _).comp ?_
      exact ((tendsto_const_nhds (x := An n s)).add (hmtop n hn s)).div_const ℓ
    exact tendsto_nhds_unique h1 (h2.congr fun x => (hbd n hn s x).symm)
  have hbdry_form : ∀ x ∈ closure half, x ∉ half → x = pt 0 ∨ x = pole ∨
      ∃ s t, x = pt (IGBlueprint.Lib.N76_4Rigid.edge s t : ℂ) := by
    intro x hx hxh
    rcases bdry_cases hx hxh with h' | ⟨r, rfl⟩
    · exact Or.inr (Or.inl h')
    rcases lt_trichotomy r 0 with hr | hr | hr
    · refine Or.inr (Or.inr ⟨.left, Real.log (-r), ?_⟩)
      unfold IGBlueprint.Lib.N76_4Rigid.edge sgn
      rw [if_pos rfl, Real.exp_log (by linarith), neg_neg]
    · subst hr
      exact Or.inl (by simp)
    · refine Or.inr (Or.inr ⟨.right, Real.log r, ?_⟩)
      unfold IGBlueprint.Lib.N76_4Rigid.edge sgn
      rw [if_neg (by decide), Real.exp_log hr]
  have hα0 : α 0 = pt 0 := h.start
  have hαO : ∀ v ∈ Ioo (0:ℝ) 1, αr v ≠ pt 0 ∧ αr v ≠ pole := by
    intro v hv
    rw [hαr_in v hv]
    exact ⟨fun h' => Complex.exp_ne_zero _ (pt_injective h'), pt_ne_pole _⟩
  have hGbd : ∀ n ∈ J, ∀ x ∈ closure half, x ∉ half → ∃ v ∈ Ioo (0:ℝ) 1, G n x = αr v := by
    intro n hn x hx hxh
    rcases hbdry_form x hx hxh with rfl | rfl | ⟨s, t, rfl⟩
    · exact ⟨_, ⟨(hz01 n hn .left).1, (hz01 n hn .left).2.2.trans (hz01 n hn .left).2.1⟩,
        hGa n hn .left⟩
    · exact ⟨_, ⟨(hz01 n hn .left).1.trans (hz01 n hn .left).2.2, (hz01 n hn .left).2.1⟩,
        hGb n hn .left⟩
    · exact ⟨_, hzO n hn s t, hbd n hn s t⟩
  have hGne : ∀ n ∈ J, ∀ x ∈ closure half, G n x ≠ pt 0 ∧ G n x ≠ pole := by
    intro n hn x hx
    by_cases hxh : x ∈ half
    · have hoff := P.off n hn x hxh
      have h1 : α 1 = pole := h.finish
      exact ⟨fun e' => hoff (e' ▸ hα0 ▸ mem_range_self _),
        fun e' => hoff (e' ▸ h1 ▸ mem_range_self _)⟩
    · obtain ⟨v, hv, e'⟩ := hGbd n hn x hx hxh
      exact e' ▸ hαO v hv
  have hGpt : ∀ n ∈ J, ∀ x ∈ closure half, pt (value (G n x)) = G n x ∧ value (G n x) ≠ 0 := by
    intro n hn x hx
    have := hGne n hn x hx
    obtain ⟨w, hw⟩ : ∃ w : ℂ, G n x = pt w := by
      cases hc : G n x using OnePoint.rec with
      | infty => exact absurd hc this.2
      | coe w => exact ⟨w, rfl⟩
    rw [hw, value_pt]
    exact ⟨rfl, fun h0 => this.1 (by rw [hw, h0])⟩
  -- the logarithm of each disc map
  have hPtz : ∀ v ∈ Ioo (0:ℝ) 1, Pt (Fr v) = p v - c0 := fun v hv => by
    simp only [Pt, hκFr v (Ioo_subset_Icc_self hv)]
  have hexpP : ∀ v ∈ Ioo (0:ℝ) 1, αr v = pt (Complex.exp (p v)) := hαr_in
  have hkp0 : (kp 0 : Sph) = pt 0 := IGBlueprint.Lib.N76_4Geom.kp_val (by simp)
  have hlog : ∀ n ∈ J, ∃ Λ : C(closure half, ℂ), Λ (kp 0) = Pt (Fr (An n .right / ℓ)) ∧
      ∀ x : closure half, Complex.exp (Λ x) = value (G n x) / z0 := by
    intro n hn
    have ha := hz01 n hn .right
    have haO : An n .right / ℓ ∈ Ioo (0:ℝ) 1 := ⟨ha.1, ha.2.2.trans ha.2.1⟩
    refine K_log (fun x => value (G n x) / z0) ?_ ?_ (kp 0) _ ?_
    · refine ContinuousOn.div_const ?_ _
      refine continuousOn_iff_continuous_domRestrict.2
        (OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.2 ?_)
      have : ((↑) : ℂ → OnePoint ℂ) ∘ (closure half).domRestrict (fun x => value (G n x))
          = (closure half).domRestrict (G n) := funext fun x => (hGpt n hn x x.2).1
      rw [this]
      exact continuousOn_iff_continuous_domRestrict.1 (P.cont n hn)
    · exact fun x hx => div_ne_zero (hGpt n hn x hx).2 hz0
    · rw [hPtz _ haO, Complex.exp_sub, hkp0, hGa n hn .right, hexpP _ haO, value_pt]
  choose! Λ hΛ0 hΛ using hlog
  -- the banks
  set a : ℕ → Side → ℝ := fun n s => Fr (An n s / ℓ) with ha
  set b : ℕ → Side → ℝ := fun n s => Fr ((An n s + Ln n s) / ℓ) with hb
  have hzz : ∀ n ∈ J, ∀ s, An n s / ℓ ∈ Ioo (0:ℝ) 1 ∧ (An n s + Ln n s) / ℓ ∈ Ioo (0:ℝ) 1 := by
    intro n hn s
    have h1 := hz01 n hn s
    exact ⟨⟨h1.1, h1.2.2.trans h1.2.1⟩, h1.1.trans h1.2.2, h1.2.1⟩
  have hab : ∀ n ∈ J, ∀ s, 0 < a n s ∧ a n s < b n s ∧ b n s < 1 := by
    intro n hn s
    refine ⟨(hFrO _ (hzz n hn s).1).1, ?_, (hFrO _ (hzz n hn s).2).2⟩
    exact hFr_sm (Ioo_subset_Icc_self (hzz n hn s).1) (Ioo_subset_Icc_self (hzz n hn s).2)
      (hz01 n hn s).2.2
  set u : ℕ → Side → ℝ → ℝ := fun n s x => Fr (z n s x) with hu
  have huc : ∀ n ∈ J, ∀ s, Continuous (u n s) := fun n hn s => hFr_cont.comp (hzc n hn s)
  have hus : ∀ n ∈ J, ∀ s, StrictMono (u n s) := by
    intro n hn s x y hxy
    refine hFr_sm (Ioo_subset_Icc_self (hzO n hn s x)) (Ioo_subset_Icc_self (hzO n hn s y)) ?_
    exact div_lt_div_of_pos_right (by linarith [hms n hn s hxy]) hℓ
  have huab : ∀ n ∈ J, ∀ s x, u n s x ∈ Ioo (a n s) (b n s) := by
    intro n hn s x
    have h1 := hzI n hn s x
    have h2 := Ioo_subset_Icc_self (hzO n hn s x)
    exact ⟨hFr_sm (Ioo_subset_Icc_self (hzz n hn s).1) h2 h1.1,
      hFr_sm h2 (Ioo_subset_Icc_self (hzz n hn s).2) h1.2⟩
  have hur : ∀ n ∈ J, ∀ s, range (u n s) = Ioo (a n s) (b n s) := by
    intro n hn s
    refine Subset.antisymm (range_subset_iff.2 (huab n hn s)) fun t ht => ?_
    have h1 := hzz n hn s
    have ht01 : t ∈ Ioo (0:ℝ) 1 := ⟨(hab n hn s).1.trans ht.1, ht.2.trans (hab n hn s).2.2⟩
    have hk1 : An n s / ℓ < κ t := by
      have := hκ_sm (hFrI _) (Ioo_subset_Icc_self ht01) ht.1
      rwa [hκFr _ (Ioo_subset_Icc_self h1.1)] at this
    have hk2 : κ t < (An n s + Ln n s) / ℓ := by
      have := hκ_sm (Ioo_subset_Icc_self ht01) (hFrI _) ht.2
      rwa [hκFr _ (Ioo_subset_Icc_self h1.2)] at this
    have hy : κ t * ℓ - An n s ∈ Ioo 0 (Ln n s) := by
      rw [div_lt_iff₀ hℓ] at hk1
      rw [lt_div_iff₀ hℓ] at hk2
      exact ⟨by linarith, by linarith⟩
    rw [← hmr n hn s] at hy
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, ?_⟩
    have : z n s x = κ t := by
      simp only [z, hx]
      field_simp
      ring
    simp only [u, this]
    exact hFrκ t (Ioo_subset_Icc_self ht01)
  have huPt : ∀ n ∈ J, ∀ s x, Pt (u n s x) = p (z n s x) - c0 := fun n hn s x =>
    hPtz _ (hzO n hn s x)
  -- the pinches
  set R : ℝ → ℝ → Prop := seamRelation γ D (Ioo 0 T) with hR
  set pl : ℝ → ℂ := fun x => p (x / ℓ) with hpl
  set V : Set ℝ := Ioo 0 ℓ with hV
  have hdivV : ∀ x ∈ V, x / ℓ ∈ Ioo (0:ℝ) 1 := fun x hx =>
    ⟨div_pos hx.1 hℓ, (div_lt_one hℓ).2 hx.2⟩
  have hplinj : InjOn pl V := by
    intro x hx y hy hxy
    have := hpi (hdivV x hx) (hdivV y hy) hxy
    exact (div_left_inj' hℓ.ne').1 this
  have hplc : ContinuousOn pl V :=
    hpc.comp (continuousOn_id.div_const _) fun x hx => hdivV x hx
  set Gen : Set (ℝ × ℝ) := {w | ∃ n, (D n).1 ∈ Ioo 0 T ∧
    (w = beadTotals γ D (Ioo 0 (D n).1) ∨ w = beadTotals γ D (Ioc 0 (D n).1))} with hGen
  have hRG : ∀ x y, R x y → (x, y) ∈ closure Gen := fun x y h' => h'
  have hle : ∀ s (X : Set ℝ), X ⊆ Ioo 0 T → (sideMass γ D s X).toReal ∈ Icc 0 ℓ := by
    intro s X hX
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    rw [← htot s]
    exact ENNReal.toReal_mono (hfin s _ Subset.rfl) (hmono s hX)
  have hRI : ∀ x y, R x y → x ∈ Icc 0 ℓ ∧ y ∈ Icc 0 ℓ := by
    intro x y h'
    have hsubG : Gen ⊆ Icc 0 ℓ ×ˢ Icc 0 ℓ := by
      rintro _ ⟨n, hn, rfl | rfl⟩
      · exact ⟨hle .left _ (hsub' n hn), hle .right _ (hsub' n hn)⟩
      · exact ⟨hle .left _ (hsub n hn), hle .right _ (hsub n hn)⟩
    exact closure_minimal hsubG (isClosed_Icc.prod isClosed_Icc) (hRG x y h')
  have hIα : ∀ x ∈ Icc 0 ℓ, x / ℓ ∈ unitInterval := fun x hx =>
    ⟨div_nonneg hx.1 hℓ.le, (div_le_one hℓ).2 hx.2⟩
  have hquot : ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ,
      (αr (x/ℓ) = αr (y/ℓ) ↔ Relation.EqvGen R x y) := by
    intro x hx y hy
    have := h.quot ⟨x/ℓ, hIα x hx⟩ ⟨y/ℓ, hIα y hy⟩
    rw [← hαr_coe, ← hαr_coe] at this
    simp only [mul_div_cancel₀ _ hℓ.ne'] at this
    exact this
  have hαV : ∀ x ∈ Icc 0 ℓ, (x ∈ V ↔ αr (x/ℓ) ≠ pt 0 ∧ αr (x/ℓ) ≠ pole) := by
    intro x hx
    constructor
    · exact fun h' => hαO _ (hdivV x h')
    · intro h'
      refine ⟨lt_of_le_of_ne hx.1 fun e' => h'.1 ?_, lt_of_le_of_ne hx.2 fun e' => h'.2 ?_⟩
      · rw [← e', zero_div]
        exact (hαr_coe 0).trans h.start
      · rw [e', div_self hℓ.ne']
        exact (hαr_coe 1).trans h.finish
  have hstep : ∀ x y, R x y →
      (x ∈ V ↔ y ∈ V) ∧ (x ∈ V → pl y = pl x + 2 * π * Complex.I) := by
    intro x y hxy
    obtain ⟨hx, hy⟩ := hRI x y hxy
    have heq : αr (x/ℓ) = αr (y/ℓ) := (hquot x hx y hy).2 (Relation.EqvGen.rel _ _ hxy)
    have hiff : x ∈ V ↔ y ∈ V := by rw [hαV x hx, hαV y hy, heq]
    refine ⟨hiff, fun hxV => ?_⟩
    have hyV := hiff.1 hxV
    set F : ℝ × ℝ → ℂ := fun w => pl w.2 - pl w.1 with hF
    have hUo : IsOpen (V ×ˢ V) := isOpen_Ioo.prod isOpen_Ioo
    have hFc : ContinuousOn F (V ×ˢ V) :=
      (hplc.comp continuous_snd.continuousOn fun w hw => hw.2).sub
        (hplc.comp continuous_fst.continuousOn fun w hw => hw.1)
    have hmem : (x, y) ∈ closure (V ×ˢ V ∩ Gen) :=
      hUo.inter_closure ⟨⟨hxV, hyV⟩, hRG x y hxy⟩
    have himg : F '' (V ×ˢ V ∩ Gen) ⊆ {2 * π * Complex.I} := by
      rintro _ ⟨w, ⟨hw, n, hn, hK⟩, rfl⟩
      have key : ∀ K ∈ ({Ioo 0 (D n).1, Ioc 0 (D n).1} : Set (Set ℝ)),
          w = beadTotals γ D K → F w = 2 * π * Complex.I := by
        intro K hKm e'
        have h1 : ℓ * (w.1/ℓ) = (beadTotals γ D K).1 := by
          rw [mul_div_cancel₀ _ hℓ.ne', e']
        have h2 : ℓ * (w.2/ℓ) = (beadTotals γ D K).2 := by
          rw [mul_div_cancel₀ _ hℓ.ne', e']
        have := hpt n hn K hKm _ (hdivV _ hw.1) _ (hdivV _ hw.2) h1 h2
        simp only [F, pl, this]
        ring
      rcases hK with hK | hK
      · exact key _ (mem_insert _ _) hK
      · exact key _ (mem_insert_of_mem _ rfl) hK
    have hFat : ContinuousAt F (x, y) := hFc.continuousAt (hUo.mem_nhds ⟨hxV, hyV⟩)
    have h1 := mem_closure_image hFat hmem
    have h2 := closure_mono himg h1
    rw [closure_singleton, mem_singleton_iff] at h2
    simp only [F] at h2
    linear_combination h2
  -- the sides of a bead are not the second, respectively first, side of a pinch
  have hgap : ∀ n ∈ J, ∀ s, ∀ w ∈ Gen, (if s = .left then w.1 else w.2) ≤ An n s ∨
      An n s + Ln n s ≤ (if s = .left then w.1 else w.2) := by
    intro n hn s w hw
    obtain ⟨k, hk, hK⟩ := hw
    have hcoord : ∀ K, w = beadTotals γ D K →
        (if s = .left then w.1 else w.2) = (sideMass γ D s K).toReal := by
      intro K e'
      cases s
      · rw [if_pos rfl, e']; rfl
      · rw [if_neg (by decide), e']; rfl
    have low : ∀ K, K ⊆ Ioo 0 (D n).1 → (sideMass γ D s K).toReal ≤ An n s := fun K hKs =>
      ENNReal.toReal_mono (hfin s _ (hsub' n hn)) (hmono s hKs)
    have high : ∀ K, Ioc 0 (D n).1 ⊆ K → K ⊆ Ioo 0 T →
        An n s + Ln n s ≤ (sideMass γ D s K).toReal := by
      intro K h1 h2
      rw [← hAL n hn]
      exact ENNReal.toReal_mono (hfin s _ h2) (hmono s h1)
    rcases hK with hK | hK
    · rw [hcoord _ hK]
      rcases le_or_gt (D k).1 (D n).1 with ht | ht
      · exact Or.inl (low _ fun t h' => ⟨h'.1, lt_of_lt_of_le h'.2 ht⟩)
      · exact Or.inr (high _ (fun t h' => ⟨h'.1, lt_of_le_of_lt h'.2 ht⟩) (hsub' k hk))
    · rw [hcoord _ hK]
      rcases lt_or_ge (D k).1 (D n).1 with ht | ht
      · exact Or.inl (low _ fun t h' => ⟨h'.1, lt_of_le_of_lt h'.2 ht⟩)
      · exact Or.inr (high _ (fun t h' => ⟨h'.1, le_trans h'.2 ht⟩) (hsub k hk))
  have hnot : ∀ n ∈ J, ∀ s, ∀ w : ℝ × ℝ, w ∈ closure Gen →
      (if s = .left then w.1 else w.2) ∉ Ioo (An n s) (An n s + Ln n s) := by
    intro n hn s w hw hmem
    have hcl : IsClosed {w : ℝ × ℝ | (if s = .left then w.1 else w.2) ≤ An n s ∨
        An n s + Ln n s ≤ (if s = .left then w.1 else w.2)} := by
      have hc : Continuous fun w : ℝ × ℝ => if s = .left then w.1 else w.2 := by
        split_ifs
        exacts [continuous_fst, continuous_snd]
      exact (isClosed_le hc continuous_const).union (isClosed_le continuous_const hc)
    rcases closure_minimal (s := Gen) (fun w hw => hgap n hn s w hw) hcl hw with h' | h'
    · exact absurd (lt_of_lt_of_le hmem.1 h') (lt_irrefl _)
    · exact absurd (lt_of_lt_of_le hmem.2 h') (lt_irrefl _)
  -- the two walls of a bead
  have hwallne : ∀ n ∈ J, ∀ s, ∀ t ∈ Ioo (a n s) (b n s), ∀ t' ∈ Ioo (0:ℝ) 1,
      beadWall Pt s t ≠ beadWall Pt s.opp t' := by
    intro n hn s t ht t' ht' heq
    have htO : t ∈ Ioo (0:ℝ) 1 := ⟨(hab n hn s).1.trans ht.1, ht.2.trans (hab n hn s).2.2⟩
    have hk1 : An n s / ℓ < κ t := by
      have := hκ_sm (hFrI _) (Ioo_subset_Icc_self htO) ht.1
      rwa [hκFr _ (Ioo_subset_Icc_self (hzz n hn s).1)] at this
    have hk2 : κ t < (An n s + Ln n s) / ℓ := by
      have := hκ_sm (Ioo_subset_Icc_self htO) (hFrI _) ht.2
      rwa [hκFr _ (Ioo_subset_Icc_self (hzz n hn s).2)] at this
    set v := ℓ * κ t with hv
    set v' := ℓ * κ t' with hv'
    have hvI : v ∈ Ioo (An n s) (An n s + Ln n s) := by
      rw [div_lt_iff₀ hℓ] at hk1
      rw [lt_div_iff₀ hℓ] at hk2
      exact ⟨by rw [hv, mul_comm]; exact hk1, by rw [hv, mul_comm]; exact hk2⟩
    have hvV : v ∈ V := ⟨(hApos n hn s).trans hvI.1, hvI.2.trans (hbelow n hn s)⟩
    have hv'V : v' ∈ V := by
      have := hκO t' ht'
      exact ⟨mul_pos hℓ this.1, by
        have := mul_lt_mul_of_pos_left this.2 hℓ
        rwa [mul_one] at this⟩
    have hdv : v / ℓ = κ t := mul_div_cancel_left₀ _ hℓ.ne'
    have hdv' : v' / ℓ = κ t' := mul_div_cancel_left₀ _ hℓ.ne'
    have hrel : Relation.EqvGen R v v' := by
      refine (hquot v (Ioo_subset_Icc_self hvV) v' (Ioo_subset_Icc_self hv'V)).1 ?_
      rw [hdv, hdv', hαr_in _ (hκO t htO), hαr_in _ (hκO t' ht')]
      congr 1
      have hper : ∀ s t, Complex.exp (beadWall Pt s t) = Complex.exp (Pt t) := by
        intro s t
        unfold beadWall
        split
        · rw [Complex.exp_add]
          have : Complex.exp (fullTurn * Complex.I) = 1 := by
            unfold fullTurn
            push_cast
            exact Complex.exp_two_pi_mul_I
          rw [this, mul_one]
        · rfl
      have h1 : Complex.exp (Pt t) = Complex.exp (Pt t') := by
        rw [← hper s t, ← hper s.opp t', heq]
      simp only [Pt, Complex.exp_sub] at h1
      exact (div_left_inj' (Complex.exp_ne_zero _)).1 h1
    have hturn : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have hft : (fullTurn : ℂ) * Complex.I = 2 * π * Complex.I := by
      unfold fullTurn
      push_cast
      ring
    cases s with
    | right =>
      have h1 : Pt t = Pt t' + 2 * π * Complex.I := by
        have := heq
        simp only [beadWall, Side.opp, reduceCtorEq, if_false, if_true, hft] at this
        exact this
      have h2 : pl v' = pl v - 2 * π * Complex.I := by
        simp only [pl, hdv, hdv']
        simp only [Pt] at h1
        linear_combination -h1
      refine no_turn hturn hplinj hstep hvV hrel h2 fun x hx => ?_
      exact hnot n hn .right (x, v) (hRG _ _ hx) (by rw [if_neg (by decide)]; exact hvI)
    | left =>
      have h1 : Pt t + 2 * π * Complex.I = Pt t' := by
        have := heq
        simp only [beadWall, Side.opp, reduceCtorEq, if_false, if_true, hft] at this
        exact this
      have h2 : (fun x => -pl x) v' = (fun x => -pl x) v - 2 * π * Complex.I := by
        simp only [pl, hdv, hdv']
        simp only [Pt] at h1
        linear_combination h1
      have hsw : ∀ x y, Relation.EqvGen R x y → Relation.EqvGen (fun x y => R y x) x y := by
        intro x y hxy
        induction hxy with
        | rel x y r => exact .symm _ _ (.rel _ _ r)
        | refl x => exact .refl _
        | symm x y _ ih => exact .symm _ _ ih
        | trans x y z _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
      refine no_turn (R := fun x y => R y x) (f := fun x => -pl x) (S := V) hturn
        (fun x hx y hy hxy => hplinj hx hy (neg_injective hxy)) (fun x y r => ?_) hvV
        (hsw _ _ hrel) h2 fun x hx => ?_
      · have s1 := hstep y x r
        refine ⟨s1.1.symm, fun hxV => ?_⟩
        rw [s1.2 (s1.1.2 hxV)]
        ring
      · exact hnot n hn .left (v, x) (hRG _ _ hx) (by rw [if_pos rfl]; exact hvI)
  -- the witnesses
  have hpinch : ∀ n ∈ J, ∀ K ∈ ({Ioo 0 (D n).1, Ioc 0 (D n).1} : Set (Set ℝ)),
      ∀ X : Side → ℝ, (∀ s, (sideMass γ D s K).toReal = X s) → (∀ s, X s / ℓ ∈ Ioo (0:ℝ) 1) →
      Pt (Fr (X .right / ℓ)) = Pt (Fr (X .left / ℓ)) + fullTurn * Complex.I := by
    intro n hn K hK X hX hXI
    have h1 : ℓ * (X .left / ℓ) = (beadTotals γ D K).1 := by
      rw [mul_div_cancel₀ _ hℓ.ne', ← hX]; rfl
    have h2 : ℓ * (X .right / ℓ) = (beadTotals γ D K).2 := by
      rw [mul_div_cancel₀ _ hℓ.ne', ← hX]; rfl
    have := hpt n hn K hK _ (hXI .left) _ (hXI .right) h1 h2
    rw [hPtz _ (hXI .right), hPtz _ (hXI .left), this]
    unfold fullTurn
    push_cast
    ring
  have henter : ∀ n ∈ J, Pt (a n .right) = Pt (a n .left) + fullTurn * Complex.I := fun n hn =>
    hpinch n hn _ (mem_insert _ _) (An n) (fun _ => rfl) fun s => (hzz n hn s).1
  have hleave : ∀ n ∈ J, Pt (b n .right) = Pt (b n .left) + fullTurn * Complex.I := fun n hn =>
    hpinch n hn _ (mem_insert_of_mem _ rfl) (fun s => An n s + Ln n s) (hAL n hn)
      fun s => (hzz n hn s).2
  have hex : ∀ n ∈ J, ∃ w : Wit, Geom A w ∧ (∀ s, bk w s = fun x => u n s x) ∧
      disk A w = S '' (G n '' half) := by
    intro n hn
    set w : Wit := (⟨fun t => Pt t, continuousOn_iff_continuous_domRestrict.1 hPt_cont⟩,
      ((a n .left, b n .left), (a n .right, b n .right)),
      (⟨u n .left, huc n hn .left⟩, ⟨u n .right, huc n hn .right⟩), Λ n) with hw
    have hpath : ∀ t ∈ Ioo (0:ℝ) 1, path w t = Pt t := fun t ht => by
      unfold path
      rw [dif_pos ht]
      rfl
    have hlo : ∀ s, lo w s = a n s := fun s => by cases s <;> rfl
    have hhi : ∀ s, hi w s = b n s := fun s => by cases s <;> rfl
    have hbk : ∀ s x, bk w s x = u n s x := fun s x => by cases s <;> rfl
    have habO : ∀ s, a n s ∈ Ioo (0:ℝ) 1 ∧ b n s ∈ Ioo (0:ℝ) 1 := fun s =>
      ⟨⟨(hab n hn s).1, (hab n hn s).2.1.trans (hab n hn s).2.2⟩,
        ⟨(hab n hn s).1.trans (hab n hn s).2.1, (hab n hn s).2.2⟩⟩
    have huO : ∀ s x, u n s x ∈ Ioo (0:ℝ) 1 := fun s x =>
      ⟨(hab n hn s).1.trans (huab n hn s x).1, (huab n hn s x).2.trans (hab n hn s).2.2⟩
    have hwallpath : ∀ s t, t ∈ Ioo (0:ℝ) 1 → beadWall (path w) s t = beadWall Pt s t := by
      intro s t ht
      unfold beadWall
      rw [hpath t ht]
    have hper : ∀ s t, Complex.exp (beadWall Pt s t) = Complex.exp (Pt t) := by
      intro s t
      unfold beadWall
      split
      · rw [Complex.exp_add]
        have : Complex.exp (fullTurn * Complex.I) = 1 := by
          unfold fullTurn
          push_cast
          exact Complex.exp_two_pi_mul_I
        rw [this, mul_one]
      · rfl
    have hEmem : ∀ s x, (pt (IGBlueprint.Lib.N76_4Rigid.edge s x : ℂ)) ∈ closure half :=
      hpin n hn
    have hkpE : ∀ s x, (kp (IGBlueprint.Lib.N76_4Rigid.edge s x : ℂ) : Sph)
        = pt (IGBlueprint.Lib.N76_4Rigid.edge s x : ℂ) := fun s x =>
      IGBlueprint.Lib.N76_4Geom.kp_val (by simp)
    set E : Side → ℝ → closure half := fun s x => kp (IGBlueprint.Lib.N76_4Rigid.edge s x : ℂ)
      with hE
    have hEc : ∀ s, Continuous (E s) := by
      intro s
      refine continuous_induced_rng.2 ?_
      have : (Subtype.val ∘ E s) = fun x => pt (IGBlueprint.Lib.N76_4Rigid.edge s x : ℂ) :=
        funext (hkpE s)
      rw [this]
      exact pt_continuous.comp (Complex.continuous_ofReal.comp
        ((sgn_continuous s).comp Real.continuous_exp))
    have hE0 : ∀ s, Tendsto (E s) atBot (𝓝 (kp 0)) := by
      intro s
      refine tendsto_subtype_rng.2 ?_
      rw [hkp0]
      have : (fun x => (E s x : Sph)) = fun x => pt (IGBlueprint.Lib.N76_4Rigid.edge s x : ℂ) :=
        funext (hkpE s)
      rw [this]
      exact (pt_continuous.tendsto _).comp ((Complex.continuous_ofReal.tendsto _).comp (hedge0 s))
    have hE1 : ∀ s, Tendsto (E s) atTop (𝓝 ⟨pole, pole_closure_half⟩) := by
      intro s
      refine tendsto_subtype_rng.2 ?_
      have : (fun x => (E s x : Sph)) = fun x => pt (IGBlueprint.Lib.N76_4Rigid.edge s x : ℂ) :=
        funext (hkpE s)
      rw [this]
      exact hinfty s
    have hPat : ∀ t ∈ Ioo (0:ℝ) 1, ContinuousAt Pt t := fun t ht =>
      hPt_cont.continuousAt (isOpen_Ioo.mem_nhds ht)
    have hwat : ∀ s, ∀ t ∈ Ioo (0:ℝ) 1, ContinuousAt (beadWall Pt s) t := by
      intro s t ht
      unfold beadWall
      split
      · exact (hPat t ht).add continuousAt_const
      · exact hPat t ht
    have hwu : ∀ s, Continuous fun x => beadWall Pt s (u n s x) := fun s =>
      continuous_iff_continuousAt.2 fun x =>
        (hwat s _ (huO s x)).comp (huc n hn s).continuousAt
    have hulim : ∀ s, Tendsto (u n s) atBot (𝓝 (a n s)) ∧ Tendsto (u n s) atTop (𝓝 (b n s)) := by
      intro s
      constructor
      · refine (hFr_cont.tendsto _).comp ?_
        have := ((tendsto_const_nhds (x := An n s)).add (hmbot n hn s)).div_const ℓ
        rwa [add_zero] at this
      · refine (hFr_cont.tendsto _).comp ?_
        exact ((tendsto_const_nhds (x := An n s)).add (hmtop n hn s)).div_const ℓ
    have hedgeΛ : ∀ s x, Λ n (E s x) = beadWall Pt s (u n s x) := by
      intro s
      set d : ℝ → ℂ := fun x => Λ n (E s x) - beadWall Pt s (u n s x) with hd
      have hdc : Continuous d := ((Λ n).continuous.comp (hEc s)).sub (hwu s)
      have hd1 : ∀ x, Complex.exp (d x) = 1 := by
        intro x
        have h1 : Complex.exp (Λ n (E s x)) = Complex.exp (beadWall Pt s (u n s x)) := by
          rw [hΛ n hn, hper, huPt n hn, Complex.exp_sub]
          show value (G n (E s x)) / z0 = _
          rw [show (E s x : Sph) = _ from hkpE s x, hbd n hn, hexpP _ (hzO n hn s x), value_pt]
        simp only [d, Complex.exp_sub, h1]
        exact div_self (Complex.exp_ne_zero _)
      have hlim : Tendsto d atBot (𝓝 (Pt (a n .right) - beadWall Pt s (a n s))) := by
        refine Tendsto.sub ?_ ?_
        · rw [← hΛ0 n hn]
          exact ((Λ n).continuous.tendsto _).comp (hE0 s)
        · exact (hwat s _ (habO s).1).tendsto.comp (hulim s).1
      have h0 : Pt (a n .right) - beadWall Pt s (a n s) = 0 := by
        unfold beadWall
        cases s
        · rw [if_pos rfl, henter n hn, sub_self]
        · rw [if_neg (by decide), sub_self]
      rw [h0] at hlim
      have hd0 : d 0 = 0 := by
        have h2 : d = fun _ => d 0 := funext fun x => const_of_exp hdc hd1 x 0
        rw [h2] at hlim
        exact tendsto_nhds_unique tendsto_const_nhds hlim
      intro x
      have := (const_of_exp hdc hd1 x 0).trans hd0
      exact sub_eq_zero.1 this
    have hpoleΛ : Λ n ⟨pole, pole_closure_half⟩ = Pt (b n .right) := by
      have h1 : Tendsto (fun x => Λ n (E .right x)) atTop (𝓝 (Λ n ⟨pole, pole_closure_half⟩)) :=
        ((Λ n).continuous.tendsto _).comp (hE1 .right)
      have h2 : Tendsto (fun x => beadWall Pt .right (u n .right x)) atTop
          (𝓝 (beadWall Pt .right (b n .right))) :=
        (hwat .right _ (habO .right).2).tendsto.comp (hulim .right).2
      have := tendsto_nhds_unique h1 (h2.congr fun x => (hedgeΛ .right x).symm)
      rw [this]
      unfold beadWall
      rw [if_neg (by decide)]
    have h0Λ : Λ n (kp 0) = Pt (a n .right) := hΛ0 n hn
    have hchart : ∀ ζ, chart w ζ = Λ n (kp ζ) := fun _ => rfl
    have hdisj : ∀ s, Disjoint (beadWall (path w) s '' Ioo (lo w s) (hi w s))
        (beadWall (path w) s.opp '' Ioo 0 1) := by
      intro s
      rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', heq⟩
      rw [hlo, hhi] at ht
      have htO : t ∈ Ioo (0:ℝ) 1 := ⟨(hab n hn s).1.trans ht.1, ht.2.trans (hab n hn s).2.2⟩
      rw [hwallpath _ _ ht', hwallpath _ _ htO] at heq
      exact hwallne n hn s t ht t' ht' heq.symm
    -- injectivity on the boundary
    have hwinj : ∀ s s', ∀ t ∈ Icc (a n s) (b n s), ∀ t' ∈ Icc (a n s') (b n s'),
        (s = .left → t ∈ Ioo (a n s) (b n s)) → (s' = .left → t' ∈ Ioo (a n s') (b n s')) →
        beadWall Pt s t = beadWall Pt s' t' → s = s' ∧ t = t' := by
      intro s s' t ht t' ht' hs hs' heq
      have hIO : ∀ s, ∀ t ∈ Icc (a n s) (b n s), t ∈ Ioo (0:ℝ) 1 := fun s t ht =>
        ⟨lt_of_lt_of_le (hab n hn s).1 ht.1, lt_of_le_of_lt ht.2 (hab n hn s).2.2⟩
      cases s <;> cases s'
      · refine ⟨rfl, hPt_inj (hIO _ t ht) (hIO _ t' ht') ?_⟩
        simpa [beadWall] using heq
      · exact absurd heq (hwallne n hn .left t (hs rfl) t' (hIO _ t' ht'))
      · exact absurd heq.symm (hwallne n hn .left t' (hs' rfl) t (hIO _ t ht))
      · refine ⟨rfl, hPt_inj (hIO _ t ht) (hIO _ t' ht') ?_⟩
        simpa [beadWall] using heq
    have hbval : ∀ x : closure half, (x : Sph) ∉ half →
        ∃ s, ∃ t ∈ Icc (a n s) (b n s), (s = .left → t ∈ Ioo (a n s) (b n s)) ∧
          Λ n x = beadWall Pt s t ∧
          ((x : Sph) = pt 0 ∧ s = .right ∧ t = a n .right ∨
           (x : Sph) = pole ∧ s = .right ∧ t = b n .right ∨
           ∃ r, (x : Sph) = pt (IGBlueprint.Lib.N76_4Rigid.edge s r : ℂ) ∧ t = u n s r) := by
      intro x hx
      rcases hbdry_form x x.2 hx with h' | h' | ⟨s, r, h'⟩
      · refine ⟨.right, a n .right, ⟨le_rfl, (hab n hn .right).2.1.le⟩, fun h => by simp at h,
          ?_, Or.inl ⟨h', rfl, rfl⟩⟩
        have : x = kp 0 := Subtype.ext (h'.trans hkp0.symm)
        rw [this, h0Λ]
        unfold beadWall
        rw [if_neg (by decide)]
      · refine ⟨.right, b n .right, ⟨(hab n hn .right).2.1.le, le_rfl⟩, fun h => by simp at h,
          ?_, Or.inr (Or.inl ⟨h', rfl, rfl⟩)⟩
        have : x = ⟨pole, pole_closure_half⟩ := Subtype.ext h'
        rw [this, hpoleΛ]
        unfold beadWall
        rw [if_neg (by decide)]
      · refine ⟨s, u n s r, Ioo_subset_Icc_self (huab n hn s r), fun _ => huab n hn s r, ?_,
          Or.inr (Or.inr ⟨r, h', rfl⟩)⟩
        have : x = E s r := Subtype.ext (h'.trans (hkpE s r).symm)
        rw [this, hedgeΛ]
    have hGeq : ∀ x y : closure half, Λ n x = Λ n y → G n x = G n y := by
      intro x y hxy
      have h1 : value (G n x) / z0 = value (G n y) / z0 := by
        rw [← hΛ n hn x, ← hΛ n hn y, hxy]
      have h2 := (div_left_inj' hz0).1 h1
      rw [← (hGpt n hn x x.2).1, ← (hGpt n hn y y.2).1, h2]
    have hinjΛ : Function.Injective (Λ n) := by
      intro x y hxy
      have hG := hGeq x y hxy
      have hmix : ∀ x y : closure half, (x:Sph) ∈ half → (y:Sph) ∉ half → G n x ≠ G n y := by
        intro x y hx hy e'
        obtain ⟨v, _, hv⟩ := hGbd n hn y y.2 hy
        exact P.off n hn x hx (by rw [e', hv]; exact mem_range_self _)
      by_cases hx : (x:Sph) ∈ half
      · by_cases hy : (y:Sph) ∈ half
        · exact Subtype.ext (P.inj n hn hx hy hG)
        · exact absurd hG (hmix x y hx hy)
      by_cases hy : (y:Sph) ∈ half
      · exact absurd hG.symm (hmix y x hy hx)
      obtain ⟨s, t, ht, hs, he1, hf1⟩ := hbval x hx
      obtain ⟨s', t', ht', hs', he2, hf2⟩ := hbval y hy
      obtain ⟨rfl, rfl⟩ := hwinj s s' t ht t' ht' hs hs' (by rw [← he1, ← he2, hxy])
      have hau : ∀ r, u n .right r ≠ a n .right ∧ u n .right r ≠ b n .right := fun r =>
        ⟨(huab n hn .right r).1.ne', (huab n hn .right r).2.ne⟩
      have hane : a n .right ≠ b n .right := (hab n hn .right).2.1.ne
      apply Subtype.ext
      rcases hf1 with ⟨e1, c1, d1⟩ | ⟨e1, c1, d1⟩ | ⟨r, e1, d1⟩ <;>
        rcases hf2 with ⟨e2, c2, d2⟩ | ⟨e2, c2, d2⟩ | ⟨r', e2, d2⟩
      · rw [e1, e2]
      · exact absurd (d1.symm.trans d2) hane
      · subst c1
        exact absurd (d2.symm.trans d1) (hau r').1
      · exact absurd (d2.symm.trans d1) hane
      · rw [e1, e2]
      · subst c1
        exact absurd (d2.symm.trans d1) (hau r').2
      · subst c2
        exact absurd (d1.symm.trans d2) (hau r).1
      · subst c2
        exact absurd (d1.symm.trans d2) (hau r).2
      · rw [e1, e2, (hus n hn s).injective (d1.symm.trans d2)]
    have hHK : ∀ ζ ∈ QuantumZipper.H, (kp ζ : Sph) = pt ζ := fun ζ hζ =>
      IGBlueprint.Lib.N76_4Geom.kp_val (le_of_lt hζ)
    have hHhalf : ∀ ζ ∈ QuantumZipper.H, pt ζ ∈ half := fun ζ hζ => mem_image_of_mem _ hζ
    have hbpchart : ∀ ζ ∈ QuantumZipper.H, beadProjection A (chart w ζ) = S (G n (pt ζ)) := by
      intro ζ hζ
      have hmem : pt ζ ∈ closure half := subset_closure (hHhalf ζ hζ)
      rw [hbp, hchart, hΛ n hn, hHK ζ hζ]
      conv_rhs => rw [← (hGpt n hn _ hmem).1]
      rw [hSpt, div_eq_inv_mul]
    have hdisk : disk A w = S '' (G n '' half) := by
      unfold disk dom
      rw [show half = pt '' QuantumZipper.H from rfl, image_image, image_image, image_image]
      exact image_congr fun ζ hζ => hbpchart ζ hζ
    refine ⟨w, ?_, fun s => funext (hbk s), hdisk⟩
    refine
      { ends := Or.inl ⟨hstart, hfinish⟩
        inj := fun t ht t' ht' e' => hPt_inj ht ht' (by rwa [hpath t ht, hpath t' ht'] at e')
        lift := ?_
        order := fun s => by rw [hlo, hhi]; exact hab n hn s
        enter_eq := ?_
        leave_eq := ?_
        disj := hdisj
        chart_inj := hinjΛ
        holo := ?_
        at_edge := ?_
        at_zero := ?_
        at_pole := ?_
        mono := fun s x y hxy => by rw [hbk, hbk]; exact hus n hn s hxy
        range_eq := fun s => by
          rw [hlo, hhi, ← hur n hn s]
          exact congrArg range (funext (hbk s))
        proj_inj := ?_
        off := ?_ }
    · intro t ht
      rw [hpath t ht, hbp, hrunr t (Ioo_subset_Icc_self ht), hαr_in _ (hκO t ht), hSpt]
      simp only [Pt, Complex.exp_sub, z0, div_eq_inv_mul]
    · unfold IGBlueprint.Lib.N76_4Geom.enter
      rw [hlo, hlo, hwallpath _ _ (habO .right).1, hwallpath _ _ (habO .left).1]
      unfold beadWall
      rw [if_neg (by decide), if_pos rfl]
      exact henter n hn
    · unfold IGBlueprint.Lib.N76_4Geom.leave
      rw [hhi, hhi, hwallpath _ _ (habO .right).2, hwallpath _ _ (habO .left).2]
      unfold beadWall
      rw [if_neg (by decide), if_pos rfl]
      exact hleave n hn
    · have hc : ContinuousOn (chart w) QuantumZipper.H := by
        refine continuousOn_iff_continuous_domRestrict.2 ((Λ n).continuous.comp ?_)
        refine continuous_induced_rng.2 ?_
        have : (Subtype.val ∘ QuantumZipper.H.domRestrict fun ζ => kp ζ)
            = fun ζ : QuantumZipper.H => pt (ζ:ℂ) := funext fun ζ => hHK ζ ζ.2
        show Continuous (Subtype.val ∘ QuantumZipper.H.domRestrict fun ζ => kp ζ)
        rw [this]
        exact pt_continuous.comp continuous_subtype_val
      obtain ⟨g, hg, hgG⟩ := h.holo n hn
      refine holo_log IGBlueprint.Lib.N76_4Geom.isOpen_H hc (hg.div_const z0) fun ζ hζ => ?_
      rw [hchart, hΛ n hn, hHK ζ hζ, hgG ζ hζ, value_pt]
    · intro s x
      rw [geom_edge, hchart, hbk, hwallpath _ _ (huO s x)]
      exact hedgeΛ s x
    · unfold IGBlueprint.Lib.N76_4Geom.enter
      rw [hlo, hwallpath _ _ (habO .right).1, hchart, h0Λ]
      unfold beadWall
      rw [if_neg (by decide)]
    · unfold IGBlueprint.Lib.N76_4Geom.leave
      rw [hhi, hwallpath _ _ (habO .right).2]
      unfold beadWall
      rw [if_neg (by decide)]
      exact hpoleΛ
    · rintro _ ⟨ζ, hζ, rfl⟩ _ ⟨ζ', hζ', rfl⟩ e'
      rw [hbpchart ζ hζ, hbpchart ζ' hζ'] at e'
      have := P.inj n hn (hHhalf ζ hζ) (hHhalf ζ' hζ') (S.injective e')
      rw [pt_injective this]
    · rintro _ ⟨ζ, hζ, rfl⟩ hm'
      rw [hbpchart ζ hζ, htrace, S.injective.mem_set_image] at hm'
      exact P.off n hn _ (hHhalf ζ hζ) hm'
  choose! W hW hWbk hWdisk using hex
  set E : ℕ → QuantumBead := fun n =>
    if n ∈ J then bead A (W n) (D n).2.field else (D n).2 with hE
  have hEJ : ∀ n ∈ J, E n = bead A (W n) (D n).2.field := fun n hn => by
    simp only [E, if_pos hn]
  have hEfield : ∀ n ∈ J, (E n).field = (D n).2.field := fun n hn => by
    rw [hEJ n hn]; rfl
  have hEgeom : ∀ n ∈ J, (E n).geometry A := fun n hn => by
    rw [hEJ n hn]; exact geometry_of_geom (hW n hn) γ _
  have hEdisk : ∀ n ∈ J, (E n).openDisk = S '' (G n '' half) := fun n hn => by
    rw [hEJ n hn]; exact hWdisk n hn
  have hEbank : ∀ n ∈ J, ∀ s, (E n).bank s = fun y => u n s (sgn s y) := by
    intro n hn s
    rw [hEJ n hn]
    funext y
    show bk (W n) s (if s = .left then -y else y) = _
    rw [hWbk n hn]
    rfl
  have hElen : ∀ n ∈ J, ∀ s, (E n).length γ s = (D n).2.length γ s := fun n hn s => by
    unfold QuantumBead.length QuantumBead.shoreField
    rw [hEfield n hn]
  -- the beads are the components of the complement, in order
  have hcompmem : ∀ n ∈ J, (E n).openDisk ∈ componentsOf A.traceᶜ := by
    intro n hn
    obtain ⟨_, _, _, _, _, F', _, _, _, _, hh⟩ := hEgeom n hn
    exact hh.2.2.2.2.2.1
  have hordered : orderedBeads D E (Ioo 0 T) A := by
    refine ⟨⟨fun n hn => hcompmem n hn, ?_, ?_⟩, ?_⟩
    · intro n hn k hk e'
      simp only [hEdisk n hn, hEdisk k hk] at e'
      have e2 := S.injective.image_injective e'
      refine P.dis n hn k hk ?_
      rw [← e2, inter_self]
      exact (show half.Nonempty from ⟨pt Complex.I, mem_image_of_mem _ (by
        show 0 < Complex.I.im
        simp)⟩).image _
    · rintro U ⟨x, hx, rfl⟩
      have hx' : S.symm x ∉ range α := fun h' => hx (by
        rw [htrace]
        exact ⟨_, h', S.apply_symm_apply x⟩)
      obtain ⟨n, hn, hmem⟩ := P.cov _ hx'
      have hxn : x ∈ (E n).openDisk := by
        rw [hEdisk n hn]
        exact ⟨_, hmem, S.apply_symm_apply x⟩
      refine ⟨n, hn, ?_⟩
      obtain ⟨y, hy, e'⟩ := hcompmem n hn
      show (E n).openDisk = connectedComponentIn A.traceᶜ x
      rw [e'] at hxn ⊢
      exact connectedComponentIn_eq hxn
    · intro n k hn hk hlt s y y'
      rw [hEbank n hn, hEbank k hk]
      refine lt_of_lt_of_le (huab n hn s _).2 (le_trans ?_ (huab k hk s _).1.le)
      refine hFr_sm.monotoneOn (Ioo_subset_Icc_self (hzz n hn s).2)
        (Ioo_subset_Icc_self (hzz k hk s).1) (div_le_div_of_nonneg_right ?_ hℓ.le)
      rw [← hAL n hn]
      exact ENNReal.toReal_mono (hfin s _ (hsub' k hk))
        (hmono s fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hlt⟩)
  -- the bridge shore is the image of the length
  set f : ℝ → ℝ := fun x => Fr (x / ℓ) with hf
  have hfc : Continuous f := hFr_cont.comp (continuous_id.div_const _)
  set Iv : ℕ → Side → Set ℝ := fun n s => if n ∈ J then Ioo (An n s) (An n s + Ln n s) else ∅
    with hIv
  have hshore : ∀ s, bridgeShore γ D E T s = (volume.restrict (Ioo 0 ℓ)).map f := by
    intro s
    have hterm : ∀ n, (if (D n).1 ∈ Ioo 0 T then ((E n).length γ s).map ((E n).bank s) else 0)
        = (volume.restrict (Iv n s)).map f := by
      intro n
      by_cases hn : n ∈ J
      · rw [if_pos (show (D n).1 ∈ Ioo 0 T from hn)]
        simp only [Iv, if_pos hn]
        rw [hElen n hn, hEbank n hn]
        have e1 : (fun y => u n s (sgn s y)) = (fun x => f (An n s + m n s x)) ∘ sgn s := rfl
        have hm1 : Measurable fun x => An n s + m n s x :=
          measurable_const.add (hmc n hn s).measurable
        rw [e1, ← Measure.map_map (show Measurable fun x => f (An n s + m n s x) from
          hfc.measurable.comp hm1) (hsgnm s)]
        rw [show (fun x => f (An n s + m n s x)) = f ∘ (fun x => An n s + x) ∘ m n s from rfl,
          ← Measure.map_map hfc.measurable
            ((measurable_const_add _).comp (hmc n hn s).measurable),
          ← Measure.map_map (measurable_const_add _) (hmc n hn s).measurable]
        congr 1
        show ((ν n s).map (m n s)).map (fun x => An n s + x) = _
        rw [hmpush n hn s]
        have := (measurePreserving_add_left (volume : Measure ℝ) (An n s)).restrict_preimage
          (measurableSet_Ioo (a := An n s) (b := An n s + Ln n s))
        rw [preimage_const_add_Ioo, sub_self, add_sub_cancel_left] at this
        exact this.map_eq
      · rw [if_neg (show (D n).1 ∉ Ioo 0 T from hn)]
        simp only [Iv, if_neg hn, Measure.restrict_empty, Measure.map_zero]
    have hIvm : ∀ n, MeasurableSet (Iv n s) := by
      intro n
      simp only [Iv]
      split_ifs
      exacts [measurableSet_Ioo, MeasurableSet.empty]
    have hdisj : Pairwise (Function.onFun Disjoint fun n => Iv n s) := by
      have key : ∀ n ∈ J, ∀ k ∈ J, (D n).1 < (D k).1 → Disjoint (Iv n s) (Iv k s) := by
        intro n hn k hk hlt
        simp only [Iv, if_pos hn, if_pos hk]
        rw [Set.disjoint_left]
        intro x hx hx'
        have : An n s + Ln n s ≤ An k s := by
          rw [← hAL n hn]
          exact ENNReal.toReal_mono (hfin s _ (hsub' k hk))
            (hmono s fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hlt⟩)
        linarith [hx.2, hx'.1]
      intro n k hnk
      show Disjoint (Iv n s) (Iv k s)
      by_cases hn : n ∈ J
      swap
      · simp only [Iv, if_neg hn, empty_disjoint]
      by_cases hk : k ∈ J
      swap
      · simp only [Iv, if_neg hk, disjoint_empty]
      rcases lt_trichotomy (D n).1 (D k).1 with h' | h' | h'
      · exact key n hn k hk h'
      · exact absurd (htimes hn hk h') hnk
      · exact (key k hk n hn h').symm
    have hun : volume.restrict (⋃ n, Iv n s) = volume.restrict (Ioo 0 ℓ) := by
      refine Measure.restrict_congr_set ?_
      have hsubI : (⋃ n, Iv n s) ⊆ Ioo 0 ℓ := by
        refine iUnion_subset fun n => ?_
        simp only [Iv]
        split_ifs with hn
        · exact fun x hx => ⟨(hApos n hn s).trans hx.1, hx.2.trans (hbelow n hn s)⟩
        · exact empty_subset _
      refine ae_eq_of_subset_of_measure_ge hsubI ?_
        (MeasurableSet.iUnion hIvm).nullMeasurableSet measure_Ioo_lt_top.ne
      rw [measure_iUnion hdisj hIvm, Real.volume_Ioo, sub_zero, ← hside s]
      refine ENNReal.tsum_le_tsum fun n => ?_
      split_ifs with hn
      · show ln n s ≤ volume (Iv n s)
        simp only [Iv, if_pos (show n ∈ J from hn), Real.volume_Ioo, add_sub_cancel_left]
        exact (ENNReal.ofReal_toReal (hgood n hn s).2.2.2.ne).ge
      · exact zero_le
    unfold bridgeShore
    rw [show (fun n => if (D n).1 ∈ Ioo 0 T then ((E n).length γ s).map ((E n).bank s) else 0)
        = fun n => (volume.restrict (Iv n s)).map f from funext hterm,
      ← hun, Measure.restrict_iUnion hdisj hIvm, Measure.map_sum hfc.measurable.aemeasurable]
  have hc : ∀ t ∈ unitInterval, ((bridgeShore γ D E T .left) (Icc 0 t)).toReal = ℓ * κ t := by
    intro t ht
    rw [hshore, Measure.map_apply hfc.measurable measurableSet_Icc,
      Measure.restrict_apply (hfc.measurable measurableSet_Icc)]
    have e1 : f ⁻¹' Icc 0 t ∩ Ioo 0 ℓ = Ioc 0 (ℓ * κ t) ∩ Ioo 0 ℓ := by
      ext x
      constructor
      · rintro ⟨hx, hxI⟩
        refine ⟨⟨hxI.1, ?_⟩, hxI⟩
        have h1 := Ioo_subset_Icc_self (hdivV x hxI)
        have h2 : x/ℓ ≤ κ t := by
          have := hκ_sm.monotoneOn (hFrI _) ht hx.2
          rwa [hκFr _ h1] at this
        rw [div_le_iff₀ hℓ, mul_comm] at h2
        exact h2
      · rintro ⟨hx, hxI⟩
        refine ⟨⟨(hFrI _).1, ?_⟩, hxI⟩
        have h1 := Ioo_subset_Icc_self (hdivV x hxI)
        have h2 : x/ℓ ≤ κ t := by
          rw [div_le_iff₀ hℓ, mul_comm]
          exact hx.2
        have := hFr_sm.monotoneOn h1 (hκI _) h2
        rwa [hFrκ t ht] at this
    have e2 : volume (Ioc 0 (ℓ * κ t) ∩ Ioo 0 ℓ) = ENNReal.ofReal (ℓ * κ t) := by
      have h1 : ℓ * κ t ≤ ℓ := by
        have := mul_le_mul_of_nonneg_left (hκI t).2 hℓ.le
        rwa [mul_one] at this
      refine le_antisymm (le_trans (measure_mono inter_subset_left) (by simp)) ?_
      refine le_trans (by simp) (measure_mono (show Ioo 0 (ℓ * κ t) ⊆ _ from fun x hx =>
        ⟨⟨hx.1, hx.2.le⟩, hx.1, lt_of_lt_of_le hx.2 h1⟩))
    rw [e1, e2, ENNReal.toReal_ofReal (mul_nonneg hℓ.le (hκI t).1)]
  refine ⟨A, ⟨hproper, E, fun n hn => ⟨hEfield n hn, hEgeom n hn⟩, hordered, ?_, ?_, ?_⟩, ?_⟩
  · rw [hshore, hshore]
  · rw [hshore, Measure.map_apply hfc.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
  · have hceq : EqOn (fun t => ((bridgeShore γ D E T .left) (Icc 0 t)).toReal)
        (fun t => ℓ * κ t) unitInterval := hc
    refine ⟨(continuous_const.mul hκ_cont).continuousOn.congr hceq, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      dsimp only
      rw [hc x hx, hc y hy]
      exact mul_lt_mul_of_pos_left (hκ_sm hx hy hxy) hℓ
    · show ((bridgeShore γ D E T .left) (Icc 0 0)).toReal = 0
      rw [hc 0 unitInterval.zero_mem, hκ0, mul_zero]
    · show ((bridgeShore γ D E T .left) (Icc 0 1)).toReal = ℓ
      rw [hc 1 unitInterval.one_mem, hκ1, mul_one]
    · intro t ht t' ht'
      show _ ↔ Relation.EqvGen R ((bridgeShore γ D E T .left) (Icc 0 t)).toReal
        ((bridgeShore γ D E T .left) (Icc 0 t')).toReal
      rw [hc t ht, hc t' ht', hrunr t ht, hrunr t' ht', S.injective.eq_iff]
      have hmem : ∀ t, ℓ * κ t ∈ Icc 0 ℓ := fun t => ⟨mul_nonneg hℓ.le (hκI t).1, by
        have := mul_le_mul_of_nonneg_left (hκI t).2 hℓ.le
        rwa [mul_one] at this⟩
      have := hquot _ (hmem t) _ (hmem t')
      rwa [mul_div_cancel_left₀ _ hℓ.ne', mul_div_cancel_left₀ _ hℓ.ne'] at this
    · have hthalf : Fr (1/2) ∈ Ioo (0:ℝ) 1 := hFrO _ hhalf
      refine ⟨Fr (1/2), hthalf, ?_, ?_⟩
      · rw [hrunr _ (Ioo_subset_Icc_self hthalf), hκFr _ (Ioo_subset_Icc_self hhalf),
          hαr_in _ hhalf, hSpt]
        show pt (z0⁻¹ * z0) = pt 1
        rw [inv_mul_cancel₀ hz0]
      · rw [hc _ (Ioo_subset_Icc_self hthalf), hκFr _ (Ioo_subset_Icc_self hhalf)]
        ring
  -- the seam is removable
  · intro Φ hΦ x hx
    set E0 : Set ℂ := pt ⁻¹' A.trace with hE0
    have hE0img : E0 = (fun w => z0⁻¹ * w) '' (pt ⁻¹' range α) := by
      ext w
      simp only [E0, htrace, mem_preimage, mem_image]
      constructor
      · rintro ⟨y, hy, hyw⟩
        refine ⟨z0 * w, ?_, by field_simp⟩
        have : y = pt (z0 * w) := by
          apply S.injective
          rw [hyw, hSpt]
          congr 1
          field_simp
        rwa [← this]
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, hy, hSpt _⟩
    have hrem : LocRem E0 := by
      have := hloc.image isOpen_univ (φ := fun w => z0⁻¹ * w)
        (differentiableOn_id.const_mul _)
        (mul_right_injective₀ (inv_ne_zero hz0)).injOn
      rw [inter_univ] at this
      rw [hE0img]
      exact this
    have hE0c : IsClosed E0 := by
      refine IsClosed.preimage pt_continuous ?_
      rw [htrace]
      exact (S.isClosed_image).2 (isCompact_range P.curve).isClosed
    set O : Set ℂ := {w | Φ (pt w) ≠ pole} with hO
    have hOo : IsOpen O := isOpen_ne_fun (Φ.continuous.comp pt_continuous) continuous_const
    have hval : ∀ w ∈ O, pt (localCoord Φ w) = Φ (pt w) := by
      intro w hw
      unfold localCoord
      simp only [Function.comp]
      cases hc' : Φ (pt w) using OnePoint.rec with
      | infty => exact absurd hc' hw
      | coe v => rfl
    have hfc' : ContinuousOn (localCoord Φ) O := by
      refine continuousOn_iff_continuous_domRestrict.2
        (OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.2 ?_)
      have : ((↑) : ℂ → OnePoint ℂ) ∘ O.domRestrict (localCoord Φ)
          = fun w : O => Φ (pt (w:ℂ)) := funext fun w => hval w w.2
      rw [this]
      exact Φ.continuous.comp (pt_continuous.comp continuous_subtype_val)
    have hfi : InjOn (localCoord Φ) O := by
      intro w hw w' hw' e'
      have : Φ (pt w) = Φ (pt w') := by rw [← hval w hw, ← hval w' hw', e']
      exact pt_injective (Φ.injective this)
    have hfa : ∀ w ∈ O, w ∉ E0 → AnalyticAt ℂ (localCoord Φ) w := by
      intro w hw hwE
      have hU : IsOpen (O ∩ E0ᶜ) := hOo.inter hE0c.isOpen_compl
      have hd : DifferentiableOn ℂ (localCoord Φ) (O ∩ E0ᶜ) := fun y hy =>
        (hΦ y hy.2 hy.1).differentiableWithinAt
      exact hd.analyticAt (hU.mem_nhds ⟨hw, hwE⟩)
    exact (hrem O _ hOo hfc' hfi hfa).differentiableAt (hOo.mem_nhds hx)

end IGBlueprint.Lib.N76_4
