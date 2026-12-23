import IGBlueprint.Lib.N13_2FinStg
import IGBlueprint.Lib.N6_4FinPull
import IGBlueprint.Lib.N8_1FinTurn

/-!
# Node 13.2: inclusions with their boundary homeomorphism

`Inc s F T a b`: the injective map `F` of the closed half-plane keeps `0` and `∞`, and it moves the real
points, except those of an interval of the side opposite to `s`, by the increasing homeomorphism `T` of
the line. `exists_boundary`: every inclusion has such a homeomorphism.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib.N6_4Fin
open IGBlueprint.Lib.N8_1Fin (reO reO_apply)
open IGBlueprint.Lib.N7_3Fin (Emb sign_opp sign_sq)

section Boundary

variable {F : SphereMap} {a b : ℝ}

theorem real_ne (I : Incl F a b) (x : ℝ) : F (realPt x) ≠ pole := fun h =>
  pt_ne_pole _ (I.inj (realPt_mem x) pole_mem (h.trans I.top.symm))

theorem rl_continuous (I : Incl F a b) : Continuous (rl F) := by
  have h1 : Continuous fun x : ℝ => F (realPt x) :=
    I.cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) realPt_mem
  refine continuous_iff_continuousAt.2 fun x => ?_
  exact (Complex.continuous_re.tendsto _).comp
    ((N4_5.continuousAt_value (real_ne I x)).tendsto.comp h1.continuousAt)

/-- The boundary values are real on the closure of the complement of the missing interval. -/
theorem rl_closed (I : Incl F a b) {x : ℝ} (hx : x ∉ Ioo a b) : F (realPt x) = realPt (rl F x) := by
  have h1 : Continuous fun x : ℝ => F (realPt x) :=
    I.cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) realPt_mem
  have h2 : Continuous fun x : ℝ => realPt (rl F x) :=
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (rl_continuous I)
  have h3 : IsClosed {x : ℝ | F (realPt x) = realPt (rl F x)} := isClosed_eq h1 h2
  have h4 : (Icc a b)ᶜ ⊆ {x : ℝ | F (realPt x) = realPt (rl F x)} := fun y hy => rl_spec I hy
  have h5 := closure_minimal h4 h3
  rw [closure_compl, interior_Icc] at h5
  exact h5 hx

theorem rl_injOn (I : Incl F a b) : InjOn (rl F) (Ioo a b)ᶜ := fun x hx y hy h =>
  realPt_inj (I.inj (realPt_mem x) (realPt_mem y) (by rw [rl_closed I hx, rl_closed I hy, h]))

theorem tendsto_realPt_pole {l : Filter ℝ} (h : Tendsto (fun x : ℝ => |x|) l atTop) :
    Tendsto realPt l (𝓝 pole) := by
  have h1 : Tendsto (fun x : ℝ => (x : ℂ)) l (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa using h
  have h2 := OnePoint.tendsto_coe_infty (X := ℂ)
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h2
  exact h2.comp h1

theorem rl_top (I : Incl F a b) : Tendsto (rl F) atTop atTop := by
  obtain ⟨j, hj⟩ := I.gap
  have h1 : Tendsto (fun x : ℝ => F (realPt x)) atTop (𝓝 pole) := by
    have := (I.cont pole pole_mem).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_realPt_pole tendsto_abs_atTop_atTop, Eventually.of_forall realPt_mem⟩)
    rwa [I.top] at this
  have h2 : ∀ᶠ x in atTop, F (realPt x) = realPt (rl F x) ∧ j < rl F x := by
    filter_upwards [eventually_gt_atTop b] with x hx
    exact ⟨rl_spec I fun h => absurd h.2 (not_le.2 hx), rl_gt I hj hx⟩
  refine tendsto_atTop.2 fun M => ?_
  have h3 : IsOpen (pt '' (Metric.closedBall 0 (max |j| |M|)))ᶜ :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have h4 : pole ∈ (pt '' (Metric.closedBall 0 (max |j| |M|)))ᶜ := by
    rintro ⟨z, -, hz⟩
    exact pt_ne_pole z hz
  filter_upwards [h1.eventually (h3.mem_nhds h4), h2] with x h5 ⟨h6, h7⟩
  by_contra h8
  refine h5 ⟨((rl F x : ℝ) : ℂ), ?_, h6.symm⟩
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor
  · have := neg_abs_le j
    linarith [le_max_left |j| |M|]
  · have := le_abs_self M
    linarith [le_max_right |j| |M|]

theorem rl_bot (I : Incl F a b) : Tendsto (rl F) atBot atBot := by
  refine tendsto_atBot.2 fun M => ?_
  rcases le_or_gt (rl F 0) M with h | h
  · have h0 : (0 : ℝ) < a := I.apos
    filter_upwards [eventually_le_atBot 0] with x hx
    exact ((rl_mono I).monotoneOn (show x < a by linarith) h0 hx).trans h
  · obtain ⟨z, hz, e⟩ := Moved.rl_onto I le_rfl h
    filter_upwards [eventually_le_atBot z] with x hx
    rw [← e]
    exact (rl_mono I).monotoneOn (show x < a by linarith [I.apos]) (show z < a by linarith [I.apos]) hx

/-- **The boundary homeomorphism of an inclusion.** -/
theorem exists_boundary (I : Incl F a b) : ∃ T : ℝ ≃o ℝ, T 0 = 0 ∧
    ∀ x ∉ Icc a b, F (realPt x) = realPt (T x) := by
  obtain ⟨j, hj⟩ := I.gap
  set g := rl F with hg
  have hc : Continuous g := rl_continuous I
  have hab := I.ab
  have hia : a ∉ Ioo a b := fun h => lt_irrefl _ h.1
  have hib : b ∉ Ioo a b := fun h => lt_irrefl _ h.2
  -- the left part
  have m1 : StrictMonoOn g (Iic a) := by
    have h1 : MonotoneOn g (closure (Iio a)) := by
      intro x hx y hy hxy
      rcases hxy.eq_or_lt with rfl | hxy
      · exact le_rfl
      have hxa : x < a := lt_of_lt_of_le hxy (by rwa [closure_Iio] at hy)
      have h2 : y ∈ closure (Ioo x a) := by
        rw [closure_Ioo hxa.ne]
        exact ⟨hxy.le, by rwa [closure_Iio] at hy⟩
      have h3 : Ioo x a ⊆ {y | g x ≤ g y} := fun z hz => ((rl_mono I) hxa hz.2 hz.1).le
      exact closure_minimal h3 (isClosed_le continuous_const hc) h2
    rw [closure_Iio] at h1
    intro x hx y hy hxy
    refine lt_of_le_of_ne (h1 hx hy hxy.le) fun e => hxy.ne (rl_injOn I ?_ ?_ e)
    · exact fun h => absurd h.1 (not_lt.2 hx)
    · exact fun h => absurd h.1 (not_lt.2 hy)
  have m3 : StrictMonoOn g (Ici b) := by
    intro x hx y hy hxy
    have hn : ∀ {z}, b ≤ z → z ∈ (Ioo a b)ᶜ := fun hz h => absurd h.2 (not_lt.2 hz)
    by_contra h
    have h1 : g y < g x := lt_of_le_of_ne (not_lt.1 h) fun e => hxy.ne' (rl_injOn I (hn hy) (hn hx) e)
    obtain ⟨z, hz1, hz2⟩ := (((rl_top I).eventually (eventually_gt_atTop (g x))).and
      (eventually_gt_atTop y)).exists
    obtain ⟨w, hw, e⟩ := intermediate_value_Icc hz2.le hc.continuousOn ⟨h1.le, le_of_lt hz1⟩
    have := rl_injOn I (hn (le_trans hy hw.1)) (hn hx) e
    linarith [hw.1]
  have hgab : g a < g b := by
    have h1 : g a ≤ j := by
      have h3 : Iio a ⊆ {y | g y ≤ j} := fun z hz => (rl_lt I hj hz).le
      have h4 := closure_minimal h3 (isClosed_le hc continuous_const)
      rw [closure_Iio] at h4
      exact h4 self_mem_Iic
    have h2 : j ≤ g b := by
      have h3 : Ioi b ⊆ {y | j ≤ g y} := fun z hz => (rl_gt I hj hz).le
      have h4 := closure_minimal h3 (isClosed_le continuous_const hc)
      rw [closure_Ioi] at h4
      exact h4 self_mem_Ici
    exact lt_of_le_of_ne (h1.trans h2) fun e => hab.ne (rl_injOn I hia hib e)
  set m : ℝ → ℝ := fun x => g a + (x - a) * ((g b - g a) / (b - a)) with hm
  have hba : 0 < b - a := sub_pos.2 hab
  have hma : m a = g a := by simp [hm]
  have hmb : m b = g b := by simp only [hm]; field_simp; ring
  have mm : StrictMono m := by
    intro x y hxy
    simp only [hm]
    have := div_pos (sub_pos.2 hgab) hba
    nlinarith
  let T : ℝ → ℝ := fun x => if x ≤ a then g x else if x ≤ b then m x else g x
  have T1 : ∀ x ≤ a, T x = g x := fun x hx => ite_eq_left hx
  have T3 : ∀ x, b ≤ x → T x = g x := fun x hx => by
    show (if _ then _ else _) = _
    rw [ite_eq_right (not_le.2 (hab.trans_le hx))]
    rcases hx.eq_or_lt with rfl | hx
    · rw [ite_eq_left le_rfl, hmb]
    · rw [ite_eq_right (not_le.2 hx)]
  have T2 : ∀ x ∈ Icc a b, T x = m x := fun x hx => by
    show (if _ then _ else _) = _
    rcases hx.1.eq_or_lt with rfl | hx'
    · rw [ite_eq_left le_rfl, hma]
    · rw [ite_eq_right (not_le.2 hx'), ite_eq_left hx.2]
  have hT : StrictMono T := by
    have t1 : StrictMonoOn T (Iic a) := m1.congr fun x hx => (T1 x hx).symm
    have t2 : StrictMonoOn T (Icc a b) := (mm.strictMonoOn _).congr fun x hx => (T2 x hx).symm
    have t3 : StrictMonoOn T (Ici b) := m3.congr fun x hx => (T3 x hx).symm
    have t4 : StrictMonoOn T (Iic b) := by
      have := t1.union t2 (c := a) isGreatest_Iic (isLeast_Icc hab.le)
      rwa [Iic_union_Icc_eq_Iic hab.le] at this
    have t5 := t4.union t3 (c := b) isGreatest_Iic isLeast_Ici
    rwa [Iic_union_Ici, strictMonoOn_univ] at t5
  have hTc : Continuous T := by
    refine Continuous.if_le hc (Continuous.if_le (by fun_prop) hc continuous_id continuous_const ?_)
      continuous_id continuous_const ?_
    · intro x hx
      rw [hx, hmb]
    · intro x hx
      rw [hx, ite_eq_left hab.le, hma]
  have hTs : Function.Surjective T := by
    refine hTc.surjective ?_ ?_
    · refine (rl_top I).congr' ?_
      filter_upwards [eventually_ge_atTop b] with x hx using (T3 x hx).symm
    · refine (rl_bot I).congr' ?_
      filter_upwards [eventually_le_atBot a] with x hx using (T1 x hx).symm
  refine ⟨hT.orderIsoOfSurjective T hTs, ?_, fun x hx => ?_⟩
  · show T 0 = 0
    rw [T1 0 I.apos.le]
    exact rl_zero I
  · show _ = realPt (T x)
    rcases lt_or_ge x a with h | h
    · rw [T1 x h.le, rl_spec I hx]
    · have h' : b < x := by
        by_contra h'
        exact hx ⟨h, not_lt.1 h'⟩
      rw [T3 x h'.le, rl_spec I hx]

end Boundary

/-- The missing points of the line for a pass along the side `s`. -/
def Gap (s : Side) (a b : ℝ) : Set ℝ := {y | s.opp.sign * y ∈ Icc a b}

/-- An inclusion for passes along `s`, with its boundary homeomorphism. -/
structure Inc (s : Side) (F : SphereMap) (T : ℝ ≃o ℝ) (a b : ℝ) : Prop where
  incl : Incl (fl s ∘ F ∘ fl s) a b
  zero : T 0 = 0
  real : ∀ y ∉ Gap s a b, F (realPt y) = realPt (T y)

theorem fl_realO (s : Side) (y : ℝ) : fl s (realPt y) = realPt (s.opp.sign * y) := by
  rw [fl_real, sign_opp]

theorem gap_side {s : Side} {a b y : ℝ} (ha : 0 < a) (hy : 0 ≤ s.sign * y) : y ∉ Gap s a b := by
  intro h
  have h1 := h.1
  rw [sign_opp] at h1
  linarith

theorem unconj (s : Side) (F : SphereMap) : fl s ∘ (fl s ∘ F ∘ fl s) ∘ fl s = F := by
  funext x
  simp only [Function.comp_apply, fl_fl]

namespace Inc

variable {s : Side} {F : SphereMap} {T : ℝ ≃o ℝ} {a b : ℝ}

theorem ofIncl (I : Incl (fl s ∘ F ∘ fl s) a b) : ∃ T, Inc s F T a b := by
  obtain ⟨T, h0, hT⟩ := exists_boundary I
  refine ⟨reO s.opp T, I, by rw [reO_apply, mul_zero, h0, mul_zero], fun y hy => ?_⟩
  have h1 := hT _ hy
  rw [reO_apply, ← fl_realO, ← h1]
  simp only [Function.comp_apply]
  rw [fl_fl, ← fl_realO, fl_fl]

theorem emb (h : Inc s F T a b) : Emb F := by
  have hI := h.incl
  have hF := unconj s F
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hF]
    exact (fl_cont s).comp_continuousOn (hI.cont.comp (fl_cont s).continuousOn (fl_closed s))
  · rw [← hF]
    exact (fl_inj s).injOn.comp (hI.inj.comp (fl_inj s).injOn (fl_closed s)) (mapsTo_univ _ _)
  · rw [← hF]
    show fl s ((fl s ∘ F ∘ fl s) (fl s pole)) = pole
    rw [fl_pole, hI.top, fl_pole]
  · rw [← hF]
    exact (fl_half s).comp (hI.maps.comp (fl_half s))
  · have := fl_diff s hI.diff
    rwa [hF] at this

theorem fix (h : Inc s F T a b) : F (pt 0) = pt 0 := by
  have h1 := h.real 0 (gap_side h.incl.apos (by simp))
  rw [h.zero] at h1
  simpa [realPt] using h1

theorem miss (h : Inc s F T a b) : ∃ j, 0 < s.opp.sign * j ∧ realPt j ∉ F '' closure half := by
  obtain ⟨j, hj⟩ := h.incl.gap
  refine ⟨s.opp.sign * j, ?_, ?_⟩
  · rw [← mul_assoc, sign_sq, one_mul]
    exact gap_pos h.incl hj
  · rintro ⟨x, hx, e⟩
    refine hj ⟨fl s x, fl_closed s hx, ?_⟩
    simp only [Function.comp_apply]
    rw [fl_fl, e, fl_realO, ← mul_assoc, sign_sq, one_mul]

/-- The conditions for an embedding to be an inclusion. -/
theorem of_emb (h : Emb F) (ha : 0 < a) (hab : a < b) (h0 : F (pt 0) = pt 0)
    (hr : ∀ y ∉ Gap s a b, ∃ y', F (realPt y) = realPt y')
    (hj : ∃ j, realPt j ∉ F '' closure half) : ∃ T, Inc s F T a b := by
  refine ofIncl ⟨ha, hab, ?_, ?_, ?_, fl_diff s h.diff, ?_, ?_, fun x hx => ?_, ?_⟩
  · exact (fl_cont s).comp_continuousOn (h.cont.comp (fl_cont s).continuousOn (fl_closed s))
  · exact (fl_inj s).injOn.comp (h.inj.comp (fl_inj s).injOn (fl_closed s)) (mapsTo_univ _ _)
  · exact (fl_half s).comp (h.up.comp (fl_half s))
  · simp only [Function.comp_apply, fl_zero, h0]
  · simp only [Function.comp_apply, fl_pole, h.inf]
  · obtain ⟨y, hy⟩ := hr (s.opp.sign * x) (by
      show s.opp.sign * (s.opp.sign * x) ∉ Icc a b
      rwa [← mul_assoc, sign_sq, one_mul])
    exact ⟨_, by simp only [Function.comp_apply, fl_realO, hy]; rfl⟩
  · obtain ⟨j, hj⟩ := hj
    refine ⟨s.opp.sign * j, ?_⟩
    rintro ⟨x, hx, e⟩
    refine hj ⟨fl s x, fl_closed s hx, ?_⟩
    simp only [Function.comp_apply] at e
    rw [← fl_realO] at e
    exact fl_inj s e

end Inc

end IGBlueprint.Lib.N13_2Fin
