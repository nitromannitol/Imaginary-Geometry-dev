import IGBlueprint.Lib.N6_5FinChoose

/-!
# Node 6.5: a function of either curve of a pair does not see the middle of the first curve

`same_ends_eq`: let the law `M` of a pair `(x, y)` be read beside `x` on the side `τ` and beside
`y` on the opposite side, and let `g x = h y` almost surely. If `y` has late contacts with the
shore on its own side of `x`, then `g x₁ = g x₂` for any two typical `x₁, x₂` with common ends.
The input is the comparison of the resampling laws beside two holders with the same ends and
middles off the shore (node 6.4).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N15_4Fin (ft_mem)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

/-- Small closed balls inside the half-plane with rational data. -/
def balls : Set (Set Sph) :=
  range fun q : {q : ℚ × ℚ × ℚ // q.2.2 < q.2.1} =>
    pt '' Metric.closedBall (⟨q.1.1, q.1.2.1⟩ : ℂ) q.1.2.2

theorem balls_countable : balls.Countable := countable_range _

theorem balls_spec {K : Set Sph} (h : K ∈ balls) : IsClosed K ∧ K ⊆ half := by
  obtain ⟨⟨⟨a, b, r⟩, hq⟩, rfl⟩ := h
  refine ⟨((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨z, ?_, rfl⟩
  have h1 : |(z - (⟨a, b⟩ : ℂ)).im| ≤ r :=
    (Complex.abs_im_le_norm _).trans (by simpa [dist_eq_norm] using hz)
  have h2 : (z - (⟨a, b⟩ : ℂ)).im = z.im - b := by simp
  rw [h2] at h1
  have h3 : ((r : ℚ) : ℝ) < b := by exact_mod_cast hq
  show 0 < z.im
  linarith [(abs_le.1 h1).1]

theorem exists_ball {z : Sph} (hz : z ∈ half) : ∃ K ∈ balls, z ∈ K := by
  obtain ⟨u, hu, rfl⟩ := hz
  have hu' : 0 < u.im := hu
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0 : ℝ) < u.im / 2 by linarith)
  have hr2 : (0 : ℝ) < r / 2 := by linarith
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show u.re - r / 2 < u.re + r / 2 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show u.im - r / 2 < u.im + r / 2 by linarith)
  have hrb : (r : ℝ) < b := by linarith
  refine ⟨_, ⟨⟨(a, b, r), by exact_mod_cast hrb⟩, rfl⟩, u, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (u - (⟨a, b⟩ : ℂ)).re = u.re - a := by simp
  have e2 : (u - (⟨a, b⟩ : ℂ)).im = u.im - b := by simp
  rw [e1, e2]
  have h1 : |u.re - a| ≤ r / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : |u.im - b| ≤ r / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  show |u.re - a| + |u.im - b| ≤ (r : ℝ)
  linarith

/-- The input from node 6.4. -/
def MiddleInput (k : ℝ) (w : Word) (τ : Side) (b : ℝ) : Prop :=
  ∀ c d : Curve, Holder c τ w → Holder d τ w → SameEndsOff τ c d →
    HolderLaw k w τ b c (holderDraw k w τ b c) ∧ HolderLaw k w τ b d (holderDraw k w τ b d) ∧
      CommonPart (holderDraw k w τ b c) (holderDraw k w τ b d)

variable {M : Measure (Curve × Curve)} {k b₁ b₂ : ℝ} {w₁ w₂ : Word} {τ : Side} {g h : Curve → ℝ}

/-- The first typical property of a holder. -/
structure Fit (k : ℝ) (w : Word) (b : ℝ) (τ : Side) (g h : Curve → ℝ) (x : Curve) : Prop where
  good : Good x
  holder : Holder x τ w
  up : ∀ ε : ℝ, 0 < ε → ∃ a ∈ Ioo 0 ε, x.run a ∈ half
  eq : ∀ᵐ y ∂N5_3Fin.resample k w b τ good, g x = h y

/-- **Changing the middle of a typical holder does not change `g`.** -/
theorem Fit.middle (hk : ordinary k) (hw : w₁.legal) (hb : -2 < b₁)
    (h64 : MiddleInput k w₁ τ b₁) {x x' : Curve} (hx : Fit k w₁ b₁ τ g h x)
    (hx' : Fit k w₁ b₁ τ g h x') (hs : SameEndsOff τ x x') : g x = g x' := by
  obtain ⟨a1, a2, ν, hν, n1, n2⟩ := h64 x x' hx.holder hx'.holder hs
  rw [holder_unique hk hx.good hw hb a1] at n1
  rw [holder_unique hk hx'.good hw hb a2] at n2
  have e1 : ∀ᵐ y ∂ν, g x = h y := n1.ae_le hx.eq
  have e2 : ∀ᵐ y ∂ν, g x' = h y := n2.ae_le hx'.eq
  obtain ⟨y, h1, h2⟩ := (e1.and e2).exists
  exact h1.trans h2.symm

/-- The property of a pair used for the change. -/
def Changes (k : ℝ) (w : Word) (b : ℝ) (τ : Side) (g h : Curve → ℝ) (x y : Curve) : Prop :=
  ∀ K ∈ balls, ∀ J ∈ landings τ.opp,
    y.firstTime J < 1 ∧ x.firstTime K < x.firstTime {hitPt J y} →
      ∃ x', Fit k w b τ g h x' ∧ g x' = h y ∧ Mid K (hitPt J y) (shore τ) x' ∧
        ends K (hitPt J y) x' = ends K (hitPt J y) x

theorem ae_resample (hk : ordinary k) {w : Word} (hw : w.legal) {b : ℝ} (hb : -2 < b) {x : Curve}
    (hx : Good x) : ∀ᵐ y ∂N5_3Fin.resample k w b τ hx,
      Good y ∧ ∀ z ∈ y.trace, z ∈ shore τ.opp → z ∈ x.trace := by
  have := countable_disks (σ := τ) hx
  have : ∀ i : Disks τ x, IsProbabilityMeasure (armLaw k w b i) := prob_arm hk.1 hw hb
  have hP : IsProbabilityMeasure (armProd k w b τ x) := by unfold armProd; infer_instance
  refine AeFactor.ae_map_of_ae (measurable_glue hx) ?_
  filter_upwards [ae_pieces hk hx hw hb] with Y hY
  rw [glue_eq hx hY]
  exact ⟨⟨pasted_simple hx hY, pasted_chord hx hY⟩, fun z hz hs => opp_trace hx hY hz hs⟩

theorem prob_resample (hk : ordinary k) {w : Word} (hw : w.legal) {b : ℝ} (hb : -2 < b) {x : Curve}
    (hx : Good x) : IsProbabilityMeasure (N5_3Fin.resample k w b τ hx) := by
  have := countable_disks (σ := τ) hx
  have : ∀ i : Disks τ x, IsProbabilityMeasure (armLaw k w b i) := prob_arm hk.1 hw hb
  have hP : IsProbabilityMeasure (armProd k w b τ x) := by unfold armProd; infer_instance
  exact (Measure.isProbabilityMeasure_map_iff (measurable_glue hx).aemeasurable).2 hP

/-- **Almost every pair can be changed.** -/
theorem ae_changes [IsFiniteMeasure M] (hk : flowing k) (hw₂ : w₂.legal) (hb₂ : -2 < b₂)
    (dX : Dis M k w₁ b₁ τ) (dY : Dis (M.map Prod.swap) k w₂ b₂ τ.opp)
    (hgh : ∀ᵐ q ∂M, g q.1 = h q.2)
    (hup : ∀ᵐ x ∂M.map Prod.fst, Holder x τ w₁ ∧ ∀ ε : ℝ, 0 < ε → ∃ a ∈ Ioo 0 ε, x.run a ∈ half) :
    (∀ᵐ x ∂M.map Prod.fst, Fit k w₁ b₁ τ g h x) ∧
      ∀ᵐ q ∂M, Changes k w₁ b₁ τ g h q.1 q.2 := by
  have hfit : ∀ᵐ x ∂M.map Prod.fst, Fit k w₁ b₁ τ g h x := by
    filter_upwards [dX.good, hup, dX.ae hgh] with x h1 h2 h3
    exact ⟨h1, h2.1, h2.2, h3 h1⟩
  refine ⟨hfit, ?_⟩
  have hsw : ∀ {S : Curve × Curve → Prop}, (∀ᵐ q ∂M, S q) ↔
      ∀ᵐ q ∂M.map Prod.swap, S q.swap := by
    intro S
    have := (MeasurableEquiv.prodComm (α := Curve) (β := Curve)).measurableEmbedding.ae_map_iff
      (μ := M) (p := fun q => S q.swap)
    exact this.symm
  have hN : (M.map Prod.swap) {q | ¬(g q.2 = h q.1 ∧ Fit k w₁ b₁ τ g h q.2)} = 0 := by
    have h1 : ∀ᵐ q ∂M, g q.1 = h q.2 ∧ Fit k w₁ b₁ τ g h q.1 :=
      hgh.and (ae_of_ae_map measurable_fst.aemeasurable hfit)
    exact hsw.1 h1
  refine hsw.2 ?_
  unfold Changes
  have : IsFiniteMeasure (M.map Prod.swap) := inferInstance
  rw [ae_ball_iff balls_countable]
  intro K hK
  rw [ae_ball_iff (landings_countable τ.opp)]
  intro J hJ
  obtain ⟨hK1, hK2⟩ := balls_spec hK
  obtain ⟨hJ1, hJ2⟩ := landings_closed hJ
  filter_upwards [pair_move dY hk hw₂ hb₂ hK1 hK2 hJ1 hJ2 hN] with q hq hqh
  obtain ⟨x', h1, h2, h3⟩ := hq hqh
  rw [opp_opp] at h2
  have h1' := not_not.1 h1
  exact ⟨x', h1'.2, h1'.1, h2, h3⟩

/-- **Typical first curves with common ends have the same value.** -/
theorem same_ends_eq [IsFiniteMeasure M] (hk : flowing k) (hw₁ : w₁.legal) (hb₁ : -2 < b₁)
    (hw₂ : w₂.legal) (hb₂ : -2 < b₂) (h64 : MiddleInput k w₁ τ b₁)
    (dX : Dis M k w₁ b₁ τ) (dY : Dis (M.map Prod.swap) k w₂ b₂ τ.opp)
    (hgh : ∀ᵐ q ∂M, g q.1 = h q.2) (hfar : ∀ᵐ q ∂M, Far τ.opp q.2)
    (hup : ∀ᵐ x ∂M.map Prod.fst, Holder x τ w₁ ∧ ∀ ε : ℝ, 0 < ε → ∃ a ∈ Ioo 0 ε, x.run a ∈ half) :
    ∃ S : Set Curve, (∀ᵐ x ∂M.map Prod.fst, x ∈ S) ∧ ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ a b u v : ℝ,
      0 < a → a < b → b < 1 → 0 < u → u < v → v < 1 → x₁.part 0 a = x₂.part 0 u →
      x₁.part b 1 = x₂.part v 1 → g x₁ = g x₂ := by
  have ho := flow_ordinary hk
  obtain ⟨hfit, hch⟩ := ae_changes hk hw₂ hb₂ dX dY hgh hup
  refine ⟨{x | Fit k w₁ b₁ τ g h x ∧ ∀ hx : Good x, ∀ᵐ y ∂N5_3Fin.resample k w₁ b₁ τ hx,
    Changes k w₁ b₁ τ g h x y ∧ Far τ.opp y}, ?_, ?_⟩
  · filter_upwards [hfit, dX.ae (hch.and hfar)] with x h1 h2 using ⟨h1, h2⟩
  rintro x₁ ⟨f1, c1⟩ x₂ ⟨f2, c2⟩ a b u v ha hab hb hu huv hv hstart htail
  have g1 := f1.good
  have g2 := f2.good
  have A1 := (ae_resample (τ := τ) ho hw₁ hb₁ g1).and ((c1 g1).and f1.eq)
  have A2 := (ae_resample (τ := τ) ho hw₁ hb₁ g2).and ((c2 g2).and f2.eq)
  obtain ⟨J, hJ, s, s', hs, hs1, hs', hs1', ht, n1, n2, p1, p2, hoff⟩ :=
    choice ho hw₁ hb₁ g1 g2 (A1.mono fun y hy => ⟨hy.1.1, hy.2.1.2⟩)
      (A2.mono fun y hy => ⟨hy.1.1, hy.2.1.2⟩) (ha.trans hab) hb (hu.trans huv) hv htail
  obtain ⟨hJ1, hJ2⟩ := landings_closed hJ
  -- a visit of a ball in the common initial part
  obtain ⟨e, he, heh⟩ := f1.up a ha
  obtain ⟨K, hK, heK⟩ := exists_ball heh
  obtain ⟨hK1, hK2⟩ := balls_spec hK
  have h0K : pt 0 ∉ K := fun h0 => by
    have : pt 0 ∈ shore τ := by
      have := (end_contacts (σ := τ) g1.2).1.2
      have h3 : x₁.run 0 ∈ shore τ := this
      rwa [show x₁.run 0 = pt 0 from g1.2.1] at h3
    exact disjoint_left.1 shore_half this (hK2 h0)
  have hle : x₁.firstTime K ≤ e := first_le ⟨he.1.le, (he.2.trans (hab.trans hb)).le⟩ heK
  have hf : x₁.firstTime K < a := hle.trans_lt he.2
  have hf0 : 0 < x₁.firstTime K := by
    refine lt_of_le_of_ne (ft_mem K x₁).1 fun h3 => h0K ?_
    have := first_spec hK1 (hf.trans (hab.trans hb))
    rwa [← h3, show x₁.run 0 = pt 0 from g1.2.1] at this
  obtain ⟨hthr, hf2⟩ := through_share hK1 g1.1 g2.1 ha (hab.trans hb).le hu (huv.trans hv).le
    hstart hf0 hf
  -- one curve at a time
  have one : ∀ {x : Curve} (hx : Good x) {q : ℝ} (_ : q < 1) (_ : x.firstTime K < q)
      (_ : ∀ t ∈ Icc 0 q, x.run t ∉ J)
      (_ : 0 < N5_3Fin.resample k w₁ b₁ τ hx {y | y.firstTime J < 1})
      (_ : ∀ᵐ y ∂N5_3Fin.resample k w₁ b₁ τ hx,
        (Good y ∧ ∀ z ∈ y.trace, z ∈ shore τ.opp → z ∈ x.trace) ∧
          (Changes k w₁ b₁ τ g h x y ∧ Far τ.opp y) ∧ g x = h y),
      ∃ t ∈ Ioo q 1, x.run t ∈ J ∧ ∃ x', Fit k w₁ b₁ τ g h x' ∧ g x' = g x ∧
        Mid K (x.run t) (shore τ) x' ∧ ends K (x.run t) x' = ends K (x.run t) x := by
    intro x hx q hq hfq hnJ hpos hae
    obtain ⟨y, hy1, ⟨hyG, hytr⟩, ⟨hych, -⟩, hyeq⟩ :
        ∃ y, y.firstTime J < 1 ∧ (Good y ∧ ∀ z ∈ y.trace, z ∈ shore τ.opp → z ∈ x.trace) ∧
          (Changes k w₁ b₁ τ g h x y ∧ Far τ.opp y) ∧ g x = h y := by
      by_contra! hno
      refine hpos.ne' (measure_mono_null ?_ (ae_iff.1 hae))
      intro y hy hyc
      exact hno y hy hyc.1 hyc.2.1 hyc.2.2
    have hzJ : hitPt J y ∈ J := first_spec hJ1 hy1
    obtain ⟨t, ht, hte⟩ := hytr _ (mem_trace_of (ft_mem J y)) (hJ2 hzJ)
    have hte' : x.run t = hitPt J y := hte
    have htq : q < t := by
      by_contra hn
      exact hnJ t ⟨ht.1, not_lt.1 hn⟩ (hte' ▸ hzJ)
    have ht1 : t < 1 := by
      refine lt_of_le_of_ne ht.2 fun h1 => ?_
      have h2 : y.run (y.firstTime J) = y.run 1 := by
        rw [show y.run 1 = pole from hyG.2.2.1, ← show x.run 1 = pole from hx.2.2.1, ← h1]
        exact hte.symm
      exact hy1.ne (hyG.1 (ft_mem J y) ⟨zero_le_one, le_rfl⟩ h2)
    obtain ⟨x', q1, q2, q3, q4⟩ := hych K hK J hJ ⟨hy1, by
      rw [← hte', first_run hx.1 ht]; exact hfq.trans htq⟩
    exact ⟨t, ⟨htq, ht1⟩, hte' ▸ hzJ, x', q1, q2.trans hyeq.symm, hte' ▸ q3, hte' ▸ q4⟩
  obtain ⟨t₁, ht₁, hJt₁, x₁', r1, r2, r3, r4⟩ :=
    one g1 hs1 (hf.trans (hab.trans_le hs)) n1 p1 A1
  obtain ⟨t₂', ht₂', hJt₂', x₂', q1, q2, q3, q4⟩ :=
    one g2 hs1' (hf2.trans (huv.trans_le hs')) n2 p2 A2
  have hs0 := (ha.trans hab).trans_le hs
  have hs0' := (hu.trans huv).trans_le hs'
  obtain ⟨θ, hθ⟩ := share g1.1 g2.1 hs0.le hs1 le_rfl hs0'.le hs1' le_rfl ht
  obtain ⟨t₂, ht₂, rfl⟩ := hθ.surj t₂' ⟨ht₂'.1.le, ht₂'.2.le⟩
  have ht₂o : t₂ ∈ Ioo s 1 := by
    refine ⟨lt_of_le_of_ne ht₂.1 fun h1 => ?_, lt_of_le_of_ne ht₂.2 fun h1 => ?_⟩
    · have := ht₂'.1
      rw [← h1, hθ.left] at this
      exact lt_irrefl _ this
    · have := ht₂'.2
      rw [h1, hθ.right] at this
      exact lt_irrefl _ this
  rw [hθ.run t₂ ht₂] at hJt₂' q3 q4
  have hm := match_ends (τ := τ) hK1 h0K g1 g2 r1.good q1.good hthr hs0 hs1 hs0' hs1' ht ht₁ ht₂o
    (hoff t₁ ht₁ t₂ ht₂o hJt₁ hJt₂') r4 q4 r3 q3
  rw [← r2, ← q2]
  exact Fit.middle ho hw₁ hb₁ h64 r1 q1 hm

end IGBlueprint.Lib.N6_5Fin
