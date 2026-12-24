import IGBlueprint.Lib.N80_5FinBnkGeo

/-!
# Bank lemma, file 4: heights and derivative arguments on the stub

`J` a marked cut, `e` a ray up to the time of `J` which carries the stub. On the strip: `ζ = diskLift` (log of the disk coordinate `u`), `L` a logarithm of `e.j`,
`log z = ζ + log (F u / u)` and `log z = -L + Q` up to a whole number of turns (`heights`). The sum of the arguments of the derivatives of the three maps
`w ↦ ζ ↦ log z ↦ -L` tends to 0 on the stub, with NO multiple of `2π` (`turns`): this point was uncertain before.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real NNReal

namespace IGBlueprint.Lib.N80_5FinBnk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_2 (strip isOpen_strip convex_strip neBot_left ringSet logMap)
open IGBlueprint.Lib.N79_1PosSta (E map_facts turn_facts)
open IGBlueprint.Lib.N21_3 (recipChart)

/-- `log (z j(z) / e^t)`, normalized at infinity. -/
def qL (e : PlaneRay) (t : ℝ) : ℂ → ℂ := e.extLog t (fun x => x * e.jCoord t x / Real.exp t)
/-- `log (- z² j'(z) / e^t)`, normalized at infinity. -/
def dL (e : PlaneRay) (t : ℝ) : ℂ → ℂ := e.extLog t (fun x => -x ^ 2 * deriv (e.jCoord t) x / Real.exp t)
/-- `log (F u / u)`, real at 0. -/
def rM (M : OuterObservation) : ℂ → ℂ := logRatio D (localCoord M.diskChart) (Real.log (deriv (localCoord M.diskChart) 0).re)
/-- `log F' u`, real at 0. -/
def dM (M : OuterObservation) : ℂ → ℂ := logDeriv D (localCoord M.diskChart) (Real.log (deriv (localCoord M.diskChart) 0).re)

theorem diskLogs {M : OuterObservation} (hM : M.good) :
    DiskLogs (localCoord M.diskChart) (rM M) (dM M) (Real.log (deriv (localCoord M.diskChart) 0).re) := by
  obtain ⟨-, a1, a2, a3, -, -⟩ := N80_5FinFix.chart_facts hM
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := N80_5FinFix.logs_facts hM
  exact ⟨a1, a2, a3, b1, b2, b3, b4, b5, b6⟩

variable {J : AnnularCut} {e : PlaneRay}

/-- What the strip knows of the ray. -/
structure StubData (J : AnnularCut) (e : PlaneRay) (L : ℂ → ℂ) (α : ℝ → ℝ) : Prop where
  chart : reciprocalDisk (e.trace J.time) J.time (e.inv J.time)
  ext : ∀ w ∈ strip J.modulus, E J w ∈ e.exterior J.time
  dL : DifferentiableOn ℂ L (strip J.modulus)
  eL : ∀ w ∈ strip J.modulus, exp (L w) = e.jCoord J.time (E J w)
  turn : TurnMap (strip J.modulus) fun w => -L w
  mono : StrictMono α
  per : ∀ y, α (y + 2 * π) = α y + 2 * π
  lim : ∀ y : ℝ, Tendsto L (𝓝[strip J.modulus] ((y : ℂ) * I)) (𝓝 (((-α y : ℝ) : ℂ) * I))
  der : ∀ y : ℝ, ∃ θ : ℝ, 0 < θ ∧ Tendsto (deriv fun w => -L w) (𝓝[strip J.modulus] (((0 : ℝ) : ℂ) + y * I)) (𝓝 (θ : ℂ))
  tip : cis (α J.driver) = cis (e.U J.time)

theorem stub_data (hJ : J.marked) (hg : e.geometricTo J.time) (hs : J.stub = e.prefixTo J.time) : ∃ L α, StubData J e L α := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨g, hgen, hsg, htip⟩ := hJ.2.2.2.2.2.2.2.1
  obtain ⟨hη, n, hU⟩ := ray_match hgen hg (hsg.symm.trans hs)
  have htr : g.trace J.time = e.trace J.time := N27_1.TipRead.trace_congr hη
  have hinv : g.inv J.time = e.inv J.time := N27_1.TipRead.inv_congr hη
  have hf : reciprocalDisk (e.trace J.time) J.time (e.inv J.time) := (hg.2.2.2 J.time le_rfl).2.1.1
  have hfill : J.fill = (e.domain J.time)ᶜ := by
    unfold AnnularCut.fill
    rw [hsg, N27_1.PrefixState.trace_prefixTo hgen, htr]; rfl
  have hreg : J.region = J.outer.region ∩ e.domain J.time := by
    unfold AnnularCut.region; rw [hfill, sdiff_eq, compl_compl]
  have hF : Extended J.map (pt '' ringSet J.modulus) (J.outer.region ∩ e.domain J.time) := hreg ▸ hJ.2.2.2.2.1
  obtain ⟨d1, d2, d3, d4, d5, d6, -, -⟩ := N79_2.exterior_read (O := J.outer.region) (c := J.outer.diskChart) hm hf hF (N79_1PosSta.isOpen_outer J)
    isPreconnected_connectedComponentIn (N78_Member.pole_notMem_region J hJ) (hfill ▸ hJ.2.1) (hfill ▸ ⟨_, N78_Member.zero_mem_fill J hJ⟩)
    hJ.1.2.2.2.1 hJ.2.2.2.2.2.2.2.2.1 (fun w => e.jCoord J.time (E J w)) rfl
  obtain ⟨L, hLd, hLe⟩ := N79_2.exists_strip_log hm d1 d2
  obtain ⟨T, ⟨α, h1, h2, h3⟩, h4⟩ := strip_edge hm hLd hLe d3 d4 d5 d6
  refine ⟨L, α, hf, fun w hw => ?_, hLd, hLe, T, h1, h2, h3, h4, ?_⟩
  · have : E J w ∈ pt ⁻¹' J.region := (map_facts hJ).2.2 ▸ mem_image_of_mem _ hw
    rw [hreg] at this; exact this.2
  · -- the tip
    have := neBot_left hm J.driver
    have a1 : Tendsto (fun w => e.jCoord J.time (E J w)) (𝓝[strip J.modulus] ((J.driver : ℂ) * I)) (𝓝 (exp (((-α J.driver : ℝ) : ℂ) * I))) :=
      ((continuous_exp.tendsto _).comp (h3 J.driver)).congr' (eventually_nhdsWithin_of_forall hLe)
    have a2 : Tendsto (fun w => e.jCoord J.time (E J w)) (𝓝[strip J.modulus] ((J.driver : ℂ) * I)) (𝓝 (cis (g.w J.time))) := by
      refine htip.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
      have h5 : g.j J.time = e.j J.time := by unfold PlaneRay.j; rw [hinv]
      have h6 : pt (E J w) = J.logPoint w := (J.logPoint_read hJ).1 w hw
      show value (g.j J.time (J.logPoint w)) = value (e.j J.time (pt (E J w)))
      rw [h5, h6]
    have a3 : cis (-α J.driver) = cis (-g.U J.time) := by
      have a5 : cis (-α J.driver) = cis (g.w J.time) := tendsto_nhds_unique a1 a2
      obtain ⟨k, hk⟩ := N79_2.cis_eq_cis (N24_5.cis_neg_w g J.time)
      rw [a5, show g.w J.time = -g.U J.time + ((-k : ℤ) : ℝ) * (2 * π) by push_cast; linarith, N79_2.cis_add_int]
    have a4 : cis (-g.U J.time) = cis (-e.U J.time) := by
      rw [hU _ le_rfl, show -(e.U J.time + n * fullTurn) = -e.U J.time + ((-n : ℤ) : ℝ) * (2 * π) by unfold fullTurn; push_cast; ring, N79_2.cis_add_int]
    obtain ⟨k, hk⟩ := N79_2.cis_eq_cis (a3.trans a4)
    rw [show α J.driver = e.U J.time + ((-k : ℤ) : ℝ) * (2 * π) by push_cast; linarith, N79_2.cis_add_int]

/-- The two logarithms of the physical point. -/
theorem heights (hJ : J.marked) {L : ℂ → ℂ} {α : ℝ → ℝ} (S : StubData J e L α) :
    ∃ n : ℤ, ∀ w ∈ strip J.modulus, J.diskLift w + rM J.outer (J.diskLog w) = -L w + qL e J.time (E J w) + J.time + n * tau := by
  obtain ⟨l, d, hP, hQ, -⟩ := ext_logs S.chart
  have hle := (N78_Member.diskLift_spec J hJ).2.1
  have hld := (N78_Member.diskLift_spec J hJ).1
  have hlogc := (N78_Member.diskLog_diff J hJ).1
  have H := diskLogs hJ.1
  have hcE := (map_facts hJ).1.continuousOn
  have hop : ContinuousOn (qL e J.time) (e.exterior J.time) := (N21_3.extLog_Q_spec S.chart).1.continuousOn
  have hc : ContinuousOn (fun w => J.diskLift w + rM J.outer (J.diskLog w) - (-L w + qL e J.time (E J w) + J.time)) (strip J.modulus) :=
    (hld.continuousOn.add (H.dl.continuousOn.comp hlogc.continuousOn fun w hw => (read_E hJ hw).2.1)).sub
      ((S.dL.continuousOn.neg.add (hop.comp hcE S.ext)).add continuousOn_const)
  have h1 : ∀ w ∈ strip J.modulus, exp (J.diskLift w + rM J.outer (J.diskLog w) - (-L w + qL e J.time (E J w) + J.time)) = 1 := fun w hw => by
    obtain ⟨-, r1, r2⟩ := read_E hJ hw
    have hu : J.diskLog w ≠ 0 := by rw [← hle w hw]; exact exp_ne_zero _
    have hj := N21_3.jCoord_mem S.chart (S.ext w hw)
    have hz0 : E J w ≠ 0 := N78_OlfFin.E_ne hJ hw
    have hexp : (Real.exp J.time : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have hj0 : e.jCoord J.time (E J w) ≠ 0 := hj.2
    rw [exp_sub, exp_add, exp_add, exp_add, hle w hw, H.el _ r1 hu, r2, exp_neg, S.eL w hw, qL, (N21_3.extLog_Q_spec S.chart).2.2 _ (S.ext w hw), ← ofReal_exp]
    field_simp
  have hk := const_exp (convex_strip J.modulus).isPreconnected hc h1
  obtain ⟨w₀, hw₀⟩ := S.turn.ne
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (h1 w₀ hw₀)
  refine ⟨n, fun w hw => ?_⟩
  have := (hk w hw w₀ hw₀).trans hn
  have ht : tau = 2 * π * I := by simp [tau]
  rw [ht]; linear_combination this

/-- **The arguments of the derivatives add up to 0 on the stub.** -/
theorem turns (hJ : J.marked) {L : ℂ → ℂ} {α : ℝ → ℝ} (S : StubData J e L α) (y : ℝ) :
    Tendsto (fun w => J.diskTurn w + ((dM J.outer (J.diskLog w)).im - (rM J.outer (J.diskLog w)).im) +
      ((dL e J.time (E J w)).im - (qL e J.time (E J w)).im)) (𝓝[strip J.modulus] ((y : ℂ) * I)) (𝓝 0) := by
  obtain ⟨l, d, hP, hQ, hD⟩ := ext_logs S.chart
  have hle := (N78_Member.diskLift_spec J hJ).2.1
  have H := diskLogs hJ.1
  obtain ⟨T1, -⟩ := disk_turnMap hJ
  have T2 := half_turn H
  have T3 := half_turn hP
  obtain ⟨L₁, b₁⟩ := exists_branch T1
  obtain ⟨L₂, b₂⟩ := exists_branch T2
  obtain ⟨K₁, c₁⟩ := exists_branch S.turn
  obtain ⟨K₂, c₂⟩ := exists_branch T3
  have mg : MapsTo J.diskLift (strip J.modulus) halfL := fun w hw => by
    show (J.diskLift w).re < 0
    have := (read_E hJ hw).2.1
    rw [← hle w hw, mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff] at this; exact this
  have mh : MapsTo L (strip J.modulus) halfL := fun w hw => by
    show (L w).re < 0
    have := (N21_3.jCoord_mem S.chart (S.ext w hw)).1
    rw [← S.eL w hw, mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff] at this; exact this
  obtain ⟨n, hn⟩ := heights hJ S
  have hE : ∀ w ∈ strip J.modulus, logForm (rM J.outer) (J.diskLift w) = -logForm l (L w) + n * tau := fun w hw => by
    have h1 := hn w hw
    have h2 : qL e J.time (E J w) = -J.time - l (e.jCoord J.time (E J w)) := hQ _ (S.ext w hw)
    unfold logForm
    rw [hle w hw, S.eL w hw]
    linear_combination h1 + h2
  have h0 := edge_small S.turn c₁ S.der y
  rw [ofReal_zero, zero_add] at h0
  refine h0.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
  have h1 := branch_comp T1 S.turn b₁ b₂ c₁ c₂ mg mh T2 T3 hE hw
  rw [half_branch H b₂ (mg hw), half_branch hP c₂ (mh hw), turn_right hJ b₁ hw, hle w hw, S.eL w hw] at h1
  have h2 : (qL e J.time (E J w)).im = -(l (e.jCoord J.time (E J w))).im := by rw [qL, hQ _ (S.ext w hw)]; simp
  have h3 : (dL e J.time (E J w)).im = -(d (e.jCoord J.time (E J w))).im := by rw [dL, hD _ (S.ext w hw)]; simp
  beta_reduce
  rw [h2, h3]; linarith

end IGBlueprint.Lib.N80_5FinBnk
