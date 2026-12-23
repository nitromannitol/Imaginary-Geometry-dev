import IGBlueprint.Lib.N29_12FinRel

/-!
# Node 29.12: the Borel map of the regular continuation

`offGraph_of_good`: if almost every field of the conic background is good (`Gh`), there is a Borel
map which gives a continuation, unique up to a change of the clock. This is the first part of the
node.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ v : ℝ} {w u₀ : ℂ} {U : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h : Fld U}

/-- The disc with rational center and radius. -/
def td (x : (ℚ × ℚ) × ℚ) : TravelDisk := ⟨ratC x.1, x.2⟩

section Curves

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

theorem measurable_translated (z : ℂ) : Measurable fun c : Curve => c.map (translate z) :=
  (N17_2Chart.continuous_mapCurve (N30_2Trace.continuous_translate z)).measurable

end Curves

theorem measurable_read (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) {d : TravelDisk}
    (hd : d.allowed U) {z : ℂ} (hz : z ∈ points d.inside) (l : Sheet) :
    Measurable fun h : Fld U => d.read p z v l h := by
  obtain ⟨h1, h2, h3⟩ := travel_windows hd.1 hz
  have hs : Measurable (d.graph p.q z) := (spc_graph hk hG d h1 h2 h3).1
  have hcU : d.collar ≤ U := fun x hx => by
    refine (hd.2.2.2 (subset_closure ?_)).1
    have h4 : x ∈ points (ballWin d.z (2 * d.r)) := hx
    show x ∈ points (ballWin d.z (3 * d.r))
    rw [points_ball] at h4 ⊢
    exact Metric.ball_subset_ball (by linarith [hd.1]) h4
  have m1 : Measurable fun h : Fld U => l.field d.collar p h :=
    (N25_2.measurable_add_fld _).comp (N25_2.measurable_restrictField hcU)
  have m2 : Measurable (moveField (around d.collar z) z v : Fld d.collar → Fld (around d.collar z)) :=
    measurable_moveField around_maps
  have m3 := (N22_1Fin.measurable_reduceField (U := around d.collar z) (sd p.q).r).comp (m2.comp m1)
  exact (measurable_translated z).comp (hs.comp m3)

theorem read_congr {d : TravelDisk} {l l' : Sheet} (hl : EqOn l.log l'.log (points d.collar))
    (z : ℂ) (h : Fld U) : d.read p z v l h = d.read p z v l' h := by
  unfold TravelDisk.read
  rw [field_eq hl]

/-- The labels of the first readings. -/
def Fst (U : Window) (w u₀ : ℂ) : Type :=
  {x : ((ℚ × ℚ) × ℚ) × ℤ // (td x.1).allowed U ∧ w ∈ points (td x.1).inside ∧
    (discSheet 0 (ratC x.1.1) x.2).over (td x.1).collar ∧ (discSheet 0 (ratC x.1.1) x.2).log w = u₀}

/-- The labels of the inner readings. -/
def Inn (U : Window) : Type :=
  {x : (((ℚ × ℚ) × ℚ) × ℤ) × ℕ // (td x.1.1).allowed U ∧ rs x.2 ∈ points (td x.1.1).inside ∧
    (discSheet 0 (ratC x.1.1.1) x.1.2).over (td x.1.1).collar}

instance : Countable (Fst U w u₀) := by unfold Fst; infer_instance
instance : Countable (Inn U) := by unfold Inn; infer_instance

def fstRead (p : Seed) (v : ℝ) (i : Fst U w u₀) (h : Fld U) : Curve :=
  (td i.1.1).read p w v (discSheet 0 (ratC i.1.1.1) i.1.2) h

def innRead (p : Seed) (v : ℝ) (a : Inn U) (h : Fld U) : Curve :=
  (td a.1.1.1).read p (rs a.1.2) v (discSheet 0 (ratC a.1.1.1.1) a.1.1.2) h

/-- The logarithms which stay on the sheet of a disc. -/
def lset (a : Inn U) : Set ℂ := {c | Complex.exp c ∈ points (td a.1.1.1).inside ∧
  (discSheet 0 (ratC a.1.1.1.1) a.1.1.2).log (Complex.exp c) = c}

theorem isOpen_lset (a : Inn U) : IsOpen (lset a) := by
  obtain ⟨x, hd, -, hl⟩ := a
  set l := discSheet 0 (ratC x.1.1.1) x.1.2 with hld
  set d := td x.1.1 with hdd
  have hsub : points d.inside ⊆ points d.collar :=
    subset_closure.trans (inside_sub_collar d hd.1)
  have hO : IsOpen (Complex.exp ⁻¹' points d.inside) :=
    d.inside.isOpen.preimage Complex.continuous_exp
  have hc : ContinuousOn (fun c => l.log (Complex.exp c) - c) (Complex.exp ⁻¹' points d.inside) :=
    (hl.1.continuousOn.comp Complex.continuous_exp.continuousOn fun c hc => hsub hc).sub
      continuousOn_id
  have h1 := hc.isOpen_inter_preimage hO (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1))
  convert h1 using 1
  ext c
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨h2, ?_⟩
    show l.log (Complex.exp c) - c ∈ Metric.ball (0 : ℂ) 1
    rw [show l.log (Complex.exp c) = c from h3, sub_self]
    exact Metric.mem_ball_self one_pos
  · rintro ⟨h2, h3⟩
    refine ⟨h2, ?_⟩
    have h4 : Complex.exp (l.log (Complex.exp c)) = Complex.exp c := by
      rw [hl.2 _ (hsub h2)]; exact sub_zero _
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
    have h5 : l.log (Complex.exp c) - c = n * (2 * π * Complex.I) := by rw [hn]; ring
    have h6 : ‖l.log (Complex.exp c) - c‖ < 1 := mem_ball_zero_iff.1 h3
    have h7 : ‖(n : ℂ) * (2 * π * Complex.I)‖ = |(n : ℝ)| * (2 * π) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Complex.norm_two, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast]
    rw [h5, h7] at h6
    have hn0 : n = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      nlinarith [Real.pi_gt_three]
    rw [hn0] at h5
    show l.log (Complex.exp c) = c
    simpa [sub_eq_zero] using h5

/-- A sheet on a travel disc is one of the list. -/
theorem sheet_label {d : TravelDisk} (hd : d.allowed U) {l : Sheet} (hl0 : l.z = 0)
    (hl : l.over d.collar) : ∃ (x : (ℚ × ℚ) × ℚ) (N : ℤ), d = td x ∧
      EqOn l.log (discSheet 0 (ratC x.1) N).log (points (td x).collar) ∧
      (discSheet 0 (ratC x.1) N).over (td x).collar := by
  obtain ⟨q, ρ, rfl, hρ, hok⟩ := allowed_cases hd
  have h0 : (0 : ℂ) ∉ Metric.ball (ratC q) (2 * (ρ : ℝ)) := by
    have := (hok 0).notMem
    simpa [cl] using this
  obtain ⟨N, hN⟩ := exists_label (q := ratC q) (ρ := 2 * (ρ : ℝ)) (by linarith) h0 hl0 hl
  exact ⟨(q, ρ), N, rfl, hN, discSheet_over (by linarith) h0 N⟩

theorem cont_of_rl {y : Pt}
    (H : Rl U u₀ (fun i : Fst U w u₀ => fstRead p v i h) (fun a => innRead p v a h) lset y)
    (hw : Complex.exp u₀ = w) : (⟨y⟩ : OffRay).continuation p u₀ v h := by
  subst hw
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  refine ⟨⟨y.continuous, h1, ?_, offRay_localArc y.continuous h3, fun z hz => h4.nolim hz⟩, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩; exact ⟨h2 t, Complex.exp_ne_zero _⟩
  · intro d hd hin l hl0 hl hlog
    obtain ⟨x, N, rfl, hN, hov⟩ := sheet_label hd hl0 hl
    have hc := inside_sub_collar _ hd.1 (subset_closure hin)
    obtain ⟨t, ht, h7⟩ := h5 ⟨(x, N), hd, hin, hov, (hN hc).symm.trans hlog⟩
    exact ⟨t, ht, h7.trans (read_congr hN _ _).symm⟩
  · intro t ht
    obtain ⟨s, r, hs, hr, a, h7, h8, i, j, h9, h10, h11, h12⟩ := h6 t ht
    exact ⟨td a.1.1.1, discSheet 0 (ratC a.1.1.1.1) a.1.1.2, rs a.1.2, a.2.1,
      ratPoint_iff.2 ⟨_, rfl⟩, a.2.2.1, rfl, a.2.2.2, s, r, i, j, h7, hs, hr, h8, h9, h10, h11, h12⟩

theorem rl_of_cont (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w h) (hU : w ∈ points U)
    (hw : Complex.exp u₀ = w) :
    ∃ y : Pt, Rl U u₀ (fun i : Fst U w u₀ => fstRead p v i h) (fun a => innRead p v a h) lset y := by
  obtain ⟨y, hy, hb, hp⟩ := exists_reg (hk := hk) (hG := hG) hv hh hU hw
  have hc := cont_of_reg hv hh hw hy hb
  subst hw
  refine ⟨⟨y, hy.cont⟩, hy.zero, hy.mem, fun s hs => (hy.fl s hs).locArc, hp, fun i => ?_,
    fun t ht => ?_⟩
  · exact hc.2.1 _ i.2.1 i.2.2.1 _ rfl i.2.2.2.1 i.2.2.2.2
  · obtain ⟨d, l, z, hd, hzr, hz, hl0, hl, s, r, i, j, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc.2.2 t ht
    obtain ⟨x, N, rfl, hN, hov⟩ := sheet_label hd hl0 hl
    obtain ⟨q, rfl⟩ := ratPoint_iff.1 hzr
    obtain ⟨n, hn⟩ := rs_range q
    rw [← hn] at hz h8
    have hsub := inside_sub_collar _ hd.1
    refine ⟨s, r, h2, h3, ⟨((x, N), n), hd, hz, hov⟩, h1, fun m hm => ⟨(h4 m hm).1, ?_⟩,
      i, j, h5, h6, h7, h8.trans (congrArg (fun c : Curve => c.part i j) (read_congr hN _ _))⟩
    exact (hN (hsub (subset_closure (h4 m hm).1))).symm.trans (h4 m hm).2

open scoped Classical in
/-- **The Borel map of the continuation.** -/
theorem offGraph_of_good (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (b : Background)
    [IsFiniteMeasure b.law] (hv : φ * (sd p.q).σ = v)
    (hU : Complex.exp u₀ ∈ points b.U)
    (hh : ∀ᵐ h ∂b.law, Gh hk hG F φ (Complex.exp u₀) h) :
    OffGraph b p u₀ v (offGraph b p u₀ v) := by
  refine Classical.epsilon_spec (p := OffGraph b p u₀ v) ?_
  have hsb : StandardBorelSpace (Fld b.U) := LQGMetric.standardBorelSpace_distOn b.U
  obtain ⟨τ, hB, hP⟩ := hsb.polish
  obtain ⟨G, hGm, hGe⟩ := @exists_sel (Fld b.U) τ hP _ hB (Fst b.U (Complex.exp u₀) u₀) (Inn b.U)
    _ _ b.U u₀ (fun i => fstRead p v i) (fun i => measurable_read hk hG i.2.1 i.2.2.1 _)
    (fun a => innRead p v a) (fun a => measurable_read hk hG a.2.1 a.2.2.1 _) lset isOpen_lset
    b.law _
  refine ⟨fun h => ⟨G h⟩, ?_, ?_⟩
  · have h1 : Measurable fun h : Fld b.U =>
        ((fun t => (G h) t : ℝ → ℂ), decide (Continuous (G h))) := by
      refine Measurable.prodMk (measurable_pi_iff.2 fun t => ?_) ?_
      · exact (continuous_eval_const t).measurable.comp hGm
      · have : (fun h : Fld b.U => decide (Continuous (G h))) = fun _ => true := by
          funext h; exact decide_eq_true (G h).continuous
        rw [this]; exact measurable_const
    exact measurable_comap_iff.2 h1
  · filter_upwards [hh, hGe] with h h1 h2
    have h3 := cont_of_rl (h2 (rl_of_cont hv h1 hU rfl)) rfl
    exact ⟨h3, fun a ha => same_of_cont hv h1 hU h3 ha⟩

end IGBlueprint.Lib.N29_12Fin
