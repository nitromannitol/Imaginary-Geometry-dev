import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1Dkr01

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 3950 to 4521. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_FullFromStopped

section RemainderPart
set_option autoImplicit false

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal Classical
set_option autoImplicit false

/-! 79.1, `Transport` in the form of ig-max (`ig-Q-groupL.md` section 2), from named pieces (igx-s2, 23 Dec).
`GrowSome`   some measurable growth exists at level `s`. Supplier: piece `Grow` (s3, x1) and Measurability (c3).
`Fiber`      under `K J` the field grows `I` to `J` itself. PROVED below.
`Order`      two levels `u < s` are two times `T < T'` on one stopped line. PROVED below from `Nested` and
             `DrivenLines` (s4), with `modulus_falls` of GrowthEdgeRoot.
`Remainder`  (a), LOCALITY. NO SUPPLIER: what is left of the line of `I` after the stub of `J` is a line of `J`
             in the restricted field. The line may be followed a little further than asked: where it touches
             the stub it ends on the left edge of `J`, and `lineBefore` wants an end inside the strip.
`GrowGrow`   (c), deterministic: a growth of a growth is a growth. Supplier: s2 (boundary values of the maps).
`CrossCarries` (b), the first half. Supplier: s2; needs (a) for the full lines and, after a collision, the piece
             of the second line in the closed pocket. Not split yet. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
set_option autoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root79Remainder
open IGBlueprint AnnularCut IGBlueprint.Root79Transport

/-! ### An initial part of a line is a line -/
theorem part_of_prefix (c : Curve) {u x y : ℝ} (hu : u ∈ unitInterval) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    (c.part 0 u).part x y = c.part (u * x) (u * y) := by
  show Curve.ofFun (fun s => (c.part 0 u).run (x + (y - x) * s)) =
    Curve.ofFun (fun s => c.run (u * x + (u * y - u * x) * s))
  refine IGBlueprint.Lib.N27_1.CurveSplit.ofFun_congr_I fun s => ?_
  have hs : x + (y - x) * (s : ℝ) ∈ unitInterval :=
    ⟨by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2]⟩
  rw [IGBlueprint.Lib.N27_1.CurveSplit.run_part0 c hu hs]
  congr 1; ring

theorem part_ofFun_prefix {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    ∃ μ ∈ Icc (0 : ℝ) 1, (Curve.ofFun F).part 0 μ = Curve.ofFun (fun s => F (0 + (ν - 0) * s)) := by
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hF
  have hs : Icc (0 : ℝ) ν ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hν.2
  refine ⟨φ ν, hφ.maps hν, ?_⟩
  have := IGBlueprint.Lib.N47_2Fin.part_of (d := Curve.ofFun F) (G := F) (σ := φ) hν.1 (hφ.toClk.cont.mono hs)
    (hφ.mono.mono hs) (fun t ht => hφ.run t (hs ht))
  rwa [hφ.toClk.zero] at this

theorem subarc_shorter (c R : Curve) {a b b' : ℝ} (h : (c.part a b).subarc R) (ha : 0 ≤ a) (hb' : a < b')
    (hbb : b' ≤ b) (hb : b ≤ 1) : (c.part a b').subarc R := by
  obtain ⟨p, hp, q, hq, e⟩ := h
  have hab : a < b := hb'.trans_le hbb
  set ν := (b' - a) / (b - a) with hνd
  have hν : ν ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  have hmul : (b - a) * ν = b' - a := by rw [hνd]; field_simp [(sub_pos.2 hab).ne']
  have run_c : Continuous c.run := IGBlueprint.Lib.N17_2Window.continuous_run c
  have run_R : Continuous R.run := IGBlueprint.Lib.N17_2Window.continuous_run R
  have hF : ContinuousOn (fun s => c.run (a + (b - a) * s)) (Icc 0 1) := (run_c.comp (by fun_prop)).continuousOn
  have hG : ContinuousOn (fun s => R.run (p + (q - p) * s)) (Icc 0 1) := (run_R.comp (by fun_prop)).continuousOn
  obtain ⟨μ, hμ, e1⟩ := part_ofFun_prefix hF hν
  have e2 : (Curve.ofFun (fun s => c.run (a + (b - a) * s))).part 0 μ = c.part a b' := by
    rw [e1]
    refine IGBlueprint.Lib.N27_1.CurveSplit.ofFun_congr_I fun s => ?_
    show c.run _ = c.run _
    congr 1
    linear_combination (s : ℝ) * hmul
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hG
  obtain ⟨ν', hν', eν⟩ := hφ.surj hμ
  have hs : Icc (0 : ℝ) ν' ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hν'.2
  have e3 := IGBlueprint.Lib.N47_2Fin.part_of (d := Curve.ofFun (fun s => R.run (p + (q - p) * s)))
    (G := fun s => R.run (p + (q - p) * s)) (σ := φ) hν'.1 (hφ.toClk.cont.mono hs)
    (hφ.mono.mono hs) (fun t ht => hφ.run t (hs ht))
  rw [hφ.toClk.zero, eν] at e3
  have hpq : p ≤ q := hq.1
  have hq' : p + (q - p) * ν' ∈ Icc p 1 :=
    ⟨by nlinarith [hν'.1], by nlinarith [hν'.2, hq.2]⟩
  refine ⟨p, hp, _, hq', ?_⟩
  have e4 : R.part p (p + (q - p) * ν') = Curve.ofFun (fun s => R.run (p + (q - p) * (0 + (ν' - 0) * s))) := by
    refine IGBlueprint.Lib.N27_1.CurveSplit.ofFun_congr_I fun s => ?_
    show R.run _ = R.run _
    congr 1; ring
  have e5 : R.part p q = Curve.ofFun (fun s => R.run (p + (q - p) * s)) := rfl
  rw [e4, ← e3, ← e5, e, ← e2]
  rfl

theorem follows_prefix (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve)
    (hf : I.follows p h s A) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : I.follows p h s (A.part 0 u) := by
  have hu : u ∈ unitInterval := ⟨hu0.le, hu1⟩
  have run : ∀ t ∈ Icc (0 : ℝ) 1, (A.part 0 u).run t = A.run (u * t) := fun t ht =>
    IGBlueprint.Lib.N27_1.CurveSplit.run_part0 A hu ht
  have key : ∀ (R : Curve) (t a b : ℝ), t ∈ Ico (0 : ℝ) 1 → 0 ≤ a → a ≤ u * t → u * t < b → b < 1 →
      (A.part a b).subarc R → ∃ b₁, u * t < u * b₁ ∧ b₁ < 1 ∧ t < b₁ ∧ ((A.part 0 u).part (a / u) b₁).subarc R := by
    intro R t a b ht ha hat htb hb1 hsub
    have hut : u * t < u := by nlinarith [ht.2]
    set b' := min b ((u * t + u) / 2) with hb'
    have h1 : u * t < b' := lt_min htb (by linarith)
    have h2 : b' < u := (min_le_right _ _).trans_lt (by linarith)
    have e1 : u * (b' / u) = b' := by field_simp [hu0.ne']
    have e2 : u * (a / u) = a := by field_simp [hu0.ne']
    have h3 : t < b' / u := by rw [lt_div_iff₀ hu0, mul_comm]; exact h1
    have h4 : b' / u < 1 := (div_lt_one hu0).2 h2
    refine ⟨b' / u, by rw [e1]; exact h1, h4, h3, ?_⟩
    have hab : a / u ≤ b' / u := div_le_div_of_nonneg_right (by linarith) hu0.le
    rw [part_of_prefix A hu (div_nonneg ha hu0.le) hab h4.le, e1, e2]
    exact subarc_shorter A R hsub ha (hat.trans_lt h1) (min_le_left _ _) hb1.le
  constructor
  · intro t ht hs
    rw [run t (Ioo_subset_Icc_self ht)] at hs
    have hut : u * t ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hu0 ht.1, by nlinarith [ht.2, ht.1]⟩
    obtain ⟨c, z, δ, η, ε, a, b, hc, hz, h1, h2, h3, hrest⟩ := hf.1 (u * t) hut hs
    obtain ⟨hzV, hU, ha, hat, htb, hb1, hsub⟩ := hrest
    obtain ⟨b₁, -, hb₁, htb₁, hsub'⟩ := key _ t a b (Ioo_subset_Ico_self ht) ha.le hat.le htb hb1 hsub
    refine ⟨c, z, δ, η, ε, a / u, b₁, hc, hz, h1, h2, h3, hzV, hU, div_pos ha hu0, ?_, htb₁, hb₁, hsub'⟩
    rw [div_lt_iff₀ hu0, mul_comm]; exact hat
  · intro t ht hs
    rw [run t (Ico_subset_Icc_self ht)] at hs
    have hut : u * t ∈ Ico (0 : ℝ) 1 := ⟨mul_nonneg hu0.le ht.1, by nlinarith [ht.2, ht.1]⟩
    obtain ⟨c, ε, y, a, b, hε, h2ε, hy, hcase, hready, htb, hb1, hsub⟩ := hf.2 (u * t) hut hs
    have ha : 0 ≤ a ∧ a ≤ u * t := by
      rcases hcase with ⟨e, ea, -⟩ | ⟨h1, h2, -⟩
      · exact ⟨ea.ge, by rw [ea]; exact hut.1⟩
      · exact ⟨h1.le, h2.le⟩
    obtain ⟨b₁, -, hb₁, htb₁, hsub'⟩ := key _ t a b ht ha.1 ha.2 htb hb1 hsub
    refine ⟨c, ε, y, a / u, b₁, hε, h2ε, hy, ?_, hready, htb₁, hb₁, hsub'⟩
    rcases hcase with ⟨e, ea, ey⟩ | ⟨h1, h2, h3⟩
    · have : t = 0 := by
        rcases mul_eq_zero.1 e with h | h
        · exact absurd h hu0.ne'
        · exact h
      exact Or.inl ⟨this, by rw [ea, zero_div], ey⟩
    · refine Or.inr ⟨div_pos h1 hu0, ?_, h3⟩
      rw [div_lt_iff₀ hu0, mul_comm]; exact h2

/-! ### The chart of a cut on a line -/
theorem chart_cont (I : AnnularCut) (hI : I.marked) :
    ContinuousOn (I.logPoint ∘ value) (pt '' {w : ℂ | w.re ∈ Icc 0 I.modulus}) := by
  rintro _ ⟨w, hw, rfl⟩
  have e : 𝓝[pt '' {w : ℂ | w.re ∈ Icc 0 I.modulus}] (pt w) = Filter.map pt (𝓝[{w : ℂ | w.re ∈ Icc 0 I.modulus}] w) :=
    OnePoint.nhdsWithin_coe_image _ _
  show Tendsto (I.logPoint ∘ value) (𝓝[pt '' {w : ℂ | w.re ∈ Icc 0 I.modulus}] (pt w)) (𝓝 (I.logPoint (value (pt w))))
  rw [e, tendsto_map'_iff]
  exact (IGBlueprint.QGrow.strip_facts I hI).cont w hw

theorem line_in (I : AnnularCut) (hm : 0 < I.modulus) (A : Curve) (h : A.trace ⊆ I.strip ∪ I.base) :
    A.trace ⊆ pt '' {w : ℂ | w.re ∈ Icc 0 I.modulus} := by
  refine h.trans (union_subset (image_mono fun w hw => ?_) (image_mono fun w hw => ?_))
  · exact Ioo_subset_Icc_self hw
  · have e : w.re = 0 := hw
    show w.re ∈ Icc 0 I.modulus
    rw [e]; exact ⟨le_rfl, hm.le⟩

theorem value_cont : ContinuousOn value (range pt) := by
  rintro _ ⟨w, rfl⟩
  have h : ContinuousAt value (pt w) := OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
  exact h.continuousWithinAt

theorem chart_line (I : AnnularCut) (hI : I.marked) (A : Curve) (h : A.trace ⊆ I.strip ∪ I.base) :
    ContinuousOn (I.logPoint ∘ value) A.trace :=
  (chart_cont I hI).mono (line_in I hI.2.2.2.1 A h)

theorem chart_run (I : AnnularCut) (hI : I.marked) (A : Curve) (h : A.trace ⊆ I.strip ∪ I.base) (f : ℝ → ℝ)
    (hf : Continuous f) (hm : MapsTo f (Icc 0 1) (Icc 0 1)) :
    ContinuousOn (fun s => I.logPoint (value (A.run (f s)))) (Icc 0 1) :=
  (chart_line I hI A h).comp (((IGBlueprint.Lib.N17_2Window.continuous_run A).comp hf).continuousOn)
    (fun x hx => ⟨f x, hm hx, rfl⟩)

theorem re_bound (I : AnnularCut) (hm : 0 < I.modulus) (A : Curve) (h : A.trace ⊆ I.strip ∪ I.base) :
    ∃ m0 < I.modulus, ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : ℂ, A.run t = pt w ∧ 0 ≤ w.re ∧ w.re ≤ m0 := by
  have at_ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : ℂ, A.run t = pt w ∧ 0 ≤ w.re ∧ w.re < I.modulus := by
    intro t ht
    rcases h ⟨t, ht, rfl⟩ with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    · exact ⟨w, e.symm, hw.1.le, hw.2⟩
    · have e0 : w.re = 0 := hw
      exact ⟨w, e.symm, e0.ge, e0 ▸ hm⟩
  have hc : ContinuousOn (fun t => (value (A.run t)).re) (Icc 0 1) := by
    refine Complex.continuous_re.comp_continuousOn (value_cont.comp
      (IGBlueprint.Lib.N17_2Window.continuous_run A).continuousOn fun t ht => ?_)
    obtain ⟨w, e, -⟩ := at_ t ht
    exact ⟨w, e.symm⟩
  obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hc
  have val : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, A.run t = pt w → (value (A.run t)).re = w.re := by
    intro t _ w e; rw [e]; rfl
  obtain ⟨w0, e0, -, lt0⟩ := at_ t0 ht0
  refine ⟨w0.re, lt0, fun t ht => ?_⟩
  obtain ⟨w, e, h0, -⟩ := at_ t ht
  have := hmax ht
  simp only [mem_setOf_eq] at this
  rw [val t ht w e, val t0 ht0 w0 e0] at this
  exact ⟨w, e, h0, this⟩

/-! ### Long lines of the grown cut leave the trace of a line of the old one -/
theorem exit (I J : AnnularCut) (A : Curve) (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer)
    (hA : A.trace ⊆ I.strip ∪ I.base) :
    ∃ N : ℕ, ∀ n ≥ N, 1/((n:ℝ)+1) < J.modulus ∧ ∀ w : ℂ, w.re = J.modulus - 1/((n:ℝ)+1) →
      J.logPoint w ∉ (I.logPoint ∘ value) '' A.trace := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hmJ : 0 < J.modulus := hJ.2.2.2.1
  have sI := IGBlueprint.QGrow.strip_facts I hI
  have sJ := IGBlueprint.QGrow.strip_facts J hJ
  obtain ⟨m0, hm0, hre⟩ := re_bound I hm A hA
  obtain ⟨F, hF, -, hv⟩ := IGBlueprint.QGrow.cut_ringMap_val I hI
  obtain ⟨F', hF', -, hv'⟩ := IGBlueprint.QGrow.cut_ringMap_val J hJ
  obtain ⟨hDd, hDi, -, -, -, -⟩ := IGBlueprint.QGrow.chart_facts I hI
  set D := localCoord I.outer.diskChart with hD
  set m1 := max m0 (I.modulus / 2) with hm1
  have hm1m : m1 < I.modulus := max_lt hm0 (by linarith)
  have hm10 : 0 < m1 := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hρ : Real.exp (m1 - I.modulus) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  obtain ⟨r0, hr0, hback⟩ := hF.back _ hρ
  set r := max r0 0 with hr
  have hr1 : r < 1 := max_lt hr0 one_pos
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball 0 1 := Metric.closedBall_subset_ball hr1
  set S0 : Set Sph := pt '' (D '' Metric.closedBall 0 r) with hS0
  have S0c : IsClosed S0 :=
    (((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn (hDd.continuousOn.mono hsub)).image
      OnePoint.continuous_coe).isClosed
  have hin : ∀ w : ℂ, 0 < w.re → w.re ≤ m1 → I.logPoint w ∈ S0 := by
    intro w h1 h2
    have hζ : Complex.exp (w - I.modulus) ∈ IGBlueprint.Lib.N30_1FinKoebe.Ann (Real.exp (-I.modulus)) 1 := by
      show Real.exp (-I.modulus) < ‖Complex.exp (w - I.modulus)‖ ∧ ‖Complex.exp (w - I.modulus)‖ < 1
      rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
      exact ⟨Real.exp_lt_exp.2 (by linarith), Real.exp_lt_one_iff.2 (by linarith)⟩
    have hle : ‖F (Complex.exp (w - I.modulus))‖ ≤ r := by
      refine le_trans (le_of_not_gt fun c => ?_) (le_max_left _ _)
      have := hback _ hζ c
      rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re] at this
      exact absurd (Real.exp_lt_exp.1 this) (by linarith)
    have hne : I.logPoint w ≠ pole := sI.fin w ⟨h1.le, h2.trans_lt hm1m⟩
    obtain ⟨v, hv1⟩ := OnePoint.ne_infty_iff_exists.1 hne
    refine ⟨v, ⟨_, mem_closedBall_zero_iff.2 hle, ?_⟩, hv1⟩
    rw [hv _ hζ]
    show value (I.logPoint w) = v
    rw [← hv1]; rfl
  have hall : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ m1 → I.logPoint w ∈ S0 := by
    intro w h1 h2
    rcases h1.lt_or_eq with h1 | h1
    · exact hin w h1 h2
    set T : Set ℂ := {z | 0 < z.re ∧ z.re ≤ m1} with hT
    have hwT : w ∈ closure T := by
      have t0 : Tendsto (fun x : ℝ => w + x) (𝓝[>] 0) (𝓝 w) := by
        have : Tendsto (fun x : ℝ => w + x) (𝓝 0) (𝓝 (w + ((0 : ℝ) : ℂ))) :=
          (continuous_const.add Complex.continuous_ofReal).tendsto 0
        rw [Complex.ofReal_zero, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto t0 ?_
      filter_upwards [Ioo_mem_nhdsGT hm10] with x hx
      show 0 < (w + x).re ∧ (w + x).re ≤ m1
      rw [Complex.add_re, Complex.ofReal_re, ← h1, zero_add]
      exact ⟨hx.1, hx.2.le⟩
    have hcont : ContinuousWithinAt I.logPoint T w :=
      (sI.cont w ⟨h1.le, h1 ▸ hm.le⟩).mono fun z hz => ⟨hz.1.le, hz.2.trans hm1m.le⟩
    have := hcont.mem_closure_image hwT
    refine (closure_minimal (image_subset_iff.2 fun z hz => ?_) S0c) this
    exact hin z hz.1 hz.2
  have hK : (I.logPoint ∘ value) '' A.trace ⊆ S0 := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨w, e, h0, h1⟩ := hre t ht
    rw [e]
    exact hall w h0 (h1.trans (le_max_left _ _))
  obtain ⟨ρ, hρ1, hout⟩ := hF'.out (1 - r) (by linarith)
  have small : ∀ᶠ n : ℕ in atTop, ρ < Real.exp (-(1/((n:ℝ)+1))) ∧ 1/((n:ℝ)+1) < J.modulus := by
    have t0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have t1 : Tendsto (fun n : ℕ => Real.exp (-(1/((n:ℝ)+1)))) atTop (𝓝 1) := by
      have := (Real.continuous_exp.tendsto (-0)).comp t0.neg
      rwa [neg_zero, Real.exp_zero] at this
    exact (t1.eventually (lt_mem_nhds hρ1)).and (t0.eventually (gt_mem_nhds hmJ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 small
  refine ⟨N, fun n hn => ⟨(hN n hn).2, fun w hw hmem => ?_⟩⟩
  have hpos : (0 : ℝ) < 1/((n:ℝ)+1) := Nat.one_div_pos_of_nat
  have hn2 := (hN n hn).2
  have hζ : Complex.exp (w - J.modulus) ∈ IGBlueprint.Lib.N30_1FinKoebe.Ann (Real.exp (-J.modulus)) 1 := by
    show Real.exp (-J.modulus) < ‖Complex.exp (w - J.modulus)‖ ∧ ‖Complex.exp (w - J.modulus)‖ < 1
    rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
    exact ⟨Real.exp_lt_exp.2 (by linarith), Real.exp_lt_one_iff.2 (by linarith)⟩
  have hgt : r < ‖F' (Complex.exp (w - J.modulus))‖ := by
    have := hout _ hζ (by
      rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, hw]
      have e : J.modulus - 1/((n:ℝ)+1) - J.modulus = -(1/((n:ℝ)+1)) := by ring
      rw [e]; exact (hN n hn).1)
    linarith
  obtain ⟨v, ⟨y, hy, hyv⟩, hv1⟩ := hK hmem
  have hval : value (J.logPoint w) = D (F' (Complex.exp (w - J.modulus))) := by
    have := hv' _ hζ
    rw [ho] at this
    exact this.symm
  have : D (F' (Complex.exp (w - J.modulus))) = D y := by
    rw [← hval, ← hv1, hyv]; rfl
  have hball : F' (Complex.exp (w - J.modulus)) ∈ Metric.ball (0 : ℂ) 1 := (hF'.bij.mapsTo hζ).1
  have := hDi hball (hsub hy) this
  rw [this] at hgt
  exact absurd (mem_closedBall_zero_iff.1 hy) (not_le.2 hgt)

/-- The image of the end of a line is not constant. -/
theorem not_const (I : AnnularCut) (hI : I.marked) (A : Curve) (hs : A.Simple) (hf : A.finish ∈ I.strip)
    {t1 : ℝ} (h0 : 0 ≤ t1) (h1 : t1 < 1) :
    ∃ t ∈ Icc t1 1, I.logPoint (value (A.run t)) ≠ I.logPoint (value (A.run 1)) := by
  by_contra c
  push Not at c
  have sI := IGBlueprint.QGrow.strip_facts I hI
  obtain ⟨w1, hw1, e1⟩ := hf
  have e1' : A.run 1 = pt w1 := e1.symm
  have run_c : Continuous A.run := IGBlueprint.Lib.N17_2Window.continuous_run A
  have hr : ∀ᶠ t in 𝓝 (1 : ℝ), A.run t ∈ range pt := by
    refine run_c.continuousAt.preimage_mem_nhds (OnePoint.isOpenEmbedding_coe.isOpen_range.mem_nhds ?_)
    rw [e1']; exact ⟨w1, rfl⟩
  have hv : Tendsto (fun t => value (A.run t)) (𝓝 1) (𝓝 w1) := by
    have h : ContinuousAt value (pt w1) := OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    have h2 : Tendsto A.run (𝓝 1) (𝓝 (pt w1)) := e1' ▸ run_c.tendsto 1
    exact h.tendsto.comp h2
  have hopen : IsOpen {w : ℂ | w.re ∈ Ioo 0 I.modulus ∧ ‖w - w1‖ < 1} :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
  have hmem : ∀ᶠ t in 𝓝 (1 : ℝ), value (A.run t) ∈ {w : ℂ | w.re ∈ Ioo 0 I.modulus ∧ ‖w - w1‖ < 1} :=
    hv.eventually_mem (hopen.mem_nhds ⟨hw1, by simp⟩)
  obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ : ∃ t, (A.run t ∈ range pt ∧
      value (A.run t) ∈ {w : ℂ | w.re ∈ Ioo 0 I.modulus ∧ ‖w - w1‖ < 1}) ∧ t ∈ Ioo t1 1 := by
    have h2 : ∀ᶠ t in 𝓝[<] (1 : ℝ), (A.run t ∈ range pt ∧
        value (A.run t) ∈ {w : ℂ | w.re ∈ Ioo 0 I.modulus ∧ ‖w - w1‖ < 1}) ∧ t ∈ Ioo t1 1 :=
      ((hr.and hmem).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT h1)
    exact h2.exists
  have heq := c t ⟨ht3.1.le, ht3.2.le⟩
  rw [e1'] at heq
  obtain ⟨n, hn⟩ := (sI.inj _ ht2.1 w1 hw1).1 (congrArg value heq)
  have hn0 : n = 0 := by
    by_contra hn0
    have h2 : ‖(n : ℂ) * IGBlueprint.Lib.N79_1RingEdge.τ‖ < 1 := by
      have : (n : ℂ) * IGBlueprint.Lib.N79_1RingEdge.τ = -(value (A.run t) - w1) := by
        linear_combination -hn
      rw [this, norm_neg]; exact ht2.2
    have h3 : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hn0
    have h4 : (1 : ℝ) ≤ ‖IGBlueprint.Lib.N79_1RingEdge.τ‖ := by
      have : ‖IGBlueprint.Lib.N79_1RingEdge.τ‖ = 2 * π := by
        unfold IGBlueprint.Lib.N79_1RingEdge.τ
        rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          mul_one]
      rw [this]; linarith [Real.two_le_pi]
    rw [norm_mul] at h2
    nlinarith [norm_nonneg (n : ℂ)]
  rw [hn0] at hn
  simp only [Int.cast_zero, zero_mul, add_zero] at hn
  have : A.run t = A.run 1 := by
    obtain ⟨v, hv1⟩ := ht1
    have : value (A.run t) = v := by rw [← hv1]; rfl
    rw [e1', ← hv1, ← this, ← hn]
  exact ht3.2.ne (hs ⟨h0.trans ht3.1.le, ht3.2.le⟩ ⟨zero_le_one, le_rfl⟩ this)

/-! ### The deterministic step -/
theorem step (p : PairParameters) (I J : AnnularCut) (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer)
    (h : Fld I.window) (A B' C : Curve) (T σ : ℝ) (hA : I.lineBefore p h false A) (hC : I.lineBefore p h false C)
    (hB' : J.lineBefore p (restrictField J.window h) false B')
    (hthin : interior {t ∈ Icc (0 : ℝ) 1 | B'.run t ∈ J.base} = ∅)
    (hT : T ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioo (0 : ℝ) 1) (hCA : C.part 0 σ = A.part 0 T)
    (hphys : phys I (C.part σ 1) = phys J B') (hcmp : A.Prefix C ∨ C.Prefix A)
    (w : ℂ) (hw : B'.finish = pt w) (hexit : J.logPoint w ∉ (I.logPoint ∘ value) '' A.trace)
    (T₁ : ℝ) (hT₁ : T₁ ∈ Ioo T 1) :
    ∃ T₂ ∈ Ico T₁ 1, ∃ B : Curve, J.lineBefore p (restrictField J.window h) false B ∧
      phys J B = phys I (A.part T T₂) ∧
      interior {t ∈ Icc (0 : ℝ) 1 | B.run t ∈ J.base} = ∅ := by
  have hTI : T ∈ unitInterval := ⟨hT.1.le, hT.2.le⟩
  have T1 : (0 : ℝ) < 1 - T := by linarith [hT.2]
  have affm : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → MapsTo (fun s => a + (b - a) * s) (Icc (0:ℝ) 1) (Icc 0 1) :=
    fun a b h0 hab hb s hs => ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  set F : ℝ → Sph := fun x => J.logPoint (value (B'.run x)) with hFd
  set G : ℝ → Sph := fun x => I.logPoint (value (A.run (T + (1 - T) * x))) with hGd
  have hFc : ContinuousOn F (Icc 0 1) := chart_run J hJ B' hB'.2.2.2.1 id continuous_id (mapsTo_id _)
  have hGc : ContinuousOn G (Icc 0 1) :=
    chart_run I hI A hA.2.2.2.1 (fun x => T + (1 - T) * x) (by fun_prop) (affm T 1 hT.1.le hT.2.le le_rfl)
  set E : Curve := phys J B' with hEd
  have hE : E = Curve.ofFun F := rfl
  set Dc : Curve := phys I (A.part T 1) with hDd
  have hD : Dc = Curve.ofFun G :=
    IGBlueprint.Lib.N60_4Fin.part_map (A := A) (Φ := I.logPoint ∘ value) hT.1.le hT.2.le le_rfl
      (chart_line I hI A hA.2.2.2.1)
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hFc
  obtain ⟨ψ, hψ⟩ := IGBlueprint.Lib.N62_7Fin.exists_clocked hGc
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have Drun : ∀ x ∈ Icc (0 : ℝ) 1, Dc.run (ψ x) = G x := fun x hx => by rw [hD]; exact hψ.run x hx
  have Erun : ∀ x ∈ Icc (0 : ℝ) 1, E.run (φ x) = F x := fun x hx => by rw [hE]; exact hφ.run x hx
  have notpre : ¬ E.Prefix Dc := by
    rintro ⟨τ, hτ, he⟩
    have h1 : E.finish = F 1 := by
      have := Erun 1 i1
      rwa [hφ.toClk.one] at this
    have h2 : E.finish = Dc.run τ := by
      show E.run 1 = _
      rw [← he, IGBlueprint.Lib.N27_1.CurveSplit.run_part0 Dc hτ unitInterval.one_mem, mul_one]
    obtain ⟨y, hy, hyτ⟩ := hψ.surj hτ
    rw [← hyτ, Drun y hy, h1] at h2
    have h3 : F 1 = J.logPoint w := by
      show J.logPoint (value (B'.run 1)) = _
      rw [show B'.run 1 = pt w from hw]; rfl
    apply hexit
    rw [← h3, h2]
    exact ⟨_, ⟨_, affm T 1 hT.1.le hT.2.le le_rfl hy, rfl⟩, rfl⟩
  have DpreE : Dc.Prefix E := by
    have Csimple : C.Simple := hC.1
    have Cc := chart_line I hI C hC.2.2.2.1
    have Crun : Continuous C.run := IGBlueprint.Lib.N17_2Window.continuous_run C
    rcases hcmp with ⟨τ', hτ', he⟩ | ⟨τ', hτ', he⟩
    · have e1 : σ = τ' * T := by
        have h1 : C.part 0 σ = C.part 0 (τ' * T) := by
          rw [hCA, ← he, IGBlueprint.Lib.N1_1.part_part C hτ' hTI]
        have h2 := congrArg Curve.finish h1
        rw [IGBlueprint.Lib.N47_3Fin.run_part_one, IGBlueprint.Lib.N47_3Fin.run_part_one] at h2
        exact Csimple ⟨hσ.1.le, hσ.2.le⟩ (unitInterval.mul_mem hτ' hTI) h2
      have hτ0 : 0 < τ' := by
        refine hτ'.1.lt_of_ne fun c => ?_
        rw [← c, zero_mul] at e1
        exact hσ.1.ne' e1
      have hστ : σ < τ' := by rw [e1]; nlinarith [hT.2]
      have e2 : A.part T 1 = C.part σ τ' := by
        rw [← he, IGBlueprint.Lib.N27_1.CurveSplit.part_suffix_prefix C hτ' hTI, ← e1]
      set H : ℝ → Sph := fun x => I.logPoint (value (C.run (σ + (1 - σ) * x))) with hHd
      have hHc : ContinuousOn H (Icc 0 1) :=
        chart_run I hI C hC.2.2.2.1 (fun x => σ + (1 - σ) * x) (by fun_prop) (affm σ 1 hσ.1.le hσ.2.le le_rfl)
      have hEH : E = Curve.ofFun H := by
        rw [← hphys]
        exact IGBlueprint.Lib.N60_4Fin.part_map (A := C) (Φ := I.logPoint ∘ value) hσ.1.le hσ.2.le le_rfl Cc
      set μ := (τ' - σ) / (1 - σ) with hμd
      have s1 : (0 : ℝ) < 1 - σ := by linarith [hσ.2]
      have hμ : μ ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) s1.le, (div_le_one s1).2 (by linarith [hτ'.2])⟩
      have hmul : (1 - σ) * μ = τ' - σ := by rw [hμd]; field_simp [s1.ne']
      obtain ⟨χ, hχ, eχ⟩ := part_ofFun_prefix hHc hμ
      have hDH : Dc = Curve.ofFun (fun s => H (0 + (μ - 0) * s)) := by
        rw [hDd, e2]
        refine (IGBlueprint.Lib.N60_4Fin.part_map (A := C) (Φ := I.logPoint ∘ value) hσ.1.le hστ.le hτ'.2 Cc).trans ?_
        refine IGBlueprint.Lib.N27_1.CurveSplit.ofFun_congr_I fun s => ?_
        show I.logPoint (value (C.run _)) = I.logPoint (value (C.run _))
        congr 3
        linear_combination (-(s : ℝ)) * hmul
      exact ⟨χ, hχ, by rw [hEH, eχ, hDH]⟩
    · exfalso
      apply notpre
      have hσI : σ ∈ unitInterval := ⟨hσ.1.le, hσ.2.le⟩
      have e1 : τ' * σ = T := by
        have h1 : A.part 0 (τ' * σ) = A.part 0 T := by
          rw [← IGBlueprint.Lib.N1_1.part_part A hτ' hσI, he, hCA]
        have h2 := congrArg Curve.finish h1
        rw [IGBlueprint.Lib.N47_3Fin.run_part_one, IGBlueprint.Lib.N47_3Fin.run_part_one] at h2
        exact hA.1 (unitInterval.mul_mem hτ' hσI) hTI h2
      have hTτ : T < τ' := by
        have hτ0 : 0 < τ' := by
          refine hτ'.1.lt_of_ne fun c => ?_
          rw [← c, zero_mul] at e1
          exact hT.1.ne e1
        rw [← e1]; nlinarith [hσ.2]
      have e2 : C.part σ 1 = A.part T τ' := by
        rw [← he, IGBlueprint.Lib.N27_1.CurveSplit.part_suffix_prefix A hτ' hσI, e1]
      set μ := (τ' - T) / (1 - T) with hμd
      have hμ : μ ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) T1.le, (div_le_one T1).2 (by linarith [hτ'.2])⟩
      have hmul : (1 - T) * μ = τ' - T := by rw [hμd]; field_simp [T1.ne']
      obtain ⟨χ, hχ, eχ⟩ := part_ofFun_prefix hGc hμ
      have hEG : E = Curve.ofFun (fun s => G (0 + (μ - 0) * s)) := by
        rw [← hphys, e2]
        refine (IGBlueprint.Lib.N60_4Fin.part_map (A := A) (Φ := I.logPoint ∘ value) hT.1.le hTτ.le hτ'.2
          (chart_line I hI A hA.2.2.2.1)).trans ?_
        refine IGBlueprint.Lib.N27_1.CurveSplit.ofFun_congr_I fun s => ?_
        show I.logPoint (value (A.run _)) = I.logPoint (value (A.run _))
        congr 3
        linear_combination (-(s : ℝ)) * hmul
      exact ⟨χ, hχ, by rw [hD, eχ, hEG]⟩
  obtain ⟨τ, hτ, he⟩ := DpreE
  set x1 := (T₁ - T) / (1 - T) with hx1d
  have hx1 : x1 ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [hT₁.1]) T1, (div_lt_one T1).2 (by linarith [hT₁.2])⟩
  have hx1m : (1 - T) * x1 = T₁ - T := by rw [hx1d]; field_simp [T1.ne']
  have x1I : x1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx1
  have nc : ∃ x ∈ Icc x1 1, G x ≠ G 1 := by
    obtain ⟨t, ht, hne⟩ := not_const I hI A hA.1 hA.2.2.1 (t1 := T₁) (by linarith [hT.1, hT₁.1]) hT₁.2
    refine ⟨(t - T) / (1 - T), ⟨div_le_div_of_nonneg_right (by linarith [ht.1]) T1.le,
      (div_le_one T1).2 (by linarith [ht.2])⟩, ?_⟩
    have e1 : T + (1 - T) * ((t - T) / (1 - T)) = t := by field_simp [T1.ne']; ring
    have e2 : T + (1 - T) * 1 = (1 : ℝ) := by ring
    show I.logPoint (value (A.run _)) ≠ I.logPoint (value (A.run _))
    rw [e1, e2]; exact hne
  have D1 : Dc.run 1 = G 1 := by
    have := Drun 1 i1
    rwa [hψ.toClk.one] at this
  have hψ1 : ψ x1 < 1 := by
    refine lt_of_le_of_ne (hψ.maps x1I).2 fun c => ?_
    obtain ⟨x, hx, hne⟩ := nc
    have xI : x ∈ Icc (0 : ℝ) 1 := ⟨x1I.1.trans hx.1, hx.2⟩
    have : ψ x = 1 := le_antisymm (hψ.maps xI).2 (c ▸ hψ.mono x1I xI hx.1)
    apply hne
    rw [← Drun x xI, this, D1]
  have τ0 : 0 < τ := by
    refine hτ.1.lt_of_ne fun c => ?_
    obtain ⟨x, hx, hne⟩ := nc
    have xI : x ∈ Icc (0 : ℝ) 1 := ⟨x1I.1.trans hx.1, hx.2⟩
    have cst : ∀ y ∈ Icc (0 : ℝ) 1, Dc.run y = E.run 0 := by
      intro y hy
      rw [← he, ← c, IGBlueprint.Lib.N27_1.CurveSplit.run_part0 E unitInterval.zero_mem hy, zero_mul]
    apply hne
    rw [← Drun x xI, cst _ (hψ.maps xI), ← D1, cst 1 i1]
  have hψ0 : 0 ≤ ψ x1 := (hψ.maps x1I).1
  have hv : τ * ψ x1 < τ := by nlinarith
  have hv0 : 0 ≤ τ * ψ x1 := mul_nonneg τ0.le hψ0
  obtain ⟨u2, hu2, e2⟩ := hφ.surj (show τ * ψ x1 + (τ - τ * ψ x1) / 3 ∈ Icc (0:ℝ) 1 from
    ⟨by linarith, by linarith [hτ.2]⟩)
  obtain ⟨u3, hu3, e3⟩ := hφ.surj (show τ * ψ x1 + 2 * (τ - τ * ψ x1) / 3 ∈ Icc (0:ℝ) 1 from
    ⟨by linarith, by linarith [hτ.2]⟩)
  have h23 : u2 < u3 := by
    by_contra c
    have := hφ.mono hu3 hu2 (not_lt.1 c)
    rw [e2, e3] at this
    linarith
  obtain ⟨u, hu, hub⟩ : ∃ u ∈ Ioo u2 u3, B'.run u ∉ J.base := by
    by_contra c
    push Not at c
    have hsub : Ioo u2 u3 ⊆ interior {t ∈ Icc (0 : ℝ) 1 | B'.run t ∈ J.base} :=
      interior_maximal (fun x hx => ⟨⟨hu2.1.trans hx.1.le, hx.2.le.trans hu3.2⟩, c x hx⟩) isOpen_Ioo
    rw [hthin] at hsub
    obtain ⟨x, hx⟩ := nonempty_Ioo.2 h23
    exact hsub hx
  have u0 : 0 < u := lt_of_le_of_lt hu2.1 hu.1
  have u1 : u < 1 := lt_of_lt_of_le hu.2 hu3.2
  have uI : u ∈ Icc (0 : ℝ) 1 := ⟨u0.le, u1.le⟩
  have φlo := hφ.mono hu2 uI hu.1.le
  have φhi := hφ.mono uI hu3 hu.2.le
  rw [e2] at φlo
  rw [e3] at φhi
  set lam := φ u / τ with hlamd
  have hlm : τ * lam = φ u := by rw [hlamd]; field_simp [τ0.ne']
  have lam1 : lam < 1 := (div_lt_one τ0).2 (by linarith)
  have lamlo : ψ x1 < lam := by
    rw [hlamd, lt_div_iff₀ τ0, mul_comm]; linarith
  have lamI : lam ∈ Icc (0 : ℝ) 1 := ⟨hψ0.trans lamlo.le, lam1.le⟩
  obtain ⟨x, xI, ex⟩ := hψ.surj lamI
  have xlo : x1 < x := by
    by_contra c
    have := hψ.mono xI x1I (not_lt.1 c)
    rw [ex] at this
    linarith
  have xhi : x < 1 := by
    refine lt_of_le_of_ne xI.2 fun c => ?_
    rw [c, hψ.toClk.one] at ex
    exact lam1.ne' ex
  set T₂ := T + (1 - T) * x with hT₂d
  have hTT₂ : T₁ ≤ T₂ := by
    rw [hT₂d]; nlinarith
  have hT₂1 : T₂ < 1 := by rw [hT₂d]; nlinarith
  have hTT : T ≤ T₂ := by rw [hT₂d]; nlinarith [xI.1]
  refine ⟨T₂, ⟨hTT₂, hT₂1⟩, B'.part 0 u, ?_, ?_, ?_⟩
  · refine ⟨IGBlueprint.Lib.N4_5B.simple_part hB'.1 le_rfl u0 u1.le, ?_, ?_, ?_,
      follows_prefix p J _ false B' hB'.2.2.2.2 u0 u1.le⟩
    · rw [IGBlueprint.Lib.N47_3Fin.run_part_zero]; exact hB'.2.1
    · rw [IGBlueprint.Lib.N47_3Fin.run_part_one]
      exact (hB'.2.2.2.1 ⟨u, uI, rfl⟩).resolve_right hub
    · rw [IGBlueprint.Lib.N47_3Fin.trace_part B' le_rfl u0.le u1.le]
      exact (image_mono (Icc_subset_Icc le_rfl u1.le)).trans hB'.2.2.2.1
  · have s1 : phys J (B'.part 0 u) = Curve.ofFun (fun s => F (0 + (u - 0) * s)) :=
      IGBlueprint.Lib.N60_4Fin.part_map (A := B') (Φ := J.logPoint ∘ value) le_rfl u0.le u1.le
        (chart_line J hJ B' hB'.2.2.2.1)
    have hs : Icc (0 : ℝ) u ⊆ Icc 0 1 := Icc_subset_Icc le_rfl u1.le
    have s2 : E.part (φ 0) (φ u) = Curve.ofFun (fun s => F (0 + (u - 0) * s)) :=
      IGBlueprint.Lib.N47_2Fin.part_of u0.le (hφ.toClk.cont.mono hs) (hφ.mono.mono hs)
        (fun t ht => Erun t (hs ht))
    have hsx : Icc (0 : ℝ) x ⊆ Icc 0 1 := Icc_subset_Icc le_rfl xI.2
    have s3 : Dc.part (ψ 0) (ψ x) = Curve.ofFun (fun s => G (0 + (x - 0) * s)) :=
      IGBlueprint.Lib.N47_2Fin.part_of xI.1 (hψ.toClk.cont.mono hsx) (hψ.mono.mono hsx)
        (fun t ht => Drun t (hsx ht))
    have s4 : phys I (A.part T T₂) = Curve.ofFun (fun s => G (0 + (x - 0) * s)) := by
      refine (IGBlueprint.Lib.N60_4Fin.part_map (A := A) (Φ := I.logPoint ∘ value) hT.1.le hTT hT₂1.le
        (chart_line I hI A hA.2.2.2.1)).trans ?_
      refine IGBlueprint.Lib.N27_1.CurveSplit.ofFun_congr_I fun s => ?_
      show I.logPoint (value (A.run _)) = I.logPoint (value (A.run _))
      congr 3
      rw [hT₂d]; ring
    have s5 : E.part 0 (φ u) = Dc.part 0 lam := by
      have φuI : lam ∈ unitInterval := lamI
      rw [← he, IGBlueprint.Lib.N1_1.part_part E hτ φuI, hlm]
    rw [hφ.toClk.zero] at s2
    rw [hψ.toClk.zero, ex] at s3
    rw [s1, ← s2, s5, s3, ← s4]
  · rw [eq_empty_iff_forall_notMem]
    intro t0 ht0
    set S := {t ∈ Icc (0 : ℝ) 1 | (B'.part 0 u).run t ∈ J.base} with hS
    have hSI : interior S ⊆ Ioo (0 : ℝ) 1 := by
      rw [← interior_Icc]
      exact interior_mono fun t ht => ht.1
    set g : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ u u0.ne' with hg
    have hopen : IsOpen (g '' interior S) := g.isOpenMap _ isOpen_interior
    have hsub : g '' interior S ⊆ {t ∈ Icc (0 : ℝ) 1 | B'.run t ∈ J.base} := by
      rintro _ ⟨t, ht, rfl⟩
      have htI := Ioo_subset_Icc_self (hSI ht)
      have hb := (interior_subset ht).2
      rw [IGBlueprint.Lib.N27_1.CurveSplit.run_part0 B' uI htI] at hb
      exact ⟨unitInterval.mul_mem uI htI, hb⟩
    have := interior_maximal hsub hopen
    rw [hthin] at this
    exact this (mem_image_of_mem g ht0)

end IGBlueprint.Root79Remainder

end

end

end

end RemainderPart

end Part_FullFromStopped

end
