import IGBlueprint.Lib.PrintedP8dShort
import IGBlueprint.Lib.PrintedP5Parts
import IGBlueprint.Lib.N30_1Proof
import IGBlueprint.Lib.N30_1FinRuleContact
import IGBlueprint.Lib.N30_1EarlyLoopReduction

/-!
# Two lines together have finitely many exceptional accesses

The deterministic assembly. `α` and `β` are two paths from two different points which are locally
simple after time `0`. Each misses the other's start. Each has the pair rule against itself up to a
time after which it only retraces its past, and the two have the contact clauses `Con` at every
contact. Then the two stopped paths, as curves, have finitely many exceptional accesses from every
face of a smooth window (`two_lines_exceptions`).

Both paths are cut: at the start by early loops (or not at all if the path is simple there), then into
short parts. Parts of different lines near a start are disjoint from the other line; all other pairs of
parts of different lines satisfy the pair rule (`cross_pairRule`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.PrintedIV.P8d

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N30_1Fin
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut JordanSides)

variable {α β x y X Y : ℝ → ℂ} {k D s t : ℝ}

/-- Common arcs which arrive give common arcs which leave. -/
theorem keep_of_con
    (h : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, t), x q.1 = y q.2 → Con k D x y q.1 q.2) (h0 : x s = y t)
    (hc : Co (neg x) (neg y) (-s) (-t)) : Co x y s t := by
  by_cases hD : ∃ n : ℤ, D = n * period k
  · exact ((h.self_of_nhds h0).1 hD).keep hc
  · exfalso
    obtain ⟨u, hu, σ, σ0, hσ⟩ := hc
    have hu : -s < u := hu
    have hσc : Tendsto σ (𝓝[>] (-s)) (𝓝 (-t)) := by
      have := hσ.cont (-s) ⟨le_rfl, hu.le⟩
      rw [ContinuousWithinAt, σ0] at this
      exact this.mono_left
        (nhdsWithin_le_iff.2 (mem_of_superset (Ioc_mem_nhdsGT hu) Ioc_subset_Icc_self))
    have hpair : Tendsto (fun r => (-r, -σ r)) (𝓝[>] (-s)) (𝓝 (s, t)) := by
      have h1 : Tendsto (fun r : ℝ => -r) (𝓝[>] (-s)) (𝓝 s) := by
        have := (continuous_neg.tendsto (-s)).mono_left
          (nhdsWithin_le_nhds (a := -s) (s := Ioi (-s)))
        rwa [neg_neg] at this
      have h2 : Tendsto (fun r => -σ r) (𝓝[>] (-s)) (𝓝 t) := by
        have := hσc.neg
        rwa [neg_neg] at this
      exact h1.prodMk_nhds h2
    have ev : ∀ᶠ r in 𝓝[>] (-s), r ∈ Ioo (-s) u := Ioo_mem_nhdsGT hu
    obtain ⟨r, hr, hq⟩ := (ev.and (hpair.eventually h)).exists
    have hpos : x (-r) = y (-σ r) := (hσ.pos r (Ioo_subset_Icc_self hr)).symm
    refine ((hq hpos).2 hD).out ?_
    have hm : MapsTo (fun a : ℝ => -a) (Icc (-r) s) (Icc (-s) u) := fun a ha =>
      ⟨by linarith [ha.2], by linarith [ha.1, hr.2]⟩
    refine ⟨s, by linarith [hr.1], fun a => -σ (-a), by simp, ?_, ?_, ?_⟩
    · exact (hσ.cont.comp continuousOn_neg hm).neg
    · intro a ha b hb hab
      exact neg_lt_neg (hσ.mono (hm hb) (hm ha) (neg_lt_neg hab))
    · intro a ha
      have := hσ.pos (-a) (hm ha)
      simpa only [neg, neg_neg] using this

/-- No common arc in opposite directions, from the contact clauses. -/
theorem norev_of_con (h : Con k D x y s t) : ¬ Co x (neg y) s (-t) := by
  by_cases hD : ∃ n : ℤ, D = n * period k
  · exact (h.1 hD).norev
  · exact (h.2 hD).rev

/-- **The pair rule across the two lines, on short parts**, in both orders. -/
theorem cross_pairRule (hx : Continuous x) (hy : Continuous y) (lx : ∀ r, LocArc x r)
    (ly : ∀ r, LocArc y r)
    (hR : ∀ s t, x s = y t →
      ∃ D, ∀ᶠ q : ℝ × ℝ in 𝓝 (s, t), x q.1 = y q.2 → Con k D x y q.1 q.2)
    (hR' : ∀ s t, y s = x t →
      ∃ D, ∀ᶠ q : ℝ × ℝ in 𝓝 (s, t), y q.1 = x q.2 → Con k D y x q.1 q.2)
    (α0 β0 α' β' : ℝ) :
    ∃ δ > 0, ∀ p q c d : ℝ, α0 ≤ p → p ≤ q → q ≤ β0 → q - p < δ → α' ≤ c → c ≤ d → d ≤ β' →
      d - c < δ → ∀ φ ψ : ℝ → ℝ, Clock φ p q → Clock ψ c d →
      PairRule (x ∘ φ) (y ∘ ψ) ∧ PairRule (y ∘ ψ) (x ∘ φ) := by
  obtain ⟨δ1, h1, s1⟩ := short_parts hx hy ly (α := α0) (β := β0) (α' := α') (β' := β')
    (τ1 := β' + 1) (by linarith)
  obtain ⟨δ2, h2, s2⟩ := short_parts hy hx lx (α := α') (β := β') (α' := α0) (β' := β0)
    (τ1 := β0 + 1) (by linarith)
  obtain ⟨δ3, h3, s3⟩ := uniform_one_cross hy hx ly lx hR' (K := Icc α' β') (L := Icc α0 β0)
    isCompact_Icc isCompact_Icc
  obtain ⟨δ4, h4, s4⟩ := uniform_one_cross hx hy lx ly hR (K := Icc α0 β0) (L := Icc α' β')
    isCompact_Icc isCompact_Icc
  refine ⟨min (min δ1 δ2) (min δ3 δ4), lt_min (lt_min h1 h2) (lt_min h3 h4), ?_⟩
  intro p q c d hp hpq hq hqp hc hcd hd hdc φ ψ hφ hψ
  simp only [lt_min_iff] at hqp hdc
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := hqp
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := hdc
  have m1 := s1 p q c d hp hpq hq q1 hc hcd hd d1
  have m2 := s2 c d p q hc hcd hd d2 hp hpq hq q2
  have keep : ∀ s t, x s = y t → Co (neg x) (neg y) (-s) (-t) → Co x y s t := fun s t e h => by
    obtain ⟨D, hD⟩ := hR s t e
    exact keep_of_con hD e h
  have keep' : ∀ s t, y s = x t → Co (neg y) (neg x) (-s) (-t) → Co y x s t := fun s t e h => by
    obtain ⟨D, hD⟩ := hR' s t e
    exact keep_of_con hD e h
  have norev : ∀ s t, x s = y t → ¬ Co x (neg y) s (-t) := fun s t e => by
    obtain ⟨D, hD⟩ := hR s t e
    exact norev_of_con (hD.self_of_nhds e)
  have norev' : ∀ s t, y s = x t → ¬ Co y (neg x) s (-t) := fun s t e => by
    obtain ⟨D, hD⟩ := hR' s t e
    exact norev_of_con (hD.self_of_nhds e)
  have box : ∀ {a b a' b' : ℝ} {δ : ℝ}, b - a < δ → b' - a' < δ → 0 < δ →
      Icc a b ×ˢ Icc a' b' ⊆ ball (a, a') δ := by
    intro a b a' b' δ h h' hδ z hz
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      by linarith [hz.2.1], by linarith [hz.2.2]⟩
  constructor
  · refine pairRule_clocks hφ hψ hx hy lx ly hcd (by linarith : d ≤ β' + 1) m1.1 m1.2
      (fun s _ t _ => keep s t) (fun s _ t _ => norev s t) ?_
    exact (s3 c ⟨hc, hcd.trans hd⟩ p ⟨hp, hpq.trans hq⟩).anti
      (inter_subset_inter_right _ (box d3 q3 h3))
  · refine pairRule_clocks hψ hφ hy hx ly lx hpq (by linarith : q ≤ β0 + 1) m2.1 m2.2
      (fun s _ t _ => keep' s t) (fun s _ t _ => norev' s t) ?_
    exact (s4 p ⟨hp, hpq.trans hq⟩ c ⟨hc, hcd.trans hd⟩).anti
      (inter_subset_inter_right _ (box q4 d4 h4))

/-- Disjoint paths have the pair rule. -/
theorem pairRule_disjoint (h : ∀ s t, X s ≠ Y t) : PairRule X Y := by
  refine ⟨fun J _ => ?_, fun a b c d hab _ hsub _ => ?_, ∅, finite_empty, fun s t e => absurd e (h s t)⟩
  · have : {s | ∃ t ∈ J, Germ X Y s t} = ∅ := by
      refine eq_empty_of_forall_notMem fun s => ?_
      rintro ⟨t, -, ε, hε, σ, σ0, hσ⟩
      have := hσ.pos s ⟨by linarith, by linarith⟩
      rw [σ0] at this
      exact h s t this.symm
    rw [this]
    exact ordConnected_empty
  · obtain ⟨t, -, e⟩ := hsub (mem_image_of_mem X (left_mem_Icc.2 hab.le))
    exact absurd e.symm (h a t)

theorem exists_clock {p q : ℝ} (hpq : p < q) : ∃ φ : ℝ → ℝ, Clock φ p q := by
  have hπ := Real.pi_pos
  have hd : 0 < (q - p) / Real.pi := div_pos (by linarith) hπ
  have he : (q - p) / Real.pi * Real.pi = q - p := div_mul_cancel₀ _ hπ.ne'
  refine ⟨fun s => p + (q - p) / Real.pi * (Real.arctan s + Real.pi / 2), ?_, ?_, ?_⟩
  · exact continuous_const.add (continuous_const.mul (Real.continuous_arctan.add continuous_const))
  · intro a b hab
    have := Real.arctan_strictMono hab
    show p + _ < p + _
    nlinarith
  · refine Subset.antisymm ?_ fun u hu => ?_
    · rintro _ ⟨s, rfl⟩
      have h1 := Real.neg_pi_div_two_lt_arctan s
      have h2 := Real.arctan_lt_pi_div_two s
      exact ⟨by show p < p + _; nlinarith, by show p + _ < q; nlinarith⟩
    · set a := (u - p) / ((q - p) / Real.pi) - Real.pi / 2 with ha
      have h1 : 0 < (u - p) / ((q - p) / Real.pi) := div_pos (by linarith [hu.1]) hd
      have h2 : (u - p) / ((q - p) / Real.pi) < Real.pi := by
        rw [div_lt_iff₀ hd, mul_comm, he]
        linarith [hu.2]
      refine ⟨Real.tan a, ?_⟩
      show p + (q - p) / Real.pi * (Real.arctan (Real.tan a) + Real.pi / 2) = u
      rw [Real.arctan_tan (by rw [ha]; linarith) (by rw [ha]; linarith), ha, sub_add_cancel,
        mul_div_cancel₀ _ hd.ne']
      ring

/-- A clock below `L`, as in logarithmic time. -/
def below (L r : ℝ) : ℝ := L - Real.exp (-r)

theorem below_lt (L r : ℝ) : below L r < L := sub_lt_self _ (Real.exp_pos _)

theorem below_cont (L : ℝ) : Continuous (below L) := by unfold below; fun_prop

theorem below_mono (L : ℝ) : StrictMono (below L) := fun a b hab => by
  have := Real.exp_lt_exp.2 (neg_lt_neg hab)
  show L - _ < L - _
  linarith

/-- **A clock which reads a part** of a path over the times `(S, R)`: `φ` runs in logarithmic time,
`ψ` gives the clock value of a logarithm. -/
theorem exists_reading {S R : ℝ} (hS : 0 ≤ S) (hSR : S < R) :
    ∃ φ ψ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ (∀ r, φ r < Real.log R) ∧
      (0 < S → Clock φ (Real.log S) (Real.log R)) ∧
      (∀ u ∈ Ioo S R, φ (ψ (Real.log u)) = Real.log u) ∧
      ContinuousOn (fun u => ψ (Real.log u)) (Ioo S R) ∧
      StrictMonoOn (fun u => ψ (Real.log u)) (Ioo S R) := by
  have pos : ∀ u ∈ Ioo S R, 0 < u := fun u hu => hS.trans_lt hu.1
  have hlc : ContinuousOn Real.log (Ioo S R) :=
    Real.continuousOn_log.mono fun u hu => (pos u hu).ne'
  have hlm : StrictMonoOn Real.log (Ioo S R) := fun u hu v _ huv => Real.log_lt_log (pos u hu) huv
  have lt : ∀ u ∈ Ioo S R, Real.log u < Real.log R := fun u hu => Real.log_lt_log (pos u hu) hu.2
  rcases hS.eq_or_lt with h0 | h0
  · refine ⟨below (Real.log R), fun w => -Real.log (Real.log R - w), below_cont _, below_mono _,
      below_lt _, fun h => absurd h0 h.ne, fun u hu => ?_, ?_, ?_⟩
    · show Real.log R - Real.exp (- -Real.log (Real.log R - Real.log u)) = _
      rw [neg_neg, Real.exp_log (sub_pos.2 (lt u hu))]
      ring
    · exact ((continuousOn_const.sub hlc).log fun u hu => (sub_pos.2 (lt u hu)).ne').neg
    · intro u hu v hv huv
      have := hlm hu hv huv
      exact neg_lt_neg (Real.log_lt_log (sub_pos.2 (lt v hv)) (by linarith))
  · obtain ⟨φ, hφ⟩ := exists_clock (Real.log_lt_log h0 hSR)
    obtain ⟨ψ, -, hr, hc, hm⟩ := hφ.inv
    have mt : MapsTo Real.log (Ioo S R) (Ioo (Real.log S) (Real.log R)) := fun u hu =>
      ⟨Real.log_lt_log h0 hu.1, lt u hu⟩
    exact ⟨φ, ψ, hφ.cont, hφ.mono, fun r => (hφ.mem r).2, fun _ => hφ, fun u hu => hr _ (mt hu),
      hc.comp hlc mt, fun u hu v hv huv => hm (mt hu) (mt hv) (hlm hu hv huv)⟩

theorem locArc_exp {r : ℝ} (h : LocArc α (Real.exp r)) : LocArc (fun u => α (Real.exp u)) r := by
  obtain ⟨d, hd, hc, hi⟩ := h
  have h1 : ∀ᶠ u in 𝓝 r, Real.exp u ∈ Ioo (Real.exp r - d) (Real.exp r + d) :=
    Real.continuous_exp.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have hm : MapsTo Real.exp (Icc (r - η / 2) (r + η / 2))
      (Icc (Real.exp r - d) (Real.exp r + d)) := fun u hu => by
    refine Ioo_subset_Icc_self (h2 ?_)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  exact ⟨η / 2, by linarith, hc.comp Real.continuous_exp.continuousOn hm,
    fun a ha b hb e => Real.exp_injective (hi (hm ha) (hm hb) e)⟩

/-- The contact conditions of one ordered pair of simple arcs (as in `GoalContact`). -/
theorem pair_contact {c d : Curve} {g g' : ℝ → ℝ} (hc : c.Simple) (hcf : c.trace ⊆ pt '' univ)
    (hd : d.Simple) (hdf : d.trace ⊆ pt '' univ) (hX : Continuous X) (hY : Continuous Y)
    (gc : ContinuousOn g (Ioo 0 1)) (gm : StrictMonoOn g (Ioo 0 1))
    (gr : ∀ r ∈ Ioo (0 : ℝ) 1, value (c.run r) = X (g r))
    (gc' : ContinuousOn g' (Ioo 0 1)) (gm' : StrictMonoOn g' (Ioo 0 1))
    (gr' : ∀ r ∈ Ioo (0 : ℝ) 1, value (d.run r) = Y (g' r)) (hp : PairRule X Y) :
    (frontier (interior ((value ∘ c.run) ⁻¹' d.finiteTrace))).Finite ∧
      ∃ Bad : Set ℂ, Bad.Finite ∧
        ∀ τ ∈ Ioo (0 : ℝ) 1, value (c.run τ) ∈ d.finiteTrace → value (c.run τ) ∉ Bad →
          ∃ (F : ℂ ≃ₜ ℂ) (N : Set ℂ), F 0 = value (c.run τ) ∧ IsOpen N ∧ F 0 ∈ N ∧
            (∀ z ∈ N, z ∈ d.finiteTrace ↔ (F.symm z).im = 0) ∧
            ¬ ((∃ᶠ v in 𝓝[<] τ, 0 < (F.symm (value (c.run v))).im) ∧
                ∃ᶠ v in 𝓝[>] τ, (F.symm (value (c.run v))).im < 0) ∧
            ¬ ((∃ᶠ v in 𝓝[<] τ, (F.symm (value (c.run v))).im < 0) ∧
                ∃ᶠ v in 𝓝[>] τ, 0 < (F.symm (value (c.run v))).im) := by
  have h1 := arcOf_curve hc hcf gc gm gr
  have h2 := arcOf_curve hd hdf gc' gm' gr'
  constructor
  · rw [h2.2]
    exact h1.1.overlap_finite h2.1 hp
  · obtain ⟨Bad, hB, h3⟩ := h1.1.contact_flat h2.1 hp
    refine ⟨Bad, hB, fun τ hτ hm hn => ?_⟩
    rw [h2.2] at hm ⊢
    obtain ⟨F, N, a1, a2, a3, a4, a5⟩ := h3 τ hτ hm hn
    exact ⟨F, N, a1, a2, a3, a4, a5.1, a5.2⟩

/-- Loops of a path around its start at arbitrarily early times. -/
def EarlyLoops (α : ℝ → ℂ) : Prop :=
  ∀ S > 0, ∃ m n : ℝ, 0 < m ∧ m < n ∧ n ≤ S ∧ IsJordanCurve (α '' Icc m n) ∧
    α 0 ∈ jordanIn (α '' Icc m n)

/-- **Early loops hide the beginning** of a path from a face, whatever else is removed. -/
theorem cut_start (hα : Continuous α)
    (hst : (∃ r > 0, InjOn α (Icc 0 r)) ∨ EarlyLoops α) {T : ℝ} (hT : 0 < T) (K V : Set ℂ)
    {z : ℂ} (hz : z ∈ V \ (K ∪ α '' Icc 0 T)) :
    ∃ S, 0 ≤ S ∧ S < T ∧ (S = 0 → ∃ r > 0, InjOn α (Icc 0 r)) ∧
      connectedComponentIn (V \ (K ∪ α '' Icc 0 T)) z =
        connectedComponentIn (V \ (K ∪ α '' Icc S T)) z := by
  rcases hst with hi | hl
  · exact ⟨0, le_rfl, hT, fun _ => hi, rfl⟩
  set L := Real.log T with hL
  set e : ℝ → ℂ := fun u => α (Real.exp u) with he
  set w := α 0 with hw
  have himg : ∀ m n, 0 < m → m ≤ n → e '' Icc (Real.log m) (Real.log n) = α '' Icc m n := by
    intro m n hm hmn
    ext v
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨Real.exp q, ⟨(Real.log_le_iff_le_exp hm).1 hq.1,
        (Real.le_log_iff_exp_le (hm.trans_le hmn)).1 hq.2⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      have h0 : 0 < r := hm.trans_le hr.1
      refine ⟨Real.log r, ⟨Real.log_le_log hm hr.1, Real.log_le_log h0 hr.2⟩, ?_⟩
      show α (Real.exp (Real.log r)) = α r
      rw [Real.exp_log h0]
  have hK : α '' Icc 0 T = insert w (e '' Iic L) := by
    ext v
    constructor
    · rintro ⟨r, hr, rfl⟩
      rcases hr.1.eq_or_lt with rfl | h0
      · exact Or.inl rfl
      refine Or.inr ⟨Real.log r, Real.log_le_log h0 hr.2, ?_⟩
      show α (Real.exp (Real.log r)) = α r
      rw [Real.exp_log h0]
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩
      · exact ⟨Real.exp q, ⟨(Real.exp_pos _).le, (Real.le_log_iff_exp_le hT).1 hq⟩, rfl⟩
  have hTail : Tendsto e atBot (𝓝 w) := (hα.tendsto 0).comp Real.tendsto_exp_atBot
  rw [hK] at hz
  have hzw : z ≠ w := fun h => hz.2 (Or.inr (Or.inl h))
  let r := ‖z - w‖ / 2
  have hr0 : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hzw)
  have hr : 0 < r := div_pos hr0 (by norm_num)
  have hrz : r < ‖z - w‖ := by dsimp [r]; linarith
  obtain ⟨T1, hT1⟩ := eventually_atBot.1 (hTail.eventually (ball_mem_nhds w hr))
  obtain ⟨m, n, hm, hmn, hn, hJ, hin⟩ := hl (min (Real.exp T1) T) (lt_min (Real.exp_pos _) hT)
  have hn1 : Real.log n ≤ T1 := (Real.log_le_iff_le_exp (hm.trans hmn)).2 (hn.trans (min_le_left _ _))
  have hnL : Real.log n ≤ L := Real.log_le_log (hm.trans hmn) (hn.trans (min_le_right _ _))
  have hmn' : Real.log m < Real.log n := Real.log_lt_log hm hmn
  rw [← himg m n hm hmn.le] at hJ hin
  set J := e '' Icc (Real.log m) (Real.log n) with hJdef
  have hJD : J ⊆ closedBall w r := by
    rintro _ ⟨q, hq, rfl⟩
    exact ball_subset_closedBall (hT1 q (hq.2.trans hn1))
  have hout := N30_1EarlyLoopReduction.mem_jordanOut_of_far hJD hrz hzw
  obtain ⟨T2, hT2⟩ := eventually_atBot.1 (hTail.eventually ((JordanSides hJ).1.mem_nhds hin))
  set S := min T2 (Real.log m - 1) with hS
  have hSm : S < Real.log m := (min_le_right _ _).trans_lt (sub_lt_self _ one_pos)
  have hSL : S < L := hSm.trans (hmn'.trans_le hnL)
  have hST : Real.exp S < T := by
    rw [hL] at hSL
    exact (Real.lt_log_iff_exp_lt hT).1 hSL
  refine ⟨Real.exp S, (Real.exp_pos _).le, hST, fun h => absurd h (Real.exp_pos _).ne', ?_⟩
  have hS' : e '' Icc S L = α '' Icc (Real.exp S) T := by
    rw [hL, ← himg _ _ (Real.exp_pos _) hST.le, Real.log_exp]
  rw [hK, ← hS']
  have hkeep : K ∪ e '' Icc S L ⊆ K ∪ insert w (e '' Iic L) :=
    union_subset_union_right _ ((image_mono Icc_subset_Iic_self).trans (subset_insert _ _))
  have hloops : J ⊆ K ∪ e '' Icc S L :=
    (image_mono (Icc_subset_Icc hSm.le hnL)).trans subset_union_right
  have hremoved : (K ∪ insert w (e '' Iic L)) \ (K ∪ e '' Icc S L) ⊆ ⋃ _ : Unit, jordanIn J := by
    rintro p ⟨hp, hp'⟩
    refine mem_iUnion.2 ⟨(), ?_⟩
    rcases hp with hp | rfl | ⟨q, hq, rfl⟩
    · exact absurd (Or.inl hp) hp'
    · exact hin
    · have hq' : q ≤ S := by
        by_contra! h
        exact hp' (Or.inr ⟨q, ⟨h.le, hq⟩, rfl⟩)
      exact hT2 q (hq'.trans (min_le_left _ _))
  exact N30_1EnclosingLoops.connectedComponentIn_eq_of_remove_enclosed (fun _ : Unit => J)
    (fun _ => hJ) hkeep (fun _ => hloops) hremoved ⟨hz.1, fun h => hz.2 (hkeep h)⟩ (fun _ => hout)

/-- The trace of a stopped path. -/
theorem finiteTrace_arc0 {T : ℝ} (hT : 0 ≤ T) (hc : Continuous α) :
    (arc α 0 T).finiteTrace = α '' Icc 0 T := by
  have htr : (arc α 0 T).trace = pt '' (α '' Icc 0 T) := by
    rw [arc_eq hT hc.continuousOn, N15_3G1Cut.trace_ofRaw]
    ext v
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, ⟨0 + (T - 0) * q, ⟨by nlinarith [q.2.1], by nlinarith [q.2.2]⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      rcases hT.eq_or_lt with rfl | hlt
      · refine ⟨0, ?_⟩
        show pt (α (0 + (0 - 0) * _)) = pt (α q)
        rw [sub_self, zero_mul, add_zero, le_antisymm hq.2 hq.1]
      · refine ⟨⟨q / T, div_nonneg hq.1 hlt.le, (div_le_one hlt).2 hq.2⟩, ?_⟩
        show pt (α (0 + (T - 0) * (q / T))) = pt (α q)
        rw [sub_zero, zero_add, mul_div_cancel₀ _ hlt.ne']
  show pt ⁻¹' (arc α 0 T).trace = _
  rw [htr]
  exact preimage_image_eq _ OnePoint.coe_injective

/-- The simple parts of one line over `[S, U]`, each either at the start or short. -/
structure Cover (α : ℝ → ℂ) (T S U m δ : ℝ) where
  J : Type
  fin : Finite J
  a : J → ℝ
  c : J → ℝ
  p : J → ℝ
  q : J → ℝ
  g : J → ℝ → ℝ
  part : ∀ i, 0 ≤ a i ∧ a i < c i ∧ c i ≤ 1 ∧ ((arc α 0 T).part (a i) (c i)).Simple
  times : ∀ i, 0 ≤ p i ∧ p i < q i ∧ q i ≤ U
  size : ∀ i, p i = 0 ∧ q i ≤ m ∨ 0 < p i ∧ m ≤ p i ∧ Real.log (q i) - Real.log (p i) < δ
  clock : ∀ i, ContinuousOn (g i) (Ioo 0 1) ∧ StrictMonoOn (g i) (Ioo 0 1) ∧
    MapsTo (g i) (Ioo 0 1) (Ioo (p i) (q i)) ∧
    ∀ r ∈ Ioo (0 : ℝ) 1, value (((arc α 0 T).part (a i) (c i)).run r) = α (g i r)
  zero : ∀ i, p i = 0 → S = 0
  union : (⋃ i, ((arc α 0 T).part (a i) (c i)).finiteTrace) = α '' Icc S U

theorem exists_cover (hα : Continuous α) (hl : ∀ s > 0, LocArc α s) {T S U m δ : ℝ} (hS : 0 ≤ S)
    (hSm : S ≤ m) (hm : 0 < m) (hmU : m < U) (hUT : U ≤ T) (hδ : 0 < δ) (hmS : S = m ∨ S = 0)
    (h0 : S = 0 → ∃ r > 0, InjOn α (Icc 0 r)) : Nonempty (Cover α T S U m δ) := by
  have hU : 0 < U := hm.trans hmU
  set G := Real.log U - Real.log m with hG
  have hG0 : 0 < G := sub_pos.2 (Real.log_lt_log hm hmU)
  obtain ⟨N, hN⟩ := exists_nat_gt (G / δ)
  have hN0 : (0 : ℝ) < N := (div_pos hG0 hδ).trans hN
  set h := G / N with hh
  have hh0 : 0 < h := div_pos hG0 hN0
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hN0]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  set w : ℕ → ℝ := fun j => Real.exp (Real.log m + j * h) with hw
  have wpos : ∀ j, 0 < w j := fun j => Real.exp_pos _
  have wmono : StrictMono w := fun i j hij => by
    have : (i : ℝ) < j := by exact_mod_cast hij
    exact Real.exp_lt_exp.2 (by nlinarith)
  have w0 : w 0 = m := by simp [hw, Real.exp_log hm]
  have wN : w N = U := by
    have e : (N : ℝ) * h = G := mul_div_cancel₀ _ hN0.ne'
    show Real.exp (Real.log m + N * h) = U
    rw [e, hG, add_sub_cancel, Real.exp_log hU]
  have wlog : ∀ j, Real.log (w (j + 1)) - Real.log (w j) = h := fun j => by
    simp only [hw, Real.log_exp]
    push_cast
    ring
  -- the intervals: the start, if there is one, and the mesh
  let J := {o : Option (Fin N) // o = none → S < m}
  let lo : J → ℝ := fun o => o.1.elim S fun j => w j
  let hi : J → ℝ := fun o => o.1.elim m fun j => w (j + 1)
  have ends : ∀ o : J, 0 ≤ lo o ∧ lo o < hi o ∧ hi o ≤ U ∧ (lo o = 0 → S = 0) ∧
      (lo o = 0 ∧ hi o ≤ m ∨ 0 < lo o ∧ m ≤ lo o ∧ Real.log (hi o) - Real.log (lo o) < δ) := by
    rintro ⟨o, ho⟩
    cases o with
    | none =>
      have hSm' : S < m := ho rfl
      have hS0 : S = 0 := hmS.resolve_left hSm'.ne
      exact ⟨hS, hSm', hmU.le, fun _ => hS0, Or.inl ⟨hS0, le_rfl⟩⟩
    | some j =>
      have h1 : w (j + 1) ≤ U := wN ▸ wmono.monotone (Nat.succ_le_of_lt j.2)
      have h2 : m ≤ w j := w0 ▸ wmono.monotone (Nat.zero_le _)
      refine ⟨(wpos _).le, wmono (Nat.lt_succ_self _), h1, fun e => absurd e (wpos _).ne',
        Or.inr ⟨wpos _, h2, ?_⟩⟩
      show Real.log (w (j + 1)) - Real.log (w j) < δ
      rw [wlog]; exact hhδ
  have P := fun o : J => PrintedP5.exists_simple_parts (T := T) (S := lo o) (R := hi o) hα hl
    (ends o).1 (ends o).2.1 ((ends o).2.2.1.trans hUT) fun e => h0 ((ends o).2.2.2.1 e)
  choose n a c g hp hu hg using P
  have : Finite J := Subtype.finite
  refine ⟨{
    J := Σ o : J, Fin (n o)
    fin := inferInstance
    a := fun i => a i.1 i.2
    c := fun i => c i.1 i.2
    p := fun i => lo i.1
    q := fun i => hi i.1
    g := fun i => g i.1 i.2
    part := fun i => hp i.1 i.2
    times := fun i => ⟨(ends i.1).1, (ends i.1).2.1, (ends i.1).2.2.1⟩
    size := fun i => (ends i.1).2.2.2.2
    zero := fun i => (ends i.1).2.2.2.1
    clock := fun i => hg i.1 i.2
    union := ?_ }⟩
  have e : (⋃ i : Σ o : J, Fin (n o), ((arc α 0 T).part (a i.1 i.2) (c i.1 i.2)).finiteTrace) =
      ⋃ o : J, α '' Icc (lo o) (hi o) := by
    rw [iUnion_sigma]
    exact iUnion_congr hu
  rw [e, ← image_iUnion]
  congr 1
  refine Subset.antisymm (iUnion_subset fun o => Icc_subset_Icc ?_ (ends o).2.2.1) fun r hr => ?_
  · obtain ⟨o, ho⟩ := o
    cases o with
    | none => exact le_rfl
    | some j => exact hSm.trans (le_of_eq_of_le w0.symm (wmono.monotone (Nat.zero_le _)))
  rw [mem_iUnion]
  rcases lt_or_ge r m with h1 | h1
  · exact ⟨⟨none, fun _ => hr.1.trans_lt h1⟩, hr.1, h1.le⟩
  have mesh : ∀ M, r ≤ w M → 0 < M → ∃ j < M, r ∈ Icc (w j) (w (j + 1)) := by
    intro M
    induction M with
    | zero => exact fun _ h => absurd h (lt_irrefl _)
    | succ M ih =>
      intro hM _
      rcases le_or_gt (w M) r with h2 | h2
      · exact ⟨M, Nat.lt_succ_self _, h2, hM⟩
      rcases Nat.eq_zero_or_pos M with rfl | h3
      · exact absurd (w0 ▸ h2) (not_lt.2 h1)
      obtain ⟨j, hj, h4⟩ := ih h2.le h3
      exact ⟨j, hj.trans (Nat.lt_succ_self _), h4⟩
  obtain ⟨j, hj, h2⟩ := mesh N (wN ▸ hr.2) (by exact_mod_cast hN0)
  exact ⟨⟨some ⟨j, hj⟩, by simp⟩, h2⟩

/-- A stopped path with the pair rule against itself: after time `U` it only retraces its past. -/
def SelfRule (α : ℝ → ℂ) (T : ℝ) : Prop :=
  ∃ U ∈ Ioc 0 T, α '' Icc 0 U = α '' Icc 0 T ∧
    ∀ θ : ℝ → ℝ, Continuous θ → StrictMono θ → (∀ r, θ r < Real.log U) →
      PairRule (fun r => α (Real.exp (θ r))) fun r => α (Real.exp (θ r))

/-- The contact clauses of two paths in logarithmic time, near every contact. -/
def ContactRules (k : ℝ) (α β : ℝ → ℂ) : Prop :=
  ∀ s t, α (Real.exp s) = β (Real.exp t) → ∃ D, ∀ᶠ q : ℝ × ℝ in 𝓝 (s, t),
    α (Real.exp q.1) = β (Real.exp q.2) →
      Con k D (fun r => α (Real.exp r)) (fun r => β (Real.exp r)) q.1 q.2

/-- **Two lines have finitely many exceptional accesses.** -/
theorem two_lines_exceptions {T : ℝ} (hα : Continuous α) (hβ : Continuous β)
    (hlα : ∀ s > 0, LocArc α s) (hlβ : ∀ s > 0, LocArc β s) {t : ℝ}
    (hsα : (∃ r > 0, InjOn α (Icc 0 r)) ∨ EarlyLoops α)
    (hsβ : (∃ r > 0, InjOn β (Icc 0 r)) ∨ EarlyLoops β)
    (h1 : ∀ s ∈ Icc 0 T, α s ≠ β 0) (h2 : ∀ s ∈ Icc 0 t, β s ≠ α 0)
    (selfα : SelfRule α T) (selfβ : SelfRule β t)
    (hR : ContactRules k α β) (hR' : ContactRules k β α)
    {V : Window} (hV : smoothBoundary V) (hVc : IsCompact (closure (points V)))
    (hαV : α '' Icc 0 T ⊆ points V) (hβV : β '' Icc 0 t ⊆ points V) {A : Set ℂ}
    (hA : IsComp (points V \ (α '' Icc 0 T ∪ β '' Icc 0 t)) A) :
    finiteExceptions (fun i : Fin 2 => ![arc α 0 T, arc β 0 t] i) V A := by
  obtain ⟨U, hU, eU, pU⟩ := selfα
  obtain ⟨W, hW, eW, pW⟩ := selfβ
  have hT : 0 < T := hU.1.trans_le hU.2
  have ht : 0 < t := hW.1.trans_le hW.2
  obtain ⟨z, hz, rfl⟩ := hA
  rw [← eU, ← eW] at hz ⊢
  -- cut the two starts
  obtain ⟨S, hS0, hSU, hSi, e1⟩ := cut_start hα hsα hU.1 (β '' Icc 0 W) (points V) (z := z)
    (by rwa [union_comm])
  have hz1 : z ∈ points V \ (α '' Icc S U ∪ β '' Icc 0 W) :=
    ⟨hz.1, fun h => hz.2 (union_subset_union_left _ (image_mono (Icc_subset_Icc hS0 le_rfl)) h)⟩
  obtain ⟨S', hS0', hSW, hSi', e2⟩ := cut_start hβ hsβ hW.1 (α '' Icc S U) (points V) (z := z) hz1
  have eA : connectedComponentIn (points V \ (α '' Icc 0 U ∪ β '' Icc 0 W)) z =
      connectedComponentIn (points V \ (α '' Icc S U ∪ β '' Icc S' W)) z := by
    rw [union_comm, e1, union_comm, e2]
  have hz2 : z ∈ points V \ (α '' Icc S U ∪ β '' Icc S' W) :=
    ⟨hz1.1, fun h => hz1.2 (union_subset_union_right _ (image_mono (Icc_subset_Icc hS0' le_rfl)) h)⟩
  rw [eA]
  -- near its start each line is away from the other one
  have away : ∀ (γ δ : ℝ → ℂ) (τ : ℝ), Continuous γ → Continuous δ →
      (∀ s ∈ Icc 0 τ, δ s ≠ γ 0) → ∃ η > 0, ∀ r ∈ Icc 0 η, γ r ∉ δ '' Icc 0 τ := by
    intro γ δ τ hγ hδ h
    have h0 : γ 0 ∈ (δ '' Icc 0 τ)ᶜ := fun ⟨s, hs, e⟩ => h s hs e
    have hopen : IsOpen (δ '' Icc 0 τ)ᶜ := (isCompact_Icc.image hδ).isClosed.isOpen_compl
    obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.1 (hopen.preimage hγ) 0 h0
    refine ⟨η / 2, by linarith, fun r hr => hsub ?_⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    linarith [hr.2]
  obtain ⟨η, hη, haway⟩ := away α β t hα hβ h2
  obtain ⟨η', hη', haway'⟩ := away β α T hβ hα h1
  -- the first mesh point of each line
  have start : ∀ (S U η : ℝ), 0 ≤ S → S < U → 0 < U → 0 < η →
      ∃ m, S ≤ m ∧ 0 < m ∧ m < U ∧ (S = m ∨ S = 0) ∧ (S = 0 → m ≤ η) := by
    intro S U η hS hSU hU hη
    rcases hS.eq_or_lt with h | h
    · refine ⟨min η (U / 2), ?_, lt_min hη (by linarith), ?_, Or.inr h.symm,
        fun _ => min_le_left _ _⟩
      · rw [← h]; exact (lt_min hη (by linarith : 0 < U / 2)).le
      · exact (min_le_right _ _).trans_lt (by linarith)
    · exact ⟨S, le_rfl, h, hSU, Or.inl rfl, fun e => absurd e h.ne'⟩
  obtain ⟨m, hSm, hm, hmU, hmS, hmη⟩ := start S U η hS0 hSU hU.1 hη
  obtain ⟨m', hSm', hm', hmW, hmS', hmη'⟩ := start S' W η' hS0' hSW hW.1 hη'
  -- the size of the parts
  set x : ℝ → ℂ := fun r => α (Real.exp r) with hx
  set y : ℝ → ℂ := fun r => β (Real.exp r) with hy
  have cx : Continuous x := hα.comp Real.continuous_exp
  have cy : Continuous y := hβ.comp Real.continuous_exp
  obtain ⟨δ, hδ, rule⟩ := cross_pairRule (k := k) cx cy
    (fun r => locArc_exp (hlα _ (Real.exp_pos r))) (fun r => locArc_exp (hlβ _ (Real.exp_pos r)))
    hR hR' (Real.log m) (Real.log U) (Real.log m') (Real.log W)
  obtain ⟨C⟩ := exists_cover hα hlα (T := T) (U := U) hS0 hSm hm hmU hU.2 hδ hmS hSi
  obtain ⟨C'⟩ := exists_cover hβ hlβ (T := t) (U := W) hS0' hSm' hm' hmW hW.2 hδ hmS' hSi'
  have := C.fin
  have := C'.fin
  -- all parts
  let c2 : Fin 2 → Curve := fun i => ![arc α 0 T, arc β 0 t] i
  let K := C.J ⊕ C'.J
  obtain ⟨n, ⟨E⟩⟩ := Finite.exists_equiv_fin K
  let lab : K → Fin 2 := Sum.elim (fun _ => 0) fun _ => 1
  let ua : K → ℝ := Sum.elim C.a C'.a
  let va : K → ℝ := Sum.elim C.c C'.c
  let P : K → Curve := fun i => (c2 (lab i)).part (ua i) (va i)
  have htr : ∀ i : Fin 2, (c2 i).trace ⊆ pt '' (univ : Set ℂ) := by
    have h0 : ∀ (γ : ℝ → ℂ) (τ : ℝ), 0 ≤ τ → Continuous γ → (arc γ 0 τ).trace ⊆ pt '' univ := by
      intro γ τ hτ hγ
      rw [arc_eq hτ hγ.continuousOn, N15_3G1Cut.trace_ofRaw]
      rintro _ ⟨q, rfl⟩
      exact ⟨_, mem_univ _, rfl⟩
    intro i
    fin_cases i
    · exact h0 α T hT.le hα
    · exact h0 β t ht.le hβ
  have hpart : ∀ i, 0 ≤ ua i ∧ ua i < va i ∧ va i ≤ 1 ∧ (P i).Simple := by
    rintro (i | i)
    · exact C.part i
    · exact C'.part i
  have hPf : ∀ i, (P i).trace ⊆ pt '' (univ : Set ℂ) := fun i =>
    (N30_1Subparts.trace_part_subset (hpart i).1 (hpart i).2.1.le (hpart i).2.2.1).trans (htr _)
  -- the contact conditions, pair by pair
  have mkθ : ∀ (γ : ℝ → ℂ) (τ R p q : ℝ) (a c : ℝ) (g : ℝ → ℝ), Continuous γ → 0 ≤ p → q ≤ R →
      0 < R → ContinuousOn g (Ioo 0 1) → StrictMonoOn g (Ioo 0 1) →
      MapsTo g (Ioo 0 1) (Ioo p q) →
      (∀ r ∈ Ioo (0 : ℝ) 1, value (((arc γ 0 τ).part a c).run r) = γ (g r)) →
      (∀ θ : ℝ → ℝ, Continuous θ → StrictMono θ → (∀ r, θ r < Real.log R) →
        PairRule (fun r => γ (Real.exp (θ r))) fun r => γ (Real.exp (θ r))) →
      ∃ (Z : ℝ → ℂ) (g' : ℝ → ℝ), Continuous Z ∧ ContinuousOn g' (Ioo 0 1) ∧
        StrictMonoOn g' (Ioo 0 1) ∧
        (∀ r ∈ Ioo (0 : ℝ) 1, value (((arc γ 0 τ).part a c).run r) = Z (g' r)) ∧
        Z = (fun r => γ (Real.exp (below (Real.log R) r))) ∧ PairRule Z Z := by
    intro γ τ R p q a c g hγ hp hqR hR0 gc gm gmaps gr rule
    obtain ⟨φ, ψ, -, -, -, -, hinv, hcont, hmono⟩ := exists_reading (le_refl (0 : ℝ)) hR0
    have mt : MapsTo g (Ioo 0 1) (Ioo 0 R) := fun r hr =>
      ⟨hp.trans_lt (gmaps hr).1, (gmaps hr).2.trans_le hqR⟩
    let ι : ℝ → ℝ := fun u => -Real.log (Real.log R - Real.log u)
    have lt : ∀ u ∈ Ioo 0 R, Real.log u < Real.log R := fun u hu => Real.log_lt_log hu.1 hu.2
    have ιc : ContinuousOn ι (Ioo 0 R) :=
      ((continuousOn_const.sub (Real.continuousOn_log.mono fun u hu => (hu.1.ne' : u ≠ 0))).log
        fun u hu => (sub_pos.2 (lt u hu)).ne').neg
    have ιm : StrictMonoOn ι (Ioo 0 R) := fun u hu v hv huv => by
      have := Real.log_lt_log hu.1 huv
      exact neg_lt_neg (Real.log_lt_log (sub_pos.2 (lt v hv)) (by linarith))
    refine ⟨_, ι ∘ g, hγ.comp (Real.continuous_exp.comp (below_cont _)), ιc.comp gc mt,
      ιm.comp gm mt, fun r hr => ?_, rfl, rule _ (below_cont _) (below_mono _) (below_lt _)⟩
    have h3 : below (Real.log R) (ι (g r)) = Real.log (g r) := by
      show Real.log R - Real.exp (- -Real.log (Real.log R - Real.log (g r))) = _
      rw [neg_neg, Real.exp_log (sub_pos.2 (lt _ (mt hr)))]
      ring
    show _ = γ (Real.exp (below (Real.log R) (ι (g r))))
    rw [h3, Real.exp_log (mt hr).1, gr r hr]
  have mkφ : ∀ (γ : ℝ → ℂ) (τ p q : ℝ) (a c : ℝ) (g : ℝ → ℝ), Continuous γ → 0 ≤ p → p < q →
      ContinuousOn g (Ioo 0 1) → StrictMonoOn g (Ioo 0 1) → MapsTo g (Ioo 0 1) (Ioo p q) →
      (∀ r ∈ Ioo (0 : ℝ) 1, value (((arc γ 0 τ).part a c).run r) = γ (g r)) →
      ∃ (φ g' : ℝ → ℝ), Continuous φ ∧ (∀ r, φ r < Real.log q) ∧
        (0 < p → Clock φ (Real.log p) (Real.log q)) ∧ ContinuousOn g' (Ioo 0 1) ∧
        StrictMonoOn g' (Ioo 0 1) ∧
        ∀ r ∈ Ioo (0 : ℝ) 1, value (((arc γ 0 τ).part a c).run r) = γ (Real.exp (φ (g' r))) := by
    intro γ τ p q a c g hγ hp hpq gc gm gmaps gr
    obtain ⟨φ, ψ, hφc, -, hlt, hcl, hinv, hcont, hmono⟩ := exists_reading hp hpq
    refine ⟨φ, (fun u => ψ (Real.log u)) ∘ g, hφc, hlt, hcl, hcont.comp gc gmaps,
      hmono.comp gm gmaps, fun r hr => ?_⟩
    show _ = γ (Real.exp (φ (ψ (Real.log (g r)))))
    rw [hinv _ (gmaps hr), Real.exp_log (hp.trans_lt (gmaps hr).1), gr r hr]
  have key : ∀ i j : K, ∃ (X Y : ℝ → ℂ) (g g' : ℝ → ℝ), Continuous X ∧ Continuous Y ∧
      ContinuousOn g (Ioo 0 1) ∧ StrictMonoOn g (Ioo 0 1) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, value ((P i).run r) = X (g r)) ∧
      ContinuousOn g' (Ioo 0 1) ∧ StrictMonoOn g' (Ioo 0 1) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, value ((P j).run r) = Y (g' r)) ∧ PairRule X Y := by
    -- two parts of different lines
    have cross : ∀ (i : C.J) (j : C'.J), ∃ (φ φ' g g' : ℝ → ℝ), Continuous φ ∧ Continuous φ' ∧
        ContinuousOn g (Ioo 0 1) ∧ StrictMonoOn g (Ioo 0 1) ∧
        (∀ r ∈ Ioo (0 : ℝ) 1, value ((P (.inl i)).run r) = x (φ (g r))) ∧
        ContinuousOn g' (Ioo 0 1) ∧ StrictMonoOn g' (Ioo 0 1) ∧
        (∀ r ∈ Ioo (0 : ℝ) 1, value ((P (.inr j)).run r) = y (φ' (g' r))) ∧
        PairRule (x ∘ φ) (y ∘ φ') ∧ PairRule (y ∘ φ') (x ∘ φ) := by
      intro i j
      obtain ⟨φ, g, c1, lt1, cl1, a1, a2, a3⟩ := mkφ α T _ _ _ _ _ hα (C.times i).1 (C.times i).2.1
        (C.clock i).1 (C.clock i).2.1 (C.clock i).2.2.1 (C.clock i).2.2.2
      obtain ⟨φ', g', c2', lt2, cl2, b1, b2, b3⟩ := mkφ β t _ _ _ _ _ hβ (C'.times j).1
        (C'.times j).2.1 (C'.clock j).1 (C'.clock j).2.1 (C'.clock j).2.2.1 (C'.clock j).2.2.2
      refine ⟨φ, φ', g, g', c1, c2', a1, a2, a3, b1, b2, b3, ?_⟩
      have mx : ∀ u, Real.exp (φ u) ∈ Icc 0 (C.q i) := fun u =>
        ⟨(Real.exp_pos _).le, ((Real.lt_log_iff_exp_lt
          ((C.times i).1.trans_lt (C.times i).2.1)).1 (lt1 u)).le⟩
      have my : ∀ u, Real.exp (φ' u) ∈ Icc 0 (C'.q j) := fun u =>
        ⟨(Real.exp_pos _).le, ((Real.lt_log_iff_exp_lt
          ((C'.times j).1.trans_lt (C'.times j).2.1)).1 (lt2 u)).le⟩
      have inT : ∀ u, x (φ u) ∈ α '' Icc 0 T := fun u =>
        mem_image_of_mem _ ⟨(mx u).1, (mx u).2.trans ((C.times i).2.2.trans hU.2)⟩
      have int : ∀ u, y (φ' u) ∈ β '' Icc 0 t := fun u =>
        mem_image_of_mem _ ⟨(my u).1, (my u).2.trans ((C'.times j).2.2.trans hW.2)⟩
      have disj : (∀ u v, x (φ u) ≠ y (φ' v)) →
          PairRule (x ∘ φ) (y ∘ φ') ∧ PairRule (y ∘ φ') (x ∘ φ) := fun h =>
        ⟨pairRule_disjoint h, pairRule_disjoint fun u v => (h v u).symm⟩
      rcases C.size i with ⟨p0, qm⟩ | ⟨p0, pm, psmall⟩
      · have hS : S = 0 := C.zero i p0
        refine disj fun u v e => ?_
        refine haway (Real.exp (φ u)) ⟨(mx u).1, (mx u).2.trans (qm.trans (hmη hS))⟩ ?_
        show x (φ u) ∈ β '' Icc 0 t
        rw [e]; exact int v
      rcases C'.size j with ⟨p0', qm'⟩ | ⟨p0', pm', psmall'⟩
      · have hS' : S' = 0 := C'.zero j p0'
        refine disj fun u v e => ?_
        refine haway' (Real.exp (φ' v)) ⟨(my v).1, (my v).2.trans (qm'.trans (hmη' hS'))⟩ ?_
        show y (φ' v) ∈ α '' Icc 0 T
        rw [← e]; exact inT u
      refine rule _ _ _ _ (Real.log_le_log hm pm) (Real.log_le_log p0 (C.times i).2.1.le)
        (Real.log_le_log (p0.trans (C.times i).2.1) (C.times i).2.2) psmall
        (Real.log_le_log hm' pm') (Real.log_le_log p0' (C'.times j).2.1.le)
        (Real.log_le_log (p0'.trans (C'.times j).2.1) (C'.times j).2.2) psmall' _ _ (cl1 p0)
        (cl2 p0')
    rintro (i | i) (j | j)
    · obtain ⟨Z, g, z1, a1, a2, a3, rfl, a4⟩ := mkθ α T U _ _ _ _ _ hα (C.times i).1 (C.times i).2.2
        hU.1 (C.clock i).1 (C.clock i).2.1 (C.clock i).2.2.1 (C.clock i).2.2.2 pU
      obtain ⟨Z', g', -, b1, b2, b3, rfl, -⟩ := mkθ α T U _ _ _ _ _ hα (C.times j).1
        (C.times j).2.2 hU.1 (C.clock j).1 (C.clock j).2.1 (C.clock j).2.2.1 (C.clock j).2.2.2 pU
      exact ⟨_, _, g, g', z1, z1, a1, a2, a3, b1, b2, b3, a4⟩
    · obtain ⟨φ, φ', g, g', c1, c2', a1, a2, a3, b1, b2, b3, r1, -⟩ := cross i j
      exact ⟨x ∘ φ, y ∘ φ', g, g', cx.comp c1, cy.comp c2', a1, a2, a3, b1, b2, b3, r1⟩
    · obtain ⟨φ, φ', g, g', c1, c2', a1, a2, a3, b1, b2, b3, -, r2⟩ := cross j i
      exact ⟨y ∘ φ', x ∘ φ, g', g, cy.comp c2', cx.comp c1, b1, b2, b3, a1, a2, a3, r2⟩
    · obtain ⟨Z, g, z1, a1, a2, a3, rfl, a4⟩ := mkθ β t W _ _ _ _ _ hβ (C'.times i).1
        (C'.times i).2.2 hW.1 (C'.clock i).1 (C'.clock i).2.1 (C'.clock i).2.2.1
        (C'.clock i).2.2.2 pW
      obtain ⟨Z', g', -, b1, b2, b3, rfl, -⟩ := mkθ β t W _ _ _ _ _ hβ (C'.times j).1
        (C'.times j).2.2 hW.1 (C'.clock j).1 (C'.clock j).2.1 (C'.clock j).2.2.1
        (C'.clock j).2.2.2 pW
      exact ⟨_, _, g, g', z1, z1, a1, a2, a3, b1, b2, b3, a4⟩
  have hC : N30_1SurveyGeometry.ContactGeometry fun i : Fin n =>
      (c2 (lab (E.symm i))).part (ua (E.symm i)) (va (E.symm i)) := by
    refine ⟨fun i j _ => ?_, fun i j _ => ?_⟩
    all_goals
      obtain ⟨X, Y, g, g', cX, cY, a1, a2, a3, b1, b2, b3, r⟩ := key (E.symm i) (E.symm j)
      have h := pair_contact (hpart (E.symm i)).2.2.2 (hPf (E.symm i)) (hpart (E.symm j)).2.2.2
        (hPf (E.symm j)) cX cY a1 a2 a3 b1 b2 b3 r
    exacts [h.1, h.2]
  have hunion : (⋃ i : Fin n, ((c2 (lab (E.symm i))).part (ua (E.symm i))
      (va (E.symm i))).finiteTrace) = α '' Icc S U ∪ β '' Icc S' W := by
    rw [E.symm.surjective.iUnion_comp fun i : K => (P i).finiteTrace, iUnion_sum, ← C.union,
      ← C'.union]
    rfl
  refine N30_1SurveyGeometry.finiteExceptions_of_part_geometry hV hVc c2 htr (fun i => ?_)
    (fun i => lab (E.symm i)) (fun i => ua (E.symm i)) (fun i => va (E.symm i))
    (fun i => hpart (E.symm i))
    (N30_1Fin.circularFaces_of N30_1Proof.faces hV hVc _ (fun i => (hpart (E.symm i)).2.2.2)
      fun i => hPf (E.symm i)) hC ?_
  · fin_cases i
    · show (arc α 0 T).finiteTrace ⊆ _
      rw [finiteTrace_arc0 hT.le hα]; exact hαV
    · show (arc β 0 t).finiteTrace ⊆ _
      rw [finiteTrace_arc0 ht.le hβ]; exact hβV
  · rw [hunion]
    exact ⟨z, hz2, rfl⟩

end IGBlueprint.PrintedIV.P8d
