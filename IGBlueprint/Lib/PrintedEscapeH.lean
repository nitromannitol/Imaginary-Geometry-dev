import IGBlueprint.Lib.N29_12FinStrip
import IGBlueprint.Lib.N29_12FinRuleC
import IGBlueprint.Lib.N29_12FinPath
import IGBlueprint.Lib.N29_14FinOff
import IGBlueprint.Lib.N29_2Closed
import IGBlueprint.Lib.N29_5Closed
import IGBlueprint.Lib.N29_8Plane
import IGBlueprint.Lib.N54_2FinLin
import IGBlueprint.Lib.N29_9FinCore
import IGBlueprint.Lib.N46_1Cover

/-!
# A tail of a followed path is mapped injectively by `exp`

Two lines of the angles `θ` and `θ + π` from the origin are disjoint for `p.q ≤ 2`. A path
which follows the field stays, after some time, between two consecutive turns of each of them.
On such a set `exp` is injective.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.PrintedEscape

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair Switches)

/-- A path without reversed meetings with a line is eventually on one closed side of it. -/
theorem eventually_side {f b : ℝ → ℂ} {k D : ℝ} (hf : ProperLine f) (hb : Continuous b)
    (hloc : ∀ t, LocArc (ex b) t) (hR : ∀ s t, f s = b t → NR k D (ex f) (ex b) s t) :
    ∃ T : ℝ, b '' Ici T ⊆ closure (upSet f) ∨ b '' Ici T ⊆ closure (downSet f) := by
  have hX := one_cross hf hb hloc hR
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ s t, f s = b t → XP (ex f) (ex b) s t → t < T := by
    by_cases h : ∃ q : ℝ × ℝ, f q.1 = b q.2 ∧ XP (ex f) (ex b) q.1 q.2
    · obtain ⟨q, hq⟩ := h
      refine ⟨q.2 + 1, fun s t h1 h2 => ?_⟩
      have h3 : (s, t) = q := hX ⟨h1, h2⟩ hq
      rw [← h3]; exact lt_add_one t
    · exact ⟨0, fun s t h1 h2 => absurd ⟨(s, t), h1, h2⟩ h⟩
  have harc : ∀ u v, u < v → ¬ b '' Icc u v ⊆ range f := by
    have hloc' := hloc
    have hR' := hR
    simp only [← prj_zero] at hloc' hR'
    intro u v huv h
    obtain ⟨t, -, s, hs, h1⟩ := exists_run hf hb hloc' huv h
    exact h1.elim (hR' s t hs).out (hR' s t hs).rev
  obtain ⟨-, -, hdisj, hcov, -, -, -, -, hfr⟩ := hf.sides'
  have nosw : ∀ (e : Side) (u v : ℝ), T ≤ u → u < v → b u ∈ sd1 f e → b v ∈ sd1 f e.opp → False := by
    intro e u v hu huv h1 h2
    obtain ⟨t, ht, ⟨s, hs⟩, hsw⟩ :=
      N29_1.exists_switch hf hb harc (pair_sd f e) huv h1 h2
    obtain ⟨F, hF⟩ := exists_flat (x := prj 0 f) (s := s) (locArc_line hf 0 s)
    have h3 := (switched_iff hf hb hs hF e).2 hsw
    have h4 : XP (ex f) (ex b) s t := by
      rw [← prj_zero, ← prj_zero]
      exact ⟨by simp only [prj, hs], e, F, hF, h3⟩
    exact (lt_irrefl T) ((hu.trans_lt ht.1).trans (hT s t hs h4))
  have side : ∀ (S S' : Set ℂ), S ∪ S' = (range f)ᶜ → range f ⊆ closure S' →
      (∀ u, T ≤ u → b u ∉ S) → b '' Ici T ⊆ closure S' := by
    rintro S S' h1 h2 h3 _ ⟨u, hu, rfl⟩
    by_cases h4 : b u ∈ range f
    · exact h2 h4
    · have h5 : b u ∈ S ∪ S' := h1 ▸ h4
      exact subset_closure (h5.resolve_left (h3 u hu))
  refine ⟨T, ?_⟩
  by_cases hu : ∀ u, T ≤ u → b u ∉ upSet f
  · exact Or.inr (side _ _ hcov (fun z hz => (hfr hz).2) hu)
  by_cases hv : ∀ u, T ≤ u → b u ∉ downSet f
  · exact Or.inl (side _ _ (by rw [union_comm]; exact hcov) (fun z hz => (hfr hz).1) hv)
  push Not at hu hv
  obtain ⟨u, hu, hu'⟩ := hu
  obtain ⟨v, hv, hv'⟩ := hv
  rcases lt_trichotomy u v with h | rfl | h
  · exact (nosw .left u v hu h hu' hv').elim
  · exact (Set.disjoint_left.1 hdisj hu' hv').elim
  · exact (nosw .right v u hv h hv' hu').elim

/-- The closed strip between two consecutive turns. -/
abbrev Strip (p : ℝ → ℝ → ℂ) (τ r : ℝ) : Set ℂ :=
  closure (upSet (p τ)) ∩ closure (downSet (p (τ + r)))

/-- A path between two heights of the period, which meets the turns only forwards, ends up
between two consecutive turns. -/
theorem eventually_strip {r k v : ℝ} {T : Set ℝ} {p : ℝ → ℝ → ℂ} {b : ℝ → ℂ} {τ : ℝ}
    (G : Grid r T p) (hτ : τ ∈ T) (hP : 0 < period k) (hPr : period k ≤ r)
    (hT : ∀ n : ℤ, v + n * period k ∈ T) (hgen : ∀ n m : ℤ, τ + m * r - v ≠ n * period k)
    (hb : Continuous b) (hloc : ∀ t, LocArc (ex b) t)
    (hR : ∀ t ∈ T, ∀ s u, p t s = b u → Con k (t - v) (ex (p t)) (ex b) s u) :
    ∃ (m : ℤ) (T₀ : ℝ), b '' Ici T₀ ⊆ Strip p (τ + m * r) r := by
  have hr := G.pos
  obtain ⟨n, hn⟩ := strip G hP hT hb hloc hR
  set s₀ := v + n * period k with hs₀
  set m : ℤ := ⌈(s₀ - τ) / r⌉ - 1 with hm
  have h1 : τ + m * r < s₀ := by
    have : (m : ℝ) < (s₀ - τ) / r := by
      rw [hm]; push_cast; linarith [Int.ceil_lt_add_one ((s₀ - τ) / r)]
    rw [lt_div_iff₀ hr] at this; linarith
  have h2 : s₀ < τ + (m + 1 : ℤ) * r := by
    have h3 : (s₀ - τ) / r ≤ ((m + 1 : ℤ) : ℝ) := by
      rw [hm, sub_add_cancel]; exact Int.le_ceil _
    rw [div_le_iff₀ hr] at h3
    refine lt_of_le_of_ne (by linarith) fun h => hgen n (m + 1) ?_
    rw [← h, hs₀]; ring
  have h3 : v + (n + 1 : ℤ) * period k ≤ τ + (m + 2 : ℤ) * r := by
    have : v + (n + 1 : ℤ) * period k = s₀ + period k := by rw [hs₀]; push_cast; ring
    rw [this]; push_cast at h2 ⊢; linarith
  have m0 := G.mem τ hτ
  have lo : range b ⊆ closure (upSet (p (τ + m * r))) := fun z hz =>
    closure_mono (G.up (m0 m) (hT n) h1.le) (hn hz).1
  have hi : range b ⊆ closure (downSet (p (τ + (m + 2 : ℤ) * r))) := fun z hz =>
    closure_mono (G.mono _ (hT (n + 1)) _ (m0 (m + 2)) h3) (hn hz).2
  obtain ⟨T₀, h⟩ := eventually_side (k := k) (D := τ + (m + 1 : ℤ) * r - v) (G.line _ (m0 (m + 1))) hb hloc
    fun s t hst => (hR _ (m0 (m + 1)) s t hst).2 fun ⟨j, hj⟩ => hgen j (m + 1) hj
  rcases h with h | h
  · refine ⟨m + 1, T₀, subset_inter h ?_⟩
    rw [show τ + (m + 1 : ℤ) * r + r = τ + (m + 2 : ℤ) * r by push_cast; ring]
    exact (image_subset_range _ _).trans hi
  · refine ⟨m, T₀, subset_inter ((image_subset_range _ _).trans lo) ?_⟩
    rw [show τ + m * r + r = τ + (m + 1 : ℤ) * r by push_cast; ring]
    exact h

/-- A point of a strip whose translate is in the same strip lies on the lower turn, and the
translation is by one turn. -/
theorem of_translate {r : ℝ} {T : Set ℝ} {p : ℝ → ℝ → ℂ} {τ : ℝ} (G : Grid r T p) (hτ : τ ∈ T)
    (hi : Function.Injective (ex (p τ))) {m j : ℤ} (hj : 1 ≤ j) {w : ℂ}
    (hw : w ∈ Strip p (τ + m * r) r) (hw' : deck j w ∈ Strip p (τ + m * r) r) :
    j = 1 ∧ Complex.exp w ∈ range (ex (p τ)) := by
  have m0 := G.mem τ hτ
  have hr := G.pos
  have htm : ∀ i : ℤ, τ + m * r + i * r = τ + (m + i : ℤ) * r := fun i => by push_cast; ring
  have hsh : ∀ i : ℤ, p (τ + (m + i : ℤ) * r) = deck i ∘ p (τ + m * r) := fun i => by
    funext s
    rw [← htm]; exact G.shift _ (m0 m) i s
  have h1 : τ + m * r + r = τ + (m + 1 : ℤ) * r := by push_cast; ring
  have hle : ∀ a c : ℤ, a ≤ c → τ + (a : ℝ) * r ≤ τ + c * r := fun a c h => by
    have : (a : ℝ) ≤ c := by exact_mod_cast h
    nlinarith
  have hup : deck j w ∈ closure (upSet (p (τ + (m + j : ℤ) * r))) := by
    have hc : Continuous (deck j) := by unfold deck; fun_prop
    have := image_closure_subset_closure_image (s := upSet (p (τ + m * r))) hc ⟨w, hw.1, rfl⟩
    refine closure_mono ?_ this
    rintro _ ⟨z, hz, rfl⟩
    rw [hsh]
    exact N54_2Fin.up_deck (G.line _ (m0 m)) j hz
  have hw'2 : deck j w ∈ closure (downSet (p (τ + (m + 1 : ℤ) * r))) := h1 ▸ hw'.2
  have h2 : deck j w ∈ range (p (τ + (m + j : ℤ) * r)) :=
    mem_line (G.line _ (m0 _)) hup
      (closure_mono (G.mono _ (m0 (m + 1)) _ (m0 (m + j)) (hle _ _ (by omega))) hw'2)
  have h3 : deck j w ∈ range (p (τ + (m + 1 : ℤ) * r)) :=
    mem_line (G.line _ (m0 _))
      (closure_mono (G.up (m0 (m + 1)) (m0 (m + j)) (hle _ _ (by omega))) hup) hw'2
  have hex : ∀ i : ℤ, ex (p (τ + (i : ℝ) * r)) = ex (p τ) := fun i => by
    funext s
    simp only [ex, G.shift τ hτ i s, deck]
    unfold fullTurn
    push_cast
    rw [show (2 * (π : ℂ)) * (i : ℂ) * Complex.I = (i : ℂ) * (2 * π * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨a, ha⟩ := h3
  obtain ⟨c, hc⟩ := h2
  have hac : a = c := by
    refine hi ?_
    rw [← congrFun (hex (m + 1)) a, ← congrFun (hex (m + j)) c]
    simp only [ex, ha, hc]
  subst hac
  have h4 : deck j w = deck (j - 1) (deck j w) := by
    conv_lhs => rw [← hc]
    conv_rhs => rw [← ha]
    rw [show τ + (m + j : ℤ) * r = τ + (m + 1 : ℤ) * r + (j - 1 : ℤ) * r by push_cast; ring]
    exact G.shift _ (m0 (m + 1)) (j - 1) a
  have hj1 : j = 1 := by
    have h5 : ((j - 1 : ℤ) : ℂ) * (fullTurn * Complex.I) = 0 := by
      have := h4
      simp only [deck] at this ⊢
      push_cast at this ⊢
      linear_combination -this
    have h6 : (fullTurn : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by unfold fullTurn; exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)) Complex.I_ne_zero
    have : j - 1 = 0 := by exact_mod_cast (mul_eq_zero.1 h5).resolve_right h6
    omega
  subst hj1
  refine ⟨rfl, a, ?_⟩
  have h7 : p (τ + m * r) a = w := by
    have := ha
    rw [← htm, show τ + m * r + (1 : ℤ) * r = τ + m * r + ((1 : ℤ) : ℝ) * r from rfl,
      G.shift _ (m0 m) 1 a] at this
    unfold deck at this
    exact add_right_cancel this
  rw [← congrFun (hex m) a]
  simp only [ex, h7]

/-- A strip between two proper lines is bounded over each compact set of real parts. -/
theorem strip_bounded {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (M : ℝ) :
    ∃ K : ℝ, ∀ z ∈ closure (upSet f) ∩ closure (downSet g), |z.re| ≤ M → |z.im| ≤ K := by
  have bnd : ∀ l : ℝ → ℂ, ProperLine l → ∃ K : ℝ, ∀ t, |(l t).re| < M + 1 → |(l t).im| ≤ K := by
    intro l hl
    obtain ⟨a, ha⟩ := eventually_atBot.1 (hl.lo.eventually_le_atBot (-(M + 1)))
    obtain ⟨b, hb⟩ := eventually_atTop.1 (hl.hi.eventually_ge_atTop (M + 1))
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      (f := fun t => (l t).im) (Complex.continuous_im.comp hl.cont).continuousOn
    refine ⟨K, fun t ht => hK t ⟨?_, ?_⟩⟩
    · refine le_of_lt (not_le.1 fun h => ?_)
      have h1 : (l t).re ≤ -(M + 1) := ha t h
      linarith [neg_le_abs (l t).re]
    · refine le_of_lt (not_le.1 fun h => ?_)
      have h1 : M + 1 ≤ (l t).re := hb t h
      linarith [le_abs_self (l t).re]
  obtain ⟨K1, h1⟩ := bnd f hf
  obtain ⟨K2, h2⟩ := bnd g hg
  obtain ⟨-, hDf, hdf, -⟩ := hf.sides'
  obtain ⟨hUg, -, hdg, -⟩ := hg.sides'
  refine ⟨max K1 K2 + 1, fun z hz hM => ?_⟩
  have hM' : |z.re| < M + 1 := hM.trans_lt (lt_add_one M)
  refine abs_le.2 ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩
  · have h3 : z ∈ downSet f := N46_1.mem_downSet_of_strip (M := -K1)
      (fun t ht => neg_le_of_abs_le (h1 t ht)) hM' (by linarith [le_max_left K1 K2])
    exact Set.disjoint_left.1 (hdf.closure_left hDf) hz.1 h3
  · have h3 : z ∈ upSet g := N46_1.mem_upSet_of_strip (M := K2)
      (fun t ht => le_of_abs_le (h2 t ht)) hM' (by linarith [le_max_right K1 K2])
    exact Set.disjoint_left.1 (hdg.closure_right hUg) h3 hz.2

/-- **A tail of a followed path is mapped injectively by `exp`** -/
theorem ae_tail_injOn (p : Seed) (hp : p.good) (hk : flowing p.q) (hk2 : p.q ≤ 2) (hα : 0 ≤ p.A)
    (hG : PlaneGraph (sd p.q)) {F : WPField (sd p.q).r → PlaneRay} (hF : PlaneVersion (sd p.q) F)
    (φ : ℝ) (w : ℂ) :
    ∀ᵐ h ∂plaw p, ∀ b : ℝ → ℂ, Continuous b → (∀ t, Fl hk hG F φ w p h b t) →
      ∃ T : ℝ, InjOn Complex.exp (closure (b '' Ici T)) ∧
        ∀ M : ℝ, ∃ K : ℝ, ∀ z ∈ closure (b '' Ici T), |z.re| ≤ M → |z.im| ≤ K := by
  have hk4 := hk.2
  have hq0 : 0 < p.q := hk.1
  have hσ : 0 < p.σ := σ_pos hp hk4
  have hr : 0 < p.r := r_pos hp
  have := isProb_plaw hp
  have h28 : N28_4Fin.Frozen28_2 := IGBlueprint.Lib.N28_2Proof.n28_2
  have h27 : N28_4Fin.Frozen27_5 := frozen27_5
  have hlam : 0 < lam p.q := by unfold lam InteractingSLE.sleLambda; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hq0)
  have hchi : 2 * π * p.σ = lam p.q * (4 - p.q) := by
    have h1 := (Real.sqrt_pos.2 hq0).ne'
    have h2 := Real.sq_sqrt hq0.le
    unfold Seed.σ chi lam QuantumZipper.chiC InteractingSLE.sleLambda
    field_simp
    rw [h2]; ring
  have hPr : period p.q ≤ p.r := by
    have h1 : 0 ≤ p.r / (2 * π) - p.σ := hα
    have h2 : p.σ ≤ p.r / (2 * π) := by linarith
    rw [le_div_iff₀ Real.two_pi_pos] at h2
    show 2 * π * p.σ ≤ p.r
    linarith
  have hP : 0 < period p.q := by
    show 0 < 2 * π * p.σ
    have := Real.two_pi_pos
    positivity
  have hρ : 2 - p.q ≤ p.ρ := by
    have h1 : 2 * π * p.σ ≤ (p.ρ + 2) * lam p.q := hPr
    rw [hchi, mul_comm] at h1
    have := le_of_mul_le_mul_right h1 hlam
    linarith
  set v : ℝ := φ * p.σ with hv
  set B : Set ℝ := range fun q : ℤ × ℤ => (q.1 * (π * p.σ) + v - q.2 * p.r) / p.σ with hB
  obtain ⟨θ, hθB, hθ⟩ := ((countable_range _ : B.Countable).dense_compl ℝ).exists_between Real.pi_pos
  have hgen : ∀ n m : ℤ, θ * p.σ + m * p.r - v ≠ n * (π * p.σ) := by
    intro n m h
    refine hθB ⟨(n, m), ?_⟩
    rw [div_eq_iff hσ.ne']
    linarith
  have hgen1 : ∀ n m : ℤ, θ * p.σ + m * p.r - v ≠ n * period p.q := by
    intro n m h
    refine hgen (2 * n) m (h.trans ?_)
    show (n : ℝ) * (2 * π * p.σ) = _
    push_cast; ring
  have hgen2 : ∀ n m : ℤ, (θ + π) * p.σ + m * p.r - v ≠ n * period p.q := by
    intro n m h
    refine hgen (2 * n - 1) m ?_
    have h' : (θ + π) * p.σ + m * p.r - v = n * (2 * π * p.σ) := h
    push_cast; linear_combination h'
  set T : Set ℝ := range (fun x : ℤ × ℤ => v + x.1 * period p.q + x.2 * p.r) ∪
    (range (fun m : ℤ => θ * p.σ + m * p.r) ∪ range (fun m : ℤ => (θ + π) * p.σ + m * p.r)) with hT
  have hTc : T.Countable := (countable_range _).union ((countable_range _).union (countable_range _))
  have hTr : ∀ t ∈ T, ∀ n : ℤ, t + n * p.r ∈ T := by
    rintro t (⟨x, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩) n
    · exact Or.inl ⟨(x.1, x.2 + n), by push_cast; ring⟩
    · exact Or.inr (Or.inl ⟨m + n, by push_cast; ring⟩)
    · exact Or.inr (Or.inr ⟨m + n, by push_cast; ring⟩)
  have hτ1 : θ * p.σ ∈ T := Or.inr (Or.inl ⟨0, by simp⟩)
  have hτ2 : (θ + π) * p.σ ∈ T := Or.inr (Or.inr ⟨0, by simp⟩)
  have hvT : ∀ n : ℤ, v + n * period p.q ∈ T := fun n => Or.inl ⟨(n, 0), by simp⟩
  obtain ⟨Φ, hΦ⟩ := IGBlueprint.Lib.N29_2Closed.exists_planeVersion_of_good h27 h28 hp hk4
  choose S hS using fun α => exists_smp hp hk4 hΦ α
  have h29 : Frozen29_2 := IGBlueprint.Lib.N29_2Closed.n29_2_of @h27 h28
  have hgrid := ae_grid h29 hp hk4 hΦ hS hTc hTr
  have hrule : ∀ᵐ h ∂plaw p, ∀ t ∈ T, Rule hk hG F φ w S h (ang p t) (idx p t) :=
    (ae_ball_iff hTc).2 fun t _ => ae_rule frozen27_3 h27 h28 hp hk hG hF hΦ hS φ w _ _
  have hγ : Measurable fun h : PlaneField => (![S θ h, S (θ + π) h] : Fin 2 → Ray) :=
    measurable_pi_iff.2 fun i => by
      fin_cases i
      · exact (hS θ).meas
      · exact (hS (θ + π)).meas
  have hg : conicPair p (plaw p) ![θ, θ + π] id (fun h => ![S θ h, S (θ + π) h]) :=
    ⟨fits_conic hp, inferInstance, ⟨aemeasurable_id, Measure.map_id⟩, fun i => by
      fin_cases i
      · exact (hS θ).sample
      · exact (hS (θ + π)).sample, indep_graph measurable_id hγ⟩
  obtain ⟨e, j, Sm⟩ := IGBlueprint.Lib.N29_8Fin.exists_smp hp hk4 hg
  have hd : (![θ, θ + π] : Fin 2 → ℝ) 1 - ![θ, θ + π] 0 = π := by simp
  have hav : avoid p.q ≤ p.ρ := by unfold avoid; linarith
  have hπσ : π * p.σ = lam p.q * (2 - p.q / 2) := by linear_combination hchi / 2
  have hapart := IGBlueprint.Lib.N29_14Fin.ae_apart
    (@IGBlueprint.Lib.N29_2Closed.n29_1_of @h27 h28) (@IGBlueprint.Lib.N29_2Closed.n29_2_of @h27 h28)
    (@IGBlueprint.Lib.N29_5Closed.n29_5_of @h27 h28)
    (IGBlueprint.Lib.N29_8Plane.plane_graphs_all @h27 h28) Sm
    (by
      rw [hd]
      refine ⟨Real.pi_pos, ?_⟩
      rw [lt_div_iff₀ hσ]
      have h1 : 2 * π * p.σ ≤ p.r := hPr
      nlinarith [mul_pos Real.pi_pos hσ])
    hav
    (by
      rw [hd, hπσ]
      show avoid p.q ≤ ((p.ρ + 2) * lam p.q - lam p.q * (2 - p.q / 2)) / lam p.q - 2
      rw [show ((p.ρ + 2) * lam p.q - lam p.q * (2 - p.q / 2)) / lam p.q = p.ρ + p.q / 2 by
        field_simp; ring]
      unfold avoid; linarith)
    (by
      rw [hd, hπσ, mul_div_cancel_left₀ _ hlam.ne']
      unfold avoid; linarith)
  filter_upwards [hgrid, hrule, ae_con_inj hp hk4 hΦ hav θ, ae_con_inj hp hk4 hΦ hav (θ + π),
    ae_con hp hk4 hΦ θ, ae_con hp hk4 hΦ (θ + π), (hS θ).seq, (hS (θ + π)).seq, Sm.seq, Sm.nice,
    hapart] with h G hR1 hi1 hi2 hn1 hn2 hs1 hs2 hse hsn hap
  intro b hb hfl
  have hloc : ∀ t, LocArc (ex b) t := fun t => (hfl t).locArc
  have hR : ∀ t ∈ T, ∀ s u, pl p S h t s = b u → Con p.q (t - v) (ex (pl p S h t)) (ex b) s u := by
    intro t ht s u hst
    have h1 := hR1 t ht b u (hfl u) s hst
    rw [ang_idx hp hk4 t] at h1
    exact h1
  have hpl : ∀ α : ℝ, α * p.σ ∈ Ico 0 p.r → pl p S h (α * p.σ) = lf p S h α 0 := by
    intro α hα'
    have h1 : α * p.σ / p.r ∈ Ico (0 : ℝ) 1 :=
      ⟨div_nonneg hα'.1 hr.le, (div_lt_one hr).2 hα'.2⟩
    have h2 : ang p (α * p.σ) = α := by
      unfold ang
      rw [Int.fract_eq_self.2 h1, div_mul_cancel₀ _ hr.ne', mul_div_cancel_right₀ _ hσ.ne']
    have h3 : idx p (α * p.σ) = 0 := Int.floor_eq_zero_iff.2 h1
    unfold pl
    rw [h2, h3]
  have hη : ∀ α : ℝ, α * p.σ ∈ Ico 0 p.r → Nice (con Φ α h) →
      (∃ i : ℤ, S α h = ((con Φ α h).addIndex i).sequence) → ex (pl p S h (α * p.σ)) = (con Φ α h).η := by
    rintro α hα' hn ⟨i, hi⟩
    funext s
    have h1 := IGBlueprint.Lib.N29_1.exp_tipLog ((logProps hn).tip s) ((logProps hn).ne s)
    rw [hpl α hα', lf_eq hn hi 0]
    unfold ex line deck fullTurn
    rw [Complex.exp_add, h1]
    push_cast
    rw [show (2 * (π : ℂ)) * ((i : ℂ) + 0) * Complex.I = (i : ℂ) * (2 * π * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h2πσ : 2 * π * p.σ ≤ p.r := hPr
  have hm1 : θ * p.σ ∈ Ico 0 p.r := by
    refine ⟨mul_nonneg hθ.1.le hσ.le, ?_⟩
    nlinarith [mul_lt_mul_of_pos_right hθ.2 hσ, mul_pos Real.pi_pos hσ]
  have hm2 : (θ + π) * p.σ ∈ Ico 0 p.r := by
    refine ⟨mul_nonneg (add_nonneg hθ.1.le Real.pi_pos.le) hσ.le, ?_⟩
    nlinarith [mul_lt_mul_of_pos_right hθ.2 hσ]
  have hη1 := hη θ hm1 hn1 hs1
  have hη2 := hη (θ + π) hm2 hn2 hs2
  have hcon : ∀ k : Fin 2, ∀ α : ℝ, (![S θ h, S (θ + π) h] : Fin 2 → Ray) k = S α h → Nice (con Φ α h) →
      (∃ i : ℤ, S α h = ((con Φ α h).addIndex i).sequence) → e h k = con Φ α h := by
    rintro k α hk' hn ⟨i, hi⟩
    exact (IGBlueprint.Lib.N29_9Fin.sequence_inj (hsn k).1 hn
      ((hse k).symm.trans (hk'.trans hi))).1
  have he1 := hcon 0 θ rfl hn1 hs1
  have he2 := hcon 1 (θ + π) rfl hn2 hs2
  obtain ⟨m1, T1, H1⟩ := eventually_strip (k := p.q) G hτ1 hP hPr hvT hgen1 hb hloc hR
  obtain ⟨m2, T2, H2⟩ := eventually_strip (k := p.q) G hτ2 hP hPr hvT hgen2 hb hloc hR
  refine ⟨max T1 T2, ?_⟩
  have C1 : closure (b '' Ici (max T1 T2)) ⊆ Strip (pl p S h) (θ * p.σ + m1 * p.r) p.r :=
    closure_minimal ((image_mono (Ici_subset_Ici.2 (le_max_left _ _))).trans H1)
      (isClosed_closure.inter isClosed_closure)
  have C2 : closure (b '' Ici (max T1 T2)) ⊆ Strip (pl p S h) ((θ + π) * p.σ + m2 * p.r) p.r :=
    closure_minimal ((image_mono (Ici_subset_Ici.2 (le_max_right _ _))).trans H2)
      (isClosed_closure.inter isClosed_closure)
  have key : ∀ x ∈ closure (b '' Ici (max T1 T2)), ∀ n : ℤ, 1 ≤ n →
      deck n x ∈ closure (b '' Ici (max T1 T2)) → False := by
    intro x hx n hn hx'
    obtain ⟨-, a, ha⟩ := of_translate G hτ1 (hη1 ▸ hi1) hn (C1 hx) (C1 hx')
    obtain ⟨-, c, hc⟩ := of_translate G hτ2 (hη2 ▸ hi2) hn (C2 hx) (C2 hx')
    apply hap a c
    rw [he1, he2, ← congrFun hη1 a, ← congrFun hη2 c, ha, hc]
  refine ⟨?_, fun M => ?_⟩
  swap
  · have m0 := G.mem _ hτ1
    obtain ⟨K, hK⟩ := strip_bounded (G.line _ (m0 m1)) (G.line _ (by
      have h2 := G.mem _ (m0 m1) 1
      rwa [show θ * p.σ + m1 * p.r + ((1 : ℤ) : ℝ) * p.r = θ * p.σ + m1 * p.r + p.r by push_cast; ring]
        at h2)) M
    exact ⟨K, fun z hz => hK z (C1 hz)⟩
  intro x hx y hy hxy
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hxy
  have hxd : x = deck n y := by
    rw [hn]; unfold deck fullTurn; push_cast; ring
  rcases lt_trichotomy n 0 with h0 | rfl | h0
  · refine (key x hx (-n) (by omega) ?_).elim
    have : deck (-n) x = y := by rw [hxd]; unfold deck; push_cast; ring
    rwa [this]
  · rw [hxd]; unfold deck; simp
  · exact (key y hy n (by omega) (hxd ▸ hx)).elim

end IGBlueprint.Lib.PrintedEscape
