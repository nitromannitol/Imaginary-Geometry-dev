import IGBlueprint.Lib.N69_4FinUseWrd
import IGBlueprint.Lib.N69_1FinUnq
import IGBlueprint.Lib.N9_2Koebe

/-!
# Gap by gap: the sides of a gap next to its exit

**`no_both`**: the two sides of a gap next to its exit are not both on the line: otherwise the gap contains a half-neighbourhood of the exit (reflection), and the
bank before the exit has no place.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N69_4Use

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_1Fin (Gp)
open IGBlueprint.Lib.N47_2Fin (edge_times edge_free run_mem)

attribute [local instance] CurveBorel.sphMetric
attribute [-instance] instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint

variable {u : ℂ} {Z : BankPair} {X : Curve} {C : Chamber} {n : ℕ} {d : RoundCell}

theorem clH {z : ℂ} : z ∈ closure H ↔ 0 ≤ z.im := N47_2FinLaw.cl_iff

theorem no_both (h : Gp u Z X C n d) (h0 : C.leave ≠ (Z .left).start) (hcl : closure C.U ⊆ closure half) (hZ : (Z .left).trace ⊆ closure half) {ε : ℝ} (hε : 0 < ε)
    (hno : ∀ x : ℝ, x ≠ 0 → |x| < ε → d.f (realPt x) ∉ half) : False := by
  set f := localCoord d.f with hf
  have hbar : ∀ {z : ℂ}, z ∈ QuantumZipper.Hbar ↔ 0 ≤ z.im := Iff.rfl
  have hreal0 : ∀ x : ℝ, x ≠ 0 → |x| < ε → (f x).im = 0 := fun x hx hxε => by
    have hx' : (x : ℂ) ∈ closure H := clH.2 (by simp)
    have h1 : d.f (pt x) ∈ closure half := hcl (h.cl_img ▸ ⟨_, N57_2Fin.clH_half hx', rfl⟩)
    have h2 := hno x hx hxε
    rw [h.val hx'] at h1
    have h3 : ¬ (0 < (f x).im) := fun h4 => h2 (by
      show d.f (pt x) ∈ half
      rw [h.val hx']; exact N17_2Chart.mem_half.2 h4)
    have h4 : 0 ≤ (f x).im := N57_2Fin.im_cl h1
    linarith [not_lt.1 h3]
  have hball : ∀ {z : ℂ}, z ∈ ball ((0 : ℝ) : ℂ) ε → z.im = 0 → z = (z.re : ℂ) ∧ |z.re| < ε := fun {z} hz hi => by
    refine ⟨Complex.ext (by simp) (by simpa using hi), ?_⟩
    rw [mem_ball, dist_eq_norm, Complex.ofReal_zero, sub_zero] at hz
    exact (Complex.abs_re_le_norm z).trans_lt hz
  have hreal : ∀ z ∈ ball ((0 : ℝ) : ℂ) ε, z.im = 0 → (f z).im = 0 := fun z hz hi => by
    obtain ⟨e, hz'⟩ := hball hz hi
    rw [e]
    by_cases hx : z.re = 0
    swap
    · exact hreal0 _ hx hz'
    rw [hx]
    have hc : Tendsto (fun x : ℝ => (f x).im) (𝓝[≠] 0) (𝓝 (f ((0 : ℝ) : ℂ)).im) := by
      have h1 : ContinuousOn (fun x : ℝ => (f x).im) univ :=
        Complex.continuous_im.comp_continuousOn (h.cF.comp Complex.continuous_ofReal.continuousOn fun x _ => clH.2 (by simp))
      exact ((continuousOn_univ.1 h1).tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique hc (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hε)] with x h1 h2
    exact (hreal0 x h1 (by simpa using h2)).symm
  have hbH : QuantumZipper.H ∩ ball ((0 : ℝ) : ℂ) ε ⊆ H := fun z hz => hz.1
  have hc : ContinuousOn f (QuantumZipper.Hbar ∩ ball ((0 : ℝ) : ℂ) ε) := h.cF.mono fun z hz => clH.2 hz.1
  obtain ⟨G, hGd, hEq, hconj⟩ := QuantumZipper.CA.exists_reflection_extension (h.dF.mono hbH) hc hreal
  have hm : MapsTo f (QuantumZipper.H ∩ ball ((0 : ℝ) : ℂ) ε) QuantumZipper.H := fun z hz => h.uF hz.1
  -- the bank before the exit
  obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (h.simple .left) h.dis
  have hl0 : 0 < l := hl.1.lt_of_ne fun e => h0 (by rw [← e1, ← e]; rfl)
  have hpre : ∀ t ∈ Ico 0 l, ∀ z ∈ closure H, d.f (pt z) ≠ (Z .left).run t := fun t ht z hz e' => by
    have htI : t ∈ unitInterval := ⟨ht.1, ht.2.le.trans hl.2⟩
    have hon : (Z .left).run t ∈ (Z .left).trace := run_mem _ htI
    rcases (clH.1 hz).eq_or_lt with hi | hi
    swap
    · exact h.rim_off (h.mem hi) .left (e' ▸ hon)
    have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hi.symm)
    rw [hzr] at e'
    by_cases hx : z.re = 0
    · rw [hx] at e'
      have h1 : d.f (pt ((0 : ℝ) : ℂ)) = C.leave := by rw [Complex.ofReal_zero]; exact h.fit.1.1.2.1
      rw [h1, ← e1] at e'
      exact ht.2.ne' (h.simple .left hl htI e')
    · obtain ⟨s, hs⟩ : ∃ s : Side, z.re ∈ s.ray := N9_3Fin.sign_pos_or hx
      have h1 := h.side hs
      have h2 : d.f (realPt z.re) ∈ (Z .left).trace := e' ▸ hon
      cases s
      · rw [e3] at h1
        obtain ⟨r, hr, h3⟩ := h1
        have h4 := h.simple .left ⟨hl.1.trans hr.1.le, hr.2.le.trans he.2⟩ htI (h3.trans e')
        rw [h4] at hr; exact lt_asymm hr.1 ht.2
      · exact edge_free h.simple h.ord.2.1 h.dis h1 ⟨h2, N47_2Fin.across_sub h.dis (N47_2Fin.open_sub _ h1)⟩
  -- the open mapping
  have h0b : ((0 : ℝ) : ℂ) ∈ ball ((0 : ℝ) : ℂ) ε := mem_ball_self hε
  have han : AnalyticAt ℂ G ((0 : ℝ) : ℂ) := hGd.analyticAt (isOpen_ball.mem_nhds h0b)
  have h0c : ((0 : ℝ) : ℂ) ∈ closure H := clH.2 (by simp)
  have hG0 : G ((0 : ℝ) : ℂ) = f ((0 : ℝ) : ℂ) := hEq ⟨hbar.2 (by simp), h0b⟩
  rcases han.eventually_constant_or_nhds_le_map_nhds with h1 | h1
  · obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (h1.and (isOpen_ball.mem_nhds h0b))
    set z : ℂ := ((δ / 2 : ℝ) : ℂ) * Complex.I with hz
    have hzi : 0 < z.im := by rw [hz]; simp; exact hδ
    have hzd : dist z ((0 : ℝ) : ℂ) < δ := by
      rw [dist_eq_norm, Complex.ofReal_zero, sub_zero, hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    obtain ⟨h3, h4⟩ := h2 hzd
    rw [hG0, hEq ⟨hbar.2 hzi.le, h4⟩] at h3
    have h5 := h.uF (z := z) hzi
    rw [h3] at h5
    have h6 := hreal _ h0b (by simp)
    have h7 : 0 < (f ((0 : ℝ) : ℂ)).im := h5
    linarith
  · have hval : pt (f ((0 : ℝ) : ℂ)) = C.leave := by rw [← h.val h0c, Complex.ofReal_zero]; exact h.fit.1.1.2.1
    have h2 : Tendsto (fun t => value ((Z .left).run t)) (𝓝[<] l) (𝓝 (f ((0 : ℝ) : ℂ))) := by
      have h3 : ContinuousAt value ((Z .left).run l) := by rw [e1, ← hval]; exact N59_2Fin.continuousAt_value
      have h4 : value ((Z .left).run l) = f ((0 : ℝ) : ℂ) := by rw [e1, ← hval]; rfl
      rw [← h4]
      exact (h3.tendsto.comp ((N60_4Fin.run_cont _).tendsto l)).mono_left nhdsWithin_le_nhds
    rw [← hG0] at h2
    have h5 : ∀ᶠ t in 𝓝[<] l, value ((Z .left).run t) ∈ G '' ball ((0 : ℝ) : ℂ) ε :=
      h2 (h1 (image_mem_map (isOpen_ball.mem_nhds h0b)))
    have h6 : ∀ᶠ t in 𝓝[<] l, (Z .left).run t ≠ pole := by
      have : C.leave ≠ pole := h.leave_ne
      rw [← e1] at this
      exact ((N60_4Fin.run_cont _).tendsto l).mono_left nhdsWithin_le_nhds (isOpen_ne.mem_nhds this)
    obtain ⟨t, ⟨⟨z, hz, e4⟩, h7⟩, h8⟩ := ((h5.and h6).and (Ioo_mem_nhdsLT hl0)).exists
    have ht : t ∈ Ico 0 l := ⟨h8.1.le, h8.2⟩
    have h9 : (Z .left).run t ∈ closure half := hZ (run_mem _ ⟨h8.1.le, h8.2.le.trans hl.2⟩)
    have e5 : pt (G z) = (Z .left).run t := by rw [e4]; exact N59_2Fin.pt_value h7
    have h10 : 0 ≤ (G z).im := N57_2Fin.im_cl (by rw [e5]; exact h9)
    rcases le_or_gt 0 z.im with hi | hi
    · refine hpre t ht z (clH.2 hi) ?_
      rw [h.val (clH.2 hi), ← e5, hEq ⟨hbar.2 hi, hz⟩]
    · linarith [(N9_2Koebe.im_reflect hEq hconj hreal hm hz).2.2 hi]

/-- **Each gap has an admissible rational first angle.** -/
theorem fst_of {K : ℝ} {w : Word} (hK : 4 < K) (hu : u ∈ H) (h : Gp u Z X C n d) (h0 : C.leave ≠ (Z .left).start) (hcl : closure C.U ⊆ closure half)
    (hZ : (Z .left).trace ⊆ closure half) (hi : (d.projected u).inherits K w u) : Fst K (d.b.innerWord K) := by
  obtain ⟨i1, i2, i3, i4, -, i6, -⟩ := hi
  have hb : d.b.valid := i1
  have hwall : ∃ s₀ : Side, ∀ᶠ t in 𝓝[>] (0 : ℝ), d.b.value (s₀.sign * t) = -s₀.sign * lam K := by
    by_contra hn
    push Not at hn
    have hfin : (d.b.changes : Set ℝ).Finite := Finset.finite_toSet _
    obtain ⟨ε, hε, h1⟩ : ∃ ε > 0, ∀ x : ℝ, x ≠ 0 → |x| < ε → x ∉ d.b.changes := by
      have h2 : ((d.b.changes : Set ℝ) \ {0})ᶜ ∈ 𝓝 (0 : ℝ) := hfin.sdiff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 h2
      exact ⟨ε, hε, fun x hx hxε hc => h3 (by simpa using hxε) ⟨hc, hx⟩⟩
    have key : ∀ (s : Side) (t : ℝ), 0 < t → t < ε → s.sign * t ∈ (d.projected u).genuine u := fun s t ht htε => by
      have hab : ∀ r : ℝ, 0 < r → |s.sign * r| = r := fun r hr => by cases s <;> simp [Side.sign, abs_of_pos hr]
      have hray : ∀ r : ℝ, 0 < r → s.sign * r ∈ s.ray := fun r hr => by
        show 0 < s.sign * (s.sign * r); rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact hr
      have hof : ∀ r : ℝ, 0 < r → r < ε → s.sign * r ∉ d.b.changes := fun r hr hrε => h1 _ (N49_5Fin.ray_ne (hray r hr)) (by rw [hab r hr]; exact hrε)
      obtain ⟨r, h2, h3⟩ := ((hn s).and_eventually (Ioo_mem_nhdsGT hε)).exists
      have h4 : s.sign * r ∈ (d.projected u).genuine u := by
        by_contra h5
        exact h2 (i6 s _ (hray r h3.1) (hof r h3.1 h3.2) h5).1
      by_contra h5
      have hS : IsPreconnected ((fun r : ℝ => s.sign * r) '' Ioo 0 ε) := isPreconnected_Ioo.image _ (by fun_prop)
      obtain ⟨_, ⟨q, hq, rfl⟩, h7⟩ := N21_3.inter_frontier_nonempty_of_isPreconnected hS ⟨r, h3, rfl⟩ h4 ⟨t, ⟨ht, htε⟩, rfl⟩ h5
      exact hof q hq.1 hq.2 (i4 h7)
    refine no_both h h0 hcl hZ hε fun x hx hxε hh => ?_
    have h2 : x ∈ (d.projected u).genuine u := by
      obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.ray := N9_3Fin.sign_pos_or hx
      have h3 : 0 < s.sign * x := hs
      have h4 : s.sign * x < ε := lt_of_le_of_lt (by cases s <;> simp only [Side.sign] <;> [linarith [neg_abs_le x]; linarith [le_abs_self x]]) hxε
      have := key s _ h3 h4
      rwa [← mul_assoc, N7_3Fin.sign_sq, one_mul] at this
    have h3 : (d.projected u).chart u (realPt x) ∈ frontier half := interior_subset (s := {x : ℝ | (d.projected u).chart u (realPt x) ∈ frontier half}) h2
    exact disjoint_left.1 (disjoint_frontier_iff_isOpen.2 N1_1.isOpen_half) h3 (N64_6Fin.out_half hu (N57_2Fin.cov_disc u hh))
  obtain ⟨s₀, hs⟩ := hwall
  obtain ⟨φ, hφ, hr⟩ := fst_wall hK hb i2 i3 hs
  refine ⟨φ, hφ, (ready_iff hK (N47_2Fin.outerSteps_valid K _) φ).2 fun s => ?_⟩
  obtain ⟨S, hS, e⟩ := N47_3Fin.outer_inner (K := K) (by linarith) hb
  have hfin : ((fun z : ℝ => s.sign * z) ⁻¹' S).Finite := hS.preimage fun a _ b _ e => mul_left_cancel₀ (N7_3Fin.sign_ne s) e
  filter_upwards [(ready_iff hK hb φ).1 hr s, N8_2Fin.ne_of_finite hfin 0] with t h1 h2
  rw [e _ h2]; exact h1

end IGBlueprint.Lib.N69_4Use
