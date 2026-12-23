import JEPair
import IGBlueprint.Lib.N7_4FinC

/-! # Node 79.1: `StartHit` (igx-s4)

The null event: if line 1 leaves the force mark in place (`Φc (J.force·i) = I.force·i`) then it left a neighbourhood of
the force arc too (`OldForce`): no line 1 passes through the force mark of `I`, by the rational edge lines which carry
it. What is left of `StartHit` is `HitMoved`: the mark was moved (the case of `MeetStart`). -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.StartFree

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Lib
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex InteractingSLE
open QuantumZipper (H Hbar)
open scoped NNReal ENNReal Real Classical

/-- A chordal word line avoids a real point beyond which the word is still above the critical value. -/
theorem word_avoid {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ordered) (s : Side) {R : ℝ} (hR : 0 < R)
    (hc : crit k < w.cum s R) : ∀ᵐ c ∂chordal k w, realPt (s.sign*R) ∉ c.trace := by
  have hw' := N6_3.ordered_more hw
  have hc' : crit k < (N6_3.seeded w).cum s R := by rwa [N6_3.cum_more]
  rw [← N6_3.chordal_more hk.1 hw]
  cases s
  · have := N5_2.ae_chordal_avoid_left_mark hk hw' hR ⟨⟨0, by simp [N6_3.seeded]⟩, by
      simpa [N6_3.seeded, Word.xL] using hR⟩ hc'
    simpa [Side.sign] using this
  · have := N5_2.ae_chordal_avoid_right_mark hk hw' hR ⟨⟨0, by simp [N6_3.seeded]⟩, by
      simpa [N6_3.seeded, Word.xR] using hR⟩ hc'
    simpa [Side.sign] using this

/-- The same for the line of a step datum, started at `x`. -/
theorem line_avoid {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (x θ : ℝ) (hw : (b.word k x θ).ordered)
    (s : Side) {R : ℝ} (hR : 0 < R) (hc : crit k < (b.word k x θ).cum s R) :
    ∀ᵐ g ∂b.law, pt ((x + s.sign*R : ℝ) : ℂ) ∉ (b.line k x θ g).trace := by
  obtain ⟨h', hlaw, e⟩ := N79Edges.line_graph hk.1 hb x θ
  have hg := N15_6.hasLawOn_graphPath hk.1 hw
  have h1 : ∀ᵐ f ∂(b.word k x θ).field k, realPt (s.sign*R) ∉ (graphPath k (b.word k x θ) f).trace := by
    have := word_avoid hk hw s hR hc
    rw [← hg.2] at this
    exact ae_of_ae_map hg.1 this
  rw [← hlaw.2] at h1
  filter_upwards [ae_of_ae_map hlaw.1 h1] with g hg1 hmem
  rw [e g] at hmem
  have hcont : Continuous (translate x) := by
    unfold translate atInfinity
    exact (Homeomorph.addRight (x : ℂ)).onePointCongr.continuous
  rw [N30_2Trace.trace_map _ hcont] at hmem
  obtain ⟨z, hz, ez⟩ := hmem
  apply hg1
  have : z = realPt (s.sign*R) := by
    have hinj : Function.Injective (translate x) := by
      unfold translate atInfinity
      exact (Homeomorph.addRight (x : ℂ)).onePointCongr.injective
    apply hinj
    rw [ez]
    show _ = ((((s.sign*R : ℝ) : ℂ) + (x:ℂ) : ℂ) : Sph)
    show ((((x + s.sign*R : ℝ)) : ℂ) : Sph) = _
    push_cast
    rw [add_comm]
  exact this ▸ hz

/-- The words of the edge lines are above the critical value at the force mark of `I`, seen from any other height. -/
theorem force_weight (p : PairParameters) (hp : p.good) (I : AnnularCut) (hsep : I.separated) (c : ℝ) {ε : ℝ}
    (hε : 0 < ε) (x0 y0 : ℝ) (hy0 : y0 = I.force ∨ y0 = I.force - fullTurn) (hyc : |y0 - c| ≤ ε) (hne : x0 ≠ y0) :
    ∃ (s : Side) (R : ℝ), 0 < R ∧ (-x0 + s.sign*R = -y0) ∧
      crit p.q < ((I.edgeSteps p c ε).word p.q (-x0) 0).cum s R := by
  have hk : 0 < p.q := hp.1.1
  have hr : 0 < p.r := hp.2.1.trans hp.2.2
  have hlam : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
  have hcrit : crit p.q < -2 := by
    unfold crit
    linarith [hp.1.2]
  have h2 : -2 < p.r / lam p.q - 2 := by
    have := div_pos hr hlam
    linarith
  obtain ⟨hv, hval⟩ := edgeSteps_spec p I c hε
  set b := I.edgeSteps p c ε
  have hT : (0:ℝ) < fullTurn := by unfold fullTurn; exact Real.two_pi_pos
  have hsep' : I.force - I.driver ∈ Ioo 0 fullTurn := hsep
  -- the value of the data at heights `y` near `y0`
  have key : ∀ y : ℝ, |y - y0| < ε → -y ∉ b.changes →
      b.value (-y) = (if y - fullTurn*⌊(y-I.driver)/fullTurn⌋ < I.force then -lam p.q else lam p.q-p.r)
        - ⌊(y-I.driver)/fullTurn⌋*p.r := by
    intro y hy hch
    have h3 := abs_lt.1 hy
    have h4 := abs_le.1 hyc
    rw [hval _ hch, neg_neg, min_eq_right (by linarith), max_eq_right (by linarith)]
    unfold leftHeight
    ring
  have floor_eq : ∀ (y : ℝ) (n : ℤ), I.driver + fullTurn*n ≤ y → y < I.driver + fullTurn*(n+1) →
      ⌊(y-I.driver)/fullTurn⌋ = n := by
    intro y n h1 h3
    rw [Int.floor_eq_iff, le_div_iff₀ hT, div_lt_iff₀ hT]
    constructor <;> nlinarith
  obtain ⟨n, hn, hyn⟩ : ∃ n : ℤ, (n = 0 ∨ n = -1) ∧ y0 = I.force + fullTurn*n := by
    rcases hy0 with h | h
    · exact ⟨0, Or.inl rfl, by simp [h]⟩
    · refine ⟨-1, Or.inr rfl, by rw [h]; push_cast; ring⟩
  set δ := min ε (min (I.force - I.driver) (I.driver + fullTurn - I.force)) with hδd
  have hδ : 0 < δ := lt_min hε (lt_min hsep'.1 (by linarith [hsep'.2]))
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ1 : δ ≤ I.force - I.driver := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ I.driver + fullTurn - I.force := (min_le_right _ _).trans (min_le_right _ _)
  have avoid : ∀ a : ℝ, ∀ᶠ t in 𝓝[≠] a, t ∉ b.changes := by
    intro a
    have : ((b.changes : Set ℝ) \ {a})ᶜ ∈ 𝓝 a :=
      (b.changes.finite_toSet.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with t ht hne ht'
    exact ht ⟨ht', hne⟩
  rcases lt_or_gt_of_ne hne with h | h
  · -- `x0 < y0`: the mark is on the left of the root
    have hl : N5_2Fin.limL b.value (-y0) = (lam p.q - p.r) - n*p.r := by
      refine N5_2Fin.limL_eq ?_
      have hI : ∀ᶠ t in 𝓝[<] (-y0), t ∈ Ioo (-y0 - δ) (-y0) := Ioo_mem_nhdsLT (by linarith)
      filter_upwards [hI, (avoid (-y0)).filter_mono (nhdsWithin_mono _ fun t ht => ne_of_lt ht)] with t ht hch
      have h1 := key (-t) (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]) (by rwa [neg_neg])
      rw [neg_neg] at h1
      have hf : ⌊(-t-I.driver)/fullTurn⌋ = n :=
        floor_eq _ n (by linarith [ht.2]) (by nlinarith [ht.1])
      rw [h1, hf, if_neg (by push Not; linarith [ht.2])]
    refine ⟨.left, y0 - x0, by linarith, by simp [Side.sign]; ring, ?_⟩
    have e := N5_2Fin.cum_left_lim hk hv (-x0) 0 (r := y0 - x0) (by linarith)
    rw [show -(y0 - x0) + -x0 = -y0 by ring, hl, zero_mul, add_zero] at e
    rcases hn with rfl | rfl
    · have : ((b.word p.q (-x0) 0).cum .left (y0 - x0)) = p.r / lam p.q - 2 := by
        push_cast at e
        field_simp
        linarith
      rw [this]; linarith
    · have : ((b.word p.q (-x0) 0).cum .left (y0 - x0)) = -2 := by
        push_cast at e
        have : lam p.q * ((b.word p.q (-x0) 0).cum .left (y0 - x0) + 2) = 0 := by linarith
        have := (mul_eq_zero.1 this).resolve_left hlam.ne'
        linarith
      rw [this]; exact hcrit
  · have hl : N5_2Fin.limR b.value (-y0) = -lam p.q - n*p.r := by
      refine N5_2Fin.limR_eq ?_
      have hI : ∀ᶠ t in 𝓝[>] (-y0), t ∈ Ioo (-y0) (-y0 + δ) := Ioo_mem_nhdsGT (by linarith)
      filter_upwards [hI, (avoid (-y0)).filter_mono (nhdsWithin_mono _ fun t ht => ne_of_gt ht)] with t ht hch
      have h1 := key (-t) (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]) (by rwa [neg_neg])
      rw [neg_neg] at h1
      have hf : ⌊(-t-I.driver)/fullTurn⌋ = n :=
        floor_eq _ n (by linarith [ht.2]) (by nlinarith [ht.1])
      rw [h1, hf, if_pos (by linarith [ht.1])]
    refine ⟨.right, x0 - y0, by linarith, by simp [Side.sign]; ring, ?_⟩
    have e := N5_2Fin.cum_right_lim hk hv (-x0) 0 (r := x0 - y0) (by linarith)
    rw [show (x0 - y0) + -x0 = -y0 by ring, hl, zero_mul, add_zero] at e
    rcases hn with rfl | rfl
    · have : ((b.word p.q (-x0) 0).cum .right (x0 - y0)) = -2 := by
        push_cast at e
        have : lam p.q * ((b.word p.q (-x0) 0).cum .right (x0 - y0) + 2) = 0 := by linarith
        have := (mul_eq_zero.1 this).resolve_left hlam.ne'
        linarith
      rw [this]; exact hcrit
    · have : ((b.word p.q (-x0) 0).cum .right (x0 - y0)) = p.r / lam p.q - 2 := by
        push_cast at e
        field_simp
        linarith
      rw [this]; linarith

/-- No rational edge line of line 1 rooted elsewhere passes through the force mark, and each starts at its root. -/
theorem force_avoid (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (hsep : I.separated) :
    ∀ᵐ h ∂I.gaussian p, ∀ c ε x : ℚ, I.refOk p false (.inr (c,ε,(x:ℝ))) →
      (I.rawLine p false c ε x h).Simple ∧ (I.rawLine p false c ε x h).run 0 = pt ((-(x:ℝ) : ℝ) : ℂ) ∧
      (I.rawLine p false c ε x h).trace ⊆ pt '' closedBall (-((c : ℝ) : ℂ)) ε ∧
      ∀ y0 : ℝ, y0 = I.force ∨ y0 = I.force - fullTurn → (x:ℝ) ≠ y0 →
        pt ((-y0 : ℝ) : ℂ) ∉ (I.rawLine p false c ε x h).trace := by
  have hF := edgeFacts_marked p I hI
  have w := edgeWords p I hp false
  have hk : flowing p.q := hp.1
  rw [ae_all_iff]; intro c
  rw [ae_all_iff]; intro ε
  rw [ae_all_iff]; intro x
  by_cases hok : I.refOk p false (.inr (c,ε,(x:ℝ)))
  swap
  · exact Eventually.of_forall fun _ h => absurd h hok
  obtain ⟨hε, h2, hy, -, hready⟩ := id hok
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have avoidOne : ∀ y0 : ℝ, y0 = I.force ∨ y0 = I.force - fullTurn → ∀ᵐ h ∂I.gaussian p, (x:ℝ) ≠ y0 →
      pt ((-y0 : ℝ) : ℂ) ∉ (I.rawLine p false c ε x h).trace := by
    intro y0 hy0
    by_cases hne : (x:ℝ) = y0
    · exact Eventually.of_forall fun _ h => absurd hne h
    by_cases hyc : |y0 - c| ≤ ε
    swap
    · filter_upwards [line_ae p I hF false w c ε x hok] with h l _ hmem
      obtain ⟨t, ht, et⟩ := hmem
      obtain ⟨z, hz, ez⟩ := l.2.2 t ht
      have : z = ((-y0 : ℝ) : ℂ) := OnePoint.coe_injective (ez.trans et)
      rw [this, mem_closedBall, dist_eq_norm, sub_neg_eq_add, show ((-y0 : ℝ) : ℂ) + ((c:ℝ):ℂ) = (((c:ℝ) - y0 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at hz
      exact hyc hz
    have hFv := Classical.epsilon_spec (w.member c ε x hok)
    set F := Classical.epsilon (I.EdgeVersion p false c ε x) with hFd
    have hb := edgeSteps_spec p I c hε'
    obtain ⟨s, R, hR, hRx, hcum⟩ := force_weight p hp I hsep c hε' x y0 hy0 hyc hne
    have hθ : pathAngle p false = 0 := rfl
    rw [hθ] at hready
    have hav := line_avoid hk hb.1 (-(x:ℝ)) 0 hready.1 s hR hcum
    rw [hRx] at hav
    refine edge_ae p I hF (m := c) (R := ε) (ρ := 2*(ε : ℝ)) hε' (by linarith) h2.le _ hb.1
      (G := ((I.edgeSteps p c ε).changes : Set ℝ)) (Finset.finite_toSet _) (fun t ht htG => ?_)
      (Q := fun f => (x:ℝ) ≠ y0 → pt ((-y0 : ℝ) : ℂ) ∉ (F f).trace) ?_
    · have h3 := abs_lt.1 ht
      rw [hb.2 t htG, min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2])]
    · have hFe := hFv.2
      rw [hθ] at hFe
      filter_upwards [hFe, hav] with g h1 h3 _ hmem
      rw [h1] at hmem
      exact h3 (image_mono (Icc_subset_Icc_right (N15_3G1Cut.firstTime_mem _ _).2) (N15_3G1Cut.trace_through_subset _ _ hmem))
  filter_upwards [line_ae p I hF false w c ε x hok, avoidOne _ (Or.inl rfl), avoidOne _ (Or.inr rfl)]
    with h l a1 a2 _
  refine ⟨l.1, l.2.1, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact l.2.2 t ht
  · rintro y0 (rfl | rfl)
    · exact a1
    · exact a2

/-- A line 1 which begins as `lineBefore` does not pass through the force mark. -/
theorem not_through (p : PairParameters) (I : AnnularCut) (hsep : I.separated) (h : Fld I.window) (A : Curve)
    (hA : I.lineBefore p h false A)
    (hq : ∀ c ε x : ℚ, I.refOk p false (.inr (c,ε,(x:ℝ))) →
      (I.rawLine p false c ε x h).Simple ∧ (I.rawLine p false c ε x h).run 0 = pt ((-(x:ℝ) : ℝ) : ℂ) ∧
      (I.rawLine p false c ε x h).trace ⊆ pt '' closedBall (-((c : ℝ) : ℂ)) ε ∧
      ∀ y0 : ℝ, y0 = I.force ∨ y0 = I.force - fullTurn → (x:ℝ) ≠ y0 →
        pt ((-y0 : ℝ) : ℂ) ∉ (I.rawLine p false c ε x h).trace)
    (y0 : ℝ) (hy0 : y0 = I.force ∨ y0 = I.force - fullTurn) : pt ((y0:ℂ)*Complex.I) ∉ A.trace := by
  rintro ⟨t, ht, et⟩
  have hT : (0:ℝ) < fullTurn := by unfold fullTurn; exact Real.two_pi_pos
  have hsep' : I.force - I.driver ∈ Ioo 0 fullTurn := hsep
  have hdrv : y0 ≠ I.driver := by
    rcases hy0 with rfl | rfl
    · exact ne_of_gt (by linarith [hsep'.1])
    · exact ne_of_lt (by linarith [hsep'.2])
  have h0 : A.run 0 = pt ((I.driver:ℂ)*Complex.I) := hA.2.1
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [h0] at et
    have := congrArg Complex.im (OnePoint.coe_injective et)
    simp at this
    exact hdrv this.symm
  have ht1 : t ≠ 1 := by
    rintro rfl
    obtain ⟨z, hz, ez⟩ := hA.2.2.1
    have : z = (y0:ℂ)*Complex.I := OnePoint.coe_injective (ez.trans et)
    have h1 : 0 < z.re := hz.1
    rw [this] at h1
    simp at h1
  have htI : t ∈ Ico (0:ℝ) 1 := ⟨ht.1, ht.2.lt_of_ne ht1⟩
  have hbase : A.run t ∈ I.base := by
    rw [et]
    exact ⟨_, by show ((y0:ℂ)*Complex.I).re = 0; simp, rfl⟩
  obtain ⟨c, ε, y, a, b, hε, h2, hyc, hcase, hready, htb, hb1, hsub⟩ := hA.2.2.2.2.2 t htI hbase
  rcases hcase with ⟨h', -, -⟩ | ⟨ha, hat, x, rfl⟩
  · exact ht0 h'
  have ok : I.refOk p false (.inr (c,ε,(x:ℝ))) := ⟨hε, h2, hyc, Or.inr ⟨x, rfl⟩, hready⟩
  obtain ⟨hs, hstart, hball, havoid⟩ := hq c ε x ok
  set E := I.rawLine p false c ε x h with hE
  set g : Sph → Sph := fun z => pt (-Complex.I*value z) with hg
  have hEd : I.edgeLine p false c ε x h = E.map g := rfl
  have hfin : ∀ z ∈ E.trace, ∃ w : ℂ, z = pt w := fun z hz => by
    obtain ⟨w, -, rfl⟩ := hball hz
    exact ⟨w, rfl⟩
  have hgc : ContinuousOn g E.trace := by
    have : ContinuousOn value E.trace := by
      refine continuousOn_of_forall_continuousAt fun z hz => ?_
      obtain ⟨w, rfl⟩ := hfin z hz
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.mul this)
  have hgi : InjOn g E.trace := by
    intro z1 h1 z2 h2 e
    obtain ⟨w1, rfl⟩ := hfin z1 h1
    obtain ⟨w2, rfl⟩ := hfin z2 h2
    have := OnePoint.coe_injective e
    change -Complex.I*w1 = -Complex.I*w2 at this
    rw [mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) this]
  have hEs : (E.map g).Simple := N7_4Fin.simple_map' hs hgc hgi
  have htr : pt ((y0:ℂ)*Complex.I) ∈ (A.part a b).trace := by
    rw [N15_1.trace_part A ha.le (hat.trans htb).le hb1.le]
    exact ⟨t, ⟨hat.le, htb.le⟩, et⟩
  have hsubtr : (A.part a b).trace ⊆ (E.map g).trace := by
    obtain ⟨u, hu, v, hv, e⟩ := hsub
    rw [hEd] at e
    rw [← e]
    exact N30_1Subparts.trace_part_subset hu.1 hv.1 hv.2
  have hg0 : g (pt ((-y0 : ℝ) : ℂ)) = pt ((y0:ℂ)*Complex.I) := by
    show ((-Complex.I*((-y0 : ℝ) : ℂ) : ℂ) : Sph) = _
    push_cast
    rw [show -Complex.I * -(y0:ℂ) = (y0:ℂ)*Complex.I by ring]
    rfl
  by_cases hxy : (x:ℝ) = y0
  swap
  · have h1 := hsubtr htr
    rw [N62_6Fin.trace_map' hgc] at h1
    obtain ⟨z, hz, ez⟩ := h1
    obtain ⟨w, rfl⟩ := hfin z hz
    have : w = ((-y0 : ℝ) : ℂ) := by
      have h3 := OnePoint.coe_injective ez
      change -Complex.I*w = (y0:ℂ)*Complex.I at h3
      apply mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero)
      rw [h3]; push_cast; ring
    exact havoid y0 hy0 hxy (this ▸ hz)
  -- the line starts at the mark, so `A.part a b` begins there, before `t`
  obtain ⟨u, hu, v, hv, e⟩ := hsub
  rw [hEd] at e
  have hE0 : (E.map g).run 0 = pt ((y0:ℂ)*Complex.I) := by
    have h1 : (E.map g).start = g E.start := N62_6Fin.start_map' hgc
    change (E.map g).run 0 = g (E.run 0) at h1
    rw [h1, hstart, hxy, hg0]
  have hu0 : u = 0 := by
    have h1 := htr
    rw [← e, N15_1.trace_part _ hu.1 hv.1 hv.2] at h1
    obtain ⟨s, hs', es⟩ := h1
    have : s = 0 := hEs ⟨hu.1.trans hs'.1, hs'.2.trans hv.2⟩ unitInterval.zero_mem (es.trans hE0.symm)
    exact le_antisymm (this ▸ hs'.1) hu.1
  have hab0 : (A.part a b).run 0 = A.run a := by
    have := N47_3Fin.run_part_zero A a b
    exact this
  have hu0' : ((E.map g).part u v).run 0 = (E.map g).run u :=
    N47_3Fin.run_part_zero _ u v
  rw [e, hab0, hu0, hE0, ← et] at hu0'
  have := hA.1 ⟨ha.le, (hat.trans htb).le.trans hb1.le⟩ ht hu0'
  exact hat.ne this

/-- What is left of `StartHit`: line 1 moved the force mark. -/
def HitMoved (p : PairParameters) : Prop :=
  AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc →
    Φc ((J.force:ℂ)*Complex.I) ≠ (I.force:ℂ)*Complex.I →
    ∀ A, I.lineBefore p h true A → ∀ H, IsStoppedTail I J Φc A H →
      StartsOnEdge p J (restrictField J.window h) H

/-- **The null event.** A line 1 which leaves the force mark in place stays away from it. -/
theorem force_null (p : PairParameters) (hp : p.good) :
    AtGrown p fun I J _ Φ => ¬ OldForce I J Φ → ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc →
      Φc ((J.force:ℂ)*Complex.I) ≠ (I.force:ℂ)*Complex.I := by
  intro I good s hs K hKg
  have Q := force_avoid p hp I good.1 good.2.1
  have hae := ae_given hKg Q
  filter_upwards [hae] with J hJ
  intro hm hs' hlaw hsepJ
  filter_upwards [hJ] with h hQ
  intro A1 T hA1 hg Φ hΦ _ _ hold Φc hc hkeep
  have hT : (0:ℝ) < fullTurn := by unfold fullTurn; exact Real.two_pi_pos
  have hsepI : I.force - I.driver ∈ Ioo 0 fullTurn := good.2.1
  have hsJ : J.force - J.driver ∈ Ioo 0 fullTurn := hsepJ
  have hm0 : 0 < J.modulus := hs' ▸ hs.1
  have hclos : closure J.openStrip = Root79Tail.closedStrip J.modulus := by
    have : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
    rw [this, Complex.closure_preimage_re, closure_Ioo hm0.ne]
    rfl
  have hmem : ∀ y : ℝ, (y:ℂ)*Complex.I ∈ Root79Tail.closedStrip J.modulus := by
    intro y
    refine ⟨?_, ?_⟩ <;> simp [hm0.le]
  apply hold
  intro Φc' hc'
  have heq : EqOn Φc' Φc (Root79Tail.closedStrip J.modulus) := by
    refine EqOn.of_subset_closure (s := J.openStrip) (fun w hw => (hc'.eq hw).trans (hc.eq hw).symm)
      hc'.cont hc.cont ?_ hclos.ge
    rw [← hclos]
    exact subset_closure
  refine ⟨(heq (hmem _)).trans hkeep, ?_⟩
  by_contra hcon
  push Not at hcon
  have hre : ∀ y : ℝ, (Φc' (y*Complex.I)).re = (Φc (y*Complex.I)).re := fun y => by rw [heq (hmem y)]
  have hfreq : ∃ᶠ y : ℝ in 𝓝 J.force, (Φc (y*Complex.I)).re ≠ 0 := by
    rw [Metric.nhds_basis_ball.frequently_iff]
    intro ρ hρ
    obtain ⟨y, hy, hne⟩ := hcon ρ hρ
    exact ⟨y, by rwa [Metric.mem_ball, Real.dist_eq], hre y ▸ hne⟩
  -- the limit of `Φ` at an edge point is the value of `Φc`
  have lim : ∀ (y : ℝ) (z : ℂ), Tendsto Φ (𝓝[J.openStrip] (y*Complex.I)) (𝓝 z) → Φc (y*Complex.I) = z := by
    intro y z hz
    have hb : (𝓝[J.openStrip] ((y:ℂ)*Complex.I)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hclos ▸ hmem y)
    have h1 : Tendsto Φc (𝓝[J.openStrip] (y*Complex.I)) (𝓝 (Φc (y*Complex.I))) := by
      refine ((hc.cont _ (hmem y)).mono ?_).tendsto
      rw [← hclos]
      exact subset_closure
    exact tendsto_nhds_unique h1 (hz.congr' (eventually_nhdsWithin_of_forall fun w hw => (hc.eq hw).symm))
  set B := A1.part 0 T with hB
  have hT01 : T ∈ Ioo (0:ℝ) 1 := hg.1
  have hBsub : B.trace ⊆ A1.trace := N30_1Subparts.trace_part_subset le_rfl hT01.1.le hT01.2.le
  have hBstart : B.start = pt ((I.driver:ℂ)*Complex.I) := by
    have := N47_3Fin.run_part_zero A1 0 T
    change (A1.part 0 T).run 0 = _
    exact this.trans hA1.2.1
  have hclosed : IsClosed A1.trace := (N4_1.isCompact_trace A1).isClosed
  have htend : Tendsto (fun y : ℝ => pt (Φc (y*Complex.I))) (𝓝 J.force) (𝓝 (pt ((I.force:ℂ)*Complex.I))) := by
    have h1 : Continuous fun y : ℝ => Φc (y*Complex.I) :=
      hc.cont.comp_continuous (Complex.continuous_ofReal.mul continuous_const) hmem
    rw [← hkeep]
    exact (OnePoint.continuous_coe.comp h1).tendsto J.force
  have seg : ∀ (a b : ℝ) (z : ℂ), pt z ∈ ((linePiece a b).map (atInfinity fun z => z*Complex.I)).trace → z.re = 0 := by
    intro a b z hz
    have hc1 : Continuous (atInfinity fun z => z*Complex.I) :=
      (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero).onePointCongr.continuous
    rw [N30_2Trace.trace_map _ hc1, N7_4.linePiece_trace] at hz
    obtain ⟨_, ⟨t, -, rfl⟩, e⟩ := hz
    have := OnePoint.coe_injective e
    rw [← this]
    simp
  have segfin : ∀ a b : ℝ, ((linePiece a b).map (atInfinity fun z => z*Complex.I)).finish = pt ((b:ℂ)*Complex.I) := by
    intro a b
    have hc1 : Continuous (atInfinity fun z => z*Complex.I) :=
      (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero).onePointCongr.continuous
    rw [N62_6Fin.finish_map' hc1.continuousOn, N7_4.linePiece_finish]
    rfl
  have hdeck : Continuous (atInfinity (deck 1)) := by
    have : deck 1 = fun w => (Homeomorph.addRight ((fullTurn:ℂ)*(1:ℤ)*Complex.I)) w := rfl
    unfold atInfinity
    rw [this]
    exact (Homeomorph.addRight _).onePointCongr.continuous
  have concl : ∀ y0 : ℝ, y0 = I.force ∨ y0 = I.force - fullTurn → pt ((y0:ℂ)*Complex.I) ∈ A1.trace → False :=
    fun y0 hy0 hm1 => not_through p I good.2.1 h A1 hA1 hQ y0 hy0 hm1
  have split : (∃ᶠ y : ℝ in 𝓝 J.force, y < J.force ∧ (Φc (y*Complex.I)).re ≠ 0) ∨
      ∃ᶠ y : ℝ in 𝓝 J.force, J.force < y ∧ (Φc (y*Complex.I)).re ≠ 0 := by
    rw [← frequently_or_distrib]
    refine hfreq.mono fun y hy => ?_
    rcases lt_trichotomy y J.force with h1 | h1 | h1
    · exact Or.inl ⟨h1, hy⟩
    · exact absurd (by rw [h1, hkeep]; simp) hy
    · exact Or.inr ⟨h1, hy⟩
  rcases split with hL | hR
  · refine concl I.force (Or.inl rfl) (hclosed.mem_of_frequently_of_tendsto ?_ htend)
    refine (hL.and_eventually (Ioi_mem_nhds (show J.driver < J.force by linarith [hsJ.1]))).mono ?_
    rintro y ⟨⟨hy, hne⟩, hyd⟩
    obtain ⟨z, hz, hlim⟩ := hΦ.2.2.2.2.1 y ⟨le_of_lt hyd, hy.le⟩
    have ez := lim y z hlim
    change pt z ∈ (((linePiece I.force I.driver).map (atInfinity fun z => z*Complex.I)).join B).trace at hz
    rw [N42_1JoinGeometry.trace_join ((segfin _ _).trans hBstart.symm)] at hz
    rcases hz with hz | hz
    · exact absurd (ez ▸ seg _ _ z hz) hne
    · exact ez ▸ hBsub hz
  · have h2 : pt ((I.force:ℂ)*Complex.I) ∈ (atInfinity (deck 1)) '' A1.trace := by
      refine ((N4_1.isCompact_trace A1).image hdeck).isClosed.mem_of_frequently_of_tendsto ?_ htend
      refine (hR.and_eventually (Iio_mem_nhds (show J.force < J.driver + fullTurn by linarith [hsJ.2]))).mono ?_
      rintro y ⟨⟨hy, hne⟩, hyd⟩
      obtain ⟨z, hz, hlim⟩ := hΦ.2.2.2.2.2 y ⟨hy.le, le_of_lt hyd⟩
      have ez := lim y z hlim
      change pt z ∈ (((linePiece I.force (I.driver+fullTurn)).map (atInfinity fun z => z*Complex.I)).join
        (B.map (atInfinity (deck 1)))).trace at hz
      have hj : ((linePiece I.force (I.driver+fullTurn)).map (atInfinity fun z => z*Complex.I)).finish =
          (B.map (atInfinity (deck 1))).start := by
        rw [segfin, N62_6Fin.start_map' hdeck.continuousOn, hBstart]
        show _ = ((deck 1 ((I.driver:ℂ)*Complex.I) : ℂ) : Sph)
        unfold deck
        show (((((I.driver+fullTurn : ℝ)) : ℂ)*Complex.I : ℂ) : Sph) = _
        push_cast
        rw [add_mul, mul_one]
      rw [N42_1JoinGeometry.trace_join hj, N30_2Trace.trace_map _ hdeck] at hz
      rcases hz with hz | hz
      · exact absurd (ez ▸ seg _ _ z hz) hne
      · exact ez ▸ image_mono hBsub hz
    obtain ⟨q, hq, eq⟩ := h2
    refine concl (I.force - fullTurn) (Or.inr rfl) ?_
    have : q = pt (((I.force - fullTurn : ℝ) : ℂ)*Complex.I) := by
      have hinj : Function.Injective (atInfinity (deck 1)) := by
        refine Option.map_injective fun a b e => ?_
        exact add_right_cancel e
      apply hinj
      rw [eq]
      show _ = ((deck 1 (((I.force - fullTurn : ℝ) : ℂ)*Complex.I) : ℂ) : Sph)
      unfold deck
      push_cast
      rw [mul_one]
      congr 2
      ring
    exact this ▸ hq

/-- **`StartHit`** from the case where line 1 moved the force mark. -/
theorem startHit_of_moved (p : PairParameters) (hp : p.good) (h1 : HitMoved p) : StartHit p := by
  intro I good s hs K hKg
  filter_upwards [force_null p hp I good s hs K hKg, h1 I good s hs K hKg] with J e1 e2
  intro hm hs' hlaw hsep
  filter_upwards [e1 hm hs' hlaw hsep, e2 hm hs' hlaw hsep] with h r1 r2
  intro A1 T hA1 hg Φ hΦ l0 l1 hold Φc hc A hA H hH _
  exact r2 A1 T hA1 hg Φ hΦ l0 l1 Φc hc (r1 A1 T hA1 hg Φ hΦ l0 l1 hold Φc hc) A hA H hH

/-- If line 1 left the force mark in place, the stopped tail is the whole line: the collision case moved the mark. -/
theorem phys_eq_of_kept (I J : AnnularCut) (hI : I.marked) (hJm : 0 < J.modulus) (p : PairParameters) (h : Fld I.window) (Φ Φc : ℂ → ℂ)
    (hc : IGBlueprint.Root79Tail.Closes I J Φ Φc) (A H : Curve) (hA : I.lineBefore p h true A)
    (hH : IsStoppedTail I J Φc A H) (hkeep : Φc ((J.force:ℂ)*Complex.I) = (I.force:ℂ)*Complex.I) :
    phys J H = phys I A := by
  obtain ⟨⟨T0, hT0, e⟩, -, hH0, -, hHtr⟩ := hH
  set g : Sph → Sph := fun q => pt (Φc (value q)) with hgd
  have hsub : H.trace ⊆ pt '' IGBlueprint.Root79Tail.closedStrip J.modulus := by
    intro q hq
    rcases hHtr hq with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact ⟨w, Ioo_subset_Icc_self hw, rfl⟩
    · refine ⟨w, ?_, rfl⟩
      exact ⟨by rw [show w.re = 0 from hw], by rw [show w.re = 0 from hw]; exact hJm.le⟩
  have hg : ContinuousOn g H.trace := by
    refine ContinuousOn.mono ?_ hsub
    rintro q ⟨z, hz, rfl⟩
    show Tendsto g (𝓝[pt '' IGBlueprint.Root79Tail.closedStrip J.modulus] (pt z)) (𝓝 (g (pt z)))
    rw [show 𝓝[pt '' IGBlueprint.Root79Tail.closedStrip J.modulus] (pt z) =
      map pt (𝓝[IGBlueprint.Root79Tail.closedStrip J.modulus] z) from OnePoint.nhdsWithin_coe_image _ _,
      tendsto_map'_iff]
    exact (OnePoint.continuous_coe.tendsto _).comp (hc.cont z hz)
  have e0 : A.run T0 = pt ((I.force:ℂ)*Complex.I) := by
    have h1 := congrArg Curve.start e
    rw [N47_3Fin.run_part_zero, N62_6Fin.start_map' hg, hH0] at h1
    refine h1.trans ?_
    show pt (Φc ((J.force:ℂ)*Complex.I)) = _
    rw [hkeep]
  have hT : T0 = 0 := hA.1 ⟨hT0.1, hT0.2.le⟩ unitInterval.zero_mem (e0.trans (show A.run 0 = _ from hA.2.1).symm)
  rw [hT, N1_1.part_zero_one] at e
  have hAsub : A.trace ⊆ pt '' IGBlueprint.Root79Tail.closedStrip I.modulus := by
    intro q hq
    rw [e, N62_6Fin.trace_map' hg] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    obtain ⟨w, hw, rfl⟩ := hsub hx
    exact ⟨Φc w, hc.maps w hw, rfl⟩
  have hf := IGBlueprint.Root79Tail.cont_logPoint I hI (Subset.rfl : IGBlueprint.Root79Tail.closedStrip I.modulus ⊆ _)
  have hf' : ContinuousOn (I.logPoint ∘ value) (g '' H.trace) := by
    refine hf.mono ?_
    rw [← N62_6Fin.trace_map' hg, ← e]
    exact hAsub
  unfold phys
  rw [e, N67_1Fin.map_map' hg hf']
  refine (N67_1Fin.map_congr' (F := (I.logPoint ∘ value) ∘ g) (hf'.comp hg (mapsTo_image _ _)) ?_).symm
  intro q hq
  obtain ⟨w, hw, rfl⟩ := hsub hq
  exact hc.comm w hw

/-- **`StartHitStopped`** from the case where line 1 moved the force mark. -/
theorem startHitStopped_of_moved (p : PairParameters) (h1 : HitMoved p) : StartHitStopped p := by
  intro I good s hs K hKg
  filter_upwards [h1 I good s hs K hKg] with J e
  intro hm hs' hlaw hsep
  filter_upwards [e hm hs' hlaw hsep] with h r
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc A hA H hH hne
  exact r A1 T hA1 hg Φ hΦ l0 l1 Φc hc
    (fun hkeep => hne (phys_eq_of_kept I J good.1 hm.2.2.2.1 p h Φ Φc hc A H hA hH hkeep)) A hA H hH

end IGBlueprint.StartFree

#print axioms IGBlueprint.StartFree.force_null
#print axioms IGBlueprint.StartFree.startHit_of_moved
#print axioms IGBlueprint.StartFree.startHitStopped_of_moved
