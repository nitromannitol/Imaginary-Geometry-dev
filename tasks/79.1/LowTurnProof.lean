import OneLowRoot
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N21_2PullRestrict

/-! # Node 79.1: `LowTurn` (one turn of the strip), proved (igx-s4)

The data of the left edge at `c - 2π` are those at `c`, shifted by `2π`, plus `r`. So the two words are equal, the
half-plane field at `c` is the translate, minus `r`, of the field at `c - 2π`, and the edge field of the strip satisfies
the same identity exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData

/-! ## One-sided limits of step data -/

theorem eventually_notMem_left (N : Finset ℝ) (y : ℝ) : ∀ᶠ t in 𝓝[<] y, t ∉ N := by
  have h1 : ∀ᶠ t in 𝓝 y, t ∉ ((N.erase y : Finset ℝ) : Set ℝ) :=
    (N.erase y).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ht ht' hN
  exact ht (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨ne_of_lt ht', hN⟩))

theorem eventually_notMem_right (N : Finset ℝ) (y : ℝ) : ∀ᶠ t in 𝓝[>] y, t ∉ N := by
  have h1 : ∀ᶠ t in 𝓝 y, t ∉ ((N.erase y : Finset ℝ) : Set ℝ) :=
    (N.erase y).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ht ht' hN
  exact ht (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨(ne_of_lt ht').symm, hN⟩))

/-- A step function is constant just left and just right of any point. -/
theorem side_const {f : ℝ → ℝ} {J : Finset ℝ} (hf : IsPiecewiseConstantBoundaryData f J) (y : ℝ) :
    (∃ v, ∀ᶠ t in 𝓝[<] y, f t = v) ∧ (∃ v, ∀ᶠ t in 𝓝[>] y, f t = v) := by
  have key : ∀ a b : ℝ, a < b → (∀ t ∈ Ioo a b, t ∉ J) → ∃ v, ∀ t ∈ Ioo a b, f t = v := by
    intro a b hab h
    have hloc : ∀ t ∈ Ioo a b, HasFDerivWithinAt f (0 : ℝ →L[ℝ] ℝ) (Ioo a b) t := fun t ht =>
      ((hasFDerivAt_const (f t) t).congr_of_eventuallyEq (hf t (h t ht))).hasFDerivWithinAt
    have hm : (a+b)/2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    refine ⟨f ((a+b)/2), fun t ht => ?_⟩
    exact (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hloc s hs).differentiableWithinAt)
      (fun s hs => (hloc s hs).fderivWithin (isOpen_Ioo.uniqueDiffWithinAt hs)) ht hm
  have far : ∀ l : Filter ℝ, l ≤ 𝓝 y → (∀ᶠ t in l, t ∉ J) → ∃ d > (0:ℝ), ∀ t, |t - y| < d → t ≠ y → t ∉ J := by
    intro _ _ _
    have h1 : ∀ᶠ t in 𝓝 y, t ∉ ((J.erase y : Finset ℝ) : Set ℝ) :=
      (J.erase y).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨d, hd, fun t ht hne hJ => hd' (by rwa [Real.dist_eq]) ?_⟩
    exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hJ⟩)
  obtain ⟨d, hd, hd'⟩ := far (𝓝[<] y) nhdsWithin_le_nhds (eventually_notMem_left J y)
  constructor
  · obtain ⟨v, hv⟩ := key (y-d) y (by linarith) fun t ht =>
      hd' t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]) (ne_of_lt ht.2)
    refine ⟨v, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (show y - d < y by linarith)] with t ht using hv t ht
  · obtain ⟨v, hv⟩ := key y (y+d) (by linarith) fun t ht =>
      hd' t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]) (ne_of_gt ht.1)
    refine ⟨v, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show y < y + d by linarith)] with t ht using hv t ht

theorem limUnder_const_near {l : Filter ℝ} [l.NeBot] {f : ℝ → ℝ} {v : ℝ} (h : ∀ᶠ t in l, f t = v) :
    limUnder l f = v :=
  (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm)).limUnder_eq

theorem sides_shift {f g : ℝ → ℝ} {J N : Finset ℝ} (hf : IsPiecewiseConstantBoundaryData f J) {d r : ℝ}
    (h : ∀ t ∉ N, g (t+d) = f t + r) (y : ℝ) :
    leftLim g (y+d) = leftLim f y + r ∧ rightLim g (y+d) = rightLim f y + r := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := side_const hf y
  have eL : ∀ᶠ t in 𝓝[<] y, g (t+d) = u + r := by
    filter_upwards [hu, eventually_notMem_left N y] with t h1 h2
    rw [h t h2, h1]
  have eR : ∀ᶠ t in 𝓝[>] y, g (t+d) = v + r := by
    filter_upwards [hv, eventually_notMem_right N y] with t h1 h2
    rw [h t h2, h1]
  have gL : ∀ᶠ s in 𝓝[<] (y+d), g s = u + r := by
    have e : map (fun t => t + d) (𝓝[<] y) = 𝓝[<] (y+d) := by
      have h := (Homeomorph.addRight d).isEmbedding.map_nhdsWithin_eq (Iio y) y
      simpa [image_add_const_Iio] using h
    rw [← e]
    exact eventually_map.2 eL
  have gR : ∀ᶠ s in 𝓝[>] (y+d), g s = v + r := by
    have e : map (fun t => t + d) (𝓝[>] y) = 𝓝[>] (y+d) := by
      have h := (Homeomorph.addRight d).isEmbedding.map_nhdsWithin_eq (Ioi y) y
      simpa [image_add_const_Ioi] using h
    rw [← e]
    exact eventually_map.2 eR
  refine ⟨?_, ?_⟩
  · show limUnder (𝓝[<] (y+d)) g = limUnder (𝓝[<] y) f + r
    rw [limUnder_const_near gL, limUnder_const_near hu]
  · show limUnder (𝓝[>] (y+d)) g = limUnder (𝓝[>] y) f + r
    rw [limUnder_const_near gR, limUnder_const_near hv]

theorem mem_jumpSet_iff_ne {f : ℝ → ℝ} {J : Finset ℝ} (hf : IsPiecewiseConstantBoundaryData f J) (y : ℝ) :
    y ∈ jumpSet f J ↔ leftLim f y ≠ rightLim f y := by
  unfold jumpSet
  rw [Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  by_contra hy
  have h1 := (hf y hy).filter_mono (nhdsWithin_le_nhds (s := Iio y))
  have h2 := (hf y hy).filter_mono (nhdsWithin_le_nhds (s := Ioi y))
  exact h (by
    show limUnder (𝓝[<] y) f = limUnder (𝓝[>] y) f
    rw [limUnder_const_near h1, limUnder_const_near h2])

theorem jumpSet_shift {f g : ℝ → ℝ} {J J' N : Finset ℝ} (hf : IsPiecewiseConstantBoundaryData f J)
    (hg : IsPiecewiseConstantBoundaryData g J') {d r : ℝ} (h : ∀ t ∉ N, g (t+d) = f t + r) :
    jumpSet g J' = (jumpSet f J).image (· + d) := by
  ext y
  have e := sides_shift hf h (y - d)
  rw [sub_add_cancel] at e
  rw [mem_jumpSet_iff_ne hg, Finset.mem_image]
  constructor
  · intro hne
    refine ⟨y - d, (mem_jumpSet_iff_ne hf _).2 fun hh => hne ?_, sub_add_cancel _ _⟩
    rw [e.1, e.2, hh]
  · rintro ⟨z, hz, rfl⟩ hh
    refine (mem_jumpSet_iff_ne hf z).1 hz ?_
    have e' := sides_shift hf h z
    rw [e'.1, e'.2] at hh
    linarith

/-! ## The words -/

theorem emb_shift {β : Type*} (S S' : Finset ℝ) (d : ℝ) (h : S' = S.image (· + d))
    (G : (n : ℕ) → (Fin n → ℝ) → β) :
    G S'.card (S'.orderEmbOfFin rfl) = G S.card (fun i => S.orderEmbOfFin rfl i + d) := by
  have hc : S'.card = S.card := by rw [h, Finset.card_image_of_injective _ (add_left_injective d)]
  have key : ∀ n (hn : S'.card = n), G n (S'.orderEmbOfFin hn) = G S'.card (S'.orderEmbOfFin rfl) := by
    intro n hn; subst hn; rfl
  rw [← key _ hc]
  congr 1
  refine (Finset.orderEmbOfFin_unique hc (f := fun i => S.orderEmbOfFin rfl i + d) (fun i => ?_) ?_).symm
  · rw [h]; exact Finset.mem_image_of_mem _ (S.orderEmbOfFin_mem rfl i)
  · intro a b hab
    have := (S.orderEmbOfFin rfl).strictMono hab
    show S.orderEmbOfFin rfl a + d < S.orderEmbOfFin rfl b + d
    linarith

theorem wordOf_shift (f g : ℝ → ℝ) (J : Finset ℝ) (k x d θ r : ℝ)
    (hL : ∀ y, leftLim g (y+d) = leftLim f y + r) (hR : ∀ y, rightLim g (y+d) = rightLim f y + r)
    (hθ : θ * QuantumZipper.chiC k = r) :
    IGBlueprint.Lib.N14_1.wordOf g (J.image (· + d)) k (x+d) 0 = IGBlueprint.Lib.N14_1.wordOf f J k x θ := by
  have h1 : (J.image (· + d)).filter (· < x+d) = (J.filter (· < x)).image (· + d) := by
    rw [Finset.filter_image]
    congr 1
    ext y
    simp
  have h2 : (J.image (· + d)).filter (x+d < ·) = (J.filter (x < ·)).image (· + d) := by
    rw [Finset.filter_image]
    congr 1
    ext y
    simp
  have hV : ∀ y, rightLim g (y+d) - leftLim g (y+d) = rightLim f y - leftLim f y := fun y => by
    rw [hL, hR]; ring
  have aL : (-(leftLim g (x+d) + 0 * QuantumZipper.chiC k) / sleLambda k - 1)
      = (-(leftLim f x + θ * QuantumZipper.chiC k) / sleLambda k - 1) := by
    rw [hL, hθ]; ring
  have aR : ((rightLim g (x+d) + 0 * QuantumZipper.chiC k) / sleLambda k - 1)
      = ((rightLim f x + θ * QuantumZipper.chiC k) / sleLambda k - 1) := by
    rw [hR, hθ]; ring
  unfold IGBlueprint.Lib.N14_1.wordOf
  congr 1
  · refine (emb_shift _ _ d h1 (fun n e => List.ofFn fun i : Fin (n+1) =>
      ((Fin.cons (0 : ℝ) fun j : Fin n => e (Fin.rev j) - (x+d) : Fin _ → ℝ) i,
       (Fin.cons (-(leftLim g (x+d) + 0 * QuantumZipper.chiC k) / sleLambda k - 1)
          fun j : Fin n => (rightLim g (e (Fin.rev j)) - leftLim g (e (Fin.rev j))) / sleLambda k
          : Fin _ → ℝ) i))).trans ?_
    simp only [add_sub_add_right_eq_sub, hV, aL]
  · refine (emb_shift _ _ d h2 (fun n e => List.ofFn fun i : Fin (n+1) =>
      ((Fin.cons (0 : ℝ) fun j : Fin n => e j - (x+d) : Fin _ → ℝ) i,
       (Fin.cons ((rightLim g (x+d) + 0 * QuantumZipper.chiC k) / sleLambda k - 1)
          fun j : Fin n => (rightLim g (e j) - leftLim g (e j)) / sleLambda k : Fin _ → ℝ) i))).trans ?_
    simp only [add_sub_add_right_eq_sub, hV, aR]

/-! ## The data of the edge one turn down -/

theorem leftHeight_sub_turn (p : PairParameters) (I : AnnularCut) (y : ℝ) :
    I.leftHeight p (y - fullTurn) = I.leftHeight p y + p.r := by
  have h2 : (fullTurn : ℝ) ≠ 0 := by
    have : (0:ℝ) < fullTurn := by show (0 : ℝ) < 2*Real.pi; positivity
    exact this.ne'
  have hfl : ⌊(y - fullTurn - I.driver)/fullTurn⌋ = ⌊(y - I.driver)/fullTurn⌋ - 1 := by
    rw [show (y - fullTurn - I.driver)/fullTurn = (y - I.driver)/fullTurn - 1 by field_simp; ring]
    exact Int.floor_sub_one _
  unfold AnnularCut.leftHeight
  simp only [hfl]
  have ht : y - fullTurn - fullTurn * ((⌊(y - I.driver)/fullTurn⌋ - 1 : ℤ) : ℝ)
      = y - fullTurn * ((⌊(y - I.driver)/fullTurn⌋ : ℤ) : ℝ) := by push_cast; ring
  rw [ht]
  push_cast
  ring

theorem data_shift (p : PairParameters) (I : AnnularCut) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset ℝ, ∀ t ∉ N, (I.edgeSteps p (c - fullTurn) ε).value (t + fullTurn)
      = (I.edgeSteps p c ε).value t + p.r := by
  refine ⟨(I.edgeSteps p c ε).changes ∪ (I.edgeSteps p (c - fullTurn) ε).changes.image (· - fullTurn),
    fun t ht => ?_⟩
  rw [Finset.mem_union, not_or] at ht
  have h1 : t + fullTurn ∉ (I.edgeSteps p (c - fullTurn) ε).changes := fun h =>
    ht.2 (Finset.mem_image.2 ⟨_, h, by ring⟩)
  rw [(edgeSteps_spec p I (c - fullTurn) hε).2 _ h1, (edgeSteps_spec p I c hε).2 _ ht.1]
  have e : max (c - fullTurn - 2*ε) (min (c - fullTurn + 2*ε) (-(t + fullTurn)))
      = max (c - 2*ε) (min (c + 2*ε) (-t)) - fullTurn := by
    rw [show c - fullTurn - 2*ε = (c - 2*ε) - fullTurn by ring,
      show c - fullTurn + 2*ε = (c + 2*ε) - fullTurn by ring,
      show -(t + fullTurn) = -t - fullTurn by ring, min_sub_sub_right, max_sub_sub_right]
  rw [e, leftHeight_sub_turn]
  ring

theorem word_turn (p : PairParameters) (hp : p.good) (I : AnnularCut) (c : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (I.edgeSteps p (c - fullTurn) ε).word p.q (-x + fullTurn) 0
      = (I.edgeSteps p c ε).word p.q (-x) (lowAngle p) := by
  obtain ⟨N, hN⟩ := data_shift p I c hε
  have hb := (edgeSteps_spec p I c hε).1
  have hb' := (edgeSteps_spec p I (c - fullTurn) hε).1
  set b := I.edgeSteps p c ε
  set b' := I.edgeSteps p (c - fullTurn) ε
  have hs := sides_shift hb hN
  have hJ := jumpSet_shift hb hb' hN
  have h1 := IGBlueprint.Lib.N14_1.word_eq_wordOf b'.value b'.changes p.q (-x + fullTurn) 0
  have h2 := IGBlueprint.Lib.N14_1.word_eq_wordOf b.value b.changes p.q (-x) (lowAngle p)
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [hJ]
  exact wordOf_shift b.value b'.value _ p.q (-x) fullTurn (lowAngle p) p.r (fun y => (hs y).1)
    (fun y => (hs y).2) (lowAngle_chi p hp)

/-! ## The half-plane field one turn down -/

theorem hWin_points : points hWin = QuantumZipper.H := rfl

theorem law_turn (p : PairParameters) (I : AnnularCut) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    HasLawOn (I.edgeSteps p (c - fullTurn) ε).law
      (pullAdd hWin (fun z => z + (fullTurn : ℂ)) (fun _ => -p.r)) (I.edgeSteps p c ε).law := by
  obtain ⟨N, hN⟩ := data_shift p I c hε
  have hb := (edgeSteps_spec p I c hε).1
  have hb' := (edgeSteps_spec p I (c - fullTurn) hε).1
  set b := I.edgeSteps p c ε
  set b' := I.edgeSteps p (c - fullTurn) ε
  have hm := IGBlueprint.Lib.N25_6Fin.mean_spec hb
  have hm' := IGBlueprint.Lib.N25_6Fin.mean_spec hb'
  have mem : ∀ z ∈ QuantumZipper.H, z + (fullTurn : ℂ) ∈ QuantumZipper.H := fun z hz => by
    show 0 < (z + (fullTurn : ℂ)).im
    simpa using (show (0:ℝ) < z.im from hz)
  have mem' : ∀ z ∈ QuantumZipper.H, z - (fullTurn : ℂ) ∈ QuantumZipper.H := fun z hz => by
    show 0 < (z - (fullTurn : ℂ)).im
    simpa using (show (0:ℝ) < z.im from hz)
  have hd : ∀ z : ℂ, DifferentiableAt ℂ (fun z => z + (fullTurn : ℂ)) z := fun z =>
    differentiableAt_id.add (differentiableAt_const _)
  have hcm : ContinuousOn b'.mean (points hWin) := by
    rw [hWin_points]
    exact fun z hz => (hm'.1 z hz).1.continuousAt.continuousWithinAt
  have hlaw := IGBlueprint.Lib.N7_3Base.hasLawOn_pullAdd_H (f := fun z => z + (fullTurn : ℂ))
    (fInv := fun z => z - (fullTurn : ℂ)) (m := b'.mean) (g := fun _ => -p.r)
    ⟨fun z _ => (hd z).differentiableWithinAt, mem, fun _ _ _ _ h => add_right_cancel h,
      fun z hz => ⟨_, mem' z hz, sub_add_cancel z _⟩⟩
    (fun z _ => by
      have : deriv (fun z => z + (fullTurn : ℂ)) z = 1 := ((hasDerivAt_id z).add_const _).deriv
      rw [this]; exact one_ne_zero)
    mem' (fun z _ => add_sub_cancel_right z _) (fun z _ => sub_add_cancel z _)
    (fun z _ => hd z) (fun z _ => differentiableAt_id.sub (differentiableAt_const _)) hcm continuousOn_const
  -- the two means agree
  set S : Set ℝ := (N : Set ℝ) ∪ (b.changes : Set ℝ) ∪ ((fun t => t + fullTurn) ⁻¹' (b'.changes : Set ℝ))
    with hS
  have hSf : S.Finite := (N.finite_toSet.union b.changes.finite_toSet).union
    (b'.changes.finite_toSet.preimage (add_left_injective _).injOn)
  have h1 : IsBoundedHarmonicExtension b.value S b.mean :=
    ⟨hm.1, hm.2.1, fun t ht => hm.2.2 t fun h => ht (Or.inl (Or.inr h))⟩
  have h2 : IsBoundedHarmonicExtension b.value S (fun z => b'.mean (z + (fullTurn : ℂ)) + -p.r) := by
    obtain ⟨hh, ⟨C, hC⟩, hlim⟩ := hm'
    refine ⟨fun z hz => ?_, ⟨C + |p.r|, fun z hz => ?_⟩, fun t ht => ?_⟩
    · have := LQGMetric.harmonicOnNhd_comp_holo QuantumZipper.isOpen_H QuantumZipper.isOpen_H hh
        (fun z _ => (hd z).differentiableWithinAt) mem
      exact (this z hz).add (InnerProductSpace.harmonicAt_const _)
    · exact (abs_add_le _ _).trans (add_le_add (hC _ (mem z hz)) (abs_neg _).le)
    · simp only [hS, mem_union, not_or, Finset.mem_coe, mem_preimage] at ht
      have htend : Tendsto (fun z => z + (fullTurn : ℂ)) (𝓝[QuantumZipper.H] (t : ℂ))
          (𝓝[QuantumZipper.H] ((t + fullTurn : ℝ) : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun _ hz => mem _ hz⟩
        rw [Complex.ofReal_add]
        exact ((continuous_id.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
      have h := ((hlim (t + fullTurn) ht.2).comp htend).add_const (-p.r)
      rw [hN t ht.1.1, add_neg_cancel_right] at h
      exact h
  have heq := InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension hSf h2 h1
  have e : gffLaw hWin (fun z => b'.mean (z + (fullTurn : ℂ)) + -p.r) = b.law := by
    refine IGBlueprint.Lib.N79_2.gffLaw_congr fun z hz => ?_
    rw [hWin_points] at hz
    exact (heq hz).symm
  exact ⟨hlaw.1, hlaw.2.trans e⟩

/-! ## The first exit under an injective coordinate map -/

theorem run_mem_trace' (c : Curve) (t : ℝ) : c.run t ∈ c.trace := by
  by_cases h : t ∈ unitInterval
  · exact ⟨t, h, rfl⟩
  by_cases h0 : t < 0
  · refine ⟨0, unitInterval.zero_mem, ?_⟩
    unfold Curve.run
    rw [dif_pos unitInterval.zero_mem, dif_neg h, if_pos h0]
    rfl
  · refine ⟨1, unitInterval.one_mem, ?_⟩
    unfold Curve.run
    rw [dif_pos unitInterval.one_mem, dif_neg h, if_neg h0]
    rfl

theorem run_ofFun_const (z : Sph) (t : ℝ) : (Curve.ofFun fun _ => z).run t = z := by
  have h := run_mem_trace' (Curve.ofFun fun _ => z) t
  rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun continuousOn_const] at h
  obtain ⟨_, -, e⟩ := h
  exact e.symm

theorem through_map_any {g : Sph → Sph} (hg : Continuous g) (hi : Function.Injective g) (c : Curve)
    (E : Set Sph) : (c.map g).through (g '' E) = (c.through E).map g := by
  by_cases hs : c.trace.Subsingleton
  · have hr : ∀ t, c.run t = c.run 0 := fun t => hs (run_mem_trace' c t) (run_mem_trace' c 0)
    have hmap : c.map g = Curve.ofFun fun _ => g (c.run 0) :=
      congrArg Curve.ofFun (funext fun t => congrArg g (hr t))
    have hth : ∀ (d : Curve) (z : Sph), (∀ t, d.run t = z) → ∀ A, d.through A = Curve.ofFun fun _ => z :=
      fun d z h A => by
        show (Curve.ofFun fun s => d.run (0 + (d.firstTime A - 0)*s)) = _
        exact congrArg Curve.ofFun (funext fun s => h _)
    rw [hth (c.map g) (g (c.run 0)) (fun t => by rw [hmap]; exact run_ofFun_const _ _)]
    refine (congrArg Curve.ofFun (funext fun t => ?_)).symm
    show g ((c.through E).run t) = g (c.run 0)
    rw [hth c (c.run 0) hr E, run_ofFun_const]
  obtain ⟨φ, hmono, hcont, hsurj, -, h1, hrun, hpart⟩ := IGBlueprint.Lib.N6_4.exists_map_clock (c := c) (F := g)
    isCompact_univ (subset_univ _) hg.continuousOn hi.injOn hs
  set S : Set ℝ := {t ∈ unitInterval | c.run t ∈ E} with hS
  set τ := c.firstTime E with hτd
  have hτ : τ = sInf (insert 1 S) := rfl
  have hbdd : BddBelow (insert (1:ℝ) S) :=
    ⟨0, by rintro y (rfl | hy); exacts [zero_le_one, hy.1.1]⟩
  have hτI : τ ∈ unitInterval :=
    ⟨le_csInf ⟨1, mem_insert _ _⟩ (by rintro y (rfl | hy); exacts [zero_le_one, hy.1.1]),
      csInf_le hbdd (mem_insert _ _)⟩
  set ψ : ℝ → ℝ := fun t => (φ (projIcc (0:ℝ) 1 zero_le_one t) : ℝ) with hψ
  have hψm : Monotone ψ := fun a b hab => hmono.monotone (monotone_projIcc _ hab)
  have hψc : Continuous ψ := continuous_subtype_val.comp (hcont.comp continuous_projIcc)
  have hψv : ∀ (u : ℝ) (hu : u ∈ unitInterval), ψ u = φ ⟨u, hu⟩ := fun u hu => by
    show (φ (projIcc (0:ℝ) 1 zero_le_one u) : ℝ) = φ ⟨u, hu⟩
    rw [projIcc_of_mem _ hu]
  have hψ1 : ψ 1 = 1 := by
    rw [hψv 1 unitInterval.one_mem]
    exact congrArg Subtype.val h1
  have himg : ψ '' S = {t ∈ unitInterval | (c.map g).run t ∈ g '' E} := by
    ext t
    constructor
    · rintro ⟨u, ⟨hu, huE⟩, rfl⟩
      rw [hψv u hu]
      refine ⟨(φ ⟨u, hu⟩).2, ?_⟩
      rw [hrun ⟨u, hu⟩]
      exact mem_image_of_mem g huE
    · rintro ⟨ht, htE⟩
      obtain ⟨u, hu⟩ := hsurj ⟨t, ht⟩
      have e : (c.map g).run t = g (c.run u) := by
        rw [← hrun u, hu]
      rw [e] at htE
      refine ⟨u, ⟨u.2, hi.mem_set_image.1 htE⟩, ?_⟩
      rw [hψv u u.2]
      exact congrArg Subtype.val hu
  have hfirst : (c.map g).firstTime (g '' E) = φ ⟨τ, hτI⟩ := by
    have h := hψm.map_csInf_of_continuousAt (hψc.continuousAt (x := sInf (insert 1 S))) ⟨1, mem_insert _ _⟩ hbdd
    rw [image_insert_eq, hψ1, himg, ← hτ, hψv τ hτI] at h
    exact h.symm
  show (c.map g).part 0 ((c.map g).firstTime (g '' E)) = (c.part 0 τ).map g
  rw [hfirst]
  exact (hpart ⟨τ, hτI⟩).symm

/-! ## The edge field one turn down -/

theorem low_points (c ε : ℝ) : points (AnnularCut.halfDisc c ε) = {ζ : ℂ | 0 < ζ.im ∧ ‖ζ+c‖ < ε} :=
  ((isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt (continuous_norm.comp (continuous_id.add continuous_const)) continuous_const)).interior_eq

theorem low_le (c ε : ℝ) : AnnularCut.halfDisc c ε ≤ hWin := fun z hz => by
  have h : z ∈ points (AnnularCut.halfDisc c ε) := hz
  rw [low_points] at h
  exact h.1

theorem low_turn (c ε : ℝ) : MapsTo (fun z => z + (fullTurn : ℂ)) (points (AnnularCut.halfDisc c ε))
    (points (AnnularCut.halfDisc (c - fullTurn) ε)) := fun z hz => by
  rw [low_points] at hz ⊢
  refine ⟨by simpa using hz.1, ?_⟩
  rw [show z + (fullTurn : ℂ) + ((c - fullTurn : ℝ) : ℂ) = z + (c : ℂ) by push_cast; ring]
  exact hz.2

theorem diff_turn (s : Set ℂ) : DifferentiableOn ℂ (fun z => z + (fullTurn : ℂ)) s :=
  (differentiable_id.add (differentiable_const _)).differentiableOn

theorem inj_turn (s : Set ℂ) : InjOn (fun z => z + (fullTurn : ℂ)) s := fun _ _ _ _ h => add_right_cancel h

/-- Restriction after the turn is the turn after restriction. -/
theorem restrict_turn (c ε a : ℝ) (h : HField) :
    restrictField (AnnularCut.halfDisc c ε) (pullAdd hWin (fun z => z + (fullTurn : ℂ)) (fun _ => a) h)
      = pullAdd (AnnularCut.halfDisc c ε) (fun z => z + (fullTurn : ℂ)) (fun _ => a)
          (restrictField (AnnularCut.halfDisc (c - fullTurn) ε) h) := by
  have mH : MapsTo (fun z => z + (fullTurn : ℂ)) (points hWin) (points hWin) := fun z hz => by
    rw [hWin_points] at hz ⊢
    show 0 < (z + (fullTurn : ℂ)).im
    simpa using (show (0:ℝ) < z.im from hz)
  rw [← IGBlueprint.Lib.N21_2.pullAdd_id_restrict (low_le c ε),
    ← IGBlueprint.Lib.N21_2.pullAdd_id_restrict (low_le (c - fullTurn) ε)]
  rw [IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := AnnularCut.halfDisc c ε)
      (diff_turn _) (inj_turn _) mH continuousOn_const differentiableOn_id (injOn_id _) (low_le c ε)
      continuousOn_const,
    IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (U := hWin) (V := halfDisc (c - fullTurn) ε) (W := AnnularCut.halfDisc c ε)
      differentiableOn_id (injOn_id _) (low_le _ ε) continuousOn_const (diff_turn _) (inj_turn _)
      (low_turn c ε) continuousOn_const]
  refine IGBlueprint.Lib.N4_6FieldRead.pullAdd_congr_on h (fun z _ => rfl) (fun z _ => ?_)
  show a + 0 = 0 + a
  ring

/-- The edge field at `c` is the edge field one turn down, turned, minus `r`. -/
theorem edgeField_turn (p : PairParameters) (I : AnnularCut) (hm : I.marked) (c : ℝ) {ε : ℝ} (hε : 0 < ε)
    (h2 : 2*ε < min Real.pi I.modulus) (h : Fld I.window) :
    pullAdd (AnnularCut.halfDisc c ε) (fun z => z + (fullTurn : ℂ)) (fun _ => -p.r) (I.edgeField p h (c - fullTurn) ε)
      = I.edgeField p h c ε := by
  have hI := edgeFacts_marked p I hm
  have hcl := IGBlueprint.QLines.cut_lift hm
  have hshift : ∀ w ∈ I.openStrip, I.diskLift (deck 1 w) = deck 1 (I.diskLift w) := by
    intro w hw
    have h := hcl.2.1 w hw
    simpa [deck, fullTurn] using h
  have hturn : ∀ w ∈ I.openStrip, I.diskTurn (deck 1 w) = I.diskTurn w := by
    intro w hw
    have h := hcl.2.2.2.2.2.2 w hw
    simpa [deck, fullTurn] using h
  have hchart := edge_chart p I hI (m := c - fullTurn) (ρ := ε) (by linarith)
  obtain ⟨-, hfd, hfi, hfU, hha⟩ := hchart
  rw [← halfDisc_eq] at hfd hfi hfU hha
  have hβ : ContinuousOn (fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)
      +Real.pi*chi p.q/2) (points (AnnularCut.halfDisc (c - fullTurn) ε)) := by
    have h1 : ContinuousOn (fun ζ => -(-γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)
        +Real.pi*chi p.q/2)) (points (AnnularCut.halfDisc (c - fullTurn) ε)) :=
      fun z hz => (hha z hz).1.continuousAt.continuousWithinAt
    exact h1.neg.congr fun z _ => (neg_neg _).symm
  unfold AnnularCut.edgeField
  rw [IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (U := I.window) (V := halfDisc (c - fullTurn) ε)
    (W := AnnularCut.halfDisc c ε) hfd hfi hfU hβ (diff_turn _) (inj_turn _) (low_turn c ε) continuousOn_const]
  refine IGBlueprint.Lib.N4_6FieldRead.pullAdd_congr_on h (fun z _ => ?_) (fun z hz => ?_)
  · have e : -Complex.I * (z + (fullTurn : ℂ)) = -Complex.I * z - (fullTurn : ℂ) * Complex.I := by ring
    have ex : Complex.exp (-Complex.I * z - (fullTurn : ℂ) * Complex.I - (I.modulus : ℂ))
        = Complex.exp (-Complex.I * z - (I.modulus : ℂ)) := by
      have h2pi : (fullTurn : ℂ) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I := by
        show ((2*Real.pi : ℝ) : ℂ) * Complex.I = _
        push_cast; ring
      rw [h2pi, sub_right_comm, Complex.exp_periodic.sub_eq]
    show localCoord (I.logPoint ∘ value) (-Complex.I * (z + (fullTurn : ℂ)))
      = localCoord (I.logPoint ∘ value) (-Complex.I * z)
    rw [e]
    show value (I.map (pt (Complex.exp (-Complex.I * z - (fullTurn : ℂ) * Complex.I - (I.modulus : ℂ)))))
      = value (I.map (pt (Complex.exp (-Complex.I * z - (I.modulus : ℂ)))))
    rw [ex]
  · have hw : -Complex.I * (z + (fullTurn : ℂ)) ∈ I.openStrip := by
      rw [low_points] at hz
      have hre : (-Complex.I * (z + (fullTurn : ℂ))).re = z.im := by simp
      have h1 : z.im ≤ ‖z + (c : ℂ)‖ := by
        have := Complex.abs_im_le_norm (z + (c : ℂ))
        rw [show (z + (c : ℂ)).im = z.im by simp] at this
        exact (le_abs_self _).trans this
      show (-Complex.I * (z + (fullTurn : ℂ))).re ∈ Ioo 0 I.modulus
      rw [hre]
      refine ⟨hz.1, ?_⟩
      have := min_le_right Real.pi I.modulus
      linarith [hz.2]
    set w := -Complex.I * (z + (fullTurn : ℂ)) with hwd
    have hd : deck 1 w = -Complex.I * z := by
      rw [hwd]; unfold deck; push_cast; ring
    have e1 := hshift w hw
    have e2 := hturn w hw
    rw [hd] at e1 e2
    have him : (I.diskLift (-Complex.I * z)).im = (I.diskLift w).im + fullTurn := by
      rw [e1]; simp [deck]
    have hγ : γ p * fullTurn = p.r := by
      have h0 : (fullTurn : ℝ) ≠ 0 := by
        have : (0:ℝ) < fullTurn := by show (0 : ℝ) < 2*Real.pi; positivity
        exact this.ne'
      unfold γ
      field_simp
    show (-γ p*(I.diskLift w).im-chi p.q*I.diskTurn w+Real.pi*chi p.q/2) + -p.r
      = -γ p*(I.diskLift (-Complex.I*z)).im-chi p.q*I.diskTurn (-Complex.I*z)+Real.pi*chi p.q/2
    rw [him, e2]
    linear_combination hγ

/-! ## One turn -/

theorem lowTurn (p : PairParameters) (hp : p.good) : LowTurn p := by
  intro I hG c ε x hε h2 hx hleg
  have e0 : (0:ℝ) < ε := by exact_mod_cast hε
  have hI := edgeFacts_marked p I hG.1
  have hy : -((x:ℝ) - fullTurn) = -(x:ℝ) + fullTurn := by ring
  have hword : (I.edgeSteps p ((c:ℝ) - fullTurn) ε).word p.q (-((x:ℝ) - fullTurn)) 0
      = (I.edgeSteps p c ε).word p.q (-(x:ℝ)) (lowAngle p) := by
    rw [hy]; exact word_turn p hp I c e0 x
  have hleg' : ((I.edgeSteps p c ε).word p.q (-(x:ℝ)) (lowAngle p)).legal := hleg
  refine ⟨by rw [hword]; exact hleg', ?_⟩
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hb := (edgeSteps_spec p I c e0).1
  have hb' := edgeSteps_spec p I ((c:ℝ) - fullTurn) e0
  have hready := IGBlueprint.Lib.N5_2.ready_of_legal hleg'
  have hxc : |-(x:ℝ) + c| < ε := by rwa [show -(x:ℝ) + c = -((x:ℝ) - c) by ring, abs_neg]
  have hxm : |-((x:ℝ) - fullTurn) + ((c:ℝ) - fullTurn)| < ε := by
    rwa [show -((x:ℝ) - fullTurn) + ((c:ℝ) - fullTurn) = -((x:ℝ) - c) by ring, abs_neg]
  have exF : ∃ F, EdgeVersionAt p I (lowAngle p) c ε x F :=
    IGBlueprint.Lib.HalfDiscLine.exists_stopped_line_reader hk hb (-(x:ℝ)) (lowAngle p) c ε hready hxc
  have exG : ∃ G, EdgeVersionAt p I 0 ((c:ℝ) - fullTurn) ε ((x:ℝ) - fullTurn) G :=
    IGBlueprint.Lib.HalfDiscLine.exists_stopped_line_reader hk hb'.1 (-((x:ℝ) - fullTurn)) 0
      ((c:ℝ) - fullTurn) ε (hword ▸ hready) hxm
  have hF := Classical.epsilon_spec exF
  have hGs := Classical.epsilon_spec exG
  set F := Classical.epsilon (EdgeVersionAt p I (lowAngle p) c ε x) with hFd
  set G := Classical.epsilon (EdgeVersionAt p I 0 ((c:ℝ) - fullTurn) ε ((x:ℝ) - fullTurn)) with hGd
  set T : Sph → Sph := translate (-(fullTurn : ℂ)) with hT
  have hTc : Continuous T := IGBlueprint.Lib.N30_2Trace.continuous_translate _
  have hTT : ∀ (a b : ℂ) (z : Sph), translate a (translate b z) = translate (b + a) z := by
    intro a b z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (z + b + a) = pt (z + (b + a)); rw [add_assoc]
  have hT0 : ∀ z : Sph, translate 0 z = z := by
    intro z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (z + 0) = pt z; rw [add_zero]
  have hTi : Function.Injective T := fun a b h => by
    have := congrArg (translate (fullTurn : ℂ)) h
    rwa [hT, hTT, hTT, neg_add_cancel, hT0, hT0] at this
  -- the half plane
  have hQ : ∀ᵐ h' ∂(I.edgeSteps p ((c:ℝ) - fullTurn) ε).law,
      F (pullAdd (AnnularCut.halfDisc c ε) (fun z => z + (fullTurn : ℂ)) (fun _ => -p.r)
          (restrictField (AnnularCut.halfDisc ((c:ℝ) - fullTurn) ε) h'))
        = (G (restrictField (AnnularCut.halfDisc ((c:ℝ) - fullTurn) ε) h')).map T ∧
      ∀ t, (G (restrictField (AnnularCut.halfDisc ((c:ℝ) - fullTurn) ε) h')).run t ≠ pole := by
    have hlaw := law_turn p I c e0
    have hF' := hF.2
    rw [← hlaw.2] at hF'
    filter_upwards [ae_of_ae_map hlaw.1 hF', hGs.2,
      IGBlueprint.Lib.N79Edges.start_lines hk.1 hb'.1 (-((x:ℝ) - fullTurn)) 0] with h' h1 h2' h3
    have hrun : ∀ t ∈ unitInterval, (G (restrictField (AnnularCut.halfDisc ((c:ℝ) - fullTurn) ε) h')).run t
        ∈ pt '' Metric.closedBall (-(((c:ℝ) - fullTurn : ℝ) : ℂ)) ε := by
      rw [h2']
      exact IGBlueprint.Lib.N79_1Edge.through_mem hxm (h3 _ _ _ _ hxm hxm).1
    refine ⟨?_, fun t hh => ?_⟩
    swap
    · obtain ⟨s, hs, e⟩ := run_mem_trace' (G (restrictField (AnnularCut.halfDisc ((c:ℝ) - fullTurn) ε) h')) t
      obtain ⟨z, -, hz⟩ := hrun s hs
      rw [e, hh] at hz
      exact OnePoint.coe_ne_infty z hz
    rw [← restrict_turn, h1, h2']
    set h'' := pullAdd hWin (fun z => z + (fullTurn : ℂ)) (fun _ => -p.r) h' with hh''
    -- the unstopped lines
    have mH : ∀ a : ℝ, MapsTo (fun z => z + (a : ℂ)) (points hWin) (points hWin) := fun a z hz => by
      rw [hWin_points] at hz ⊢
      show 0 < (z + (a : ℂ)).im
      simpa using (show (0:ℝ) < z.im from hz)
    have dg : DifferentiableOn ℂ (fun z => z + ((-(x:ℝ) : ℝ) : ℂ)) (points hWin) := fun z _ =>
      (differentiableAt_id.add (differentiableAt_const _)).differentiableWithinAt
    have hfield : pullAdd hWin (fun z => z + ((-(x:ℝ) : ℝ) : ℂ)) (fun _ => lowAngle p * chi p.q) h''
        = pullAdd hWin (fun z => z + ((-((x:ℝ) - fullTurn) : ℝ) : ℂ)) (fun _ => 0 * chi p.q) h' := by
      rw [hh'', IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin)
        (diff_turn _) (inj_turn _) (by exact_mod_cast mH fullTurn) continuousOn_const
        (g := fun z => z + ((-(x:ℝ) : ℝ) : ℂ)) dg
        (fun _ _ _ _ h => add_right_cancel h) (mH _) continuousOn_const]
      refine IGBlueprint.Lib.N4_6FieldRead.pullAdd_congr_on h' (fun z _ => ?_) (fun z _ => ?_)
      · show z + ((-(x:ℝ) : ℝ) : ℂ) + (fullTurn : ℂ) = z + ((-((x:ℝ) - fullTurn) : ℝ) : ℂ)
        push_cast; ring
      · show -p.r + lowAngle p * chi p.q = 0 * chi p.q
        rw [lowAngle_chi p hp]; ring
    have hline : (I.edgeSteps p c ε).line p.q (-(x:ℝ)) (lowAngle p) h''
        = ((I.edgeSteps p ((c:ℝ) - fullTurn) ε).line p.q (-((x:ℝ) - fullTurn)) 0 h').map T := by
      unfold Steps.line
      simp only []
      rw [hfield, hword, hT, IGBlueprint.Lib.N61_1.map_comp_curve
        (IGBlueprint.Lib.N30_2Trace.continuous_translate _) (IGBlueprint.Lib.N30_2Trace.continuous_translate _)]
      congr 1
      funext z
      show _ = translate (-(fullTurn : ℂ)) (translate ((-((x:ℝ) - fullTurn) : ℝ) : ℂ) z)
      rw [hTT]
      congr 2
      push_cast; ring
    have himg : (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ+(c:ℝ)‖ < ε})ᶜ
        = T '' (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ+(((c:ℝ) - fullTurn : ℝ) : ℂ)‖ < ε})ᶜ := by
      have hbij : Function.Bijective T := ⟨hTi, fun z => ⟨translate (fullTurn : ℂ) z, by
        rw [hT, hTT, add_neg_cancel, hT0]⟩⟩
      rw [image_compl_eq hbij]
      congr 1
      rw [image_image]
      ext z
      constructor
      · rintro ⟨ζ, hζ, rfl⟩
        refine ⟨ζ + (fullTurn : ℂ), ⟨by simpa using hζ.1, ?_⟩, ?_⟩
        · rw [show ζ + (fullTurn : ℂ) + (((c:ℝ) - fullTurn : ℝ) : ℂ) = ζ + ((c:ℝ):ℂ) by push_cast; ring]
          exact hζ.2
        · show pt (ζ + (fullTurn : ℂ) + -(fullTurn : ℂ)) = pt ζ
          rw [add_neg_cancel_right]
      · rintro ⟨ζ, hζ, rfl⟩
        refine ⟨ζ + -(fullTurn : ℂ), ⟨by simpa using hζ.1, ?_⟩, rfl⟩
        rw [show ζ + -(fullTurn : ℂ) + ((c:ℝ):ℂ) = ζ + (((c:ℝ) - fullTurn : ℝ) : ℂ) by push_cast; ring]
        exact hζ.2
    rw [hline, himg]
    exact through_map_any hTc hTi _ _
  -- the edge field
  have hae := edge_ae p I hI (m := (c:ℝ) - fullTurn) (R := ε) (ρ := 2*(ε:ℝ)) e0 (by linarith) h2.le _ hb'.1
    (G := ((I.edgeSteps p ((c:ℝ) - fullTurn) ε).changes : Set ℝ)) (Finset.finite_toSet _) (fun t ht htG => by
      have h3 := abs_lt.1 ht
      rw [hb'.2 t htG, min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2])])
    (Q := fun k => F (pullAdd (AnnularCut.halfDisc c ε) (fun z => z + (fullTurn : ℂ)) (fun _ => -p.r) k) = (G k).map T ∧
      ∀ t, (G k).run t ≠ pole) hQ
  filter_upwards [hae] with h hh
  have hfin := hh.2
  rw [edgeField_turn p I hG.1 c e0 h2 h] at hh
  set k' := I.edgeField p h ((c:ℝ) - fullTurn) ε with hk'
  show (F (I.edgeField p h c ε)).map (fun z => pt (-Complex.I*value z))
    = ((G k').map (fun z => pt (-Complex.I*value z))).map (atInfinity (deck 1))
  rw [hh.1]
  set rot' : Sph → Sph := atInfinity (fun z => -Complex.I * z) with hrot
  have hrc : Continuous rot' :=
    ((Homeomorph.mulLeft₀ (-Complex.I) (by simp)).onePointCongr).continuous
  have hdc : Continuous (atInfinity (deck 1)) := by
    have e : (atInfinity (deck 1) : Sph → Sph) = translate ((fullTurn : ℂ) * Complex.I) := by
      unfold translate
      congr 1
      funext z
      simp [deck]
    rw [e]; exact IGBlueprint.Lib.N30_2Trace.continuous_translate _
  have hmc : ∀ X : Curve, (∀ t, X.run t ≠ pole) → X.map (fun z => pt (-Complex.I*value z)) = X.map rot' := by
    intro X hX
    refine congrArg Curve.ofFun (funext fun t => ?_)
    show pt (-Complex.I*value (X.run t)) = rot' (X.run t)
    have h := hX t
    revert h
    induction X.run t using OnePoint.rec with
    | infty => exact fun h => absurd rfl h
    | coe z => exact fun _ => rfl
  have hfinT : ∀ t, ((G k').map T).run t ≠ pole := by
    intro t hh'
    have h1 := run_mem_trace' ((G k').map T) t
    rw [IGBlueprint.Lib.N30_2Trace.trace_map _ hTc, hh'] at h1
    obtain ⟨z, ⟨s, -, rfl⟩, hz⟩ := h1
    refine hfin s (hTi ?_)
    rw [hz]; rfl
  rw [hmc _ hfinT, hmc _ hfin, IGBlueprint.Lib.N61_1.map_comp_curve hTc hrc,
    IGBlueprint.Lib.N61_1.map_comp_curve hrc hdc]
  congr 1
  funext z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (-Complex.I * (z + -(fullTurn : ℂ))) = pt (deck 1 (-Complex.I * z))
    congr 1
    unfold deck
    push_cast
    ring

end IGBlueprint.Root79Line2

#print axioms IGBlueprint.Root79Line2.lowTurn
