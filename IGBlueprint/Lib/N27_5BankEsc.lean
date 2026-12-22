import IGBlueprint.Lib.N27_5BankChart

/-! Node 27.5 banks: the chart of a pocket of the past satisfies the boundary
escape condition on a measurable set of paths. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ComplexOrder

namespace IGBlueprint.Lib.N27_5

open IGBlueprint InteractingSLE SupercriticalConformalCovariance

theorem cayleyAt_den_ne (i : BankIndex) (hsc : (0 : ℝ) < i.sc) {w : ℂ} (hw : 0 < w.im) :
    (((i.sc : ℝ) : ℂ) * w + Complex.I) ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  have hs : (0 : ℝ) < (i.sc : ℝ) := by exact_mod_cast hsc
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.I_im, Complex.zero_im] at h1
  nlinarith [mul_pos hs hw]

theorem cayleyAt_differentiableOn (i : BankIndex) (hsc : (0 : ℝ) < i.sc) :
    DifferentiableOn ℂ (cayleyAt i) (halfDisk 1) := by
  intro w hw
  unfold cayleyAt
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (i.sc : ℂ) * w - Complex.I) w := by fun_prop
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (i.sc : ℂ) * w + Complex.I) w := by fun_prop
  exact ((h1.div h2 (cayleyAt_den_ne i hsc hw.1)).const_mul _).differentiableWithinAt

theorem cayleyAt_injOn (i : BankIndex) (hsc : (0 : ℝ) < i.sc) :
    InjOn (cayleyAt i) (halfDisk 1) := by
  intro a ha b hb h
  unfold cayleyAt at h
  have h1 := mul_left_cancel₀ (Complex.exp_ne_zero _) h
  rw [div_eq_div_iff (cayleyAt_den_ne i hsc ha.1) (cayleyAt_den_ne i hsc hb.1)] at h1
  have h2 : (2 * Complex.I * ((i.sc : ℝ) : ℂ)) * (a - b) = 0 := by linear_combination h1
  have hs : (((i.sc : ℝ)) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (i.sc : ℝ) := by exact_mod_cast hsc
    exact_mod_cast this.ne'
  have h3 : (2 * Complex.I * ((i.sc : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hs
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left h3)

theorem bankMap_conformal {K : Set ℂ} (hKc : IsClosed K) (hK : IsPreconnected K) {z0 : ℂ}
    (hz0 : z0 ∈ K) (i : BankIndex) (hsc : (0 : ℝ) < i.sc) (hz : z0 ∉ i.disk)
    (ha : qpt i.a ∈ i.disk \ K) :
    DifferentiableOn ℂ (bankMap K i) (halfDisk 1) ∧ InjOn (bankMap K i) (halfDisk 1) ∧
      MapsTo (bankMap K i) (halfDisk 1) (pocket K i) := by
  have hVo : IsOpen (pocket K i) := (isOpen_ball.sdiff hKc).connectedComponentIn
  have hVa : qpt i.a ∈ pocket K i := mem_connectedComponentIn ha
  have hVc : IsConnected (pocket K i) := isConnected_connectedComponentIn_iff.2 ha
  have hVs : IsSimplyConnected (pocket K i) := isSimplyConnected_pocket hKc hK hz0 i hz ha
  have hVne : pocket K i ≠ univ := by
    intro h
    have hb : Bornology.IsBounded (pocket K i) :=
      isBounded_ball.subset ((connectedComponentIn_subset _ _).trans sdiff_subset)
    rw [h] at hb
    exact NormedSpace.unbounded_univ ℝ ℂ hb
  obtain ⟨F, hF, -, -⟩ := exists_measurable_normalizedRiemannMap (Ω := Unit)
    (U := fun _ => pocket K i) (a := qpt i.a) (fun _ => hVo) (fun _ => hVc) (fun _ => hVs)
    (fun _ => hVne) (fun _ => hVa) (fun _ _ => (Set.toFinite _).measurableSet)
  obtain ⟨hFc, h0, hd⟩ := hF ()
  have hmaps : MapsTo (cayleyAt i) (halfDisk 1) (ball (0 : ℂ) 1) := fun w hw =>
    cayleyAt_mem i hsc hw.1
  have he : EqOn (bankMap K i) (F () ∘ cayleyAt i) (halfDisk 1) := fun w hw => by
    rw [bankMap_apply]
    exact riemannAt_eqOn hVo hFc h0 hd (hmaps hw)
  refine ⟨?_, ?_, ?_⟩
  · exact (hFc.1.comp (cayleyAt_differentiableOn i hsc) hmaps).congr he
  · exact (hFc.2.injOn.comp (cayleyAt_injOn i hsc) hmaps).congr he.symm
  · exact (hFc.2.mapsTo.comp hmaps).congr he.symm

theorem denseRange_qpt : DenseRange qpt := by
  have h : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have h2 : qpt = Complex.equivRealProdCLM.symm ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ) := by
    funext a
    apply Complex.ext <;> simp [qpt]
  rw [h2]
  exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp h
    Complex.equivRealProdCLM.symm.continuous

/-- The countable form of the boundary escape condition. -/
def EscapeQ (K : Set ℂ) (G : ℂ → ℂ) : Prop :=
  ∀ α β : ℚ, (-1 : ℝ) < α → (β : ℝ) < 1 → ∀ n : ℕ, ∃ k : ℕ, ∀ w : ℚ × ℚ,
    (α : ℝ) ≤ w.1 → (w.1 : ℝ) ≤ β → (0 : ℝ) < w.2 → (w.2 : ℝ) < 1 / (k + 1) →
    qpt w ∈ halfDisk 1 →
    infDist (G (qpt w)) K ≤ 1 / (n + 1) ∨ (n : ℝ) ≤ ‖G (qpt w)‖

theorem escape_iff {K : Set ℂ} (hK : IsClosed K) (hne : K.Nonempty) {G : ℂ → ℂ}
    (hG : ContinuousOn G (halfDisk 1)) :
    (∀ x ∈ Ioo (-1 : ℝ) 1, ∀ L ⊆ Kᶜ, IsCompact L →
      ∀ᶠ w in 𝓝[halfDisk 1] (x : ℂ), G w ∉ L) ↔ EscapeQ K G := by
  have hopen : IsOpen (halfDisk 1) := QuantumZipper.isOpen_H.inter isOpen_ball
  constructor
  · intro h α β hα hβ n
    by_contra hc
    push Not at hc
    choose w hw using fun k => hc k
    set L : Set ℂ := closedBall 0 n ∩ {p | 1 / ((n : ℝ) + 1) ≤ infDist p K} with hL
    have hLc : IsCompact L := (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (continuous_infDist_pt K))
    have hLK : L ⊆ Kᶜ := fun p hp hpK => by
      have h1 : 1 / ((n : ℝ) + 1) ≤ infDist p K := hp.2
      rw [infDist_zero_of_mem hpK] at h1
      exact absurd h1 (not_le.2 (by positivity))
    have hre : ∀ k, ((w k).1 : ℝ) ∈ Icc (α : ℝ) β := fun k => ⟨(hw k).1, (hw k).2.1⟩
    obtain ⟨x, hx, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hre
    have him : Tendsto (fun k => ((w k).2 : ℝ)) atTop (𝓝 0) :=
      squeeze_zero (fun k => (hw k).2.2.1.le) (fun k => (hw k).2.2.2.1.le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨hα.trans_le hx.1, hx.2.trans_lt hβ⟩
    have hq : Tendsto (fun k => qpt (w (φ k))) atTop (𝓝[halfDisk 1] (x : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => (hw (φ k)).2.2.2.2.1⟩
      have h1 : Tendsto (fun k => (((w (φ k)).1 : ℝ) : ℂ) + (((w (φ k)).2 : ℝ) : ℂ) * Complex.I)
          atTop (𝓝 ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim).add
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp
            (him.comp hφ.tendsto_atTop)).mul_const _)
      rw [Complex.ofReal_zero, zero_mul, add_zero] at h1
      refine h1.congr fun k => ?_
      apply Complex.ext <;> simp [qpt]
    obtain ⟨k, hk⟩ := (hq.eventually (h x hx' L hLK hLc)).exists
    have h1 := (hw (φ k)).2.2.2.2.2
    exact hk ⟨mem_closedBall_zero_iff.2 h1.2.le, h1.1.le⟩
  · intro h x hx L hLK hL
    by_contra hc
    rw [not_eventually] at hc
    obtain ⟨α, hα1, hα2⟩ := exists_rat_btwn hx.1
    obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn hx.2
    have hne' : L.Nonempty := by
      obtain ⟨w, hw⟩ := hc.exists
      exact ⟨G w, not_not.1 hw⟩
    obtain ⟨p, hp, hmin⟩ := hL.exists_isMinOn hne' (continuous_infDist_pt K).continuousOn
    set δ := infDist p K with hδ
    have hδ0 : 0 < δ := (hK.notMem_iff_infDist_pos hne).1 (hLK hp)
    obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
    obtain ⟨n1, hn1⟩ := exists_nat_one_div_lt (half_pos hδ0)
    obtain ⟨n2, hn2⟩ := exists_nat_gt (R + 1)
    set n := max n1 n2 with hn
    have hnδ : 1 / ((n : ℝ) + 1) < δ / 2 := lt_of_le_of_lt
      (by
        have : (n1 : ℝ) ≤ n := by exact_mod_cast le_max_left n1 n2
        exact one_div_le_one_div_of_le (by positivity) (by linarith)) hn1
    have hnR : R + 1 < n := hn2.trans_le (by exact_mod_cast le_max_right n1 n2)
    obtain ⟨k, hk⟩ := h α β hα1 hβ2 n
    have hnear : ∀ᶠ w in 𝓝[halfDisk 1] (x : ℂ),
        w.re ∈ Ioo (α : ℝ) β ∧ w.im < 1 / ((k : ℝ) + 1) ∧ w ∈ halfDisk 1 := by
      refine Eventually.and ?_ (Eventually.and ?_ self_mem_nhdsWithin)
      · exact nhdsWithin_le_nhds (Complex.continuous_re.continuousAt.preimage_mem_nhds
          (by rw [Complex.ofReal_re]; exact Ioo_mem_nhds hα2 hβ1))
      · exact nhdsWithin_le_nhds (Complex.continuous_im.continuousAt.eventually_lt_const
          (by rw [Complex.ofReal_im]; positivity))
    obtain ⟨w, hwL, hwre, hwim, hwD⟩ := (hc.and_eventually hnear).exists
    have hwL' : G w ∈ L := not_not.1 hwL
    set S : Set ℂ := (halfDisk 1 ∩ G ⁻¹' ball (G w) (min 1 (δ / 2))) ∩
      {z | z.re ∈ Ioo (α : ℝ) β ∧ z.im < 1 / ((k : ℝ) + 1)} with hS
    have hSo : IsOpen S := by
      refine (hG.isOpen_inter_preimage hopen isOpen_ball).inter ?_
      exact (isOpen_Ioo.preimage Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_im continuous_const)
    have hwS : w ∈ S := ⟨⟨hwD, mem_ball_self (lt_min one_pos (half_pos hδ0))⟩, hwre, hwim⟩
    obtain ⟨v, hv⟩ := denseRange_qpt.exists_mem_open hSo ⟨w, hwS⟩
    obtain ⟨⟨hvD, hvG⟩, hvre, hvim⟩ := hv
    have h1 := hk v (by simpa [qpt] using hvre.1.le) (by simpa [qpt] using hvre.2.le)
      (by have h : (0 : ℝ) < (v.2 : ℝ) := hvD.1
          exact_mod_cast h) (by simpa [qpt] using hvim) hvD
    have hvG' : dist (G (qpt v)) (G w) < min 1 (δ / 2) := mem_ball.1 hvG
    have h2 : δ ≤ infDist (G w) K := hmin hwL'
    have h3 : infDist (G w) K ≤ infDist (G (qpt v)) K + dist (G w) (G (qpt v)) :=
      infDist_le_infDist_add_dist
    rw [dist_comm] at h3
    have h4 : ‖G w‖ ≤ R := mem_closedBall_zero_iff.1 (hR hwL')
    have h5 : ‖G (qpt v)‖ ≤ ‖G w‖ + dist (G (qpt v)) (G w) := by
      rw [dist_eq_norm]
      exact norm_le_norm_add_norm_sub' _ _
    rcases h1 with h1 | h1
    · linarith [min_le_right (1 : ℝ) (δ / 2)]
    · linarith [min_le_left (1 : ℝ) (δ / 2)]

theorem measurable_infDist_pastSet {Ω : Type} [MeasurableSpace Ω] {η : Ω → ℝ → ℂ}
    (hη : ∀ x, Continuous (η x)) (hm : ∀ t, Measurable fun x => η x t) (z0 : ℂ) (q : ℚ)
    {G : Ω → ℂ} (hG : Measurable G) :
    Measurable fun x => infDist (G x) (pastSet (η x) z0 q) := by
  set T : Ω → Option {s : ℚ // s ≤ q} → ℂ := fun x o =>
    o.elim z0 (fun s => η x (s.1 : ℝ) + z0) with hT
  have he : ∀ x, pastSet (η x) z0 q = closure (range (T x)) := by
    intro x
    apply Subset.antisymm
    · refine closure_minimal (insert_subset (subset_closure ⟨none, rfl⟩) ?_) isClosed_closure
      rintro y ⟨t, ht, rfl⟩
      refine closure_mono ?_ (mem_closure_rat (hη x) z0 q ht)
      rintro y ⟨s, hs, rfl⟩
      exact ⟨some ⟨s, hs⟩, rfl⟩
    · refine closure_mono ?_
      rintro y ⟨(_ | ⟨s, hs⟩), rfl⟩
      · exact mem_insert _ _
      · exact mem_insert_of_mem _
          ⟨(s : ℝ), (show (s : ℝ) ≤ q by exact_mod_cast hs), rfl⟩
  have h2 : (fun x => infDist (G x) (pastSet (η x) z0 q)) =
      fun x => ⨅ o, dist (G x) (T x o) := by
    funext x
    rw [he x, infDist_closure]
    have hbdd : BddBelow (range fun o => dist (G x) (T x o)) :=
      ⟨0, by rintro _ ⟨o, rfl⟩; exact dist_nonneg⟩
    apply le_antisymm
    · exact le_ciInf fun o => infDist_le_dist_of_mem ⟨o, rfl⟩
    · refine (le_infDist (range_nonempty _)).2 ?_
      rintro _ ⟨o, rfl⟩
      exact ciInf_le hbdd o
  rw [h2]
  refine Measurable.iInf fun o => hG.dist ?_
  cases o with
  | none => exact measurable_const
  | some s => exact (hm _).add_const z0

theorem measurableSet_escapeQ {Ω : Type} [MeasurableSpace Ω] {η : Ω → ℝ → ℂ}
    (hη : ∀ x, Continuous (η x)) (hm : ∀ t, Measurable fun x => η x t) (z0 : ℂ) (q : ℚ)
    {g : Ω → ℂ → ℂ} (hg : Measurable g) :
    MeasurableSet {x | EscapeQ (pastSet (η x) z0 q) (g x)} := by
  unfold EscapeQ
  simp only [setOf_forall, setOf_exists]
  refine .iInter fun α => .iInter fun β => .iInter fun _ => .iInter fun _ => .iInter fun n =>
    .iUnion fun k => .iInter fun w => .iInter fun _ => .iInter fun _ => .iInter fun _ =>
    .iInter fun _ => .iInter fun _ => ?_
  have h1 : Measurable fun x => g x (qpt w) := (measurable_pi_apply _).comp hg
  exact (measurableSet_le (measurable_infDist_pastSet hη hm z0 q h1) measurable_const).union
    (measurableSet_le measurable_const h1.norm)

/-- One measurable chart, with a measurable set of paths on which it satisfies
the bank chart conditions; the set contains every path on which the actual chart does. -/
theorem exists_chart_data {Ω : Type} [MeasurableSpace Ω] {η : Ω → ℝ → ℂ}
    (hη : ∀ x, Continuous (η x)) (h0 : ∀ x, Tendsto (η x) atBot (𝓝 0))
    (hm : ∀ t, Measurable fun x => η x t) (z0 : ℂ) (q : ℚ) (i : BankIndex)
    (hsc : (0 : ℝ) < i.sc) (hz : z0 ∉ i.disk) :
    ∃ g : Ω → ℂ → ℂ, ∃ E : Set Ω, Measurable g ∧ MeasurableSet E ∧
      (∀ x ∈ E, bankChart (pastSet (η x) z0 q)ᶜ 1 (g x) ∧
        EqOn (g x) (bankMap (pastSet (η x) z0 q) i) (halfDisk 1)) ∧
      ∀ x, qpt i.a ∈ i.disk \ pastSet (η x) z0 q →
        (∀ t ∈ Ioo (-1 : ℝ) 1, ∀ L ⊆ (pastSet (η x) z0 q)ᶜ, IsCompact L →
          ∀ᶠ w in 𝓝[halfDisk 1] (t : ℂ), bankMap (pastSet (η x) z0 q) i w ∉ L) → x ∈ E := by
  obtain ⟨g, hg, hA, hEq⟩ := exists_measurable_bankMap hη h0 hm z0 q i hsc hz
  set K : Ω → Set ℂ := fun x => pastSet (η x) z0 q with hK
  have hKc (x) : IsClosed (K x) := isClosed_closure
  have hz0 (x) : z0 ∈ K x := subset_closure (mem_insert _ _)
  have hconf : ∀ x, qpt i.a ∈ i.disk \ K x →
      DifferentiableOn ℂ (g x) (halfDisk 1) ∧ InjOn (g x) (halfDisk 1) ∧
        MapsTo (g x) (halfDisk 1) (K x)ᶜ := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := bankMap_conformal (hKc x) (isPreconnected_pastSet (hη x) (h0 x) z0 q)
      (hz0 x) i hsc hz hx
    refine ⟨h1.congr (hEq x hx), h2.congr (hEq x hx).symm, fun w hw => ?_⟩
    rw [hEq x hx hw]
    exact (connectedComponentIn_subset _ _ (h3 hw)).2
  have hesc : ∀ x, qpt i.a ∈ i.disk \ K x →
      ((∀ t ∈ Ioo (-1 : ℝ) 1, ∀ L ⊆ (K x)ᶜ, IsCompact L →
        ∀ᶠ w in 𝓝[halfDisk 1] (t : ℂ), g x w ∉ L) ↔ EscapeQ (K x) (g x)) := fun x hx =>
    escape_iff (hKc x) ⟨z0, hz0 x⟩ (hconf x hx).1.continuousOn
  refine ⟨g, {x | qpt i.a ∈ i.disk \ K x} ∩ {x | EscapeQ (K x) (g x)}, hg,
    hA.inter (measurableSet_escapeQ hη hm z0 q hg), fun x hx => ⟨?_, hEq x hx.1⟩,
    fun x hx hb => ⟨hx, ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := hconf x hx.1
    exact ⟨one_pos, h1, h2, h3, (hesc x hx.1).2 hx.2⟩
  · refine (hesc x hx).1 fun t ht L hL hLc => ?_
    filter_upwards [hb t ht L hL hLc, self_mem_nhdsWithin] with w hw hwD
    rw [hEq x hx hwD]
    exact hw

end IGBlueprint.Lib.N27_5
