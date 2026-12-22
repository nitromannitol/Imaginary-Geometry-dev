import IGBlueprint.Lib.N34_3_NoiseDefs
import IGBlueprint.Lib.N34_3_Separated
import IGBlueprint.Lib.N34_3_GapPockets
import IGBlueprint.Lib.N34_3_Pockets
import IGBlueprint.Lib.N34_3_ChordRead
import IGBlueprint.Lib.N34_3_NoiseFullSlit
import IGBlueprint.Lib.N17_2Window

/-! Node 34.3, noise step: off the closure of the disk window at a point of the
right open side lies exactly the other pocket of the chord. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

open IGBlueprint.Lib.N29_1

private theorem off_downSet_turn {f : ℝ → ℂ} (hf : N29_1.ProperLine f) (k : ℤ) (z : ℂ) :
    z + (k:ℂ) * (fullTurn * Complex.I) ∈ downSet (turnLine f k) ↔ z ∈ downSet f :=
  (N29_1.sides_translate hf (properLine_turn hf k) (range_turn f k) z).2

private lemma off_sig_bot : Tendsto sig atBot (𝓝 0) := by
  refine tendsto_subtype_rng.2 ?_
  have h : Tendsto (fun t => Real.exp t / (1 + Real.exp t)) atBot (𝓝 (0 / (1 + 0))) :=
    Real.tendsto_exp_atBot.div (tendsto_const_nhds.add Real.tendsto_exp_atBot) (by norm_num)
  simpa [sig] using h

private lemma off_sig_top : Tendsto sig atTop (𝓝 1) := by
  refine tendsto_subtype_rng.2 ?_
  have h : Tendsto (fun t => 1 - (1 + Real.exp t)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 Real.tendsto_exp_atTop))
  have e : (fun t => ((sig t : ℝ))) = fun t => 1 - (1 + Real.exp t)⁻¹ := by
    funext t
    have h1 : (1:ℝ) + Real.exp t ≠ 0 := by positivity
    change Real.exp t / (1 + Real.exp t) = _
    field_simp
    ring
  rw [e]
  simpa using h

private theorem off_window_superset {U : Set ℂ} (hU : IsOpen U) :
    MeasurableSet {V : Window | U ⊆ points V} := by
  have h : {V : Window | U ⊆ points V} = {V : Window | (U \ points V).Nonempty}ᶜ := by
    ext V
    change U ⊆ points V ↔ ¬ (U \ points V).Nonempty
    rw [diff_nonempty, not_not]
  have h1 : MeasurableSet {V : Window | (U \ points V).Nonempty} :=
    MeasurableSpace.measurableSet_generateFrom ⟨U, hU, rfl⟩
  rw [h]
  exact h1.compl

private theorem off_window_mem (w : ℂ) : MeasurableSet {V : Window | w ∈ points V} := by
  have h : {V : Window | w ∈ points V}
      = ⋃ n : ℕ, {V : Window | Metric.ball w (1 / ((n : ℝ) + 1)) ⊆ points V} := by
    ext V
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro hw
      obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 V.isOpen w hw
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      exact ⟨n, (Metric.ball_subset_ball hn.le).trans hrV⟩
    · rintro ⟨n, hn⟩
      exact hn (Metric.mem_ball_self (by positivity))
  rw [h]
  exact MeasurableSet.iUnion fun n => off_window_superset Metric.isOpen_ball

/-- A point of the plane is read back from its packed image. -/
private theorem off_unpack_tendsto {α : Type} {l : Filter α} {u : α → ℂ} {v : ℂ}
    (h : Tendsto (fun a => packed (u a)) l (𝓝 (packed v))) : Tendsto u l (𝓝 v) := by
  have h1 : Tendsto (fun a => packedC (u a)) l (𝓝 (packedC v)) :=
    OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 h
  have h2 := (continuousAt_unpackC v).tendsto.comp h1
  rw [unpackC_packedC] at h2
  exact h2.congr fun a => unpackC_packedC (u a)

/-- The two pockets cut out of a slit plane by a second line in the gap. -/
theorem off_pockets {α β : ℝ → ℂ} (hα : N29_1.ProperLine α) (hβ : N29_1.ProperLine β)
    (hup : range β ⊆ upSet α) (hdn : range β ⊆ downSet (turnLine α 1))
    (z : ℂ) (A B : Curve) (hA : A.Simple) (hB : B.Simple)
    (hAs : A.start = pt z) (hBs : B.start = pt z) (hAf : A.finish = pole)
    (hBf : B.finish = pole) (hAB : A.trace ∩ B.trace = {pt z,pole})
    (hAt : A.trace = insert (pt z) (insert pole (range fun t => pt (Complex.exp (α t) + z))))
    (hBt : B.trace = insert (pt z) (insert pole (range fun t => pt (Complex.exp (β t) + z)))) :
    IsConnected (upSet α ∩ downSet β) ∧
    IsConnected (upSet β ∩ downSet (turnLine α 1)) ∧
    InjOn Complex.exp (upSet α ∩ downSet (turnLine α 1)) ∧
    (closure (Complex.exp '' (upSet β ∩ downSet (turnLine α 1))))ᶜ =
      Complex.exp '' (upSet α ∩ downSet β) := by
  have hα1 : N29_1.ProperLine (turnLine α 1) := properLine_turn hα 1
  obtain ⟨hUαo, hDαo, hDαd, -, -, -, -, -, hαcl⟩ := hα.sides'
  obtain ⟨hUβo, hDβo, hDβd, hβcov, -, -, -, -, hβcl⟩ := hβ.sides'
  obtain ⟨-, hD1o, hD1d, -, -, -, -, -, h1cl⟩ := hα1.sides'
  obtain ⟨hUβα, -, -⟩ := lines_order hα hβ hup
  obtain ⟨hDβ1, -, hα1β⟩ := lines_order' hα1 hβ hdn
  have h1α : range (turnLine α 1) ⊆ upSet α := hα1β.trans hUβα
  obtain ⟨-, -, hα1d⟩ := lines_order hα hα1 h1α
  set S0 := upSet α ∩ downSet (turnLine α 1) with hS0
  set Pl := upSet α ∩ downSet β with hPl
  set Pu := upSet β ∩ downSet (turnLine α 1) with hPu
  have hS0o : IsOpen S0 := hUαo.inter hD1o
  have hinj : InjOn Complex.exp S0 := injOn_exp_gap hα h1α
  have hβS : ∀ t, β t ∈ S0 := fun t => ⟨hup (mem_range_self t), hdn (mem_range_self t)⟩
  have hβPu : ∀ t, β t ∈ closure Pu := fun t => by
    rw [hPu, inter_comm]
    exact hD1o.inter_closure ⟨hdn (mem_range_self t), (hβcl (mem_range_self t)).1⟩
  have hPuS : Pu ⊆ S0 := fun v hv => ⟨hUβα hv.1, hv.2⟩
  have hPlS : Pl ⊆ S0 := fun v hv => ⟨hv.1, hDβ1 hv.2⟩
  -- a point off both branches
  obtain ⟨p, hp⟩ : Pu.Nonempty := closure_nonempty_iff.1 ⟨_, hβPu 0⟩
  have hpS : p ∈ S0 := hPuS hp
  have hdisjU : ∀ t, β t ∉ upSet β := fun t h => by
    have h1 : β t ∈ (range β)ᶜ := hβcov ▸ Or.inl h
    exact h1 (mem_range_self t)
  have hαU : ∀ t, α t ∉ upSet α := fun t h => by
    obtain ⟨-, -, -, hcov, -⟩ := hα.sides'
    have h1 : α t ∈ (range α)ᶜ := hcov ▸ Or.inl h
    exact h1 (mem_range_self t)
  have hpA : ∀ t, Complex.exp p ≠ Complex.exp (α t) := by
    intro t ht
    obtain ⟨m, hm⟩ := exp_eq_turn ht
    set τ : ℂ := (m:ℂ) * (fullTurn * Complex.I) with hτ
    have hqo : IsOpen ((fun q : ℂ => q + τ) ⁻¹' S0) := hS0o.preimage (by fun_prop)
    have hqm : α t ∈ (fun q : ℂ => q + τ) ⁻¹' S0 := by
      change α t + τ ∈ S0
      rw [← hm]
      exact hpS
    have hcl : α t ∈ closure S0 := by
      rw [hS0, inter_comm]
      exact hD1o.inter_closure ⟨hα1d (mem_range_self t), (hαcl (mem_range_self t)).1⟩
    obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 hcl _ hqo hqm
    have h1 : q + τ = q := hinj hq1 hq2 (exp_turn q m)
    have h2 : τ = 0 := by
      have h3 := congrArg (fun v => v - q) h1
      simpa using h3
    rw [h2, add_zero] at hm
    exact hαU t (hm ▸ hpS.1)
  have hpB : ∀ t, Complex.exp p ≠ Complex.exp (β t) := by
    intro t ht
    exact hdisjU t (hinj hpS (hβS t) ht ▸ hp.1)
  have hw₀ : pt (Complex.exp p + z) ∉ A.trace ∪ B.trace := by
    have h0 : (pt (Complex.exp p + z) : Sph) ≠ pt z := fun h => by
      have h1 : Complex.exp p + z = z := OnePoint.coe_injective h
      exact Complex.exp_ne_zero p (by linear_combination h1)
    rw [hAt, hBt]
    rintro ((h | h | ⟨t, ht⟩) | (h | h | ⟨t, ht⟩))
    · exact h0 h
    · exact OnePoint.coe_ne_infty _ h
    · have h1 : Complex.exp (α t) + z = Complex.exp p + z := OnePoint.coe_injective ht
      exact hpA t (add_right_cancel h1).symm
    · exact h0 h
    · exact OnePoint.coe_ne_infty _ h
    · have h1 : Complex.exp (β t) + z = Complex.exp p + z := OnePoint.coe_injective ht
      exact hpB t (add_right_cancel h1).symm
  obtain ⟨U, V, hUo, hVo, hUc, hVc, hdis, hun⟩ := two_pockets A B (pt z) hA hB hAs hBs hAf hBf
    (OnePoint.coe_ne_infty z) hAB _ hw₀
  obtain ⟨hgp, hcl, hcr, -⟩ := gap_pockets hα hβ hup hdn z A B hAt hBt hUo hVo hUc hVc hdis hun
  refine ⟨hcl, hcr, hinj, ?_⟩
  set f : ℂ → Sph := fun w => pt (Complex.exp w + z) with hf
  have hcov : f '' Pl ∪ f '' Pu = (A.trace ∪ B.trace)ᶜ := by
    rcases hgp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, hun]
    · rw [h1, h2, union_comm, hun]
  have hPlo : IsOpen (Complex.exp '' Pl) := Complex.isOpenMap_exp _ (hUαo.inter hDβo)
  have hdisj : Disjoint (Complex.exp '' Pl) (Complex.exp '' Pu) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have h1 : b = a := hinj (hPuS hb) (hPlS ha) hab
    exact disjoint_left.1 hDβd (h1 ▸ hb.1) ha.2
  apply Subset.antisymm
  · intro v hv
    by_contra hvl
    apply hv
    have hβexp : ∀ t, Complex.exp (β t) ∈ closure (Complex.exp '' Pu) := fun t =>
      image_closure_subset_closure_image Complex.continuous_exp
        (mem_image_of_mem _ (hβPu t))
    have hαexp : ∀ t, Complex.exp (α t) ∈ closure (Complex.exp '' Pu) := fun t => by
      have h1 : turnLine α 1 t ∈ closure Pu := by
        rw [hPu]
        exact hUβo.inter_closure ⟨hα1β (mem_range_self t), (h1cl (mem_range_self t)).2⟩
      have h2 := image_closure_subset_closure_image (s := Pu) Complex.continuous_exp
        (mem_image_of_mem _ h1)
      have h3 : Complex.exp (turnLine α 1 t) = Complex.exp (α t) := exp_turn (α t) 1
      rwa [h3] at h2
    have h0 : (0:ℂ) ∈ closure (Complex.exp '' Pu) := by
      have h1 : Tendsto (fun t => Complex.exp (β t)) atBot (𝓝 0) :=
        Complex.tendsto_exp_comap_re_atBot.comp (tendsto_comap_iff.2 hβ.lo)
      exact isClosed_closure.mem_of_tendsto h1 (Eventually.of_forall hβexp)
    by_cases hmem : pt (v + z) ∈ A.trace ∪ B.trace
    · rw [hAt, hBt] at hmem
      have hz : (pt (v + z) : Sph) = pt z → v ∈ closure (Complex.exp '' Pu) := fun h => by
        have h1 : v + z = z := OnePoint.coe_injective h
        have h2 : v = 0 := by linear_combination h1
        exact h2 ▸ h0
      rcases hmem with (h | h | ⟨t, ht⟩) | (h | h | ⟨t, ht⟩)
      · exact hz h
      · exact absurd h (OnePoint.coe_ne_infty _)
      · have h1 : Complex.exp (α t) + z = v + z := OnePoint.coe_injective ht
        exact add_right_cancel h1 ▸ hαexp t
      · exact hz h
      · exact absurd h (OnePoint.coe_ne_infty _)
      · have h1 : Complex.exp (β t) + z = v + z := OnePoint.coe_injective ht
        exact add_right_cancel h1 ▸ hβexp t
    · have h1 : pt (v + z) ∈ f '' Pl ∪ f '' Pu := hcov ▸ hmem
      rcases h1 with ⟨a, ha, h⟩ | ⟨a, ha, h⟩
      · have h2 : Complex.exp a + z = v + z := OnePoint.coe_injective h
        exact absurd ⟨a, ha, add_right_cancel h2⟩ hvl
      · have h2 : Complex.exp a + z = v + z := OnePoint.coe_injective h
        exact subset_closure ⟨a, ha, add_right_cancel h2⟩
  · intro v hv hvc
    exact disjoint_left.1 (hdisj.closure_right hPlo) hv hvc

/-- The component of the slit half plane whose closure holds a positive real is
read by the full lens onto the pocket next to the lower bank. -/
theorem off_chart (p : Seed) (θ : ℝ) (f : Lens) (a : Ray) {α β : ℝ → ℂ}
    (hα : N29_1.ProperLine α) (hβ : N29_1.ProperLine β)
    (hup : range β ⊆ upSet α) (hdn : range β ⊆ downSet (turnLine α 1))
    (hfv : f.valid) (he : f.entry = pt (-1)) (hx : f.exit = pt 1)
    (hdom : points f.dom = upSet α ∩ downSet (turnLine α 1))
    (hbank : packed '' range α = bank f.chart .right)
    (hb : ProperLine (sheets p θ a 0)) (hab : Ray.logPath ⊤ a = β)
    (hl : IsConnected (upSet α ∩ downSet β))
    (hu : IsConnected (upSet β ∩ downSet (turnLine α 1)))
    (D : Set ℂ) (hD : IsComp (H \ (f.transit p θ a).finiteTrace) D)
    (r : ℝ) (hr : 0 < r) (hrD : (r:ℂ) ∈ closure D) :
    f.liftMap '' D = upSet α ∩ downSet β := by
  obtain ⟨-, hDβo, hDβd, hβcov, -⟩ := hβ.sides'
  obtain ⟨hUβo, -⟩ := hβ.sides'
  have hα1 : N29_1.ProperLine (turnLine α 1) := properLine_turn hα 1
  obtain ⟨hUαo, -⟩ := hα.sides'
  obtain ⟨-, hD1o, -⟩ := hα1.sides'
  obtain ⟨hUβα, -, -⟩ := lines_order hα hβ hup
  obtain ⟨hDβ1, -, -⟩ := lines_order' hα1 hβ hdn
  obtain ⟨-, -, hαd⟩ := lines_order hα hβ hup
  set S0 := upSet α ∩ downSet (turnLine α 1) with hS0
  set Pl := upSet α ∩ downSet β with hPl
  set Pu := upSet β ∩ downSet (turnLine α 1) with hPu
  set c := f.transit p θ a with hc
  have hbij := hfv.2.2.2.1
  set G := f.chart with hG
  have hGc : ContinuousOn G (closure half) := hfv.2.2.1
  have hhalf : ∀ v ∈ H, (pt v : Sph) ∈ closure half := fun v hv =>
    subset_closure (mem_image_of_mem pt hv)
  have hroom : ∀ v ∈ H, f.liftMap v ∈ S0 ∧ packed (f.liftMap v) = G (pt v) := by
    intro v hv
    obtain ⟨u, hu, h⟩ := hfv.2.1 (mem_image_of_mem pt hv)
    have h1 : f.liftMap v = u := by
      change unpack (G (pt v)) = u
      rw [hG, ← h, unpack_packed]
    rw [h1]
    exact ⟨hdom ▸ hu, h⟩
  have hsurj : ∀ u ∈ S0, ∃ v ∈ H, f.liftMap v = u := by
    intro u hu
    have h1 : pt u ∈ pt '' points f.dom := mem_image_of_mem pt (hdom.symm ▸ hu)
    obtain ⟨y, ⟨v, hv, rfl⟩, hy⟩ := hfv.1.2.2.1.surjOn h1
    refine ⟨v, hv, ?_⟩
    exact OnePoint.coe_injective hy
  -- the chord read by the chart
  obtain ⟨τ, hτc, hτm, hτs, hτ⟩ :=
    chord_read_packed p θ f hfv he hx a hb (fun t => by
      rw [hab, hdom]
      exact subset_closure ⟨hup (mem_range_self t), hdn (mem_range_self t)⟩) G (fun _ _ => rfl)
  rw [hab] at hτ
  have hend : ∀ (l : Filter ℝ) [l.NeBot] (u : unitInterval) (s : ℝ), |s| = 1 →
      Tendsto sig l (𝓝 u) → Tendsto (fun t => packed (β (τ t))) l (𝓝 (pt s)) →
      ∀ v ∈ H, c.run u ≠ pt v := by
    intro l _ u s hs hsu hlim v hv huv
    have h1 : Tendsto (fun t => c.run (sig t)) l (𝓝[closure half] (c.run u)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => (hτ t).1⟩
      exact ((N17_2Window.continuous_run c).tendsto _).comp
        ((continuous_subtype_val.tendsto u).comp hsu)
    have h2 : c.run u ∈ closure half := huv ▸ hhalf v hv
    have h3 := (hGc _ h2).tendsto.comp h1
    have h4 : Tendsto (fun t => G (c.run (sig t))) l (𝓝 (pt s)) :=
      hlim.congr fun t => ((hτ t).2).symm
    have h5 : G (c.run u) = pt s := tendsto_nhds_unique h3 h4
    rw [huv, ← (hroom v hv).2] at h5
    have h6 : packedC (f.liftMap v) = (s:ℂ) := OnePoint.coe_injective h5
    have h7 := congrArg Complex.re h6
    have h8 : (packedC (f.liftMap v)).re = IGBlueprint.squeeze (f.liftMap v).re := by
      simp [packedC]
    rw [h8, Complex.ofReal_re] at h7
    have h9 := abs_squeeze_lt (f.liftMap v).re
    rw [h7, hs] at h9
    exact lt_irrefl _ h9
  have hft : ∀ v ∈ H, (v ∈ c.finiteTrace ↔ f.liftMap v ∈ range β) := by
    intro v hv
    constructor
    · rintro ⟨u, hu, huv⟩
      have h0 : (0:ℝ) < u := by
        rcases eq_or_lt_of_le hu.1 with h | h
        swap
        · exact h
        exfalso
        have hτbot : Tendsto τ atBot atBot := by
          refine tendsto_atBot.2 fun b => ?_
          obtain ⟨t0, ht0⟩ := hτs b
          filter_upwards [eventually_le_atBot t0] with t ht
          exact ht0 ▸ hτm.monotone ht
        refine hend atBot ⟨u, hu⟩ (-1) (by norm_num) ?_ ?_ v hv ?_
        · have e : (⟨u, hu⟩ : unitInterval) = 0 := Subtype.ext h.symm
          rw [e]
          exact off_sig_bot
        · exact tendsto_packed (by norm_num) tendsto_squeeze_atBot (hβ.lo.comp hτbot)
        · simpa [Curve.run] using huv
      have h1 : u < 1 := by
        rcases eq_or_lt_of_le hu.2 with h | h
        swap
        · exact h
        exfalso
        have hτtop : Tendsto τ atTop atTop := by
          refine tendsto_atTop.2 fun b => ?_
          obtain ⟨t0, ht0⟩ := hτs b
          filter_upwards [eventually_ge_atTop t0] with t ht
          exact ht0 ▸ hτm.monotone ht
        refine hend atTop ⟨u, hu⟩ 1 (by norm_num) ?_ ?_ v hv ?_
        · have e : (⟨u, hu⟩ : unitInterval) = 1 := Subtype.ext h
          rw [e]
          exact off_sig_top
        · exact tendsto_packed (by norm_num) tendsto_squeeze_atTop (hβ.hi.comp hτtop)
        · simpa [Curve.run] using huv
      set t := logit u with ht
      have hsig : sig t = ⟨u, hu⟩ := Subtype.ext (sig_logit h0 h1)
      have h2 := (hτ t).2
      have h3 : c.run (sig t) = pt v := by
        rw [hsig]
        simpa [Curve.run] using huv
      rw [h3, ← (hroom v hv).2] at h2
      exact ⟨τ t, (packed_injective h2).symm⟩
    · rintro ⟨s, hs⟩
      obtain ⟨t, ht⟩ := hτs s
      obtain ⟨h1, h2⟩ := hτ t
      rw [ht, hs, (hroom v hv).2] at h2
      have h3 : c.run (sig t) = pt v := hbij.injOn h1 (hhalf v hv) h2
      exact ⟨sig t, (sig t).2, h3⟩
  set E := H \ c.finiteTrace with hE
  have hmem : ∀ v ∈ E, f.liftMap v ∈ Pl ∨ f.liftMap v ∈ Pu := by
    intro v hv
    have h1 : f.liftMap v ∈ upSet β ∪ downSet β :=
      hβcov ▸ fun h => hv.2 ((hft v hv.1).2 h)
    have h2 := (hroom v hv.1).1
    rcases h1 with h | h
    · exact Or.inr ⟨h, h2.2⟩
    · exact Or.inl ⟨h2.1, h⟩
  have hnot : ∀ v ∈ H, f.liftMap v ∈ Pl ∨ f.liftMap v ∈ Pu → v ∈ E := by
    intro v hv h
    refine ⟨hv, fun hvt => ?_⟩
    have h1 : f.liftMap v ∈ (range β)ᶜ := by
      rw [← hβcov]
      rcases h with h | h
      · exact Or.inr h.2
      · exact Or.inl h.1
    exact h1 ((hft v hv).1 hvt)
  -- continuity of the chart and of its inverse
  have hLc : ContinuousOn f.liftMap H := by
    have h1 : ContinuousOn (fun v => G (pt v)) H :=
      hGc.comp OnePoint.continuous_coe.continuousOn hhalf
    intro v hv
    have h2 : Tendsto (fun u => packed (f.liftMap u)) (𝓝[H] v) (𝓝 (packed (f.liftMap v))) := by
      rw [(hroom v hv).2]
      refine (h1 v hv).tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact ((hroom u hu).2).symm
    exact off_unpack_tendsto h2
  set g := InverseOn G (closure half) with hg
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hgc : ContinuousOn g (closure f.room) := by
    rw [← hbij.image_eq]
    exact N14_1.continuousOn_inverseOn hK hGc hbij.injOn
  set I : ℂ → ℂ := fun u => value (g (packed u)) with hI
  have hgl : ∀ v ∈ H, g (G (pt v)) = pt v := by
    intro v hv
    obtain ⟨h1, h2⟩ := N14_1.inverseOn_spec (f := G) (K := closure half)
      (mem_image_of_mem G (hhalf v hv))
    exact hbij.injOn h1 (hhalf v hv) h2
  have hIl : ∀ v ∈ H, I (f.liftMap v) = v := by
    intro v hv
    have h1 : g (packed (f.liftMap v)) = pt v := by
      rw [(hroom v hv).2]
      exact hgl v hv
    change value (g (packed (f.liftMap v))) = v
    rw [h1]
    rfl
  have hIc : ContinuousOn I S0 := by
    have h1 : ContinuousOn (fun u => g (packed u)) S0 := by
      refine hgc.comp continuous_packed.continuousOn fun u hu => ?_
      exact subset_closure (mem_image_of_mem packed (hdom.symm ▸ hu))
    have h2 : ∀ u ∈ S0, g (packed u) = pt (I u) := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := hsurj u hu
      rw [hIl v hv, (hroom v hv).2]
      exact hgl v hv
    intro u hu
    have h3 : ContinuousWithinAt (fun u => (pt (I u) : Sph)) S0 u :=
      (h1 u hu).congr (fun y hy => (h2 y hy).symm) (h2 u hu).symm
    exact OnePoint.isOpenEmbedding_coe.isInducing.continuousWithinAt_iff.2 h3
  -- the component is the preimage of one pocket
  obtain ⟨v0, hv0, hDv⟩ := hD
  have hDE : D ⊆ E := hDv ▸ connectedComponentIn_subset _ _
  have hv0D : v0 ∈ D := hDv ▸ mem_connectedComponentIn hv0
  have hDc : IsPreconnected (f.liftMap '' D) := by
    refine (hDv ▸ isPreconnected_connectedComponentIn).image _ (hLc.mono ?_)
    exact hDE.trans diff_subset
  have hPlo : IsOpen Pl := hUαo.inter hDβo
  have hPuo : IsOpen Pu := hUβo.inter hD1o
  have hPd : Disjoint Pl Pu :=
    disjoint_left.2 fun u h1 h2 => disjoint_left.1 hDβd h2.1 h1.2
  have hDsub : f.liftMap '' D ⊆ Pl ∪ Pu := by
    rintro _ ⟨v, hv, rfl⟩
    exact hmem v (hDE hv)
  have hPlS : Pl ⊆ S0 := fun v hv => ⟨hv.1, hDβ1 hv.2⟩
  have hPuS : Pu ⊆ S0 := fun v hv => ⟨hUβα hv.1, hv.2⟩
  have key : ∀ Q : Set ℂ, IsConnected Q → Q ⊆ S0 → (Q = Pl ∨ Q = Pu) →
      f.liftMap '' D ⊆ Q → f.liftMap '' D = Q := by
    intro Q hQ hQS hQP hsub
    refine Subset.antisymm hsub fun u hu => ?_
    have h1 : IsPreconnected (I '' Q) := hQ.isPreconnected.image _ (hIc.mono hQS)
    have h2 : I '' Q ⊆ E := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hsurj y (hQS hy)
      rw [hIl v hv]
      refine hnot v hv ?_
      rcases hQP with h | h
      · exact Or.inl (h ▸ hy)
      · exact Or.inr (h ▸ hy)
    have h3 : v0 ∈ I '' Q :=
      ⟨f.liftMap v0, hsub (mem_image_of_mem _ hv0D), hIl v0 (hDE hv0D).1⟩
    have h4 : I '' Q ⊆ D := hDv ▸ h1.subset_connectedComponentIn h3 h2
    obtain ⟨v, hv, rfl⟩ := hsurj u (hQS hu)
    exact ⟨v, h4 ⟨_, hu, hIl v hv⟩, rfl⟩
  rcases hDc.subset_or_subset hPlo hPuo hPd hDsub with h | h
  · exact key Pl hl hPlS (Or.inl rfl) h
  exfalso
  have h1 := key Pu hu hPuS (Or.inr rfl) h
  -- the positive bank is the lower line
  have h2 : G (realPt r) ∈ packed '' range α := by
    rw [hbank]
    exact mem_image_of_mem G ⟨r, by simp [Side.ray, Side.sign, hr], rfl⟩
  obtain ⟨_, ⟨s, rfl⟩, h3⟩ := h2
  have hrh : (realPt r : Sph) ∈ closure half := by
    have h4 : (r:ℂ) ∈ closure H := closure_mono (hDE.trans diff_subset) hrD
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt h4)
  have h4 : G (realPt r) ∈ closure (packed '' Pu) := by
    have h5 : MapsTo (fun v : ℂ => G (pt v)) D (packed '' Pu) := by
      intro v hv
      exact ⟨f.liftMap v, h (mem_image_of_mem _ hv), (hroom v (hDE hv).1).2⟩
    have h6 : ContinuousWithinAt (fun v : ℂ => G (pt v)) D r := by
      refine (hGc _ hrh).comp (f := fun v : ℂ => (pt v : Sph))
        OnePoint.continuous_coe.continuousWithinAt fun v hv => ?_
      exact hhalf v (hDE hv).1
    exact h6.mem_closure hrD h5
  rw [← h3] at h4
  have h5 := mem_closure_of_packed h4
  have h6 : α s ∈ downSet β := hαd (mem_range_self s)
  have h7 : closure Pu ⊆ (downSet β)ᶜ :=
    closure_minimal (fun u hu hu' => disjoint_left.1 hDβd hu.1 hu') hDβo.isClosed_compl
  exact h7 h5 h6

variable {Ω : Type} [MeasurableSpace Ω]

/-- Off the closed disk window lies the other pocket of the chord. -/
theorem off_window (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Sample k P z h L R H γ)
    (h28_3 : ∀ (k α β : ℝ), flowing k → -chi k < α →
      let p := Seed.flow k α β
      p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
      ∀ U m, properData U m → ProperGraph p U m ∧
        ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U)
    (h29_7 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
      Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1)))
    (h29_8 : ∀ {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray),
      flowing k → -chi k < α → 0 ≤ θ 0 → θ 0 < θ 1 →
      θ 1 < (Seed.flow k α β).r/chi k →
      let p := Seed.flow k α β
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      let B := fun x => (X x).companion (γ x 1)
      (∀ h, conicPair p P θ h γ →
        Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
        Conditional P A (fun x => (B x,(X x).groundField p (h x))) (LensGraphs p (θ 0) (θ 1))) ∧
      (∀ (U : Window) m (h : Ω → Fld U), properData U m →
        RayFamily (.proper U m) p P (fun _ => 0) θ h γ →
          ∀ᵐ x ∂P, properLensGraph p (θ 0) (θ 1) (h x) (X x) (γ x 1)))
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (hfull : ∀ᵐ x ∂P, ∃ f : Lens, f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled) (w : ℂ)
    (q : Side → Ray × Curve → Pocket) (hq : Selection P k γ q) :
    ∀ᵐ x ∂rightEvent k P z h w,
      win (closure (points ((rightLens k z w L R x).window z)))ᶜ =
        win ((fun v => v + z) '' ((fullLens k (rayA γ x)).project ''
          points (q .right (rayA γ x, chordT k γ x)).dom)) := by
  haveI := S.hp
  set J := rightEvent k P z h w with hJ
  have haeJ : ∀ p : Ω → Prop, (∀ᵐ x ∂P, p x) → ∀ᵐ x ∂J, p x := fun p hp =>
    ae_mono Measure.restrict_le_self hp
  have hmemw : ∀ᵐ x ∂J, w ∈ points ((ordinaryContour k (h x)).openSide z .right) := by
    have hm : NullMeasurableSet
        {x | w ∈ points ((ordinaryContour k (h x)).openSide z .right)} P := by
      obtain ⟨-, fV, hfV, hfVe⟩ := hs.1 .right
      change ∀ᵐ x ∂P, fV (wallData L R x) = (ordinaryContour k (h x)).openSide z .right at hfVe
      have hdP : AEMeasurable (wallData L R) P := (hs.1 .right).1
      have h1 : NullMeasurableSet {x | w ∈ points (fV (wallData L R x))} P :=
        (hfV.comp_aemeasurable hdP).nullMeasurableSet_preimage (off_window_mem w)
      refine h1.congr ?_
      filter_upwards [hfVe] with x hx
      change (w ∈ points (fV (wallData L R x))) =
        (w ∈ points ((ordinaryContour k (h x)).openSide z .right))
      rw [hx]
    exact ae_restrict_mem₀ hm
  have hsep := Separated_nested k P z h L R h28_3
    (fun p P θ h γ a b c d => Lib.N29_5.n29_5_link p P θ h γ a b c d)
    h29_7 h29_8 S.hk S.hu S.hp S.hl S.hr
  have hgap := full_gap k P z h L R H γ S h29_7
  filter_upwards [hmemw, haeJ _ hsep, haeJ _ hgap, haeJ _ hfull, haeJ _ S.hae, haeJ _ S.hg,
    haeJ _ hq.2] with x hw hsx hgx hfx hix hgx' hqx
  set A := planeBranch z (L x) with hA
  set B := planeBranch z (R x) with hB
  obtain ⟨hAs, hBs, hAB, hAst, hBst, hAf, hBf, hNa, hNb, hAt, hBt, hin0⟩ := hsx
  obtain ⟨hgc, -, hsh, hex, -⟩ := hgx
  set α : ℝ → ℂ := Ray.logPath ⊤ (L x).ground with hα
  set β0 : ℝ → ℂ := Ray.logPath ⊤ ((L x).companion (R x)) with hβ0
  set β : ℝ → ℂ := turnLine β0 1 with hβ
  have hline : ∀ a : Ray, NiceRay a → N29_1.ProperLine (Ray.logPath ⊤ a) := fun a ha =>
    ⟨ha.1, fun s t hst => ha.2.2.2.1 (congrArg Complex.exp hst), ha.2.1, ha.2.2.1⟩
  have hαl : N29_1.ProperLine α := hline _ hNa
  have hβ0l : N29_1.ProperLine β0 := hline _ hNb
  have hβl : N29_1.ProperLine β := properLine_turn hβ0l 1
  have hdeck : ∀ v : ℂ, deck 1 v = v + ((1:ℤ):ℂ) * (fullTurn * Complex.I) := by
    intro v
    unfold deck
    push_cast
    ring
  have hr0 : (sheets (fp k) (π/2) (L x).ground 0).pos = α := by
    funext t
    rw [sheets_pos, deck_zero]
  have hr1 : (sheets (fp k) (π/2) (L x).ground 1).pos = turnLine α 1 := by
    funext t
    rw [sheets_pos, hdeck]
    rfl
  have hgapeq : gapOf (fp k) (π/2) (L x).ground = upSet α ∩ downSet (turnLine α 1) := by
    unfold gapOf Passage.gapRegion Passage.above Passage.below
    rw [hr0, hr1]
    rfl
  have hin : ∀ t, β t ∈ upSet α ∩ downSet (turnLine α 1) := by
    intro t
    have h1 := hin0 t
    rw [N27_1.TurnShift.logPath_addIndex, hdeck] at h1
    have h2 : β t ∈ gapOf (fp k) (π/2) (L x).ground := h1
    rwa [hgapeq] at h2
  have hup : range β ⊆ upSet α := by
    rintro _ ⟨t, rfl⟩
    exact (hin t).1
  have hdn : range β ⊆ downSet (turnLine α 1) := by
    rintro _ ⟨t, rfl⟩
    exact (hin t).2
  have hBt' : B.trace = insert (pt z) (insert pole
      (range fun t => pt (Complex.exp (β t) + z))) := by
    have e : (fun t => pt (Complex.exp (β t) + z)) = fun t => pt (Complex.exp (β0 t) + z) := by
      funext t
      rw [show β t = β0 t + ((1:ℤ):ℂ) * (fullTurn * Complex.I) from rfl, exp_turn]
    rw [e]
    exact hBt
  obtain ⟨hPl, hPu, hinj, hcompl⟩ := off_pockets hαl hβl hup hdn z A B hAs hBs hAst hBst hAf hBf
    hAB hAt hBt'
  -- the disk window at `w`
  set Pu := upSet β ∩ downSet (turnLine α 1) with hPudef
  have hrA : rayA γ x = (L x).ground := hix.1
  have hVset : points ((rightLens k z w L R x).window z) =
      (fun v => v + z) '' (Complex.exp '' Pu) := by
    obtain ⟨l0, hl0a, hl0s⟩ := hgx'.1
    have hl0w := (hgx'.2 l0 hl0a).1
    have hex0 : ∃ l : Lens, l.atWalls k (wallData L R x) .right ∧ l.scaled ∧
        w - z ∈ l.physical := by
      refine ⟨l0, hl0a, hl0s, ?_⟩
      have h1 : w ∈ points (l0.window z) := by rw [hl0w]; exact hw
      have h2 := interior_subset (show w ∈ interior ((fun v => v + z) '' l0.physical) from h1)
      obtain ⟨y, hy, rfl⟩ := h2
      simpa using hy
    have hspec := Classical.epsilon_spec hex0
    set l := rightLens k z w L R x with hl
    change l.atWalls k (wallData L R x) .right ∧ l.scaled ∧ w - z ∈ l.physical at hspec
    obtain ⟨⟨-, ⟨y, hy, hly⟩, -⟩, -⟩ := hspec.1
    set B0 := (incidentPair k (wallData L R x) .right).1 with hB0
    set A0 := (incidentPair k (wallData L R x) .right).2 with hA0
    have hB0p : B0.pos = β0 := by
      funext t
      change (sheets (fp k) (-π/2) ((L x).companion (R x)) 0).pos t = β0 t
      rw [sheets_pos, deck_zero]
    have hA0p : A0.pos = α := hr0
    have hG : B0.gapRegion A0 = (fun v => v + ((-1:ℤ):ℂ) * (fullTurn * Complex.I)) '' Pu := by
      unfold Passage.gapRegion Passage.above Passage.below
      rw [hB0p, hA0p]
      have e : ∀ v : ℂ, v + ((-1:ℤ):ℂ) * (fullTurn * Complex.I) +
          ((1:ℤ):ℂ) * (fullTurn * Complex.I) = v := fun v => by push_cast; ring
      have h1 : ∀ v : ℂ, (v + ((1:ℤ):ℂ) * (fullTurn * Complex.I) ∈ upSet β ↔ v ∈ upSet β0) :=
        fun v => upSet_turn hβ0l 1 v
      have h2 : ∀ v : ℂ, (v + ((1:ℤ):ℂ) * (fullTurn * Complex.I) ∈ downSet (turnLine α 1) ↔
          v ∈ downSet α) := fun v => off_downSet_turn hαl 1 v
      ext v
      constructor
      · intro hv
        refine ⟨v + ((1:ℤ):ℂ) * (fullTurn * Complex.I), ⟨(h1 v).2 hv.1, (h2 v).2 hv.2⟩, ?_⟩
        push_cast
        ring
      · rintro ⟨u, hu, rfl⟩
        refine ⟨(h1 _).1 ?_, (h2 _).1 ?_⟩
        · rw [e]; exact hu.1
        · rw [e]; exact hu.2
    have hGc : IsPreconnected (B0.gapRegion A0) := by
      rw [hG]
      exact hPu.isPreconnected.image _ (by fun_prop)
    have hdom : points l.dom = B0.gapRegion A0 :=
      hly.trans (hGc.connectedComponentIn hy)
    have hphys : l.physical = Complex.exp '' Pu := by
      unfold Lens.physical
      rw [hdom, hG, image_image]
      exact image_congr fun v _ => exp_turn v (-1)
    have hopen : IsOpen ((fun v => v + z) '' (Complex.exp '' Pu)) := by
      have hPuo : IsOpen Pu := by
        obtain ⟨h1, -⟩ := hβl.sides'
        obtain ⟨-, h2, -⟩ := (properLine_turn hαl 1).sides'
        exact h1.inter h2
      exact (Homeomorph.addRight z).isOpenMap _ (Complex.isOpenMap_exp _ hPuo)
    change interior ((fun v => v + z) '' l.physical) = _
    rw [hphys, hopen.interior_eq]
  -- the pocket of the chord
  set f := fullLens k (rayA γ x) with hf
  have hfspec : f.based (fp k) (π/2) (rayA γ x) ∧ f.scaled := Classical.epsilon_spec hfx
  obtain ⟨⟨hfv, ⟨y0, hy0, hfd⟩, hwalls⟩, -⟩ := hfspec.1
  have hfc := hex f hfspec.1
  have hfdom : points f.dom = upSet α ∩ downSet (turnLine α 1) := by
    have h1 : (sheets (fp k) (π/2) (rayA γ x) 0).gapRegion (sheets (fp k) (π/2) (rayA γ x) 1) =
        upSet α ∩ downSet (turnLine α 1) := by
      rw [hrA]
      exact hgapeq
    have h2 : IsPreconnected (upSet α ∩ downSet (turnLine α 1)) := by
      have h3 := hgc.isPreconnected
      rwa [hrA, hgapeq] at h3
    rw [h1] at hfd hy0
    exact hfd.trans (h2.connectedComponentIn hy0)
  have hbank : packed '' range α = bank f.chart .right := by
    have h1 := hwalls.2.2.1
    have hs0 : (sheets (fp k) (π/2) (rayA γ x) 0).pos = α := by
      rw [hrA]
      exact hr0
    have hpl : ProperLine (sheets (fp k) (π/2) (rayA γ x) 0) := by
      exact ⟨by rw [hs0]; exact hαl.cont, by rw [hs0]; exact hαl.inj,
        by rw [hs0]; exact hαl.lo, by rw [hs0]; exact hαl.hi⟩
    set s0 := sheets (fp k) (π/2) (rayA γ x) 0 with hs0def
    have h2 : (s0.packedLine).between f.entry f.exit = s0.packedLine := by
      rw [hfc.1, hfc.2, ← packedLine_start hpl, ← packedLine_finish hpl]
      exact between_ends (packedLine_simple hpl)
    rw [h2, packedLine_openTrace hpl, hs0] at h1
    exact h1
  have hrB : Ray.logPath ⊤ (rayB γ x) = β := by
    funext t
    have h1 : rayB γ x = Ray.addIndex ((L x).companion (R x)) 1 := hix.2.1
    rw [h1, N27_1.TurnShift.logPath_addIndex, hdeck]
    rfl
  have hqr := (hqx .right)
  set Q := q .right (rayA γ x, chordT k γ x) with hQ
  obtain ⟨hof, hside⟩ := hqr
  have hD := hof.2.2.2.1
  have hbase := hof.2.2.2.2.2.1
  have hstrip := hof.2.2.2.2.1
  obtain ⟨r, hr, hrD⟩ : ∃ r : ℝ, 0 < r ∧ (r:ℂ) ∈ closure (points Q.dom) := by
    have h1 : Q.chart (realPt 1) ∈ Q.base := by
      unfold Pocket.base
      rw [hside]
      exact mem_image_of_mem _ ⟨1, by simp [Side.ray, Side.sign], rfl⟩
    have h2 := hbase h1
    rw [hside] at h2
    obtain ⟨r, hr, hrq⟩ := h2
    have hr0' : 0 < r := by simpa [Side.ray, Side.sign] using hr
    refine ⟨r, hr0', ?_⟩
    have h3 : (realPt 1 : Sph) ∈ closure half := by
      have h4 : (1:ℂ) ∈ closure IGBlueprint.H := by
        change (1:ℂ) ∈ closure {v : ℂ | 0 < v.im}
        rw [Complex.closure_setOf_lt_im]
        simp
      exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt h4)
    have h5 : Q.chart (realPt 1) ∈ closure (onSphere Q.dom) := by
      have h6 := hstrip.1.1
      have h7 : ContinuousWithinAt Q.chart half (realPt 1) :=
        (h6.2 _ h3).mono subset_closure
      exact h7.mem_closure h3 h6.1.2.2.1.mapsTo
    rw [← hrq] at h5
    have h8 : (pt (r:ℂ) : Sph) ∈ closure (pt '' points Q.dom) := h5
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
    exact h8
  have hb : ProperLine (sheets (fp k) (3*π/2) (rayB γ x) 0) := hsh _
  have himg := off_chart (fp k) (3*π/2) f (rayB γ x) hαl hβl hup hdn hfv hfc.1 hfc.2 hfdom hbank
    hb hrB hPl hPu (points Q.dom) hD r hr hrD
  have hproj : f.project '' points Q.dom = Complex.exp '' (upSet α ∩ downSet β) := by
    unfold Lens.project
    rw [image_comp, himg]
  rw [hVset, hproj]
  congr 1
  have h1 : closure ((fun v => v + z) '' (Complex.exp '' Pu)) =
      (fun v => v + z) '' closure (Complex.exp '' Pu) :=
    ((Homeomorph.addRight z).image_closure _).symm
  rw [h1, ← hcompl]
  exact ((Homeomorph.addRight z).toEquiv.image_compl _).symm

end IGBlueprint.Lib.N34_3

end
