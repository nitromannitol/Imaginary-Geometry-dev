import IGBlueprint.Lib.N78_KmcMax

/-!
# Node 78.1, convergence of the means: along all times

`pair_lim`: for a test in a compact connected set `K` the tested means converge, along ALL times before the closing time, on the event
that `K` is off the path. Between two stops of the sequence which announces the closing time the tested means are read on dyadic
grids; there they are a martingale (`N4_5ZN.condExp_stop`), and Doob's inequality (`grid_max`) bounds their oscillation by an `L¹`
distance which tends to zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Kmc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Kmv
open IGBlueprint.Lib.N4_5ClosingMean IGBlueprint.Lib.N4_5L IGBlueprint.Lib.N4_5CompactMeanLimit
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N18_1Fin (toClose)

local notation "QH" => QuantumZipper.H

/-- The tested mean at the time `s`. -/
def pr (k : ℝ) (w : Word) (a : Stage) (Φ : HTest) (s : ℝ≥0) : ℝ := ∫ z, N4_5W.stageMean k w a s z * Φ z

/-- The means are jointly continuous up to a time before the lifetime, off the hull. -/
theorem mean_cont {k : ℝ} {w : Word} {a : Stage} (hF : Facts w a) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life) (h0 : 0 < s) {K : Set ℂ}
    (hKH : K ⊆ QH) (hK : ∀ z ∈ K, z ∉ QuantumZipper.fwdHull (drv a) s) :
    ContinuousOn (fun q : ℝ≥0 × ℂ => N4_5W.stageMean k w a q.1 q.2) (Iic s ×ˢ K) := by
  have hF' := stop_facts hF hs
  have hdom : K ⊆ N6_4Fin.dom (RootData.stopped a s).toDrive.realDriver s := fun z hz =>
    ⟨hKH hz, fun h => hK z hz ((hull_stop hF (le_refl s)).subset h)⟩
  exact ((N7_3Fin.contOn_mean (k := k) hF' rfl h0).mono (prod_mono_right hdom)).congr fun q hq => (stageMean_stop a hq.1 q.2).symm

/-- Joint continuity on a compact set gives continuity from the left of the tested values. -/
theorem left_cont {f : ℝ≥0 → ℂ → ℝ} {s : ℝ≥0} (Φ : HTest) (hc : ContinuousOn (fun q : ℝ≥0 × ℂ => f q.1 q.2) (Iic s ×ˢ tsupport Φ)) :
    Tendsto (fun t => ∫ z, f t z * Φ z) (𝓝[Iic s] s) (𝓝 (∫ z, f s z * Φ z)) := by
  have hK : IsCompact (Iic s ×ˢ tsupport Φ) := by
    have e : Iic s = Icc 0 s := by ext x; simp
    rw [e]
    exact isCompact_Icc.prod Φ.hasCompactSupport.isCompact
  have hu := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hc)
  have hsl : ∀ t ∈ Iic s, ContinuousOn (f t) (tsupport Φ) := fun t ht =>
    hc.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨ht, hz⟩
  refine N4_5ZM.tendsto_pair Φ (eventually_nhdsWithin_of_forall hsl) (hsl s (mem_Iic.2 le_rfl)) (Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, h⟩ := hu ε hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hδ)] with t ht htδ z hz
  refine h (s, z) ⟨mem_Iic.2 le_rfl, hz⟩ (t, z) ⟨ht, hz⟩ ?_
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
  exact htδ

/-- The tested mean is continuous from the left in time, off the hull. -/
theorem pr_cont {k : ℝ} {w : Word} {a : Stage} (hF : Facts w a) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life) (h0 : 0 < s) (Φ : HTest)
    (hΦ : ∀ z ∈ tsupport Φ, z ∉ QuantumZipper.fwdHull (drv a) s) : Tendsto (pr k w a Φ) (𝓝[Iic s] s) (𝓝 (pr k w a Φ s)) :=
  left_cont Φ (mean_cont hF hs h0 Φ.tsupport_subset hΦ)

/-- The dyadic times between two stops. -/
def grd (x y : ℝ≥0∞) (n i : ℕ) : ℝ≥0∞ := max x (min (((i : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) y)

theorem grd_zero (x y : ℝ≥0∞) (n : ℕ) : grd x y n 0 = x := by simp [grd]

theorem grd_mono (x y : ℝ≥0∞) (n i : ℕ) : grd x y n i ≤ grd x y n (i + 1) := by
  refine max_le_max le_rfl (min_le_min (ENNReal.coe_le_coe.2 ?_) le_rfl)
  gcongr
  exact Nat.le_succ i

theorem grd_le {x y : ℝ≥0∞} (h : x ≤ y) (n i : ℕ) : grd x y n i ≤ y := max_le h (min_le_right _ _)

/-- The dyadic times approach every time between the stops from the left. -/
theorem grd_lim {x s : ℝ≥0} (hx : x ≤ s) {y : ℕ → ℝ≥0∞} (hy : ∀ᶠ n in atTop, (s : ℝ≥0∞) ≤ y n) :
    Tendsto (fun n : ℕ => (grd x (y n) n ⌊s * 2 ^ n⌋₊).toNNReal) atTop (𝓝[Iic s] s) ∧ ∀ᶠ n : ℕ in atTop, ⌊s * 2 ^ n⌋₊ ≤ n * 2 ^ n := by
  have hp : ∀ n : ℕ, (0 : ℝ≥0) < 2 ^ n := fun n => by positivity
  have h1 : ∀ n : ℕ, ((⌊s * 2 ^ n⌋₊ : ℕ) : ℝ≥0) / 2 ^ n ≤ s := fun n =>
    (div_le_iff₀ (hp n)).2 (Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ s * 2 ^ n))
  have h2 : ∀ n : ℕ, s ≤ ((⌊s * 2 ^ n⌋₊ : ℕ) : ℝ≥0) / 2 ^ n + (1 / 2) ^ n := fun n => by
    have h3 := (Nat.lt_floor_add_one (s * 2 ^ n)).le
    rw [one_div_pow, ← add_div, le_div_iff₀ (hp n)]
    exact h3
  have he : ∀ᶠ n in atTop, (grd x (y n) n ⌊s * 2 ^ n⌋₊).toNNReal = max x (((⌊s * 2 ^ n⌋₊ : ℕ) : ℝ≥0) / 2 ^ n) := by
    filter_upwards [hy] with n hn
    unfold grd
    rw [min_eq_left ((ENNReal.coe_le_coe.2 (h1 n)).trans hn), ← ENNReal.coe_max, ENNReal.toNNReal_coe]
  refine ⟨tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩, ?_⟩
  · refine Tendsto.congr' (EventuallyEq.symm he) ?_
    have h4 : Tendsto (fun n : ℕ => s - (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 (s - 0)) :=
      tendsto_const_nhds.sub (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.half_lt_self one_ne_zero))
    rw [tsub_zero] at h4
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h4 tendsto_const_nhds
      (fun n => (tsub_le_iff_right.2 (h2 n)).trans (le_max_right _ _)) fun n => max_le hx (h1 n)
  · filter_upwards [he] with n hn
    rw [hn]
    exact max_le hx (h1 n)
  · filter_upwards [eventually_ge_atTop ⌈s⌉₊] with n hn
    refine Nat.floor_le_of_le ?_
    push_cast
    gcongr
    exact (Nat.le_ceil s).trans (by exact_mod_cast hn)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- **The oscillation after a stop.** -/
theorem osc_le (hk : 0 < k) (hw : w.ready) (hC : SignedCoupling k w P F X B h) (hfa : ∀ᵐ ω ∂P, Facts w (X ω))
    (r : RecordedDrive w X) {τ : ℕ → Ω → ℝ≥0∞} (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n))
    (hτm : ∀ n, τ n ≤ τ (n + 1)) {K : Set ℂ} (hKp : IsPreconnected K) {z₀ : ℂ} (hz₀ : z₀ ∈ K)
    (hτc : ∀ᵐ ω ∂P, (∀ j, τ j ω < closing (X ω) z₀) ∧ Tendsto (fun j => τ j ω) atTop (𝓝 (closing (X ω) z₀)))
    (Φ : HTest) (hΦ : tsupport Φ ⊆ K) {ε : ℝ≥0} (hε : 0 < ε) (j : ℕ) :
    P {ω | K ⊆ offTr (X ω).path ∧ ∃ s : ℝ≥0, τ j ω ≤ s ∧ (s : ℝ≥0∞) < closing (X ω) z₀ ∧
        (ε : ℝ) < |pr k w (X ω) Φ s - pr k w (X ω) Φ (τ j ω).toNNReal|} ≤
      eLpNorm (P[fun ω => h ω Φ | (hτ j).measurableSpace] - P[fun ω => h ω Φ | ⨆ n, (hτ n).measurableSpace]) 1 P / ε := by
  have : IsProbabilityMeasure P := hC.1
  have hmono : Monotone τ := monotone_nat_of_le_succ hτm
  let G (n i : ℕ) : Ω → ℝ≥0∞ := fun ω => grd (τ j ω) (τ (max j n) ω) n i
  have hG (n i : ℕ) : IsStoppingTime (driveInfo P w X r) (G n i) :=
    (hτ j).max ((isStoppingTime_const _ ((i : ℝ≥0) / 2 ^ n)).min (hτ (max j n)))
  have hGm (n i : ℕ) : G n i ≤ G n (i + 1) := fun ω => grd_mono _ _ n i
  have hGle (n i : ℕ) : G n i ≤ τ (max j n) := fun ω => grd_le (hmono (le_max_left j n) ω) n i
  have hG0 (n : ℕ) : G n 0 = τ j := funext fun ω => grd_zero _ _ n
  have hτl : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life := fun n => hτc.mono fun ω hω => (hω.1 n).trans_le (min_le_left _ _)
  have hle : ∀ n, (hτ n).measurableSpace ≤ ⨆ n, (hτ n).measurableSpace := le_iSup fun n => (hτ n).measurableSpace
  have hsup : ⨆ n, (hτ n).measurableSpace ≤ mΩ := iSup_le fun n => (hτ n).measurableSpace_le
  set g := P[fun ω => h ω Φ | ⨆ n, (hτ n).measurableSpace] with hg
  have hms : ∀ {σ σ' : Ω → ℝ≥0∞} (e : σ = σ') (h1 : IsStoppingTime (driveInfo P w X r) σ) (h2 : IsStoppingTime (driveInfo P w X r) σ'),
      h1.measurableSpace = h2.measurableSpace := by
    intro σ σ' e h1 h2
    subst e
    rfl
  -- Doob on each grid
  have hA : ∀ n, P {ω | ∃ i ≤ n * 2 ^ n, (ε : ℝ) ≤ |(P[fun ω => h ω Φ | (hG n i).measurableSpace]) ω -
      (P[fun ω => h ω Φ | (hG n 0).measurableSpace]) ω|} ≤
        eLpNorm (P[fun ω => h ω Φ | (hτ j).measurableSpace] - g) 1 P / ε := fun n => by
    have h1 := grid_max (P := P) (f := fun ω => h ω Φ) (stopFilt (hG n) (hGm n)) (g := g) integrable_condExp
      (fun i => condExp_condExp_of_le (((hG n i).measurableSpace_mono (hτ _) (hGle n i)).trans (hle _)) hsup) ε (n * 2 ^ n)
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 hε.ne')) (Or.inl ENNReal.coe_ne_top), mul_comm, eLpNorm_sub_comm]
    refine h1.trans (le_of_eq ?_)
    have e : ((stopFilt (hG n) (hGm n)) 0 : MeasurableSpace Ω) = (hτ j).measurableSpace := hms (hG0 n) (hG n 0) (hτ j)
    rw [e]
  refine liminf_le hA ?_
  filter_upwards [hfa, hτc, ae_all_iff.2 fun n => ae_all_iff.2 fun i => N4_5ZN.condExp_stop hC hk hw.1 r (hG n i)
    ((hτl (max j n)).mono fun ω hω => (hGle n i ω).trans_lt hω) Φ] with ω hF hc hst
  rintro ⟨hKT, s, hs1, hs2, hs3⟩
  have hsl : (s : ℝ≥0∞) < (X ω).life := hs2.trans_le (min_le_left _ _)
  have hdis : ∀ t : ℝ≥0, (t : ℝ≥0∞) < closing (X ω) z₀ → Disjoint (tsupport Φ) (QuantumZipper.fwdHull (drv (X ω)) t) :=
    fun t ht => (disjoint_hull hF.gen hKp hKT hz₀ ht).mono_left hΦ
  have hfin : τ j ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hs1
  set x := (τ j ω).toNNReal with hx
  have hxe : (x : ℝ≥0∞) = τ j ω := ENNReal.coe_toNNReal hfin
  have hxs : x ≤ s := by rw [← hxe] at hs1; exact ENNReal.coe_le_coe.1 hs1
  have h0 : 0 < s := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have h1 : x = s := le_antisymm hxs (by rw [h0]; exact zero_le)
    rw [h1, sub_self, abs_zero] at hs3
    exact absurd hs3 (not_lt.2 ε.coe_nonneg)
  -- the conditional means at the dyadic stops are the tested means there
  have hval : ∀ n i, (P[fun ω => h ω Φ | (hG n i).measurableSpace]) ω = pr k w (X ω) Φ (G n i ω).toNNReal := fun n i => by
    have h1 : G n i ω < closing (X ω) z₀ := (hGle n i ω).trans_lt (hc.1 _)
    exact hst n i (hdis _ (by rwa [ENNReal.coe_toNNReal (ne_top_of_lt h1)]))
  have hy : ∀ᶠ n in atTop, (s : ℝ≥0∞) ≤ τ (max j n) ω := by
    filter_upwards [hc.2.eventually (lt_mem_nhds hs2)] with n hn
    exact hn.le.trans (hmono (le_max_right j n) ω)
  obtain ⟨hl1, hl2⟩ := grd_lim hxs hy
  have hlim : Tendsto (fun n : ℕ => pr k w (X ω) Φ (G n ⌊s * 2 ^ n⌋₊ ω).toNNReal) atTop (𝓝 (pr k w (X ω) Φ s)) := by
    refine ((pr_cont hF hsl h0 Φ fun z hz => Set.disjoint_left.1 (hdis s hs2) hz).comp hl1).congr fun n => ?_
    show pr k w (X ω) Φ (grd x _ n _).toNNReal = pr k w (X ω) Φ (grd (τ j ω) _ n _).toNNReal
    rw [hxe]
  filter_upwards [((hlim.sub_const (pr k w (X ω) Φ x)).abs).eventually (lt_mem_nhds hs3), hl2] with n h1 h2
  refine ⟨_, h2, ?_⟩
  rw [hval, hval, hG0 n]
  exact h1.le

/-- **The tested means converge along all times before the closing time.** -/
theorem pair_lim (hk : 0 < k) (hw : w.ready) (hC : SignedCoupling k w P F X B h) (hfa : ∀ᵐ ω ∂P, Facts w (X ω))
    (r : RecordedDrive w X) {K : Set ℂ} (hKp : IsPreconnected K) (hKH : K ⊆ QH) {z₀ : ℂ} (hz₀ : z₀ ∈ K)
    (Φ : HTest) (hΦ : tsupport Φ ⊆ K) :
    ∀ᵐ ω ∂P, K ⊆ offTr (X ω).path → ∃ l : ℝ, Tendsto (pr k w (X ω) Φ) (toClose (X ω) z₀) (𝓝 l) := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨R, hRst, hRae⟩ := N2_2.announced_of_coupling hk hw hC r
  obtain ⟨τ, hτ, hτm, σ, -, -, hlim, hσae⟩ := N4_5ZP.exists_close_stop hC (hfa.mono fun _ h => ⟨h.frozen, h.gen⟩) r
    (S := N4_1.runMax R) (N4_1.isStoppingTime_runMax hRst) (fun n ω => N4_1.runMax_mono R ω n.le_succ)
    (fun n => by filter_upwards [hRae] with ω ⟨hm, hl, _⟩; rw [show N4_1.runMax R n ω = R n ω from N4_1.runMax_eq hm n]; exact (hl n).1)
    (by filter_upwards [hRae] with ω ⟨hm, _, ht⟩; simpa only [N4_1.runMax_eq hm] using ht) (hKH hz₀)
  have hτc : ∀ᵐ ω ∂P, (∀ j, τ j ω < closing (X ω) z₀) ∧ Tendsto (fun j => τ j ω) atTop (𝓝 (closing (X ω) z₀)) := by
    filter_upwards [hσae] with ω hω
    exact ⟨by simpa only [closing, ← hω.1] using hω.2, by simpa only [closing, ← hω.1] using hlim ω⟩
  have hL := tendsto_eLpNorm_condExp (μ := P) (ℱ := stopFilt hτ hτm) (fun ω => h ω Φ)
  -- almost surely the oscillation after the stops tends to zero
  have hbad : ∀ m : ℕ, ∀ᵐ ω ∂P, K ⊆ offTr (X ω).path → ∃ j, ∀ s : ℝ≥0, τ j ω ≤ s → (s : ℝ≥0∞) < closing (X ω) z₀ →
      |pr k w (X ω) Φ s - pr k w (X ω) Φ (τ j ω).toNNReal| ≤ 1 / ((m : ℝ) + 1) := fun m => by
    set ε : ℝ≥0 := 1 / ((m : ℝ≥0) + 1) with hε
    have hε0 : 0 < ε := by positivity
    have hεe : (ε : ℝ) = 1 / ((m : ℝ) + 1) := by rw [hε]; push_cast; rfl
    have hL' := ENNReal.Tendsto.div_const hL (Or.inr (ENNReal.coe_ne_zero.2 hε0.ne') : (0 : ℝ≥0∞) ≠ 0 ∨ (ε : ℝ≥0∞) ≠ 0)
    rw [ENNReal.zero_div] at hL'
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto' hL' fun j => ?_) bot_le
    refine (measure_mono fun ω hω => ?_).trans (osc_le hk hw hC hfa r hτ hτm hKp hz₀ hτc Φ hΦ hε0 j)
    simp only [mem_ofPred_eq, Classical.not_imp, not_exists, not_forall, not_le] at hω
    obtain ⟨h1, h2⟩ := hω
    obtain ⟨s, h3, h4, h5⟩ := h2 j
    exact ⟨h1, s, h3, h4, by rwa [hεe]⟩
  have hl0 : ∀ᵐ ω ∂P, 0 < (X ω).life := by
    filter_upwards [hRae] with ω ⟨_, hl, _⟩ using bot_le.trans_lt (hl 0).1
  filter_upwards [ae_all_iff.2 hbad, hfa, hτc, hl0] with ω hb hF hc hl hKT
  have hne : (toClose (X ω) z₀).NeBot := close_neBot hF hl (hKH hz₀)
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨j, hj⟩ := hb m hKT
  have hS : {s : ℝ≥0 | τ j ω ≤ s ∧ (s : ℝ≥0∞) < closing (X ω) z₀} ∈ toClose (X ω) z₀ := by
    have h1 : ∀ᶠ y in 𝓝[<] closing (X ω) z₀, τ j ω ≤ y ∧ y < closing (X ω) z₀ :=
      ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (hc.1 j))).mono fun _ h => le_of_lt h).and self_mem_nhdsWithin
    exact (tendsto_comap (f := fun s : ℝ≥0 => (s : ℝ≥0∞))).eventually h1
  refine ⟨_, image_mem_map hS, ?_⟩
  rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩ _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
  have h1 := hj s hs1 hs2
  have h2 := hj t ht1 ht2
  rw [Real.dist_eq]
  have h3 := abs_sub_le (pr k w (X ω) Φ s) (pr k w (X ω) Φ (τ j ω).toNNReal) (pr k w (X ω) Φ t)
  rw [abs_sub_comm (pr k w (X ω) Φ (τ j ω).toNNReal)] at h3
  linarith

end IGBlueprint.Lib.N78_Kmc
