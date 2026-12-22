import IGBlueprint.LensFields
import IGBlueprint.S29ConesData
import IGBlueprint.Lib.N29_7BranchDefect
import IGBlueprint.Lib.N29_7LensData
import IGBlueprint.Lib.N29_5Link

/-!
# Node 29.7, branches

For one lens incident with the two outer lines, the common argument defect of the three lines is a
full turn. Adding it to the turn of the lens calibrates the lens; rescaling the chart moves a
listed point to the unit circle; on the middle line the calibrated turn is the boundary passage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_7
open IGBlueprint Lib.N29_1 Lib.N29_5

/-! ## Argument lemmas -/

theorem argOf_pos_mul {x r : ℝ} {ζ : ℂ} (hr : 0 < r) : ArgOf x ((r : ℂ) * ζ) ↔ ArgOf x ζ := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hn : ‖(r : ℂ) * ζ‖ = r * ‖ζ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  unfold ArgOf
  rw [hn, Complex.ofReal_mul, mul_assoc]
  exact ⟨fun h => ⟨right_ne_zero_of_mul h.1, mul_left_cancel₀ hr0 h.2⟩,
    fun h => ⟨mul_ne_zero hr0 h.1, congrArg _ h.2⟩⟩

theorem pairLift_add {U : Set ℂ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ} (h : PairLift U f L) (n : ℤ)
    {c : ℝ} (hc : c = n * fullTurn) : PairLift U f (fun z w => L z w + c) := by
  refine ⟨h.1.add continuousOn_const, fun z hz w hw hne => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 z hz w hw hne
  refine ⟨?_, by show L z w + c = L w z + c; rw [h2]⟩
  rw [hc]
  exact (argOf_add_int_mul n).2 h1

/-- Two lifts of the secants of one traversal that agree in the limit are equal. -/
theorem lifts_eq_of_tendsto {J : Set ℝ} (hJ : Convex ℝ J) {v : ℝ → ℂ} {A B : ℝ → ℝ → ℝ}
    (hA : liftedSecants J v A) (hB : liftedSecants J v B) {l : Filter ℝ} [l.NeBot]
    (hbefore : ∀ t ∈ J, ∀ᶠ s in l, s ∈ J ∧ s < t)
    (h : ∀ t ∈ J, Tendsto (fun s => A s t - B s t) l (𝓝 0))
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s < t) : A s t = B s t := by
  have hmem : (s, t) ∈ secantDomain J := ⟨hs, ht, hst⟩
  obtain ⟨n, hn⟩ := Lib.N27_3.argOf_sub (hA.2 _ hmem) (hB.2 _ hmem)
  have heq : EqOn (Function.uncurry A)
      (fun p => Function.uncurry B p + n * fullTurn) (secantDomain J) := by
    refine Lib.N5_3LiftBase.arg_lifts_eqOn (convex_secantDomain hJ).isPreconnected
      (f := fun p => v p.2 - v p.1) hA.1 (hB.1.add continuousOn_const)
      (fun p hp => hA.2 p hp) (fun p hp => (argOf_add_int_mul n).2 (hB.2 p hp)) hmem ?_
    simp only [Function.uncurry]
    linarith
  have hlim : Tendsto (fun u => A u t - B u t) l (𝓝 ((n : ℝ) * fullTurn)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hbefore t ht] with u hu
    have := heq (x := (u, t)) ⟨hu.1, ht, hu.2⟩
    simp only [Function.uncurry] at this
    linarith
  have h0 := tendsto_nhds_unique hlim (h t ht)
  linarith

/-- A positive injective function on an interval that vanishes at the entry increases. -/
theorem lt_of_tendsto_zero {J : Set ℝ} (hJ : Convex ℝ J) {x : ℝ → ℝ} (hc : ContinuousOn x J)
    (hi : InjOn x J) (hpos : ∀ t ∈ J, 0 < x t) {l : Filter ℝ} [l.NeBot]
    (hbefore : ∀ t ∈ J, ∀ᶠ s in l, s ∈ J ∧ s < t) (h0 : Tendsto x l (𝓝 0))
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s < t) : x s < x t := by
  by_contra hcon
  have hgt : x t < x s :=
    lt_of_le_of_ne (not_lt.1 hcon) fun h => hst.ne' (hi ht hs h)
  obtain ⟨r, hr, hrx⟩ := ((hbefore s hs).and (h0.eventually (eventually_lt_nhds (hpos t ht)))).exists
  have hsub : Icc r s ⊆ J := hJ.ordConnected.out hr.1 hs
  obtain ⟨u, hu, hux⟩ := intermediate_value_Icc hr.2.le (hc.mono hsub) ⟨hrx.le, hgt.le⟩
  have := hi (hsub hu) ht hux
  exact absurd hu.2 (not_le.2 (this ▸ hst))

/-! ## The chart of a lens -/

theorem mem_closureHalf {w : ℂ} (hw : w ∈ chartDom) : pt w ∈ closure half :=
  image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hw.1)

theorem zero_mem_closureHalf : pt 0 ∈ closure half := by
  have h : (0 : ℂ) ∈ closure H := by
    refine Metric.mem_closure_iff.2 fun ε hε => ⟨((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · show 0 < (((ε / 2 : ℝ) : ℂ) * Complex.I).im
      simp [hε]
    · rw [dist_zero_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
  exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h)

theorem pole_mem_closureHalf : pole ∈ closure half := by
  have h1 : Tendsto (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have : (fun n : ℕ => ‖(((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I‖) = fun n : ℕ => (n : ℝ) + 1 := by
      funext n
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [this]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ => pt ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I)) atTop (𝓝 pole) := by
    refine OnePoint.tendsto_coe_infty.comp ?_
    rwa [coclosedCompact_eq_cocompact]
  refine mem_closure_of_tendsto h2 (Eventually.of_forall fun n => mem_image_of_mem _ ?_)
  show 0 < ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I).im
  simp
  positivity

/-- The inverse of the chart on the closed half plane. -/
def chartInv (l : Lens) : SphereMap := InverseOn l.chart (closure half)

section Chart
variable {l : Lens} (hb : BijOn l.chart (closure half) (closure l.room))
include hb

theorem chartInv_spec {y : Sph} (hy : y ∈ closure l.room) :
    chartInv l y ∈ closure half ∧ l.chart (chartInv l y) = y := by
  obtain ⟨x, hx, h⟩ := hb.surjOn hy
  exact Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ l.chart x = y) ⟨x, hx, h⟩

theorem chartInv_chart {q : Sph} (hq : q ∈ closure half) : chartInv l (l.chart q) = q := by
  have h := chartInv_spec hb (hb.mapsTo hq)
  exact hb.injOn h.1 hq h.2

theorem continuousOn_chartInv (hc : ContinuousOn l.chart (closure half)) :
    ContinuousOn (chartInv l) (closure l.room) := by
  intro y hy
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have h0 := chartInv_spec hb hy
  refine hK.tendsto_nhds_of_unique_mapClusterPt
    (eventually_mem_nhdsWithin.mono fun z hz => (chartInv_spec hb hz).1) fun q hq hcl => ?_
  have hmap : map (chartInv l) (𝓝[closure l.room] y) ≤ 𝓟 (closure half) :=
    tendsto_principal.2 (eventually_mem_nhdsWithin.mono fun z hz => (chartInv_spec hb hz).1)
  have h1 : MapClusterPt (l.chart q) (𝓝[closure l.room] y) (l.chart ∘ chartInv l) := by
    have h2 : (𝓝[closure half] q ⊓ map (chartInv l) (𝓝[closure l.room] y)).NeBot := by
      rw [nhdsWithin, inf_assoc, inf_eq_right.2 hmap]
      exact hcl
    have h3 : Tendsto l.chart (𝓝[closure half] q ⊓ map (chartInv l) (𝓝[closure l.room] y))
        (𝓝 (l.chart q) ⊓ map l.chart (map (chartInv l) (𝓝[closure l.room] y))) :=
      tendsto_inf.2 ⟨(hc q hq).mono_left inf_le_left, tendsto_map.mono_left inf_le_right⟩
    rw [map_map] at h3
    exact h3.neBot
  have h4 : map (l.chart ∘ chartInv l) (𝓝[closure l.room] y) ≤ 𝓝 y := by
    have e : (l.chart ∘ chartInv l) =ᶠ[𝓝[closure l.room] y] id :=
      eventually_mem_nhdsWithin.mono fun z hz => (chartInv_spec hb hz).2
    rw [map_congr e, map_id]
    exact nhdsWithin_le_nhds
  have h5 : l.chart q = y := eq_of_nhds_neBot (h1.neBot.mono (inf_le_inf_left _ h4))
  exact hb.injOn hq h0.1 (h5.trans h0.2.symm)

/-- Away from the two ends a point of the closed room has a finite nonzero preimage. -/
theorem exists_chartDom_of {y : Sph} (hy : y ∈ closure l.room) (h1 : y ≠ l.entry)
    (h2 : y ≠ l.exit) : ∃ w ∈ chartDom, chartInv l y = pt w ∧ l.chart (pt w) = y := by
  have h := chartInv_spec hb hy
  have hne : chartInv l y ≠ pole := fun e => h2 (by rw [← h.2, e]; rfl)
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hne
  have hw' : chartInv l y = pt w := hw.symm
  refine ⟨w, ⟨?_, fun h0 => h1 ?_⟩, hw', by rw [← hw']; exact h.2⟩
  · have hcl : pt w ∈ closure (pt '' H) := hw' ▸ h.1
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image H]
    exact hcl
  · rw [← h.2, hw', mem_singleton_iff.1 h0]
    rfl

end Chart

/-- What the chart of a lens does on the closed half plane without its two ends. -/
structure ChartData (l : Lens) : Prop where
  bij : BijOn l.chart (closure half) (closure l.room)
  cont : ContinuousOn l.chart (closure half)
  packed_eq : ∀ w ∈ chartDom, l.chart (pt w) = packed (l.liftMap w)
  f_cont : ContinuousOn l.liftMap chartDom
  f_inj : InjOn l.liftMap chartDom

theorem chartData {a b c : Passage} {l : Lens} (cd : CellData l a b c)
    (hb : BijOn l.chart (closure half) (closure l.room))
    (hc : ContinuousOn l.chart (closure half)) : ChartData l := by
  have key : ∀ w ∈ chartDom, ∃ y ∈ diamond, l.chart (pt w) = pt y := by
    intro w hw
    have hq := mem_closureHalf hw
    have hr := hb.mapsTo hq
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 (cd.finite _ hr)
    have hy' : l.chart (pt w) = pt y := hy.symm
    refine ⟨y, cd.inside y (hy' ▸ hr) (fun e => ?_) fun e => ?_, hy'⟩
    · have := hb.injOn hq zero_mem_closureHalf (hy'.trans e)
      exact hw.2 (OnePoint.coe_injective this)
    · exact OnePoint.coe_ne_infty w (hb.injOn hq pole_mem_closureHalf (hy'.trans e))
  have hpk : ∀ w ∈ chartDom, l.chart (pt w) = packed (l.liftMap w) := by
    intro w hw
    obtain ⟨y, hy, he⟩ := key w hw
    have e1 : (pt y : Sph) = packed (diaInv y) := by rw [Lib.N29_5.packed_eq, dia_diaInv hy]
    have e2 : l.liftMap w = diaInv y := by
      show unpack (l.chart (pt w)) = _
      rw [he, e1, unpack_packed]
    rw [he, e2, e1]
  have hval : ∀ w ∈ chartDom, value (l.chart (pt w)) = dia (l.liftMap w) := by
    intro w hw
    rw [hpk w hw, Lib.N29_5.packed_eq]
    rfl
  have hG : ContinuousOn (fun w => value (l.chart (pt w))) chartDom := by
    intro w hw
    have h1 : ContinuousWithinAt (fun u => l.chart (pt u)) chartDom w :=
      (hc (pt w) (mem_closureHalf hw)).comp OnePoint.continuous_coe.continuousWithinAt
        (fun u hu => mem_closureHalf hu)
    have h2 : ContinuousAt value (l.chart (pt w)) := by
      rw [hpk w hw, Lib.N29_5.packed_eq]
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun u => l.chart (pt u)) h2 h1
  have hf : ContinuousOn l.liftMap chartDom := by
    have h : ContinuousOn (fun w => diaInv (value (l.chart (pt w)))) chartDom :=
      continuousOn_diaInv.comp hG fun w hw => by
        rw [hval w hw]
        exact dia_mem _
    refine h.congr fun w hw => ?_
    show l.liftMap w = diaInv (value (l.chart (pt w)))
    rw [hval w hw, diaInv_dia]
  refine ⟨hb, hc, hpk, hf, fun w hw w' hw' h => ?_⟩
  have h1 : l.chart (pt w) = l.chart (pt w') := by rw [hpk w hw, hpk w' hw', h]
  exact OnePoint.coe_injective (hb.injOn (mem_closureHalf hw) (mem_closureHalf hw') h1)

/-! ## One line of the lens -/

/-- The times of a line inside the room. -/
def cutSet (w₁ w₂ : ℝ) : Set ℝ := logistic ⁻¹' Ioo w₁ w₂

/-- The approach of a line to the entry. -/
def entryFilter (w₁ : ℝ) : Filter ℝ := if w₁ = 0 then atBot else 𝓝[>] (logit w₁)

instance entryFilter_neBot (w₁ : ℝ) : (entryFilter w₁).NeBot := by
  unfold entryFilter
  split <;> infer_instance

/-- The chart coordinate of a line. -/
def chartPath (l : Lens) (g : Passage) (t : ℝ) : ℂ := value (chartInv l (packed (g.pos t)))

theorem convex_cutSet (w₁ w₂ : ℝ) : Convex ℝ (cutSet w₁ w₂) :=
  (ordConnected_Ioo.preimage_mono strictMono_logistic.monotone).convex

section Line
variable {l : Lens} {g : Passage} {w₁ w₂ : ℝ} (hl : ChartData l) (hg : ProperLine g.pos)
  (hc : LineCut l g w₁ w₂)
include hc

theorem cutSet_nonempty : (cutSet w₁ w₂).Nonempty := by
  have h1 := hc.lt
  have h2 := hc.m1.1
  have h3 := hc.m2.2
  have hm : (w₁ + w₂) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨logit ((w₁ + w₂) / 2), ?_⟩
  show logistic (logit ((w₁ + w₂) / 2)) ∈ Ioo w₁ w₂
  rw [logistic_logit hm]
  exact ⟨by linarith, by linarith⟩

omit hc in
theorem packed_logistic (t : ℝ) : pt (phi g.pos (logistic t)) = packed (g.pos t) := by
  rw [phi_logistic, Lib.N29_5.packed_eq]

theorem mem_room_iff (t : ℝ) : packed (g.pos t) ∈ closure l.room ↔ logistic t ∈ Icc w₁ w₂ := by
  rw [← packed_logistic (g := g)]
  exact hc.mem _ (Ioo_subset_Icc_self (logistic_mem t))

include hg

theorem path_spec {t : ℝ} (ht : t ∈ cutSet w₁ w₂) (hl : ChartData l) :
    chartPath l g t ∈ chartDom ∧ chartInv l (packed (g.pos t)) = pt (chartPath l g t) ∧
      l.chart (pt (chartPath l g t)) = packed (g.pos t) := by
  have hmem : packed (g.pos t) ∈ closure l.room :=
    (mem_room_iff hc t).2 (Ioo_subset_Icc_self ht)
  have hu : logistic t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (logistic_mem t)
  have h1 : packed (g.pos t) ≠ l.entry := by
    rw [hc.entry, ← packed_logistic (g := g)]
    exact fun h => ht.1.ne' (injOn_phi hg hu hc.m1 (OnePoint.coe_injective h))
  have h2 : packed (g.pos t) ≠ l.exit := by
    rw [hc.exit, ← packed_logistic (g := g)]
    exact fun h => ht.2.ne (injOn_phi hg hu hc.m2 (OnePoint.coe_injective h))
  obtain ⟨w, hw, e1, e2⟩ := exists_chartDom_of hl.bij hmem h1 h2
  have e : chartPath l g t = w := by
    unfold chartPath
    rw [e1]
    rfl
  rw [e]
  exact ⟨hw, e1, e2⟩

include hl

theorem path_eq {t : ℝ} (ht : t ∈ cutSet w₁ w₂) : l.liftMap (chartPath l g t) = g.pos t := by
  show unpack (l.chart (pt (chartPath l g t))) = g.pos t
  rw [(path_spec hg hc ht hl).2.2, unpack_packed]

/-- A point of the closed half plane whose image lies on the line is on its chart path. -/
theorem path_hit {w : ℂ} (hw : w ∈ chartDom) {s : ℝ} (h : l.liftMap w = g.pos s) :
    s ∈ cutSet w₁ w₂ ∧ chartPath l g s = w := by
  have hq := mem_closureHalf hw
  have hch : l.chart (pt w) = packed (g.pos s) := by rw [hl.packed_eq w hw, h]
  have hmem : logistic s ∈ Icc w₁ w₂ := (mem_room_iff hc s).1 (hch ▸ hl.bij.mapsTo hq)
  have h1 : logistic s ≠ w₁ := by
    intro e
    have : l.chart (pt w) = l.chart (pt 0) := by
      rw [hch, ← packed_logistic (g := g), e, ← hc.entry]
      rfl
    exact hw.2 (OnePoint.coe_injective (hl.bij.injOn hq zero_mem_closureHalf this))
  have h2 : logistic s ≠ w₂ := by
    intro e
    have : l.chart (pt w) = l.chart pole := by
      rw [hch, ← packed_logistic (g := g), e, ← hc.exit]
      rfl
    exact OnePoint.coe_ne_infty w (hl.bij.injOn hq pole_mem_closureHalf this)
  have hs : s ∈ cutSet w₁ w₂ := ⟨lt_of_le_of_ne hmem.1 h1.symm, lt_of_le_of_ne hmem.2 h2⟩
  have h3 := path_spec hg hc hs hl
  refine ⟨hs, hl.f_inj h3.1 hw ?_⟩
  rw [path_eq hl hg hc hs, h]

theorem path_continuousOn : ContinuousOn (chartPath l g) (cutSet w₁ w₂) := by
  have h1 : ContinuousOn (fun t => chartInv l (packed (g.pos t))) (cutSet w₁ w₂) := by
    refine (continuousOn_chartInv hl.bij hl.cont).comp ?_
      fun t ht => (mem_room_iff hc t).2 (Ioo_subset_Icc_self ht)
    have e : (fun t => packed (g.pos t)) = fun t => pt (dia (g.pos t)) :=
      funext fun t => Lib.N29_5.packed_eq _
    rw [e]
    exact (OnePoint.continuous_coe.comp (continuous_dia.comp hg.cont)).continuousOn
  intro t ht
  refine ContinuousAt.comp_continuousWithinAt (g := value) ?_ (h1 t ht)
  rw [(path_spec hg hc ht hl).2.1]
  exact OnePoint.continuousAt_coe.2 continuousAt_id

omit hl hg in
theorem tendsto_logistic_entry : Tendsto logistic (entryFilter w₁) (𝓝 w₁) := by
  unfold entryFilter
  split
  · next h => rw [h]; exact tendsto_logistic_atBot
  · next h =>
    have hw : w₁ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hc.m1.1 (Ne.symm h), hc.lt.trans_le hc.m2.2⟩
    have := continuous_logistic.tendsto (logit w₁)
    rw [logistic_logit hw] at this
    exact this.mono_left nhdsWithin_le_nhds

omit hl hg in
/-- Near the entry the times of a line are inside the room and before any given one. -/
theorem entry_basis (p : ℝ → Prop) (hp : ∀ᶠ s in entryFilter w₁, p s) :
    ∃ I ∈ entryFilter w₁, Convex ℝ I ∧ ∀ s ∈ I, p s := by
  unfold entryFilter at hp ⊢
  split at hp
  · next h =>
    obtain ⟨N, hN⟩ := mem_atBot_sets.1 hp
    rw [if_pos h]
    exact ⟨Iic N, Iic_mem_atBot N, convex_Iic N, hN⟩
  · next h =>
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hp
    rw [if_neg h]
    exact ⟨Ioo (logit w₁) u, Ioo_mem_nhdsGT hu, convex_Ioo _ _, hsub⟩

omit hl hg in
theorem cut_before {t : ℝ} (ht : t ∈ cutSet w₁ w₂) :
    ∀ᶠ s in entryFilter w₁, s ∈ cutSet w₁ w₂ ∧ s < t := by
  unfold entryFilter
  split
  · next h =>
    filter_upwards [eventually_lt_atBot t] with s hs
    exact ⟨⟨h ▸ (logistic_mem s).1, (strictMono_logistic hs).trans ht.2⟩, hs⟩
  · next h =>
    have hw : w₁ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hc.m1.1 (Ne.symm h), hc.lt.trans_le hc.m2.2⟩
    have hlt : logit w₁ < t := by
      refine strictMono_logistic.lt_iff_lt.1 ?_
      rw [logistic_logit hw]
      exact ht.1
    filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
    refine ⟨⟨?_, (strictMono_logistic hs.2).trans ht.2⟩, hs.2⟩
    have := strictMono_logistic hs.1
    rwa [logistic_logit hw] at this

theorem path_tendsto : Tendsto (chartPath l g) (entryFilter w₁) (𝓝[chartDom] 0) := by
  obtain ⟨t, ht⟩ := cutSet_nonempty hc
  have hin : ∀ᶠ s in entryFilter w₁, s ∈ cutSet w₁ w₂ :=
    (cut_before hc ht).mono fun s hs => hs.1
  refine tendsto_nhdsWithin_iff.2 ⟨?_, hin.mono fun s hs => (path_spec hg hc hs hl).1⟩
  have hentry : l.entry ∈ closure l.room := hl.bij.mapsTo zero_mem_closureHalf
  have h1 : Tendsto (fun s => packed (g.pos s)) (entryFilter w₁) (𝓝[closure l.room] l.entry) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨?_, hin.mono fun s hs => (mem_room_iff hc s).2 (Ioo_subset_Icc_self hs)⟩
    have h2 : Tendsto (fun s => pt (phi g.pos (logistic s))) (entryFilter w₁)
        (𝓝 (pt (phi g.pos w₁))) :=
      ((OnePoint.continuous_coe.comp (continuous_phi hg)).tendsto w₁).comp
        (tendsto_logistic_entry hc)
    rw [hc.entry]
    exact h2.congr fun s => packed_logistic (g := g) s
  have h3 : Tendsto (fun s => chartInv l (packed (g.pos s))) (entryFilter w₁) (𝓝 (pt 0)) := by
    have e : chartInv l l.entry = pt 0 := chartInv_chart hl.bij zero_mem_closureHalf
    rw [← e]
    exact ((continuousOn_chartInv hl.bij hl.cont) _ hentry).tendsto.comp h1
  refine OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 ?_
  exact h3.congr' (hin.mono fun s hs => (path_spec hg hc hs hl).2.1)

/-- A line of the lens has a continuous argument of its chart secants. -/
theorem line_chart (harg : g.arg = logSecants univ g.pos) :
    ∃ R, LineChart l.liftMap g.pos g.arg (entryFilter w₁) (cutSet w₁ w₂) (chartPath l g) R := by
  have hmaps : MapsTo (chartPath l g) (cutSet w₁ w₂) chartDom :=
    fun t ht => (path_spec hg hc ht hl).1
  have hinj : InjOn (chartPath l g) (cutSet w₁ w₂) := fun s hs t ht h =>
    hg.inj (by rw [← path_eq hl hg hc hs, ← path_eq hl hg hc ht, h])
  have htend := path_tendsto hl hg hc
  obtain ⟨R, hR, hRa⟩ := chart_lift (convex_cutSet w₁ w₂) (path_continuousOn hl hg hc) hinj
    hmaps (fun t ht => cut_before hc ht) (entry_basis hc)
    (htend.mono_right nhdsWithin_le_nhds)
  have hspec := logSecants_spec hg
  rw [← harg] at hspec
  exact ⟨R, ⟨hg, hspec.1, hspec.2, convex_cutSet w₁ w₂, path_continuousOn hl hg hc, hmaps,
    fun t ht => path_eq hl hg hc ht, fun t ht => cut_before hc ht, htend, hR, hRa⟩⟩

/-- On a wall whose chart coordinate lies on a half line the chart argument is its direction. -/
theorem wall_arg {R : ℝ → ℝ → ℝ} {ζ : ℂ}
    (h : LineChart l.liftMap g.pos g.arg (entryFilter w₁) (cutSet w₁ w₂) (chartPath l g) R)
    (hζ : ‖ζ‖ = 1) (hζ0 : ζ ≠ 0)
    (hray : ∀ t ∈ cutSet w₁ w₂, ∃ r : ℝ, 0 < r ∧ chartPath l g t = (r : ℂ) * ζ)
    (him : 0 ≤ ζ.im) {s t : ℝ} (hs : s ∈ cutSet w₁ w₂) (ht : t ∈ cutSet w₁ w₂) (hst : s < t) :
    (∃ ρ : ℝ, 0 < ρ ∧ chartPath l g t - chartPath l g s = (ρ : ℂ) * ζ) ∧ R s t = alpha ζ := by
  set z := chartPath l g with hz
  have hnorm : ∀ u ∈ cutSet w₁ w₂, 0 < ‖z u‖ ∧ z u = (‖z u‖ : ℂ) * ζ := by
    intro u hu
    obtain ⟨r, hr, e⟩ := hray u hu
    have : ‖z u‖ = r := by
      rw [e, norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    rw [this]
    exact ⟨hr, e⟩
  have hx0 : Tendsto (fun u => ‖z u‖) (entryFilter w₁) (𝓝 0) := by
    have := (h.tend.mono_right nhdsWithin_le_nhds).norm
    rwa [norm_zero] at this
  have hxi : InjOn (fun u => ‖z u‖) (cutSet w₁ w₂) := by
    intro a ha b hb e
    have e' : z a = z b := by
      rw [(hnorm a ha).2, (hnorm b hb).2]
      exact congrArg (fun r : ℝ => (r : ℂ) * ζ) e
    exact h.proper.inj (by rw [← h.eq a ha, ← h.eq b hb, e'])
  have hsec : ∀ a ∈ cutSet w₁ w₂, ∀ b ∈ cutSet w₁ w₂, a < b →
      ∃ ρ : ℝ, 0 < ρ ∧ z b - z a = (ρ : ℂ) * ζ := by
    intro a ha b hb hab
    have hlt := lt_of_tendsto_zero h.convex h.cont.norm hxi (fun u hu => (hnorm u hu).1)
      h.before hx0 ha hb hab
    refine ⟨‖z b‖ - ‖z a‖, sub_pos.2 hlt, ?_⟩
    rw [Complex.ofReal_sub, sub_mul, ← (hnorm a ha).2, ← (hnorm b hb).2]
  refine ⟨hsec s hs t ht hst, ?_⟩
  have hB : liftedSecants (cutSet w₁ w₂) z (fun _ _ => alpha ζ) := by
    refine ⟨continuousOn_const, fun p hp => ?_⟩
    obtain ⟨ρ, hρ, e⟩ := hsec _ hp.1 _ hp.2.1 hp.2.2
    rw [e, argOf_pos_mul hρ]
    exact argOf_alpha hζ0
  refine lifts_eq_of_tendsto h.convex h.chartLift hB h.before (fun u hu => ?_) hs ht hst
  have e : alpha (z u) = alpha ζ := by
    have h1 := (hnorm u hu)
    have hzu : z u ≠ 0 := by
      rw [h1.2]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 h1.1.ne') hζ0
    have e2 : z u * -Complex.I = (‖z u‖ : ℂ) * (ζ * -Complex.I) := by
      conv_lhs => rw [h1.2]
      ring
    unfold alpha
    rw [e2, Complex.arg_real_mul _ h1.1]
  have := (h.chartNorm u hu).sub_const (alpha ζ)
  rwa [e, sub_self] at this

/-- The image of a wall lies on its bank of the chart. -/
theorem wall_ray {e : Side}
    (hbank : (g.packedLine.between l.entry l.exit).openTrace = bank l.chart e)
    {t : ℝ} (ht : t ∈ cutSet w₁ w₂) :
    ∃ x ∈ e.ray, chartPath l g t = (x : ℂ) := by
  have h1 := (between_line g hg hc.m1 hc.m2 hc.lt).2
  rw [← hc.entry, ← hc.exit, hbank] at h1
  have h2 : packed (g.pos t) ∈ bank l.chart e := by
    rw [h1, ← packed_logistic (g := g)]
    exact mem_image_of_mem _ (mem_image_of_mem _ ht)
  obtain ⟨q, ⟨x, hx, rfl⟩, hq⟩ := h2
  refine ⟨x, hx, ?_⟩
  have hxd : (x : ℂ) ∈ chartDom := by
    refine mem_chartDom.2 ⟨by simp, Complex.ofReal_ne_zero.2 fun h0 => ?_⟩
    have : 0 < e.sign * x := hx
    simp [h0] at this
  have h3 : l.liftMap (x : ℂ) = g.pos t := by
    show unpack (l.chart (pt (x : ℂ))) = g.pos t
    have : l.chart (pt (x : ℂ)) = packed (g.pos t) := hq
    rw [this, unpack_packed]
  exact (path_hit hl hg hc hxd h3).2

/-- A continuous monotone passage of the chart path along the line. -/
theorem traversal_clock :
    ∃ σ : ℝ → ℝ, StrictMonoOn σ (Icc w₁ w₂) ∧ σ '' Icc w₁ w₂ = Icc 0 1 ∧
      ∀ v ∈ Icc w₁ w₂, (l.traversal g.packedLine).run (σ v) =
        chartInv l (pt (phi g.pos v)) := by
  have hF := line_facts hg
  set F : ℝ → Sph := packedPath g.pos with hFdef
  obtain ⟨τ, hτm, hτi, hτr⟩ := exists_clock hF.1 hF.2
  set q := Curve.ofFun F with hq
  have hqs : InjOn q.run (Icc 0 1) := (curve_facts hF.1 hF.2).1
  have hτmem : ∀ u ∈ Icc (0 : ℝ) 1, τ u ∈ Icc (0 : ℝ) 1 :=
    fun u hu => hτi ▸ mem_image_of_mem τ hu
  have hfirst : ∀ w ∈ Icc (0 : ℝ) 1, q.firstTime {F w} = τ w := by
    intro w hw
    have e : {t ∈ unitInterval | q.run t ∈ ({F w} : Set Sph)} = {τ w} := by
      ext t
      constructor
      · rintro ⟨ht, h⟩
        exact hqs ht (hτmem w hw) ((mem_singleton_iff.1 h).trans (hτr w hw).symm)
      · rintro rfl
        exact ⟨hτmem w hw, hτr w hw⟩
    unfold Curve.firstTime
    rw [e, csInf_insert (bddBelow_singleton) (singleton_nonempty _), csInf_singleton]
    exact min_eq_right (hτmem w hw).2
  have h12 : τ w₁ < τ w₂ := hτm hc.m1 hc.m2 hc.lt
  set m : ℝ → ℝ := fun s => τ w₁ + (τ w₂ - τ w₁) * s with hm
  have hmm : ∀ s ∈ Icc (0 : ℝ) 1, m s ∈ Icc (0 : ℝ) 1 := by
    intro s hs
    have h1 := (hτmem w₁ hc.m1).1
    have h2 := (hτmem w₂ hc.m2).2
    have h3 := mul_nonneg (sub_nonneg.2 h12.le) hs.1
    have h4 := mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.2 h12.le)
    exact ⟨by simp only [hm]; linarith, by simp only [hm]; linarith⟩
  have hmcont : Continuous m := by fun_prop
  set G : ℝ → Sph := fun s => q.run (m s) with hGdef
  have hbtw : q.between l.entry l.exit = Curve.ofFun G := by
    have e1 : l.entry = F w₁ := hc.entry
    have e2 : l.exit = F w₂ := hc.exit
    show q.part (q.firstTime {l.entry}) (q.firstTime {l.exit}) = _
    rw [e1, e2, hfirst w₁ hc.m1, hfirst w₂ hc.m2]
    rfl
  have hGc : ContinuousOn G unitInterval :=
    (Lib.N1_2.continuousOn_run q).comp hmcont.continuousOn hmm
  have hGi : InjOn G unitInterval := by
    intro a ha b hb e
    have := hqs (hmm a ha) (hmm b hb) e
    have h0 : (τ w₂ - τ w₁) * a = (τ w₂ - τ w₁) * b := add_left_cancel this
    exact mul_left_cancel₀ (sub_ne_zero.2 h12.ne') h0
  obtain ⟨τ₁, h1m, h1i, h1r⟩ := exists_clock hGc hGi
  set c := Curve.ofFun G with hcdef
  have hcs : InjOn c.run (Icc 0 1) := (curve_facts hGc hGi).1
  have hGmem : ∀ s ∈ Icc (0 : ℝ) 1, G s ∈ closure l.room := by
    intro s hs
    have hms := hmm s hs
    have himg := hτi.symm ▸ hms
    obtain ⟨v, hv, hve⟩ := himg
    have hv1 : w₁ ≤ v := by
      refine (hτm.le_iff_le hc.m1 hv).1 ?_
      rw [hve]
      have := mul_nonneg (sub_nonneg.2 h12.le) hs.1
      simp only [hm]; linarith
    have hv2 : v ≤ w₂ := by
      refine (hτm.le_iff_le hv hc.m2).1 ?_
      rw [hve]
      have := mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.2 h12.le)
      simp only [hm]; linarith
    have e : G s = F v := by
      show q.run (m s) = F v
      rw [← hve, hτr v hv]
    rw [e]
    exact (hc.mem v hv).2 ⟨hv1, hv2⟩
  have hcmem : ∀ s ∈ unitInterval, c.run s ∈ closure l.room := by
    intro s hs
    obtain ⟨u, hu, rfl⟩ := h1i.symm ▸ (show s ∈ Icc (0 : ℝ) 1 from hs)
    rw [h1r u hu]
    exact hGmem u hu
  set K : ℝ → Sph := fun s => chartInv l (c.run s) with hKdef
  have hKc : ContinuousOn K unitInterval :=
    (continuousOn_chartInv hl.bij hl.cont).comp (Lib.N1_2.continuousOn_run c) hcmem
  have hKi : InjOn K unitInterval := by
    intro a ha b hb e
    refine hcs ha hb ?_
    rw [← (chartInv_spec hl.bij (hcmem a ha)).2, ← (chartInv_spec hl.bij (hcmem b hb)).2]
    exact congrArg l.chart e
  obtain ⟨τ₂, h2m, h2i, h2r⟩ := exists_clock hKc hKi
  have htrav : l.traversal g.packedLine = Curve.ofFun K := by
    have e : g.packedLine = q := packedLine_eq g
    show ((g.packedLine.between l.entry l.exit).map (InverseOn l.chart (closure half))) = _
    rw [e, hbtw]
    rfl
  set n : ℝ → ℝ := fun v => (τ v - τ w₁) / (τ w₂ - τ w₁) with hn
  have hnm : StrictMonoOn n (Icc w₁ w₂) := by
    intro a ha b hb hab
    have hsub : Icc w₁ w₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hc.m1.1 hc.m2.2
    have := hτm (hsub ha) (hsub hb) hab
    exact div_lt_div_of_pos_right (by linarith) (sub_pos.2 h12)
  have hsub : Icc w₁ w₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hc.m1.1 hc.m2.2
  have hni : n '' Icc w₁ w₂ = Icc 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩
      have h1 := hτm.monotoneOn hc.m1 (hsub hv) hv.1
      have h2 := hτm.monotoneOn (hsub hv) hc.m2 hv.2
      exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (sub_pos.2 h12)).2 (by linarith)⟩
    · intro s hs
      obtain ⟨v, hv, hve⟩ := hτi.symm ▸ hmm s hs
      have hv1 : w₁ ≤ v := by
        refine (hτm.le_iff_le hc.m1 hv).1 ?_
        rw [hve]
        have := mul_nonneg (sub_nonneg.2 h12.le) hs.1
        simp only [hm]; linarith
      have hv2 : v ≤ w₂ := by
        refine (hτm.le_iff_le hv hc.m2).1 ?_
        rw [hve]
        have := mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.2 h12.le)
        simp only [hm]; linarith
      refine ⟨v, ⟨hv1, hv2⟩, ?_⟩
      simp only [hn, hve, hm, add_sub_cancel_left]
      exact mul_div_cancel_left₀ s (sub_ne_zero.2 h12.ne')
  have hnmem : ∀ v ∈ Icc w₁ w₂, n v ∈ Icc (0 : ℝ) 1 := fun v hv => hni ▸ mem_image_of_mem n hv
  have h1mem : ∀ s ∈ Icc (0 : ℝ) 1, τ₁ s ∈ Icc (0 : ℝ) 1 :=
    fun s hs => h1i ▸ mem_image_of_mem τ₁ hs
  refine ⟨τ₂ ∘ τ₁ ∘ n, h2m.comp (h1m.comp hnm hnmem) (fun v hv => h1mem _ (hnmem v hv)), ?_,
    fun v hv => ?_⟩
  · rw [image_comp, image_comp, hni, h1i, h2i]
  · rw [htrav]
    show (Curve.ofFun K).run (τ₂ (τ₁ (n v))) = _
    rw [h2r _ (h1mem _ (hnmem v hv))]
    show chartInv l (c.run (τ₁ (n v))) = _
    rw [h1r _ (hnmem v hv)]
    have e : m (n v) = τ v := by
      simp only [hm, hn]
      rw [mul_div_cancel₀ _ (sub_ne_zero.2 h12.ne')]
      ring
    show chartInv l (q.run (m (n v))) = _
    rw [e, hτr v (hsub hv)]
    rfl

/-- The boundary passage of the line in the chart has the same secant arguments. -/
theorem passage_arg {R : ℝ → ℝ → ℝ}
    (h : LineChart l.liftMap g.pos g.arg (entryFilter w₁) (cutSet w₁ w₂) (chartPath l g) R) :
    let r := boundaryPassage 0 0 (l.traversal g.packedLine)
    ∀ u ∈ r.I, ∀ v ∈ r.I, u < v →
      ∀ s t : ℝ, g.pos s = l.liftMap (r.pos u) → g.pos t = l.liftMap (r.pos v) →
        s ∈ cutSet w₁ w₂ ∧ t ∈ cutSet w₁ w₂ ∧ s < t ∧ chartPath l g s = r.pos u ∧
          chartPath l g t = r.pos v ∧ R s t = r.arg u v := by
  obtain ⟨σ, hσm, hσi, hσr⟩ := traversal_clock hl hg hc
  intro r u hu v hv huv s t hs ht
  set c := l.traversal g.packedLine with hcdef
  have hpos : r.pos = value ∘ c.run := rfl
  have hI : r.I = Ioo 0 1 := rfl
  rw [hI] at hu hv
  have hσ0 : σ w₁ = 0 := by
    have h0 : (0 : ℝ) ∈ σ '' Icc w₁ w₂ := hσi.symm ▸ ⟨le_rfl, zero_le_one⟩
    obtain ⟨a, ha, e⟩ := h0
    have h1 : σ w₁ ≤ σ a := hσm.monotoneOn (left_mem_Icc.2 hc.lt.le) ha ha.1
    have h2 : σ w₁ ∈ Icc (0 : ℝ) 1 := hσi ▸ mem_image_of_mem σ (left_mem_Icc.2 hc.lt.le)
    exact le_antisymm (e ▸ h1) h2.1
  have hσ1 : σ w₂ = 1 := by
    have h0 : (1 : ℝ) ∈ σ '' Icc w₁ w₂ := hσi.symm ▸ ⟨zero_le_one, le_rfl⟩
    obtain ⟨a, ha, e⟩ := h0
    have h1 : σ a ≤ σ w₂ := hσm.monotoneOn ha (right_mem_Icc.2 hc.lt.le) ha.2
    have h2 : σ w₂ ∈ Icc (0 : ℝ) 1 := hσi ▸ mem_image_of_mem σ (right_mem_Icc.2 hc.lt.le)
    exact le_antisymm h2.2 (e ▸ h1)
  have hsub : Icc w₁ w₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hc.m1.1 hc.m2.2
  -- the value of the passage at the times of the line
  have hval : ∀ a ∈ cutSet w₁ w₂, r.pos (σ (logistic a)) = chartPath l g a := by
    intro a ha
    have hmem : logistic a ∈ Icc w₁ w₂ := Ioo_subset_Icc_self ha
    show value (c.run (σ (logistic a))) = _
    rw [hσr _ hmem, packed_logistic]
    rfl
  have hin : ∀ a ∈ cutSet w₁ w₂, σ (logistic a) ∈ Ioo (0 : ℝ) 1 := by
    intro a ha
    have hmem : logistic a ∈ Icc w₁ w₂ := Ioo_subset_Icc_self ha
    exact ⟨hσ0 ▸ hσm (left_mem_Icc.2 hc.lt.le) hmem ha.1,
      hσ1 ▸ hσm hmem (right_mem_Icc.2 hc.lt.le) ha.2⟩
  -- the passage is a simple curve in the closed half plane
  have hrun : ∀ x ∈ Ico (0 : ℝ) 1, ∃ a ∈ Ico w₁ w₂, σ a = x := by
    intro x hx
    obtain ⟨a, ha, e⟩ := hσi.symm ▸ (show x ∈ Icc (0 : ℝ) 1 from Ico_subset_Icc_self hx)
    refine ⟨a, ⟨ha.1, lt_of_le_of_ne ha.2 fun h2 => ?_⟩, e⟩
    rw [h2, hσ1] at e
    exact hx.2.ne e.symm
  have hcase : ∀ a ∈ Ico w₁ w₂, c.run (σ a) = pt 0 ∧ a = w₁ ∨
      ∃ b ∈ cutSet w₁ w₂, logistic b = a ∧ c.run (σ a) = pt (chartPath l g b) := by
    intro a ha
    have ha' : a ∈ Icc w₁ w₂ := Ico_subset_Icc_self ha
    rcases ha.1.eq_or_lt with h1 | h1
    · refine Or.inl ⟨?_, h1.symm⟩
      rw [hσr a ha', ← h1, ← hc.entry]
      exact chartInv_chart hl.bij zero_mem_closureHalf
    · have h01 : a ∈ Ioo (0 : ℝ) 1 :=
        ⟨hc.m1.1.trans_lt h1, ha.2.trans_le hc.m2.2⟩
      have hb : logit a ∈ cutSet w₁ w₂ := by
        show logistic (logit a) ∈ Ioo w₁ w₂
        rw [logistic_logit h01]
        exact ⟨h1, ha.2⟩
      refine Or.inr ⟨logit a, hb, logistic_logit h01, ?_⟩
      rw [hσr a ha']
      conv_lhs => rw [← logistic_logit h01, packed_logistic]
      exact (path_spec hg hc hb hl).2.1
  have hfin : ∀ x ∈ Ico (0 : ℝ) 1, c.run x ≠ pole ∧ 0 ≤ (value (c.run x)).im := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := hrun x hx
    rcases hcase a ha with ⟨e, -⟩ | ⟨b, hb, -, e⟩
    · rw [e]
      exact ⟨OnePoint.coe_ne_infty _, le_of_eq Complex.zero_im.symm⟩
    · rw [e]
      exact ⟨OnePoint.coe_ne_infty _, (mem_chartDom.1 (path_spec hg hc hb hl).1).1⟩
  have hinj : InjOn c.run (Ico 0 1) := by
    intro x hx y hy e
    obtain ⟨a, ha, rfl⟩ := hrun x hx
    obtain ⟨a', ha', rfl⟩ := hrun y hy
    rcases hcase a ha with ⟨ea, h1⟩ | ⟨b, hb, h1, ea⟩ <;>
      rcases hcase a' ha' with ⟨ea', h2⟩ | ⟨b', hb', h2, ea'⟩
    · rw [h1, h2]
    · rw [ea, ea'] at e
      exact absurd (OnePoint.coe_injective e).symm (path_spec hg hc hb' hl).1.2
    · rw [ea, ea'] at e
      exact absurd (OnePoint.coe_injective e) (path_spec hg hc hb hl).1.2
    · rw [ea, ea'] at e
      have e' := OnePoint.coe_injective e
      have : b = b' := h.proper.inj (by rw [← h.eq b hb, ← h.eq b' hb', e'])
      rw [← h1, ← h2, this]
  have h00 : c.run 0 = pt 0 := by
    rw [← hσ0, hσr w₁ (left_mem_Icc.2 hc.lt.le), ← hc.entry]
    exact chartInv_chart hl.bij zero_mem_closureHalf
  have hspec := Lib.N27_4.boundaryPassage_spec (k := 0) (θ := 0) (c := c)
    (fun x hx => (hfin x hx).1) hinj (by rw [h00]; exact Complex.zero_im)
    (fun x hx => (hfin x (Ioo_subset_Ico_self hx)).2)
  have hlift : liftedSecants (Ico 0 1) r.pos r.arg := hspec.1
  have hnorm : ∀ x ∈ Ioo (0 : ℝ) 1, r.arg 0 x = (r.pos x - r.pos 0).arg := hspec.2.1
  have hr0 : r.pos 0 = 0 := by
    show value (c.run 0) = 0
    rw [h00]
    rfl
  -- identify the two times
  have hback : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ a : ℝ, g.pos a = l.liftMap (r.pos x) →
      a ∈ cutSet w₁ w₂ ∧ chartPath l g a = r.pos x ∧ σ (logistic a) = x := by
    intro x hx a ha
    obtain ⟨b, hb, e⟩ := hrun x (Ioo_subset_Ico_self hx)
    rcases hcase b hb with ⟨-, h1⟩ | ⟨b₁, hb₁, h1, e1⟩
    · rw [h1, hσ0] at e
      exact absurd e.symm hx.1.ne'
    · have hx1 : r.pos x = chartPath l g b₁ := by
        show value (c.run x) = _
        rw [← e, e1]
        rfl
      have hab : a = b₁ := h.proper.inj (by rw [ha, hx1, h.eq b₁ hb₁])
      rw [hab, hx1, h1]
      exact ⟨hb₁, rfl, e⟩
  obtain ⟨hsJ, hsz, hsσ⟩ := hback u hu s hs
  obtain ⟨htJ, htz, htσ⟩ := hback v hv t ht
  have hst : s < t := by
    have h1 : σ (logistic s) < σ (logistic t) := by rw [hsσ, htσ]; exact huv
    exact strictMono_logistic.lt_iff_lt.1
      ((hσm.lt_iff_lt (Ioo_subset_Icc_self hsJ) (Ioo_subset_Icc_self htJ)).1 h1)
  refine ⟨hsJ, htJ, hst, hsz, htz, ?_⟩
  -- compare the two lifts on the secants of the chart path
  have hσc : ContinuousOn σ (Icc w₁ w₂) := by
    rw [continuousOn_iff_continuous_restrict]
    let e : Icc w₁ w₂ ≃o Icc (0 : ℝ) 1 :=
      (hσm.orderIso σ (Icc w₁ w₂)).trans (OrderIso.setCongr _ _ hσi)
    exact continuous_subtype_val.comp e.continuous
  set ψ : ℝ → ℝ := fun a => σ (logistic a) with hψ
  have hψc : ContinuousOn ψ (cutSet w₁ w₂) :=
    hσc.comp continuous_logistic.continuousOn fun a ha => Ioo_subset_Icc_self ha
  have hψm : StrictMonoOn ψ (cutSet w₁ w₂) := fun a ha b hb hab =>
    hσm (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) (strictMono_logistic hab)
  have hB : liftedSecants (cutSet w₁ w₂) (chartPath l g) (fun a b => r.arg (ψ a) (ψ b)) := by
    have hdom : MapsTo (fun p : ℝ × ℝ => (ψ p.1, ψ p.2)) (secantDomain (cutSet w₁ w₂))
        (secantDomain (Ico 0 1)) := fun p hp =>
      ⟨Ioo_subset_Ico_self (hin _ hp.1), Ioo_subset_Ico_self (hin _ hp.2.1),
        hψm hp.1 hp.2.1 hp.2.2⟩
    refine ⟨?_, fun p hp => ?_⟩
    · exact hlift.1.comp ((hψc.comp continuousOn_fst fun p hp => hp.1).prodMk
        (hψc.comp continuousOn_snd fun p hp => hp.2.1)) hdom
    · have := hlift.2 _ (hdom hp)
      rwa [hval _ hp.1, hval _ hp.2.1] at this
  have hlim : ∀ b ∈ cutSet w₁ w₂,
      Tendsto (fun a => R a b - r.arg (ψ a) (ψ b)) (entryFilter w₁) (𝓝 0) := by
    intro b hb
    have h1 := h.chartNorm b hb
    have h2 : Tendsto (fun a => r.arg (ψ a) (ψ b)) (entryFilter w₁) (𝓝 (r.arg 0 (ψ b))) := by
      have hp0 : (0, ψ b) ∈ secantDomain (Ico (0 : ℝ) 1) :=
        ⟨⟨le_rfl, zero_lt_one⟩, Ioo_subset_Ico_self (hin b hb), (hin b hb).1⟩
      have h3 : Tendsto ψ (entryFilter w₁) (𝓝 0) := by
        have h4 : Tendsto logistic (entryFilter w₁) (𝓝[Icc w₁ w₂] w₁) := by
          obtain ⟨t₀, ht₀⟩ := cutSet_nonempty hc
          exact tendsto_nhdsWithin_iff.2 ⟨tendsto_logistic_entry hc,
            (cut_before hc ht₀).mono fun a ha => Ioo_subset_Icc_self ha.1⟩
        have h5 := (hσc w₁ (left_mem_Icc.2 hc.lt.le)).tendsto.comp h4
        rwa [hσ0] at h5
      have h6 : Tendsto (fun a => (ψ a, ψ b)) (entryFilter w₁)
          (𝓝[secantDomain (Ico 0 1)] (0, ψ b)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨h3.prodMk_nhds tendsto_const_nhds, ?_⟩
        filter_upwards [cut_before hc hb] with a ha
        exact ⟨Ioo_subset_Ico_self (hin a ha.1), Ioo_subset_Ico_self (hin b hb),
          hψm ha.1 hb ha.2⟩
      exact (hlift.1 _ hp0).tendsto.comp h6
    have h7 : r.arg 0 (ψ b) = alpha (chartPath l g b) := by
      rw [hnorm _ (hin b hb), hr0, sub_zero, hval b hb]
      exact (arg_eq_alpha (path_spec hg hc hb hl).1).symm
    rw [h7] at h2
    have := h1.sub h2
    rwa [sub_self] at this
  have hfinal := lifts_eq_of_tendsto h.convex h.chartLift hB h.before hlim hsJ htJ hst
  rw [hfinal]
  show r.arg (σ (logistic s)) (σ (logistic t)) = r.arg u v
  rw [hsσ, htσ]

end Line

/-! ## The common defect of the three lines -/

theorem common_defect {a b c : Passage} (hs : StripData a b c) {l : Lens} (hl : l.incident a c)
    (hd : ChartData l) (g : Fin 3 → Passage) (hg0 : g 0 = a) (hg1 : g 1 = b) (hg2 : g 2 = c)
    (w₁ w₂ : Fin 3 → ℝ) (hcut : ∀ i, LineCut l (g i) (w₁ i) (w₂ i))
    (hg : ∀ i, ProperLine (g i).pos) (R : Fin 3 → ℝ → ℝ → ℝ)
    (hR : ∀ i, LineChart l.liftMap (g i).pos (g i).arg (entryFilter (w₁ i))
      (cutSet (w₁ i) (w₂ i)) (chartPath l (g i)) (R i)) :
    ∃ d : ℝ, ∀ i, ∀ s ∈ cutSet (w₁ i) (w₂ i), ∀ t ∈ cutSet (w₁ i) (w₂ i), s < t →
      (g i).arg s t - l.turn (chartPath l (g i) s) (chartPath l (g i) t) - R i s t = d := by
  have hpair : PairLift chartDom l.liftMap l.turn := hl.1.2.2.2.2
  have h1f : l.entry = pt (phi (g 0).pos (w₁ 0)) := (hcut 0).entry
  by_cases h0 : w₁ 0 = 0
  · -- the entry is the point at minus infinity
    have he : l.entry = pt (-1) := by rw [h1f, h0, phi_zero]
    have hw : ∀ i, w₁ i = 0 := by
      intro i
      have e : phi (g i).pos (w₁ i) = -1 :=
        OnePoint.coe_injective (((hcut i).entry.symm).trans he)
      exact injOn_phi (hg i) (hcut i).m1 ⟨le_rfl, zero_le_one⟩ (by rw [e, phi_zero])
    have hentry : Tendsto (fun w => (l.liftMap w).re) (𝓝[chartDom] 0) atBot := by
      have h1 : Tendsto (fun w => l.chart (pt w)) (𝓝[chartDom] 0) (𝓝 (pt (-1))) := by
        rw [← he]
        exact (hd.cont (pt 0) zero_mem_closureHalf).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto 0).mono_left
            nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun w hw => mem_closureHalf hw⟩)
      have h2 : Tendsto (fun w => dia (l.liftMap w)) (𝓝[chartDom] 0) (𝓝 (-1)) := by
        refine OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 (h1.congr' ?_)
        refine eventually_mem_nhdsWithin.mono fun w hw => ?_
        show l.chart (pt w) = pt (dia (l.liftMap w))
        rw [hd.packed_eq w hw, Lib.N29_5.packed_eq]
      have h3 : Tendsto (fun w => squeeze (l.liftMap w).re) (𝓝[chartDom] 0) (𝓝 (-1)) :=
        (Complex.continuous_re.tendsto (-1)).comp h2
      refine tendsto_atBot.2 fun M => ?_
      have hM : -1 < squeeze M := (abs_lt.1 (abs_squeeze_lt M)).1
      filter_upwards [h3.eventually (eventually_lt_nhds hM)] with w hw
      exact (strictMono_squeeze.lt_iff_lt.1 hw).le
    obtain ⟨d, hdd⟩ := infinite_defect hpair hd.f_cont hentry
    refine ⟨d, fun i => hdd (g i).pos (g i).arg (cutSet (w₁ i) (w₂ i))
      (chartPath l (g i)) (R i) ?_⟩
    have := hR i
    rwa [show entryFilter (w₁ i) = atBot by rw [entryFilter, if_pos (hw i)]] at this
  · -- a finite entry
    have h00 : w₁ 0 ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne (hcut 0).m1.1 (Ne.symm h0), (hcut 0).lt.trans_le (hcut 0).m2.2⟩
    set x₀ : ℂ := (g 0).pos (logit (w₁ 0)) with hx₀
    have he : l.entry = pt (dia x₀) := by rw [h1f, phi_of_mem _ h00]
    have hphi : ∀ i, phi (g i).pos (w₁ i) = dia x₀ := fun i =>
      OnePoint.coe_injective (((hcut i).entry.symm).trans he)
    have hw : ∀ i, w₁ i ∈ Ioo (0 : ℝ) 1 := by
      intro i
      refine ⟨lt_of_le_of_ne (hcut i).m1.1 fun e => ?_, (hcut i).lt.trans_le (hcut i).m2.2⟩
      have h1 := hphi i
      rw [← e, phi_zero] at h1
      exact neg_one_notMem_diamond (h1 ▸ dia_mem x₀)
    have hx : ∀ i, (g i).pos (logit (w₁ i)) = x₀ := by
      intro i
      have h1 := hphi i
      rw [phi_of_mem _ (hw i)] at h1
      exact dia_injective h1
    set S : Set ℂ := l.liftMap '' chartDom ∪ (g 0).pos '' Ioi (logit (w₁ 0)) with hSdef
    have hS : IsPreconnected S := by
      obtain ⟨t, ht⟩ := cutSet_nonempty (hcut 0)
      have htσ : logit (w₁ 0) < t := by
        refine strictMono_logistic.lt_iff_lt.1 ?_
        rw [logistic_logit h00]
        exact ht.1
      refine IsPreconnected.union ((g 0).pos t) ?_ (mem_image_of_mem _ htσ)
        (isPreconnected_chartDom.image _ hd.f_cont)
        (isPreconnected_Ioi.image _ (hg 0).cont.continuousOn)
      exact ⟨_, (path_spec (hg 0) (hcut 0) ht hd).1, path_eq hd (hg 0) (hcut 0) ht⟩
    have hmemg : ∀ i, (g i).pos ∈ ({a.pos, b.pos, c.pos} : Set (ℝ → ℂ)) := by
      intro i
      fin_cases i
      · exact Or.inl (congrArg Passage.pos hg0)
      · exact Or.inr (Or.inl (congrArg Passage.pos hg1))
      · exact Or.inr (Or.inr (congrArg Passage.pos hg2))
    have hpast : ∀ i, Disjoint S ((g i).pos '' Iic (logit (w₁ i))) := by
      intro i
      rw [disjoint_left]
      rintro y hy ⟨s, hsσ, rfl⟩
      have hls : logistic s ≤ w₁ i := by
        have := strictMono_logistic.monotone (mem_Iic.1 hsσ)
        rwa [logistic_logit (hw i)] at this
      rcases hy with ⟨w, hwd, hfw⟩ | ⟨t, ht, hgt⟩
      · have h1 := (path_hit hd (hg i) (hcut i) hwd hfw).1
        exact absurd h1.1 (not_lt.2 hls)
      · have htw : w₁ 0 < logistic t := by
          have := strictMono_logistic (mem_Ioi.1 ht)
          rwa [logistic_logit h00] at this
        have hIcc : ∀ u, logistic u ∈ Icc (0 : ℝ) 1 := fun u =>
          Ioo_subset_Icc_self (logistic_mem u)
        have hfa : (g 0).pos = a.pos := congrArg Passage.pos hg0
        have hfc' : (g 2).pos = c.pos := congrArg Passage.pos hg2
        have hpin : phi a.pos (w₁ 0) = phi c.pos (w₁ 2) := by
          rw [← hfa, ← hfc', hphi 0, hphi 2]
        have e2 : phi (g i).pos (w₁ i) = phi a.pos (w₁ 0) := by rw [← hfa, hphi i, hphi 0]
        have e3 : phi (g i).pos (logistic s) = phi (g 0).pos (logistic t) := by
          rw [phi_logistic, phi_logistic, hgt]
        have hle := order_lo hs (hmemg 0) (hmemg i) (hcut 0).m1 h00.2 (hcut 2).m1 hpin
          (hcut 0).m1 (hcut i).m1 (hIcc t) (hIcc s) (by rw [hfa]) e2 e3 htw
        have hsw : logistic s = w₁ i := le_antisymm hls hle
        have h4 : phi (g 0).pos (logistic t) = phi (g 0).pos (w₁ 0) := by
          rw [← e3, hsw, hphi i, hphi 0]
        exact htw.ne' (injOn_phi (hg 0) (hIcc t) (hcut 0).m1 h4)
    have hfar : ∃ y ∈ S, ∀ i, ∀ s ≤ logit (w₁ i), ((g i).pos s).re < y.re := by
      have hbdd : ∀ i, BddAbove ((fun s => ((g i).pos s).re) '' Iic (logit (w₁ i))) := by
        intro i
        have hcont : Continuous fun s => ((g i).pos s).re :=
          Complex.continuous_re.comp (hg i).cont
        obtain ⟨N, hN⟩ := mem_atBot_sets.1 ((hg i).lo.eventually (eventually_le_atBot 0))
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := N) (b := logit (w₁ i))).bddAbove_image
          hcont.continuousOn
        refine ⟨max M 0, ?_⟩
        rintro _ ⟨s, hs', rfl⟩
        rcases le_total s N with h | h
        · exact (hN s h).trans (le_max_right _ _)
        · exact (hM (mem_image_of_mem _ ⟨h, hs'⟩)).trans (le_max_left _ _)
      choose M hM using hbdd
      obtain ⟨t, ht1, ht2⟩ := (((hg 0).hi.eventually
        (eventually_gt_atTop (max (M 0) (max (M 1) (M 2))))).and
          (eventually_gt_atTop (logit (w₁ 0)))).exists
      refine ⟨(g 0).pos t, Or.inr (mem_image_of_mem _ ht2), fun i s hs' => ?_⟩
      refine (hM i (mem_image_of_mem _ (mem_Iic.2 hs'))).trans_lt (lt_of_le_of_lt ?_ ht1)
      fin_cases i
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    have hentry : Tendsto l.liftMap (𝓝[chartDom] 0) (𝓝 x₀) := by
      have h1 : Tendsto (fun w => l.chart (pt w)) (𝓝[chartDom] 0) (𝓝 (pt (dia x₀))) := by
        rw [← he]
        exact (hd.cont (pt 0) zero_mem_closureHalf).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto 0).mono_left
            nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun w hw => mem_closureHalf hw⟩)
      have h2 : Tendsto (fun w => dia (l.liftMap w)) (𝓝[chartDom] 0) (𝓝 (dia x₀)) := by
        refine OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 (h1.congr' ?_)
        refine eventually_mem_nhdsWithin.mono fun w hw => ?_
        show l.chart (pt w) = pt (dia (l.liftMap w))
        rw [hd.packed_eq w hw, Lib.N29_5.packed_eq]
      have h3 : ContinuousAt diaInv (dia x₀) :=
        continuousOn_diaInv.continuousAt (isOpen_diamond.mem_nhds (dia_mem x₀))
      have h4 := h3.tendsto.comp h2
      rw [diaInv_dia] at h4
      exact h4.congr fun w => diaInv_dia _
    obtain ⟨d, hdd⟩ := finite_defect (v := fun i => (g i).pos) (σ := fun i => logit (w₁ i))
      (x₀ := x₀) hg hx hS hpast hfar hpair hd.f_cont
      (fun w hwd => Or.inl (mem_image_of_mem _ hwd)) hentry
    refine ⟨d, fun i => hdd i (g i).arg (cutSet (w₁ i) (w₂ i)) (chartPath l (g i)) (R i)
      ?_ fun t ht => ?_⟩
    · have := hR i
      rwa [show entryFilter (w₁ i) = 𝓝[>] (logit (w₁ i)) by
        rw [entryFilter, if_neg (hw i).1.ne']] at this
    · refine strictMono_logistic.lt_iff_lt.1 ?_
      rw [logistic_logit (hw i)]
      exact ht.1

/-! ## The calibrated lenses -/

theorem incident_add {a c : Passage} {l : Lens} (hl : l.incident a c) (n : ℤ) {d : ℝ}
    (hd : d = n * fullTurn) : (⟨l.dom, l.chart, fun z w => l.turn z w + d⟩ : Lens).incident a c :=
  ⟨⟨hl.1.1, hl.1.2.1, hl.1.2.2.1, hl.1.2.2.2.1, pairLift_add hl.1.2.2.2.2 n hd⟩, hl.2.1, hl.2.2⟩

/-- A positive dilation of the closed sphere, as a change of the chart. -/
def dilate (κ : ℝ) : SphereMap := OnePoint.map fun z => (κ : ℂ) * z

theorem dilate_dilate {κ κ' : ℝ} (h : κ * κ' = 1) (q : Sph) : dilate κ (dilate κ' q) = q := by
  rcases q with _ | z
  · rfl
  · refine congrArg pt ?_
    show (κ : ℂ) * ((κ' : ℂ) * z) = z
    rw [← mul_assoc, ← Complex.ofReal_mul, h, Complex.ofReal_one, one_mul]

theorem continuous_dilate {κ : ℝ} (hκ : κ ≠ 0) : Continuous (dilate κ) :=
  (Homeomorph.mulLeft₀ (κ : ℂ) (Complex.ofReal_ne_zero.2 hκ)).onePointCongr.continuous

theorem bijOn_dilate_half {κ : ℝ} (hκ : 0 < κ) : BijOn (dilate κ) half half := by
  have hm : ∀ κ : ℝ, 0 < κ → MapsTo (dilate κ) half half := by
    rintro κ hκ _ ⟨z, hz, rfl⟩
    refine ⟨(κ : ℂ) * z, ?_, rfl⟩
    show 0 < ((κ : ℂ) * z).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos hκ hz
  refine InvOn.bijOn (f' := dilate κ⁻¹) ⟨fun q _ => ?_, fun q _ => ?_⟩ (hm κ hκ)
    (hm κ⁻¹ (inv_pos.2 hκ))
  · exact dilate_dilate (inv_mul_cancel₀ hκ.ne') q
  · exact dilate_dilate (mul_inv_cancel₀ hκ.ne') q

theorem bijOn_dilate_closure {κ : ℝ} (hκ : 0 < κ) :
    BijOn (dilate κ) (closure half) (closure half) := by
  have hm : ∀ κ : ℝ, 0 < κ → MapsTo (dilate κ) (closure half) (closure half) := fun κ hκ =>
    (bijOn_dilate_half hκ).mapsTo.closure (continuous_dilate hκ.ne')
  refine InvOn.bijOn (f' := dilate κ⁻¹) ⟨fun q _ => ?_, fun q _ => ?_⟩ (hm κ hκ)
    (hm κ⁻¹ (inv_pos.2 hκ))
  · exact dilate_dilate (inv_mul_cancel₀ hκ.ne') q
  · exact dilate_dilate (mul_inv_cancel₀ hκ.ne') q

theorem dilate_bank {κ : ℝ} (hκ : 0 < κ) (e : Side) :
    dilate κ '' e.physicalRay = e.physicalRay := by
  have hm : ∀ κ : ℝ, 0 < κ → ∀ q ∈ e.physicalRay, dilate κ q ∈ e.physicalRay := by
    rintro κ hκ _ ⟨x, hx, rfl⟩
    refine ⟨κ * x, ?_, ?_⟩
    · show 0 < e.sign * (κ * x)
      rw [mul_left_comm]
      exact mul_pos hκ hx
    · exact congrArg pt (Complex.ofReal_mul κ x)
  refine Subset.antisymm (image_subset_iff.2 fun q hq => hm κ hκ q hq) fun q hq => ?_
  exact ⟨dilate κ⁻¹ q, hm _ (inv_pos.2 hκ) q hq, dilate_dilate (mul_inv_cancel₀ hκ.ne') q⟩

/-- The lens with the dilated chart and the turn shifted by full turns. -/
def rescaled (l : Lens) (κ d : ℝ) : Lens :=
  ⟨l.dom, l.chart ∘ dilate κ, fun z w => l.turn ((κ : ℂ) * z) ((κ : ℂ) * w) + d⟩

theorem incident_rescaled {a c : Passage} {l : Lens} (hl : l.incident a c) {κ : ℝ} (hκ : 0 < κ)
    (n : ℤ) {d : ℝ} (hd : d = n * fullTurn) : (rescaled l κ d).incident a c := by
  obtain ⟨⟨hu, hmaps, hcont, hbij, hpair⟩, hcomp, hpa, hpc, hwa, hwc⟩ := hl
  have hκ0 : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ.ne'
  have hentry : (rescaled l κ d).entry = l.entry := by
    show l.chart (dilate κ (pt 0)) = l.chart (pt 0)
    exact congrArg l.chart (congrArg pt (mul_zero _))
  have hexit : (rescaled l κ d).exit = l.exit := rfl
  have hbank : ∀ e : Side, bank (rescaled l κ d).chart e = bank l.chart e := by
    intro e
    show (l.chart ∘ dilate κ) '' e.physicalRay = _
    rw [image_comp, dilate_bank hκ]
    rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hcomp, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hu
    refine ⟨h1, h2, h3.comp (bijOn_dilate_half hκ),
      h4.comp (continuous_dilate hκ.ne').continuousOn (bijOn_dilate_half hκ).mapsTo,
      fun z hz hne => ?_⟩
    have hz' : pt ((κ : ℂ) * z) ∈ half := (bijOn_dilate_half hκ).mapsTo hz
    have h6 := h5 ((κ : ℂ) * z) hz' hne
    exact h6.comp z (differentiableAt_id.const_mul _)
  · exact hmaps.comp (bijOn_dilate_half hκ).mapsTo
  · exact hcont.comp (continuous_dilate hκ.ne').continuousOn (bijOn_dilate_closure hκ).mapsTo
  · exact hbij.comp (bijOn_dilate_closure hκ)
  · have hmul : MapsTo (fun z : ℂ => (κ : ℂ) * z) chartDom chartDom := by
      intro w hw
      have h := mem_chartDom.1 hw
      refine mem_chartDom.2 ⟨?_, mul_ne_zero hκ0 h.2⟩
      rw [Complex.im_ofReal_mul]
      exact mul_nonneg hκ.le h.1
    have hpair' : PairLift chartDom l.liftMap l.turn := hpair
    refine show PairLift chartDom (rescaled l κ d).liftMap (rescaled l κ d).turn from
      ⟨?_, fun z hz w hw hne => ?_⟩
    · refine ContinuousOn.add ?_ continuousOn_const
      exact hpair'.1.comp (f := fun q : ℂ × ℂ => ((κ : ℂ) * q.1, (κ : ℂ) * q.2))
        (by fun_prop) fun q hq =>
          ⟨hmul hq.1, hmul hq.2.1, fun h => hq.2.2 (mul_left_cancel₀ hκ0 h)⟩
    · obtain ⟨h1, h2⟩ := hpair'.2 _ (hmul hz) _ (hmul hw) fun h => hne (mul_left_cancel₀ hκ0 h)
      refine ⟨?_, show _ + d = _ + d by rw [h2]⟩
      show ArgOf (l.turn ((κ : ℂ) * z) ((κ : ℂ) * w) + d)
        ((l.liftMap ((κ : ℂ) * w) - l.liftMap ((κ : ℂ) * z)) / (w - z))
      have e : (l.liftMap ((κ : ℂ) * w) - l.liftMap ((κ : ℂ) * z)) / (w - z) =
          (κ : ℂ) * ((l.liftMap ((κ : ℂ) * w) - l.liftMap ((κ : ℂ) * z)) /
            ((κ : ℂ) * w - (κ : ℂ) * z)) := by
        have hwz : w - z ≠ 0 := sub_ne_zero.2 hne.symm
        rw [← mul_sub]
        field_simp
      rw [e, argOf_pos_mul hκ, hd]
      exact (argOf_add_int_mul n).2 h1
  · exact ⟨hentry ▸ hexit ▸ hpa, hentry ▸ hexit ▸ hpc,
      by rw [hentry, hexit, hbank]; exact hwa, by rw [hentry, hexit, hbank]; exact hwc⟩

theorem planeList_dense : DenseRange planeList :=
  Classical.epsilon_spec (p := fun f : ℕ → ℂ => DenseRange f)
    ⟨TopologicalSpace.denseSeq ℂ, TopologicalSpace.denseRange_denseSeq ℂ⟩

/-- A positive dilation brings the first listed point of the lens to the unit circle. -/
theorem exists_scale {l : Lens} (hv : l.valid) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ d : ℝ, (rescaled l κ d).scaled := by
  obtain ⟨⟨-, hreg, hbij, -, -⟩, -, -, -, -⟩ := hv
  have hopen : IsOpen (points l.dom) := l.dom.isOpen
  have hne : (points l.dom).Nonempty := image_nonempty.1 hreg.2.nonempty
  have hphys : IsOpen l.physical := by
    exact Complex.isOpenMap_exp _ hopen
  obtain ⟨j, hj⟩ := planeList_dense.exists_mem_open hphys (hne.image _)
  set i := sInf {i | planeList i ∈ l.physical} with hi
  have hmem : planeList i ∈ l.physical := Nat.sInf_mem (s := {i | planeList i ∈ l.physical}) ⟨j, hj⟩
  obtain ⟨u, hu, hue⟩ := hmem
  obtain ⟨q, ⟨w, hw, rfl⟩, hq⟩ := hbij.surjOn (show pt u ∈ onSphere l.dom from ⟨u, hu, rfl⟩)
  have hw0 : w ≠ 0 := by
    rintro rfl
    have h : (0 : ℝ) < (0 : ℂ).im := hw
    simp at h
  have hκ : 0 < ‖w‖ := norm_pos_iff.2 hw0
  refine ⟨‖w‖, hκ, fun d => ⟨w / (‖w‖ : ℂ), ?_, ?_, ?_⟩⟩
  · show 0 < (w / (‖w‖ : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos hw hκ
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hκ.le, div_self hκ.ne']
  · show Complex.exp (unpack (l.chart (dilate ‖w‖ (pt (w / (‖w‖ : ℂ)))))) = planeList i
    have e : dilate ‖w‖ (pt (w / (‖w‖ : ℂ))) = pt w :=
      congrArg pt (mul_div_cancel₀ w (Complex.ofReal_ne_zero.2 hκ.ne'))
    rw [e, ← hue]
    exact congrArg Complex.exp (OnePoint.coe_injective hq)

/-! ## The deterministic form of node 29.7 (branches) -/

theorem banks_det {a0 b a1 : Passage} (hs : StripData a0 b a1)
    (h0 : a0.arg = logSecants univ a0.pos) (h1 : b.arg = logSecants univ b.pos)
    (h2 : a1.arg = logSecants univ a1.pos) (l : Lens) (hl : l.incident a0 a1) :
    (∃ j : Lens, (j.incident a0 a1 ∧ j.calibrated a0 a1) ∧ j.dom = l.dom ∧ j.scaled) ∧
    (∃ j : Lens, (j.incident a0 a1 ∧ j.calibrated a0 a1) ∧ j.dom = l.dom ∧ j.chart = l.chart) ∧
    (l.calibrated a0 a1 → l.upright b b.packedLine) := by
  have cd := cell_data hs hl
  have hd : ChartData l := chartData cd hl.1.2.2.2.1 hl.1.2.2.1
  obtain ⟨p₁, p₂, hcA⟩ := cd.cutA
  obtain ⟨q₁, q₂, hcB⟩ := cd.cutB
  obtain ⟨r₁, r₂, hcC⟩ := cd.cutC
  set g : Fin 3 → Passage := ![a0, b, a1] with hgdef
  set w₁ : Fin 3 → ℝ := ![p₁, q₁, r₁] with hw1
  set w₂ : Fin 3 → ℝ := ![p₂, q₂, r₂] with hw2
  have hcut : ∀ i, LineCut l (g i) (w₁ i) (w₂ i) := by
    intro i
    fin_cases i
    exacts [hcA, hcB, hcC]
  have hg : ∀ i, ProperLine (g i).pos := by
    intro i
    fin_cases i
    exacts [properLine_of_line hs.1, properLine_of_line hs.2.1, properLine_of_line hs.2.2.1]
  have harg : ∀ i, (g i).arg = logSecants univ (g i).pos := by
    intro i
    fin_cases i
    exacts [h0, h1, h2]
  choose R hR using fun i => line_chart hd (hg i) (hcut i) (harg i)
  obtain ⟨d, hdd⟩ := common_defect hs hl hd g rfl rfl rfl w₁ w₂ hcut hg R hR
  -- the two walls
  have hrayA : ∀ t ∈ cutSet (w₁ 0) (w₂ 0), ∃ r : ℝ, 0 < r ∧ chartPath l (g 0) t = (r : ℂ) * 1 := by
    intro t ht
    obtain ⟨x, hx, e⟩ := wall_ray hd (hg 0) (hcut 0) (e := .right) hl.2.2.2.2.1 ht
    have hx' : 0 < (1 : ℝ) * x := hx
    exact ⟨x, by linarith, by rw [mul_one]; exact e⟩
  have hrayC : ∀ t ∈ cutSet (w₁ 2) (w₂ 2),
      ∃ r : ℝ, 0 < r ∧ chartPath l (g 2) t = (r : ℂ) * (-1) := by
    intro t ht
    obtain ⟨x, hx, e⟩ := wall_ray hd (hg 2) (hcut 2) (e := .left) hl.2.2.2.2.2 ht
    have hx' : 0 < (-1 : ℝ) * x := hx
    refine ⟨-x, by linarith, ?_⟩
    rw [e, Complex.ofReal_neg]
    ring
  have hwallA : ∀ s ∈ cutSet (w₁ 0) (w₂ 0), ∀ t ∈ cutSet (w₁ 0) (w₂ 0), s < t →
      a0.arg s t = l.turn (chartPath l (g 0) s) (chartPath l (g 0) t) + d ∧
      ∃ ρ : ℝ, 0 < ρ ∧ chartPath l (g 0) t - chartPath l (g 0) s = (ρ : ℂ) := by
    intro s hs' t ht hst
    obtain ⟨⟨ρ, hρ, e⟩, hRe⟩ := wall_arg hd (hg 0) (hcut 0) (hR 0) (ζ := 1) norm_one one_ne_zero
      hrayA (le_of_eq Complex.one_im.symm) hs' ht hst
    have h3 := hdd 0 s hs' t ht hst
    rw [hRe, show alpha 1 = 0 by simpa using alpha_of_pos one_pos, sub_zero] at h3
    have h4 : a0.arg s t - l.turn (chartPath l (g 0) s) (chartPath l (g 0) t) = d := h3
    exact ⟨by linarith, ρ, hρ, by rw [e, mul_one]⟩
  have hwallC : ∀ s ∈ cutSet (w₁ 2) (w₂ 2), ∀ t ∈ cutSet (w₁ 2) (w₂ 2), s < t →
      a1.arg s t = l.turn (chartPath l (g 2) s) (chartPath l (g 2) t) + d + π := by
    intro s hs' t ht hst
    have hRe := (wall_arg hd (hg 2) (hcut 2) (hR 2) (ζ := -1) (by rw [norm_neg, norm_one])
      (neg_ne_zero.2 one_ne_zero) hrayC (by simp) hs' ht hst).2
    have h3 := hdd 2 s hs' t ht hst
    rw [hRe, show alpha (-1) = π by simpa using alpha_of_neg (show (-1 : ℝ) < 0 by norm_num)] at h3
    have h4 : a1.arg s t - l.turn (chartPath l (g 2) s) (chartPath l (g 2) t) - π = d := h3
    linarith
  -- the defect is a full turn
  have hpair : PairLift chartDom l.liftMap l.turn := hl.1.2.2.2.2
  obtain ⟨n, hn⟩ : ∃ n : ℤ, d = n * fullTurn := by
    obtain ⟨t₀, ht₀⟩ := cutSet_nonempty (hcut 0)
    obtain ⟨s, hs'⟩ := (cut_before (hcut 0) ht₀).exists
    set z := chartPath l (g 0) with hz
    obtain ⟨harg0, ρ, hρ, e⟩ := hwallA s hs'.1 t₀ ht₀ hs'.2
    have hzs := (path_spec (hg 0) (hcut 0) hs'.1 hd).1
    have hzt := (path_spec (hg 0) (hcut 0) ht₀ hd).1
    have hne : z s ≠ z t₀ := by
      intro h
      rw [h, sub_self] at e
      exact hρ.ne' (Complex.ofReal_eq_zero.1 e.symm)
    have h5 := (hpair.2 _ hzs _ hzt hne).1
    rw [e, ← argOf_pos_mul hρ, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ.ne'),
      path_eq hd (hg 0) (hcut 0) ht₀, path_eq hd (hg 0) (hcut 0) hs'.1] at h5
    have h6 := (hR 0).lift.2 (s, t₀) ⟨mem_univ _, mem_univ _, hs'.2⟩
    obtain ⟨n, hn⟩ := Lib.N27_3.argOf_sub h6 h5
    refine ⟨n, ?_⟩
    have h7 : a0.arg s t₀ - l.turn (z s) (z t₀) = n * fullTurn := hn
    linarith
  -- agreement of a dilated and shifted lens with the walls
  have hagree : ∀ κ : ℝ, 0 < κ → ∀ j : Lens, (∀ w, j.liftMap w = l.liftMap ((κ : ℂ) * w)) →
      (∀ z w, j.turn z w = l.turn ((κ : ℂ) * z) ((κ : ℂ) * w) + d) → j.calibrated a0 a1 := by
    intro κ hκ j hjf hjt
    have hray : ∀ (e : Side), ∀ x ∈ e.ray, (κ : ℂ) * (x : ℂ) ∈ chartDom := by
      intro e x hx
      rw [← Complex.ofReal_mul]
      refine mem_chartDom.2 ⟨by simp, Complex.ofReal_ne_zero.2 (mul_ne_zero hκ.ne' fun h => ?_)⟩
      have : 0 < e.sign * x := hx
      simp [h] at this
    constructor
    · intro s _ t _ hst x hx y hy hxs hyt
      rw [hjf] at hxs hyt
      obtain ⟨hsJ, hsz⟩ := path_hit hd (hg 0) (hcut 0) (hray _ x hx) hxs
      obtain ⟨htJ, htz⟩ := path_hit hd (hg 0) (hcut 0) (hray _ y hy) hyt
      have h3 := (hwallA s hsJ t htJ hst).1
      rw [hsz, htz] at h3
      rw [h3, hjt]
      show _ = _ + 0
      rw [add_zero]
    · intro s _ t _ hst x hx y hy hxs hyt
      rw [hjf] at hxs hyt
      obtain ⟨hsJ, hsz⟩ := path_hit hd (hg 2) (hcut 2) (hray _ x hx) hxs
      obtain ⟨htJ, htz⟩ := path_hit hd (hg 2) (hcut 2) (hray _ y hy) hyt
      have h3 := hwallC s hsJ t htJ hst
      rw [hsz, htz] at h3
      rw [h3, hjt]
      rfl
  refine ⟨?_, ?_, fun hcal => ?_⟩
  · obtain ⟨κ, hκ, hsc⟩ := exists_scale hl.1
    refine ⟨rescaled l κ d, ⟨incident_rescaled hl hκ n hn, hagree κ hκ _ (fun w => ?_)
      fun z w => rfl⟩, rfl, hsc d⟩
    show unpack (l.chart (dilate κ (pt w))) = unpack (l.chart (pt ((κ : ℂ) * w)))
    rfl
  · refine ⟨⟨l.dom, l.chart, fun z w => l.turn z w + d⟩,
      ⟨incident_add hl n hn, hagree 1 one_pos _ (fun w => ?_) fun z w => ?_⟩, rfl, rfl⟩
    · rw [Complex.ofReal_one, one_mul]
      rfl
    · simp only [Complex.ofReal_one, one_mul]
  · -- the given lens is calibrated, so the defect vanishes
    have hd0 : d = 0 := by
      obtain ⟨t₀, ht₀⟩ := cutSet_nonempty (hcut 0)
      obtain ⟨s, hs'⟩ := (cut_before (hcut 0) ht₀).exists
      have h3 := (hwallA s hs'.1 t₀ ht₀ hs'.2).1
      obtain ⟨x, hx, ex⟩ := wall_ray hd (hg 0) (hcut 0) (e := .right) hl.2.2.2.2.1 hs'.1
      obtain ⟨y, hy, ey⟩ := wall_ray hd (hg 0) (hcut 0) (e := .right) hl.2.2.2.2.1 ht₀
      have hI : a0.I = univ := hs.1.1
      have h4 := hcal.1 s (hI ▸ mem_univ _) t₀ (hI ▸ mem_univ _) hs'.2 x hx y hy
        (by rw [← ex]; exact path_eq hd (hg 0) (hcut 0) hs'.1)
        (by rw [← ey]; exact path_eq hd (hg 0) (hcut 0) ht₀)
      rw [← ex, ← ey] at h4
      have h5 : a0.arg s t₀ = l.turn (chartPath l (g 0) s) (chartPath l (g 0) t₀) + 0 := h4
      linarith
    intro u hu v hv huv s _ t _ hst hbs hbt
    obtain ⟨hsJ, htJ, hst', hsz, htz, hRr⟩ :=
      passage_arg hd (hg 1) (hcut 1) (hR 1) u hu v hv huv s t hbs hbt
    have h3 := hdd 1 s hsJ t htJ hst'
    rw [hRr, hsz, htz, hd0] at h3
    have h4 := sub_eq_zero.1 h3
    have h5 := sub_eq_iff_eq_add.1 h4
    exact h5

/-! ## Node 29.7, branches -/

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ}
  {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}

theorem branches (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ))
    (hl : ∀ᵐ x ∂P, logPartition (sheets p (θ 0) (γ x 0) 0)
      (sheets p (θ 1) (γ x 1) 0) (sheets p (θ 0) (γ x 0) 1)) :
    ∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (γ x 0).ground ((γ x 0).companion (γ x 1)) := by
  filter_upwards [sampled hp hk hg hd] with x hs
  have hs' := stripData_deckBy (γ x 0).groundIndex hs
  rw [← sheets_addIndex, ← sheets_addIndex, ← sheets_addIndex] at hs'
  have harg : ∀ (θ' : ℝ) (β : Ray) (j : ℤ), (sheets p θ' β j).I = univ →
      (sheets p θ' β j).arg = logSecants univ (sheets p θ' β j).pos := by
    intro θ' β j hI
    show logSecants (sheets p θ' β j).I (sheets p θ' β j).pos = _
    rw [hI]
  intro l hl'
  exact banks_det hs' (harg _ _ _ hs'.1.1) (harg _ _ _ hs'.2.1.1) (harg _ _ _ hs'.2.2.1.1) l hl'

end IGBlueprint.Lib.N29_7
