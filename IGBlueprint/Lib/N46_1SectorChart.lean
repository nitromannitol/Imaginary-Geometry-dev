import IGBlueprint.LensFields
import IGBlueprint.Lib.N46_1StripChart
import InteractingSLE.Spec.Sec7.Lemma71EDomain

/-!
# A measurable chart of a sector

`exists_measurable_sectorChart`: for two random disjoint proper log lines whose positions at fixed
times are measurable, the lens charts of the region between them have one measurable version on the
half plane. Two scaled lenses of the same sector therefore have the same chart. The lines are
arbitrary: nothing refers to a field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib.N34_3
open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper (H)

/-! ### A lens chart is a strip chart -/

private theorem packed_liftMap {l : Lens} (hv : l.valid) {z : ℂ} (hz : z ∈ H) :
    packed (l.liftMap z) = l.chart (pt z) := by
  obtain ⟨w, -, hw⟩ := hv.2.1 (show pt z ∈ half from mem_image_of_mem pt hz)
  show packed (unpack (l.chart (pt z))) = _
  rw [← hw, unpack_packed]

private theorem liftMap_conf {l : Lens} (hv : l.valid) :
    IsConformalBijection l.liftMap H (points l.dom) := by
  obtain ⟨⟨-, -, hbij, -, hdiff⟩, -, -, -, -⟩ := hv
  have hmem : ∀ z ∈ H, pt z ∈ half := fun z hz => mem_image_of_mem pt hz
  have himg : ∀ z ∈ H, l.liftMap z ∈ points l.dom := by
    intro z hz
    obtain ⟨w, hw, e⟩ := hbij.mapsTo (hmem z hz)
    have : w = l.liftMap z := pt_injective e
    exact this ▸ hw
  refine ⟨fun z hz => ?_, himg, fun z hz w hw h => ?_, fun w hw => ?_⟩
  · exact (hdiff z (hmem z hz) (OnePoint.coe_ne_infty _)).differentiableWithinAt
  · refine pt_injective (hbij.injOn (hmem z hz) (hmem w hw) ?_)
    exact congrArg pt h
  · obtain ⟨x, ⟨z, hz, rfl⟩, e⟩ := hbij.surjOn (show pt w ∈ onSphere l.dom from mem_image_of_mem pt hw)
    exact ⟨z, hz, pt_injective e⟩

private theorem tendsto_of_image {l : Lens} (hv : l.valid) {x : ℕ → Sph} {p : Sph}
    (hx : ∀ n, x n ∈ closure half) (hp : p ∈ closure half)
    (h : Tendsto (fun n => l.chart (x n)) atTop (𝓝 (l.chart p))) : Tendsto x atTop (𝓝 p) := by
  have hc : ContinuousOn l.chart (closure half) := hv.2.2.1
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  refine hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hx) fun q hq hcl => ?_
  refine hv.2.2.2.1.injOn hq hp ?_
  have hne : (𝓝 q ⊓ map x atTop).NeBot := hcl
  have h1 : Tendsto l.chart (𝓝 q ⊓ map x atTop) (𝓝 (l.chart q)) := by
    refine (hc q hq).mono_left (le_inf inf_le_left (le_principal_iff.2 ?_))
    exact mem_inf_of_right (mem_map.2 (Eventually.of_forall hx))
  have h2 : Tendsto l.chart (𝓝 q ⊓ map x atTop) (𝓝 (l.chart p)) :=
    (tendsto_map'_iff.2 h).mono_left inf_le_right
  exact tendsto_nhds_unique h1 h2

private theorem continuousAt_value {q : ℂ} : ContinuousAt value (pt q) := by
  have : Tendsto value (𝓝 (pt q)) (𝓝 q) := by
    rw [show (𝓝 (pt q)) = map pt (𝓝 q) from OnePoint.nhds_coe_eq q, tendsto_map'_iff]
    exact tendsto_id
  exact this

/-- **A valid lens with the two ends at `-1`, `1` gives a strip chart** of its domain. -/
theorem stripEnds_of_lens {l : Lens} (hv : l.valid) (he : l.entry = pt (-1)) (hx : l.exit = pt 1)
    (hinj : InjOn Complex.exp (points l.dom)) (hs : l.scaled) {w₀ : ℂ} (hw₀ : w₀ ∈ points l.dom)
    (hmark : Complex.exp w₀ = planeList (sInf {i | planeList i ∈ l.physical})) :
    StripEnds (points l.dom) w₀ l.liftMap := by
  have hconf := liftMap_conf hv
  have hmem : ∀ z ∈ H, pt z ∈ closure half := fun z hz => subset_closure (mem_image_of_mem pt hz)
  have hpc : ∀ z ∈ H, pt (packedC (l.liftMap z)) = l.chart (pt z) := by
    intro z hz
    rw [← packed_eq]
    exact packed_liftMap hv hz
  have hval : ∀ (x : ℕ → ℂ) (p : ℂ), (∀ n, x n ∈ H) →
      Tendsto (fun n => l.chart (pt (x n))) atTop (𝓝 (pt p)) →
      p ∈ closure (packedC '' points l.dom) := by
    intro x p hxH ht
    refine mem_closure_of_tendsto (f := fun n => packedC (l.liftMap (x n))) (b := atTop) ?_
      (Eventually.of_forall fun n => mem_image_of_mem _ (hconf.2.mapsTo (hxH n)))
    refine (continuousAt_value.tendsto.comp ht).congr fun n => ?_
    simp only [Function.comp_apply, ← hpc _ (hxH n)]
    rfl
  have hin : ∀ (p : Sph), p ∈ closure half → ∀ x : ℕ → ℂ, (∀ n, x n ∈ H) →
      Tendsto (fun n => pt (x n)) atTop (𝓝 p) →
      Tendsto (fun n => l.chart (pt (x n))) atTop (𝓝 (l.chart p)) := by
    intro p hp x hxH ht
    exact (hv.2.2.1 p hp).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall fun n => hmem _ (hxH n)⟩)
  have hinvq : ∀ q : ℕ → ℂ, (∀ n, q n ∈ points l.dom) → ∀ n,
      Function.invFunOn l.liftMap H (q n) ∈ H ∧
      l.chart (pt (Function.invFunOn l.liftMap H (q n))) = pt (packedC (q n)) := by
    intro q hq n
    have hs' := hconf.2.surjOn (hq n)
    have h1 := Function.invFunOn_mem hs'
    refine ⟨h1, ?_⟩
    rw [← hpc _ h1, Function.invFunOn_eq hs']
  have htoC : ∀ (q : ℕ → ℂ) (p : ℂ), Tendsto (fun n => packedC (q n)) atTop (𝓝 p) →
      Tendsto (fun n => pt (packedC (q n))) atTop (𝓝 (pt p)) := fun q p h =>
    (OnePoint.continuous_coe.tendsto p).comp h
  refine
    { conf := hconf
      mark := ?_
      memlo := ?_
      memhi := ?_
      lo := ?_
      hi := ?_ }
  · obtain ⟨z, hz, hn, hp⟩ := hs
    have h1 : l.liftMap z ∈ points l.dom := hconf.2.mapsTo hz
    exact ⟨z, hz, hn, hinj h1 hw₀ (hp.trans hmark.symm)⟩
  · set x : ℕ → ℂ := fun n => ((1 / (n + 1) : ℝ) : ℂ) * Complex.I with hxd
    have hxH : ∀ n, x n ∈ H := by
      intro n
      show 0 < (x n).im
      simp only [hxd, Complex.mul_I_im, Complex.ofReal_re]
      positivity
    have h0 : Tendsto x atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => ((1 / (n + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have := h.mul_const Complex.I
      rwa [Complex.ofReal_zero, zero_mul] at this
    refine hval x (-1) hxH ?_
    rw [← he]
    exact hin (pt 0) zero_mem_closure_half x hxH ((OnePoint.continuous_coe.tendsto 0).comp h0)
  · set x : ℕ → ℂ := fun n => ((n + 1 : ℝ) : ℂ) * Complex.I with hxd
    have hxH : ∀ n, x n ∈ H := by
      intro n
      show 0 < (x n).im
      simp only [hxd, Complex.mul_I_im, Complex.ofReal_re]
      positivity
    have h0 : Tendsto x atTop (cocompact ℂ) := by
      refine tendsto_norm_atTop_iff_cobounded.1 ?_ |>.mono_right
        (Metric.cobounded_eq_cocompact (α := ℂ)).le
      refine (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop).congr fun n => ?_
      simp only [hxd, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
      rw [Real.norm_of_nonneg (by positivity)]
    have hpole : Tendsto (fun n => pt (x n)) atTop (𝓝 pole) := by
      have : Tendsto (fun z : ℂ => pt z) (cocompact ℂ) (𝓝 pole) := by
        rw [← coclosedCompact_eq_cocompact]
        exact OnePoint.tendsto_coe_infty
      exact this.comp h0
    refine hval x 1 hxH ?_
    rw [← hx]
    exact hin pole pole_mem_closure_half x hxH hpole
  · intro q hq ht
    have h1 := htoC q (-1) ht
    rw [← he] at h1
    have h2 := tendsto_of_image hv (x := fun n => pt (Function.invFunOn l.liftMap H (q n)))
      (p := pt 0) (fun n => hmem _ (hinvq q hq n).1) zero_mem_closure_half
      (h1.congr fun n => ((hinvq q hq n).2).symm)
    exact OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 h2
  · intro q hq ht
    have h1 := htoC q 1 ht
    rw [← hx] at h1
    have h2 := tendsto_of_image hv (x := fun n => pt (Function.invFunOn l.liftMap H (q n)))
      (p := pole) (fun n => hmem _ (hinvq q hq n).1) pole_mem_closure_half
      (h1.congr fun n => ((hinvq q hq n).2).symm)
    refine tendsto_norm_atTop_iff_cobounded.2 ?_
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
    refine tendsto_def.2 fun s hs => ?_
    obtain ⟨t, ⟨htc, htk⟩, hts⟩ := Filter.hasBasis_coclosedCompact.mem_iff.1 hs
    have hopen : (pt '' t)ᶜ ∈ 𝓝 pole := by
      refine IsOpen.mem_nhds ?_ ?_
      · rw [isOpen_compl_iff]
        exact (htk.image OnePoint.continuous_coe).isClosed
      · rintro ⟨z, -, hz⟩
        exact OnePoint.coe_ne_infty z hz
    filter_upwards [h2 hopen] with n hn
    exact hts fun hmemt => hn (mem_image_of_mem pt hmemt)

/-! ### The region between two proper lines -/

private theorem isClosed_range_of_proper {a : Passage} (ha : ProperLine a) :
    IsClosed (range a.pos) := by
  have h : Tendsto a.pos (cocompact ℝ) (cocompact ℂ) := by
    rw [cocompact_eq_atBot_atTop, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_sup.2 ⟨?_, ?_⟩
    · exact tendsto_atTop_mono (fun t => Complex.abs_re_le_norm (a.pos t))
        (tendsto_abs_atBot_atTop.comp ha.bot)
    · exact tendsto_atTop_mono (fun t => Complex.abs_re_le_norm (a.pos t))
        (tendsto_abs_atTop_atTop.comp ha.top)
  exact (isProperMap_iff_tendsto_cocompact.2 ⟨ha.cont, h⟩).isClosed_range

/-- The vertical ray from far enough out misses a proper line. -/
private theorem vertical_free {a : Passage} (ha : ProperLine a) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ M : ℕ, ∀ y : ℝ, (M : ℝ) ≤ y → ((σ * y : ℝ) : ℂ) * Complex.I ∉ range a.pos := by
  have hcl := isClosed_range_of_proper ha
  obtain ⟨T1, hT1⟩ := eventually_atBot.1 (ha.bot.eventually (eventually_lt_atBot 0))
  obtain ⟨T2, hT2⟩ := eventually_atTop.1 (ha.top.eventually (eventually_gt_atTop 0))
  obtain ⟨C, hC⟩ := (isCompact_Icc.image ha.cont).isBounded.exists_norm_le (s := a.pos '' Icc T1 T2)
  obtain ⟨M, hM⟩ := exists_nat_gt C
  refine ⟨M, fun y hy ⟨t, ht⟩ => ?_⟩
  have hre : (a.pos t).re = 0 := by rw [ht]; simp
  have ht1 : T1 ≤ t := by
    by_contra h
    exact (hT1 t (le_of_not_ge h)).ne hre
  have ht2 : t ≤ T2 := by
    by_contra h
    exact (hT2 t (le_of_not_ge h)).ne' hre
  have h1 := hC _ (mem_image_of_mem a.pos ⟨ht1, ht2⟩)
  rw [ht, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 : y ≤ |σ * y| := by
    rw [abs_mul]
    have : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    rw [this, one_mul]
    exact le_abs_self y
  linarith

/-- The side of a proper line which holds the far end of the vertical ray with sign `σ`. -/
private def side (a : Passage) (σ : ℝ) : Set ℂ :=
  {z | ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range a.pos)ᶜ (((σ * y : ℝ) : ℂ) * Complex.I)}

private theorem above_eq (a : Passage) : a.above = side a 1 := by
  ext z
  simp [Passage.above, side]

private theorem below_eq (a : Passage) : a.below = side a (-1) := by
  ext z
  show (∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn (range a.pos)ᶜ ((y : ℂ) * Complex.I)) ↔ _
  rw [← map_neg_atTop, eventually_map]
  simp only [side, mem_ofPred_eq, neg_one_mul]

private theorem side_comp {a : Passage} (ha : ProperLine a) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → side a σ
      = connectedComponentIn (range a.pos)ᶜ (((σ * N : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨M, hM⟩ := vertical_free ha σ hσ
  have key : ∀ y y' : ℝ, (M : ℝ) ≤ y → (M : ℝ) ≤ y' →
      connectedComponentIn (range a.pos)ᶜ (((σ * y : ℝ) : ℂ) * Complex.I)
        = connectedComponentIn (range a.pos)ᶜ (((σ * y' : ℝ) : ℂ) * Complex.I) := by
    intro y y' hy hy'
    set f : ℝ → ℂ := fun t => ((σ * t : ℝ) : ℂ) * Complex.I with hf
    have hfc : Continuous f :=
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const
    have hsub : f '' Ici (M : ℝ) ⊆ (range a.pos)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      exact hM t ht
    have h := (isPreconnected_Ici.image f hfc.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f (show y ∈ Ici (M : ℝ) from hy)) hsub
    exact connectedComponentIn_eq (h (mem_image_of_mem f (show y' ∈ Ici (M : ℝ) from hy')))
  refine ⟨M, fun N hN => ?_⟩
  have hN' : (M : ℝ) ≤ N := by exact_mod_cast hN
  ext z
  constructor
  · intro hz
    obtain ⟨y, hy, hyM⟩ := (hz.and (eventually_ge_atTop (M : ℝ))).exists
    rwa [key N y hN' hyM]
  · intro hz
    filter_upwards [eventually_ge_atTop (M : ℝ)] with y hy
    rwa [key y N hy hN']

section Measurable

variable {Ω : Type*} [MeasurableSpace Ω] {a : Ω → Passage} (ha : ∀ ω, ProperLine (a ω))
  (ham : ∀ t, Measurable fun ω => (a ω).pos t)
include ha ham

private theorem meas_free (c : ℂ) (r : ℝ) :
    MeasurableSet {ω | closedBall c r ⊆ (range (a ω).pos)ᶜ} := by
  rcases lt_or_ge r 0 with hr | hr
  · have : {ω | closedBall c r ⊆ (range (a ω).pos)ᶜ} = univ := by
      ext ω; simp [closedBall_eq_empty.2 hr]
    rw [this]; exact MeasurableSet.univ
  have e : {ω | closedBall c r ⊆ (range (a ω).pos)ᶜ} = ⋃ m : ℕ, ⋂ q : ℚ,
      {ω | r + 1 / (m + 1) ≤ dist ((a ω).pos q) c} := by
    ext ω
    simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
    have hcl := isClosed_range_of_proper (ha ω)
    constructor
    · intro h
      obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall c r).exists_cthickening_subset_open
        hcl.isOpen_compl h
      rw [cthickening_closedBall hδ.le hr] at hsub
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      refine ⟨m, fun q => ?_⟩
      by_contra hlt
      refine hsub (show (a ω).pos q ∈ closedBall c (δ + r) from ?_) ⟨_, rfl⟩
      rw [mem_closedBall]
      linarith [le_of_not_ge hlt]
    · rintro ⟨m, hm⟩ z hz ⟨t, rfl⟩
      have hm0 : (0 : ℝ) < 1 / (m + 1) := by positivity
      have hcont : Continuous fun t => dist ((a ω).pos t) c := (ha ω).cont.dist continuous_const
      have hall : ∀ t : ℝ, r + 1 / (m + 1) ≤ dist ((a ω).pos t) c := fun t =>
        Rat.denseRange_cast.induction_on (p := fun t => r + 1 / (m + 1) ≤ dist ((a ω).pos t) c) t
          (isClosed_le continuous_const hcont) hm
      rw [mem_closedBall] at hz
      linarith [hall t]
  rw [e]
  refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q => ?_
  exact measurableSet_le measurable_const ((ham q).dist measurable_const)

private theorem meas_comp (p c : ℂ) (r : ℝ) :
    MeasurableSet {ω | p ∈ (range (a ω).pos)ᶜ ∧
      closedBall c r ⊆ connectedComponentIn (range (a ω).pos)ᶜ p} := by
  have hmem : MeasurableSet {ω | p ∈ (range (a ω).pos)ᶜ} := by
    have e : {ω | p ∈ (range (a ω).pos)ᶜ} = {ω | closedBall p 0 ⊆ (range (a ω).pos)ᶜ} := by
      ext ω; simp
    rw [e]; exact meas_free ha ham p 0
  have h := InteractingSLE.Sec7.Lemma71E.measurableSet_closedBall_subset_component
    (Ω := {ω // p ∈ (range (a ω).pos)ᶜ}) (U := fun ω => (range (a ω.1).pos)ᶜ)
    (fun ω => (isClosed_range_of_proper (ha ω.1)).isOpen_compl)
    (fun c' r' => (meas_free ha ham c' r').preimage measurable_subtype_coe)
    (e := fun _ => p) (Np := fun _ => 0) measurable_const (fun ω => ω.2) c r
  have h' := hmem.subtype_image h
  have e : {ω | p ∈ (range (a ω).pos)ᶜ ∧
      closedBall c r ⊆ connectedComponentIn (range (a ω).pos)ᶜ p}
      = Subtype.val '' {ω : {ω // p ∈ (range (a ω).pos)ᶜ} |
        closedBall c r ⊆ connectedComponentIn (range (a ω.1).pos)ᶜ p} := by
    ext ω
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨ω, h1⟩, h2, rfl⟩
    · rintro ⟨ω', h2, rfl⟩
      exact ⟨ω'.2, h2⟩
  rw [e]
  exact h'

private theorem meas_side {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    MeasurableSet {ω | closedBall c r ⊆ side (a ω) σ} := by
  have e : {ω | closedBall c r ⊆ side (a ω) σ} = ⋃ M : ℕ, ⋂ N : ℕ, ⋂ (_ : M ≤ N),
      {ω | (((σ * N : ℝ) : ℂ) * Complex.I) ∈ (range (a ω).pos)ᶜ ∧
        closedBall c r ⊆ connectedComponentIn (range (a ω).pos)ᶜ (((σ * N : ℝ) : ℂ) * Complex.I)} := by
    ext ω
    simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
    obtain ⟨M0, hM0⟩ := side_comp (ha ω) hσ
    obtain ⟨M1, hM1⟩ := vertical_free (ha ω) σ hσ
    constructor
    · intro h
      refine ⟨max M0 M1, fun N hN => ⟨hM1 N (by exact_mod_cast (le_max_right M0 M1).trans hN), ?_⟩⟩
      rwa [← hM0 N ((le_max_left M0 M1).trans hN)]
    · rintro ⟨M, hM⟩
      rw [hM0 (max M M0) (le_max_right _ _)]
      exact (hM _ (le_max_left _ _)).2
  rw [e]
  exact MeasurableSet.iUnion fun M => MeasurableSet.iInter fun N => MeasurableSet.iInter fun _ =>
    meas_comp ha ham _ c r

end Measurable

private theorem gap_eq (a c : Passage) : a.gapRegion c = side a 1 ∩ side c (-1) := by
  rw [Passage.gapRegion, above_eq, below_eq]

private theorem side_subset (a : Passage) (σ : ℝ) : side a σ ⊆ (range a.pos)ᶜ := by
  intro z hz
  obtain ⟨y, hy⟩ := hz.exists
  exact connectedComponentIn_subset _ _ hy

/-- **The region between two random proper lines is measurable** in the sense the measurable Riemann
map asks for. -/
theorem measurableSet_closedBall_subset_gap {Ω : Type*} [MeasurableSpace Ω] {a c : Ω → Passage}
    (ha : ∀ ω, ProperLine (a ω)) (hc : ∀ ω, ProperLine (c ω))
    (ham : ∀ t, Measurable fun ω => (a ω).pos t) (hcm : ∀ t, Measurable fun ω => (c ω).pos t)
    (z : ℂ) (r : ℝ) : MeasurableSet {ω | closedBall z r ⊆ (a ω).gapRegion (c ω)} := by
  rcases lt_or_ge r 0 with hr | hr
  · have : {ω | closedBall z r ⊆ (a ω).gapRegion (c ω)} = univ := by
      ext ω; simp [closedBall_eq_empty.2 hr]
    rw [this]; exact MeasurableSet.univ
  have e : {ω | closedBall z r ⊆ (a ω).gapRegion (c ω)}
      = {ω | closedBall z r ⊆ side (a ω) 1} ∩ {ω | closedBall z r ⊆ side (c ω) (-1)} := by
    ext ω
    simp only [gap_eq, subset_inter_iff, mem_inter_iff, mem_ofPred_eq]
  rw [e]
  exact (meas_side ha ham (Or.inl rfl) z hr).inter (meas_side hc hcm (Or.inr rfl) z hr)

set_option maxHeartbeats 2000000 in
/-- **A measurable chart of the sector between two random proper lines.** Every scaled lens whose
domain is the sector has this chart. -/
theorem exists_measurable_sectorChart {Ω : Type*} [MeasurableSpace Ω] (a c : Ω → Passage)
    (ha : ∀ ω, ProperLine (a ω)) (hc : ∀ ω, ProperLine (c ω))
    (ham : ∀ t, Measurable fun ω => (a ω).pos t) (hcm : ∀ t, Measurable fun ω => (c ω).pos t)
    (hcon : ∀ ω, IsConnected ((a ω).gapRegion (c ω)))
    (hinj : ∀ ω, InjOn Complex.exp ((a ω).gapRegion (c ω)))
    (hl : ∀ ω, ∃ l : Lens, l.valid ∧ points l.dom = (a ω).gapRegion (c ω) ∧ l.entry = pt (-1) ∧
      l.exit = pt 1 ∧ l.scaled) :
    ∃ g : Ω → ℂ → ℂ, (∀ z, Measurable fun ω => g ω z) ∧
      ∀ ω (l : Lens), l.valid → points l.dom = (a ω).gapRegion (c ω) → l.entry = pt (-1) →
        l.exit = pt 1 → l.scaled → EqOn l.liftMap (g ω) H := by
  classical
  set U : Ω → Set ℂ := fun ω => (a ω).gapRegion (c ω) with hU
  have hmeas := measurableSet_closedBall_subset_gap ha hc ham hcm
  have hmemU : ∀ w : ℂ, MeasurableSet {ω | w ∈ U ω} := by
    intro w
    have e : {ω | w ∈ U ω} = {ω | closedBall w 0 ⊆ U ω} := by ext ω; simp
    rw [e]; exact hmeas w 0
  have hUo : ∀ ω, IsOpen (U ω) := by
    intro ω
    obtain ⟨M1, h1⟩ := side_comp (ha ω) (Or.inl rfl)
    obtain ⟨M2, h2⟩ := side_comp (hc ω) (Or.inr rfl)
    simp only [hU, gap_eq]
    rw [h1 M1 le_rfl, h2 M2 le_rfl]
    exact (isClosed_range_of_proper (ha ω)).isOpen_compl.connectedComponentIn.inter
      (isClosed_range_of_proper (hc ω)).isOpen_compl.connectedComponentIn
  have hphys : ∀ ω (l : Lens), points l.dom = U ω →
      {i | planeList i ∈ l.physical} = {i | planeList i ∈ Complex.exp '' U ω} := by
    intro ω l h
    simp only [Lens.physical, h]
  set j : Ω → ℕ := fun ω => sInf {i | planeList i ∈ Complex.exp '' U ω} with hj
  -- the preimages of one listed point
  set lg : ℕ → ℤ → ℂ := fun i k => Complex.log (planeList i) + k * (2 * π * Complex.I) with hlg
  have hex : ∀ ω, ∃ k : ℤ, lg (j ω) k ∈ U ω := by
    intro ω
    obtain ⟨l, hv, hd, -, -, z, hz, -, hp⟩ := hl ω
    rw [hphys ω l hd] at hp
    have hmem : l.liftMap z ∈ U ω := by
      have h1 := (liftMap_conf hv).2.mapsTo hz
      rw [hd] at h1
      exact h1
    have hp' : Complex.exp (l.liftMap z) = planeList (j ω) := hp
    have h0 : planeList (j ω) ≠ 0 := hp' ▸ Complex.exp_ne_zero _
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hp'.trans (Complex.exp_log h0).symm)
    exact ⟨k, by simp only [hlg]; rwa [← hk]⟩
  have hjm : Measurable j := by
    refine measurable_to_countable' fun n => ?_
    have hS : ∀ i, MeasurableSet {ω | planeList i ∈ Complex.exp '' U ω} := by
      intro i
      have e : {ω | planeList i ∈ Complex.exp '' U ω}
          = ⋃ k : ℤ, {ω | Complex.exp (lg i k) = planeList i ∧ lg i k ∈ U ω} := by
        ext ω
        simp only [mem_iUnion, mem_ofPred_eq]
        constructor
        · rintro ⟨w, hw, e⟩
          have h0 : planeList i ≠ 0 := e ▸ Complex.exp_ne_zero _
          obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (e.trans (Complex.exp_log h0).symm)
          have : lg i k = w := by rw [hk]
          exact ⟨k, this ▸ e, this ▸ hw⟩
        · rintro ⟨k, e, hw⟩
          exact ⟨_, hw, e⟩
      rw [e]
      exact MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter (hmemU _)
    have hne : ∀ ω, {i | planeList i ∈ Complex.exp '' U ω}.Nonempty := by
      intro ω
      obtain ⟨k, hk⟩ := hex ω
      obtain ⟨l, hv, hd, -, -, z, hz, -, hp⟩ := hl ω
      rw [hphys ω l hd] at hp
      have h1 := (liftMap_conf hv).2.mapsTo hz
      rw [hd] at h1
      exact ⟨j ω, l.liftMap z, h1, hp⟩
    have e : j ⁻¹' {n} = {ω | planeList n ∈ Complex.exp '' U ω}
        ∩ ⋂ i, ⋂ (_ : i < n), {ω | planeList i ∈ Complex.exp '' U ω}ᶜ := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff,
        mem_ofPred_eq, hj]
      constructor
      · intro h
        refine ⟨?_, fun i hi hPi => Nat.notMem_of_lt_sInf (h ▸ hi) hPi⟩
        have := Nat.sInf_mem (hne ω)
        rwa [h] at this
      · rintro ⟨h1, h2⟩
        exact le_antisymm (Nat.sInf_le h1) (le_csInf ⟨n, h1⟩ fun i hi =>
          not_lt.1 fun hlt => h2 i hlt hi)
    rw [e]
    exact (hS n).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (hS i).compl)
  -- the sheet of the marked point, listed by the natural numbers
  obtain ⟨en, hen⟩ := exists_surjective_nat ℤ
  set m : Ω → ℕ := fun ω => sInf {n | lg (j ω) (en n) ∈ U ω} with hm
  have hmm : Measurable m := by
    refine measurable_to_countable' fun n => ?_
    have hS : ∀ n, MeasurableSet {ω | lg (j ω) (en n) ∈ U ω} := by
      intro n
      have e : {ω | lg (j ω) (en n) ∈ U ω} = ⋃ i, (j ⁻¹' {i} ∩ {ω | lg i (en n) ∈ U ω}) := by
        ext ω
        simp
      rw [e]
      exact MeasurableSet.iUnion fun i => (hjm (measurableSet_singleton i)).inter
        (hmemU _)
    have hne : ∀ ω, {n | lg (j ω) (en n) ∈ U ω}.Nonempty := by
      intro ω
      obtain ⟨k, hk⟩ := hex ω
      obtain ⟨n, hn⟩ := hen k
      exact ⟨n, by rw [mem_ofPred_eq, hn]; exact hk⟩
    have e : m ⁻¹' {n} = {ω | lg (j ω) (en n) ∈ U ω}
        ∩ ⋂ i, ⋂ (_ : i < n), {ω | lg (j ω) (en i) ∈ U ω}ᶜ := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff,
        mem_ofPred_eq, hm]
      constructor
      · intro h
        refine ⟨?_, fun i hi hPi => Nat.notMem_of_lt_sInf (h ▸ hi) hPi⟩
        have := Nat.sInf_mem (hne ω)
        rwa [h] at this
      · rintro ⟨h1, h2⟩
        exact le_antisymm (Nat.sInf_le h1) (le_csInf ⟨n, h1⟩ fun i hi =>
          not_lt.1 fun hlt => h2 i hlt hi)
    rw [e]
    exact (hS n).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (hS i).compl)
  set w₀ : Ω → ℂ := fun ω => lg (j ω) (en (m ω)) with hw
  have hw₀m : Measurable w₀ :=
    (measurable_from_prod_countable_right (f := fun x : ℕ × ℕ => lg x.1 (en x.2))
      fun _ => measurable_from_nat).comp (hjm.prodMk hmm)
  have hw₀U : ∀ ω, w₀ ω ∈ U ω := by
    intro ω
    obtain ⟨k, hk⟩ := hex ω
    obtain ⟨n, hn⟩ := hen k
    exact Nat.sInf_mem (s := {n | lg (j ω) (en n) ∈ U ω}) ⟨n, by rw [mem_ofPred_eq, hn]; exact hk⟩
  have hw₀e : ∀ ω, Complex.exp (w₀ ω) = planeList (j ω) := by
    intro ω
    obtain ⟨l, hv, hd, -, -, z, hz, -, hp⟩ := hl ω
    rw [hphys ω l hd] at hp
    have h0 : planeList (j ω) ≠ 0 := by
      have hp' : Complex.exp (l.liftMap z) = planeList (j ω) := hp
      exact hp' ▸ Complex.exp_ne_zero _
    simp only [hw, hlg]
    rw [Complex.exp_add, Complex.exp_log h0, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsc : ∀ ω, IsSimplyConnected (U ω) := by
    intro ω
    obtain ⟨l, hv, hd, -⟩ := hl ω
    have hg := liftMap_conf hv
    rw [hd] at hg
    have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
    have hHs : IsSimplyConnected H := by
      have h : ContractibleSpace H :=
        (convex_halfSpace_im_gt (0 : ℝ)).contractibleSpace ⟨Complex.I, by simp⟩
      show SimplyConnectedSpace H
      infer_instance
    exact InteractingSLE.isSimplyConnected_of_isConformalBijection hH hg hHs
  have hne : ∀ ω, U ω ≠ univ := by
    intro ω h
    have h1 : (a ω).pos 0 ∈ U ω := h ▸ mem_univ _
    rw [hU] at h1
    simp only [gap_eq] at h1
    exact side_subset _ _ h1.1 ⟨0, rfl⟩
  obtain ⟨g, hgm, hg⟩ := exists_measurable_stripChart U w₀ hUo hcon hsc hne hw₀m hw₀U hmeas
  refine ⟨g, hgm, fun ω l hv hd he hx hs => ?_⟩
  have hd' : points l.dom = U ω := hd
  refine hg ω l.liftMap ?_
  have hmark : Complex.exp (w₀ ω) = planeList (sInf {i | planeList i ∈ l.physical}) := by
    rw [hphys ω l hd']
    exact hw₀e ω
  have h := stripEnds_of_lens hv he hx (hd' ▸ hinj ω) hs (hd' ▸ hw₀U ω) hmark
  rwa [hd'] at h

end IGBlueprint.Lib.N46_1
