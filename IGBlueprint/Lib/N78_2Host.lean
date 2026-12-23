import IGBlueprint.S77SupportData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N2_6Core
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.StageLaw

/-!
The word and the host chart of a ribbon in a vertical band whose end flanks lie on the left edge
and in a relatively open part of the right edge: the band itself is the host.
-/

namespace IGBlueprint.Lib.N78_2Host
open Set Filter Metric Complex MeasureTheory
open scoped Topology Real

/-- The vertical line `re = a`, without the pole. -/
def line (a : ℝ) : Set Sph := pt '' {z : ℂ | z.re = a}

/-- The open band `0 < re < M`. -/
def band (M : ℝ) : Set Sph := pt '' {z : ℂ | z.re ∈ Ioo 0 M}

/-! ### A step word -/

/-- The marks of the step function `χ 0, …, χ N` with mesh `h` on one side of zero. -/
noncomputable def stepMarks (σ h : ℝ) (χ : ℕ → ℝ) (N : ℕ) : Marks :=
  List.ofFn fun k : Fin (N+1) => (σ*(k.val*h), if k.val = 0 then χ 0 else χ k.val - χ (k.val-1))

theorem sum_steps (χ : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range (K+1), (if k = 0 then χ 0 else χ k - χ (k-1)) = χ K := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih]; simp

theorem sum_marks (l : Marks) (F : ℝ × ℝ → ℝ) (n : ℕ) (g : Fin n → ℝ × ℝ) (hl : l = List.ofFn g) :
    ∑ i : Fin l.length, F (l.get i) = ∑ k : Fin n, F (g k) := by
  subst hl
  rw [← List.sum_ofFn, ← List.sum_ofFn]
  congr 1
  apply List.ext_get <;> simp

theorem cum_stepMarks {σ h : ℝ} (hσ : |σ| = 1) (hh : 0 < h) (χ : ℕ → ℝ) (N : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (w : Word) (s : Side) (hw : w.atSide s = stepMarks σ h χ N) :
    w.cum s r = χ (min ⌊r/h⌋₊ N) := by
  unfold Word.cum
  simp only []
  rw [sum_marks (w.atSide s) (fun p => if |p.1| ≤ r then p.2 else 0) (N+1) _ hw]
  have key : ∀ k : ℕ, |σ*(k*h)| ≤ r ↔ k ≤ ⌊r/h⌋₊ := by
    intro k
    rw [abs_mul, hσ, one_mul, abs_of_nonneg (by positivity), Nat.le_floor_iff (div_nonneg hr hh.le),
      le_div_iff₀ hh]
  simp only [key]
  rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ ⌊r/h⌋₊ then (if k = 0 then χ 0 else χ k - χ (k-1)) else 0)]
  rw [← Finset.sum_filter]
  have e : (Finset.range (N+1)).filter (fun k => k ≤ ⌊r/h⌋₊) = Finset.range (min ⌊r/h⌋₊ N + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [e, sum_steps]

/-- One side: a step function which is `b` on the parameters landing in `B` and `ρ` on those
landing in `A`. -/
theorem exists_steps {Φ : ℝ → Sph} {A B : Set Sph} (hΦ : ContinuousOn Φ (Ici 0)) (hA : IsClosed A)
    (hB : IsClosed B) (h0 : Φ 0 ∈ B) (hAB : ∀ x ∈ A, x ∉ B) (hfar : ∀ᶠ r in atTop, Φ r ∉ B)
    (b ρ : ℝ) : ∃ h : ℝ, 0 < h ∧ ∃ χ : ℕ → ℝ, ∃ N : ℕ, χ 0 = b ∧
      ∀ r, 0 ≤ r → (Φ r ∈ B → χ (min ⌊r/h⌋₊ N) = b) ∧ (Φ r ∈ A → χ (min ⌊r/h⌋₊ N) = ρ) := by
  classical
  obtain ⟨R, hR⟩ := eventually_atTop.1 hfar
  set S := Ici (0:ℝ) ∩ Φ ⁻¹' B with hS
  set T := Ici (0:ℝ) ∩ Φ ⁻¹' A with hT
  have hSc : IsClosed S := hΦ.preimage_isClosed_of_isClosed isClosed_Ici hB
  have hTc : IsClosed T := hΦ.preimage_isClosed_of_isClosed isClosed_Ici hA
  have hSsub : S ⊆ Icc 0 (max R 0) := by
    intro r hr
    refine ⟨hr.1, ?_⟩
    by_contra hc
    exact hR r ((le_max_left _ _).trans (not_le.1 hc).le) hr.2
  have hScp : IsCompact S := isCompact_Icc.of_isClosed_subset hSc hSsub
  have hdis : S ⊆ Tᶜ := fun r hr ht => hAB _ ht.2 hr.2
  obtain ⟨δ, hδ, hsub⟩ := hScp.exists_thickening_subset_open hTc.isOpen_compl hdis
  set h := δ/2 with hh
  have hh0 : 0 < h := by positivity
  set N := ⌊max R 0/h⌋₊ + 1 with hN
  set χ : ℕ → ℝ := fun k => if N ≤ k then ρ else if ∃ t ∈ T, ⌊t/h⌋₊ = k then ρ else b with hχ
  have hSk : ∀ r ∈ S, χ (min ⌊r/h⌋₊ N) = b := by
    intro r hr
    have hlt : ⌊r/h⌋₊ < N := by
      have : ⌊r/h⌋₊ ≤ ⌊max R 0/h⌋₊ := Nat.floor_mono (by gcongr; exact (hSsub hr).2)
      omega
    rw [min_eq_left hlt.le]
    simp only [hχ]
    rw [if_neg (not_le.2 hlt), if_neg]
    rintro ⟨t, ht, e⟩
    refine hsub ?_ ht
    rw [mem_thickening_iff]
    refine ⟨r, hr, ?_⟩
    have a1 := Nat.floor_le (div_nonneg ht.1 hh0.le)
    have a2 := Nat.lt_floor_add_one (t/h)
    have b1 := Nat.floor_le (div_nonneg hr.1 hh0.le)
    have b2 := Nat.lt_floor_add_one (r/h)
    rw [e] at a1 a2
    rw [le_div_iff₀ hh0] at a1 b1
    rw [div_lt_iff₀ hh0] at a2 b2
    rw [Real.dist_eq, abs_lt]
    constructor <;> nlinarith
  refine ⟨h, hh0, χ, N, ?_, fun r hr => ⟨fun hb => hSk r ⟨hr, hb⟩, fun ha => ?_⟩⟩
  · have := hSk 0 ⟨self_mem_Ici, h0⟩
    simpa using this
  · simp only [hχ]
    by_cases hc : N ≤ min ⌊r/h⌋₊ N
    · rw [if_pos hc]
    · rw [if_neg hc, if_pos]
      refine ⟨r, ⟨hr, ha⟩, ?_⟩
      omega

theorem sign_abs (s : Side) : |s.sign| = 1 := by cases s <;> simp [Side.sign]

/-- A ready word with prescribed cumulative weights on two separated sets of parameters. -/
theorem exists_stepWord (Φ : Side → ℝ → Sph) {A B : Set Sph} (b ρ : Side → ℝ)
    (hΦ : ∀ e, ContinuousOn (Φ e) (Ici 0)) (hA : IsClosed A) (hB : IsClosed B) (h0 : ∀ e, Φ e 0 ∈ B)
    (hAB : ∀ x ∈ A, x ∉ B) (hfar : ∀ e, ∀ᶠ r in atTop, Φ e r ∉ B) (hb : ∀ e, -2 < b e) :
    ∃ w : Word, w.ready ∧ ∀ e r, 0 ≤ r → (Φ e r ∈ B → w.cum e r = b e) ∧ (Φ e r ∈ A → w.cum e r = ρ e) := by
  choose h hh χ N h0χ hχ using fun e => exists_steps (hΦ e) hA hB (h0 e) hAB (hfar e) (b e) (ρ e)
  let w : Word := ⟨stepMarks (-1) (h .left) (χ .left) (N .left),
    stepMarks 1 (h .right) (χ .right) (N .right)⟩
  have hside : ∀ e : Side, w.atSide e = stepMarks e.sign (h e) (χ e) (N e) := by
    intro e; cases e <;> rfl
  have hcum : ∀ e r, 0 ≤ r → w.cum e r = χ e (min ⌊r/h e⌋₊ (N e)) := fun e r hr =>
    cum_stepMarks (sign_abs e) (hh e) (χ e) (N e) hr w e (hside e)
  refine ⟨w, ⟨?_, ?_⟩, fun e r hr => ?_⟩
  · have hL : ∀ i : Fin w.left.length, w.xL i = -((i.val:ℝ)*h .left) := by
      intro i
      have key : ∀ (n : ℕ) (g : Fin n → ℝ × ℝ) (i : Fin (List.ofFn g).length),
          (List.ofFn g).get i = g (Fin.cast List.length_ofFn i) := fun n g i => List.get_ofFn g i
      exact (congrArg Prod.fst (key _ _ _)).trans
        (show -1 * (((i : ℕ) : ℝ) * h Side.left) = _ by ring)
    have hR : ∀ i : Fin w.right.length, w.xR i = (i.val:ℝ)*h .right := by
      intro i
      have key : ∀ (n : ℕ) (g : Fin n → ℝ × ℝ) (i : Fin (List.ofFn g).length),
          (List.ofFn g).get i = g (Fin.cast List.length_ofFn i) := fun n g i => List.get_ofFn g i
      exact (congrArg Prod.fst (key _ _ _)).trans
        (show 1 * (((i : ℕ) : ℝ) * h Side.right) = _ by ring)
    refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
    · rw [hL, hL]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) (hh _).le)
    · rw [hL]; exact neg_nonpos.2 (mul_nonneg (Nat.cast_nonneg _) (hh _).le)
    · rw [hR, hR]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) (hh _).le
    · rw [hR]; exact mul_nonneg (Nat.cast_nonneg _) (hh _).le
  · have zero : ∀ e : Side, (∑ i : Fin (w.atSide e).length,
        if |((w.atSide e).get i).1| ≤ 0 then ((w.atSide e).get i).2 else 0) = b e := by
      intro e
      have := hcum e 0 le_rfl
      simp only [Word.cum] at this
      rw [this]
      simp [h0χ]
    have hL : (∑ i ∈ Finset.univ.filter (fun i => w.xL i = 0), w.ρL i) = b .left := by
      rw [Finset.sum_filter, ← zero .left]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Word.xL, Word.ρL, abs_nonpos_iff]
      rfl
    have hR : (∑ i ∈ Finset.univ.filter (fun i => w.xR i = 0), w.ρR i) = b .right := by
      rw [Finset.sum_filter, ← zero .right]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Word.xR, Word.ρR, abs_nonpos_iff]
      rfl
    rintro (hc | hc)
    · rw [hL] at hc; linarith [hb .left]
    · rw [hR] at hc; linarith [hb .right]
  · rw [hcum e r hr]
    exact hχ e r hr

/-! ### Charts continuous up to the boundary -/

theorem half_subset_closure : half ⊆ closure half := subset_closure

/-- A chart continuous on the closed half plane has an inverse continuous at a boundary value
which is taken only once. -/
theorem tendsto_inverseOn {f : SphereMap} (hf : ContinuousOn f (closure half)) {G : Set Sph}
    (hbij : BijOn f half G) {x : Sph} (huniq : ∀ z ∈ closure half, f z = f x → z = x)
    {α : Type*} {l : Filter α} {g : α → Sph} (hg : Tendsto g l (𝓝 (f x))) (hgG : ∀ᶠ a in l, g a ∈ G) :
    Tendsto (fun a => InverseOn f half (g a)) l (𝓝 x) := by
  have inv : ∀ᶠ a in l, InverseOn f half (g a) ∈ half ∧ f (InverseOn f half (g a)) = g a := by
    filter_upwards [hgG] with a ha
    exact Classical.epsilon_spec (p := fun z => z ∈ half ∧ f z = g a) (hbij.surjOn ha)
  refine (isClosed_closure.isCompact (s := closure half)).tendsto_nhds_of_unique_mapClusterPt
    (inv.mono fun a ha => subset_closure ha.1) fun z hz hc => huniq z hz ?_
  set u := fun a => InverseOn f half (g a) with hu
  have hne : (l ⊓ comap u (𝓝 z)).NeBot := by
    rw [neBot_inf_comap_iff_map, inf_comm]
    exact hc
  have h1 : Tendsto u (l ⊓ comap u (𝓝 z)) (𝓝[closure half] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_comap.mono_left inf_le_right, ?_⟩
    exact (inv.filter_mono inf_le_left).mono fun a ha => subset_closure ha.1
  have h2 : Tendsto (fun a => f (u a)) (l ⊓ comap u (𝓝 z)) (𝓝 (f z)) := (hf z hz).tendsto.comp h1
  have h3 : Tendsto (fun a => f (u a)) (l ⊓ comap u (𝓝 z)) (𝓝 (f x)) :=
    (hg.mono_left inf_le_left).congr' ((inv.filter_mono inf_le_left).mono fun a ha => ha.2.symm)
  exact tendsto_nhds_unique h2 h3

theorem nhdsWithin_half_neBot {u : Sph} (hu : u ∈ closure half) : (𝓝[half] u).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 hu

theorem isOpen_half' : IsOpen half := OnePoint.isOpenMap_coe _ (isOpen_lt continuous_const Complex.continuous_im)

/-- A univalent chart into the finite plane sends no boundary point into its image. -/
theorem boundary_notMem {f : SphereMap} (hf : ContinuousOn f (closure half)) {M : ℝ} {U : Set Sph}
    (hbij : BijOn f half U) (hU : U ⊆ band M)
    (hd : ∀ z, pt z ∈ half → f (pt z) ≠ pole → DifferentiableAt ℂ (localCoord f) z)
    (hUo : IsOpen U) {u : Sph} (hu : u ∈ closure half) (hnu : u ∉ half) : f u ∉ U := by
  intro hmem
  obtain ⟨x0, hx0, e⟩ := hbij.surjOn hmem
  obtain ⟨z0, hz0, rfl⟩ := hx0
  have hH : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hz0' : 0 < z0.im := hz0
  have hmemH : ∀ z : ℂ, 0 < z.im → pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  have hfin : ∀ z : ℂ, 0 < z.im → f (pt z) = pt (localCoord f z) := by
    intro z hz
    obtain ⟨w, _, hw⟩ := hU (hbij.mapsTo (hmemH z hz))
    simp only [localCoord, Function.comp_apply, ← hw]
    rfl
  have han : AnalyticOnNhd ℂ (localCoord f) {z : ℂ | 0 < z.im} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => (hd z (hmemH z hz) ?_).differentiableWithinAt) hH
    rw [hfin z hz]
    exact OnePoint.coe_ne_infty _
  obtain ⟨V, W, hV, hW, huV, hx0W, hVW⟩ := t2_separation (fun h : u = pt z0 => hnu (h ▸ hmemH z0 hz0))
  have hN : {z : ℂ | 0 < z.im ∧ pt z ∈ W} ∈ 𝓝 z0 :=
    inter_mem (hH.mem_nhds hz0) ((hW.preimage OnePoint.continuous_coe).mem_nhds hx0W)
  have hopen : map (localCoord f) (𝓝 z0) ≥ 𝓝 (localCoord f z0) := by
    rcases (han z0 hz0).eventually_constant_or_nhds_le_map_nhds with hc | h
    · exfalso
      have : ∀ᶠ z in 𝓝[≠] z0, localCoord f z = localCoord f z0 ∧ 0 < z.im :=
        (hc.and (hH.mem_nhds hz0)).filter_mono nhdsWithin_le_nhds
      obtain ⟨z, ⟨h1, h2⟩, h3⟩ := (this.and self_mem_nhdsWithin).exists
      have h4 : f (pt z) = f (pt z0) := by rw [hfin z h2, hfin z0 hz0', h1]
      exact h3 (OnePoint.coe_injective (hbij.injOn (hmemH z h2) (hmemH z0 hz0) h4))
    · exact h
  have himg : pt '' (localCoord f '' {z : ℂ | 0 < z.im ∧ pt z ∈ W}) ∈ 𝓝 (f (pt z0)) := by
    rw [hfin z0 hz0', show pt (localCoord f z0) = ((localCoord f z0 : ℂ) : OnePoint ℂ) from rfl,
      OnePoint.nhds_coe_eq]
    exact image_mem_map (hopen (image_mem_map hN))
  have hev : ∀ᶠ x in 𝓝[half] u, f x ∈ pt '' (localCoord f '' {z : ℂ | 0 < z.im ∧ pt z ∈ W}) := by
    have : Tendsto f (𝓝[half] u) (𝓝 (f u)) :=
      (hf u hu).tendsto.mono_left (nhdsWithin_mono _ half_subset_closure)
    exact this.eventually (e ▸ himg)
  haveI := nhdsWithin_half_neBot hu
  have h5 : ∀ᶠ x in 𝓝[half] u, x ∈ V := nhdsWithin_le_nhds (hV.mem_nhds huV)
  have h6 : ∀ᶠ x in 𝓝[half] u, x ∈ half := self_mem_nhdsWithin
  obtain ⟨x, hx1, hx2, hx3⟩ := (hev.and (h5.and h6)).exists
  obtain ⟨_, ⟨z, hz, rfl⟩, hzx⟩ := hx1
  rw [← hfin z hz.1] at hzx
  have := hbij.injOn (hmemH z hz.1) hx3 hzx
  exact Set.disjoint_left.1 hVW (this ▸ hx2 : x ∈ V) (this ▸ hz.2 : x ∈ W)

/-! ### Half disks -/

theorem sBall_mem_nhds (y : Sph) {r : ℝ} (hr : 0 < r) : sBall y r ∈ 𝓝 y := by
  letI := CurveBorel.sphMetric
  refine Metric.mem_nhds_iff.2 ⟨2*r/π, by positivity, fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_comm] at hz
  show sdist y z < r
  refine lt_of_le_of_lt (CurveBorel.sdist_le_dist y z) ?_
  have := mul_lt_mul_of_pos_left hz (show (0:ℝ) < π/2 by positivity)
  refine this.trans_le (le_of_eq ?_)
  field_simp

theorem disjoint_band (M : ℝ) : Disjoint (band M) (line 0 ∪ line M) := by
  rw [Set.disjoint_left]
  rintro x ⟨z, hz, rfl⟩ (⟨w, hw, e⟩ | ⟨w, hw, e⟩)
  · rw [OnePoint.coe_injective e] at hw
    exact hz.1.ne' hw
  · rw [OnePoint.coe_injective e] at hw
    exact hz.2.ne hw

/-- If the components of a small disk off the two edges, taken at points tending to `y`, lie in
`T`, then a Euclidean disk about `y`, cut with the band, lies in `T`. -/
theorem halfDisk {M : ℝ} {y0 : ℂ} {δ : ℝ} (hδ : 0 < δ) {T : Set Sph} {α : Type*} {l : Filter α}
    [l.NeBot] {g : α → Sph} (hg : Tendsto g l (𝓝 (pt y0))) (hgb : ∀ᶠ a in l, g a ∈ band M)
    (hc : ∀ᶠ a in l, connectedComponentIn (sBall (pt y0) δ \ (line 0 ∪ line M)) (g a) ⊆ T) :
    ∃ r > 0, ∀ z ∈ ball y0 r, z.re ∈ Ioo 0 M → pt z ∈ T := by
  have h1 : pt ⁻¹' sBall (pt y0) δ ∈ 𝓝 y0 :=
    OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (sBall_mem_nhds _ hδ)
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨r, hr, fun z hz hzb => ?_⟩
  set D := ball y0 r ∩ {z : ℂ | z.re ∈ Ioo 0 M} with hD
  have hcv : Convex ℝ D := by
    refine (convex_ball _ _).inter ?_
    exact (convex_Ioo 0 M).linear_preimage Complex.reLm
  have hpre : IsPreconnected (pt '' D) := hcv.isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hsub : pt '' D ⊆ sBall (pt y0) δ \ (line 0 ∪ line M) := by
    rintro x ⟨w, hw, rfl⟩
    exact ⟨hrs hw.1, Set.disjoint_left.1 (disjoint_band M) ⟨w, hw.2, rfl⟩⟩
  have hnb : ∀ᶠ a in l, g a ∈ pt '' ball y0 r :=
    hg.eventually ((OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨y0, mem_ball_self hr, rfl⟩)
  obtain ⟨a, ⟨ha1, ha2⟩, ha3⟩ := ((hnb.and hgb).and hc).exists
  obtain ⟨w, hw, hwa⟩ := ha1
  obtain ⟨w', hw', hwa'⟩ := ha2
  have : w' = w := OnePoint.coe_injective (hwa'.trans hwa.symm)
  have hga : g a ∈ pt '' D := ⟨w, ⟨hw, this ▸ hw'⟩, hwa⟩
  exact ha3 (hpre.subset_connectedComponentIn hga hsub ⟨z, ⟨hz, hzb⟩, rfl⟩)

/-! ### The chart of the band -/

noncomputable def logMap (M : ℝ) (ζ : ℂ) : Sph :=
  if ζ = 0 then pole else pt (-I*(M/π)*Complex.log ζ)

theorem tendsto_pole {α : Type*} {l : Filter α} {F : α → Sph}
    (h : ∀ R : ℝ, ∀ᶠ a in l, F a = pole ∨ ∃ z, F a = pt z ∧ R < ‖z‖) : Tendsto F l (𝓝 pole) := by
  refine (nhds_basis_opens pole).tendsto_right_iff.2 fun V hV => ?_
  have hc := (OnePoint.isOpen_iff_of_mem (s := V) hV.1).1 hV.2
  obtain ⟨R, hR⟩ := hc.2.isBounded.subset_closedBall 0
  filter_upwards [h R] with a ha
  rcases ha with ha | ⟨z, ha, hz⟩
  · rw [ha]; exact hV.1
  · rw [ha]
    by_contra hcon
    have := hR (show z ∈ (((↑) : ℂ → OnePoint ℂ) ⁻¹' V)ᶜ from hcon)
    rw [mem_closedBall_zero_iff] at this
    exact absurd this (not_le.2 hz)

theorem norm_log_le {M : ℝ} (hM : 0 < M) (ζ : ℂ) :
    (M/π)*|Real.log ‖ζ‖| ≤ ‖-I*(M/π)*Complex.log ζ‖ := by
  have h1 : ‖-I*(M/π : ℂ)‖ = M/π := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hM.le, Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, h1]
  gcongr
  rw [← Complex.log_re]
  exact Complex.abs_re_le_norm _

/-- `logMap` is large where the logarithm of the modulus is large. -/
theorem logMap_large {M : ℝ} (hM : 0 < M) (R : ℝ) (ζ : ℂ) (h : ζ = 0 ∨ π*R/M < |Real.log ‖ζ‖|) :
    logMap M ζ = pole ∨ ∃ z, logMap M ζ = pt z ∧ R < ‖z‖ := by
  unfold logMap
  by_cases h0 : ζ = 0
  · exact Or.inl (if_pos h0)
  · refine Or.inr ⟨_, if_neg h0, lt_of_lt_of_le ?_ (norm_log_le hM ζ)⟩
    have h' := h.resolve_left h0
    have := mul_lt_mul_of_pos_left h' (show 0 < M/π by positivity)
    have e : M/π*(π*R/M) = R := by field_simp
    rwa [e] at this

theorem tendsto_logMap_zero {M : ℝ} (hM : 0 < M) {α : Type*} {l : Filter α} {u : α → ℂ}
    (hu : Tendsto u l (𝓝 0)) : Tendsto (fun a => logMap M (u a)) l (𝓝 pole) := by
  refine tendsto_pole fun R => ?_
  have h1 : ∀ᶠ ζ in 𝓝 (0:ℂ), ζ = 0 ∨ π*R/M < |Real.log ‖ζ‖| := by
    have h2 : Tendsto (fun ζ : ℂ => Real.log ‖ζ‖) (𝓝[≠] 0) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
    have h3 := eventually_nhdsWithin_iff.1 (h2.eventually (eventually_lt_atBot (-(π*R/M))))
    filter_upwards [h3] with ζ hζ
    by_cases h0 : ζ = 0
    · exact Or.inl h0
    · exact Or.inr ((lt_neg.1 (hζ h0)).trans_le (neg_le_abs _))
  filter_upwards [hu.eventually h1] with a ha
  exact logMap_large hM R _ ha

theorem tendsto_logMap_infty {M : ℝ} (hM : 0 < M) {α : Type*} {l : Filter α} {u : α → ℂ}
    (hu : Tendsto (fun a => ‖u a‖) l atTop) : Tendsto (fun a => logMap M (u a)) l (𝓝 pole) := by
  refine tendsto_pole fun R => ?_
  filter_upwards [(Real.tendsto_log_atTop.comp hu).eventually_gt_atTop (π*R/M)] with a ha
  exact logMap_large hM R _ (Or.inr (ha.trans_le (le_abs_self _)))

theorem continuousWithinAt_logMap {M : ℝ} (hM : 0 < M) {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    ContinuousWithinAt (logMap M) {z | 0 ≤ z.im} ζ := by
  by_cases h0 : ζ = 0
  · subst h0
    have : logMap M 0 = pole := if_pos rfl
    unfold ContinuousWithinAt
    rw [this]
    exact tendsto_logMap_zero hM (tendsto_id.mono_left nhdsWithin_le_nhds)
  · have hlog : ContinuousWithinAt Complex.log {z | 0 ≤ z.im} ζ := by
      by_cases hs : ζ ∈ slitPlane
      · exact (continuousAt_clog hs).continuousWithinAt
      · rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
        have hre : ζ.re < 0 := lt_of_le_of_ne hs.1 fun h => h0 (Complex.ext h hs.2)
        exact Complex.continuousWithinAt_log_of_re_neg_of_im_zero hre hs.2
    have h1 : ContinuousWithinAt (fun z => pt (-I*(M/π)*Complex.log z)) {z | 0 ≤ z.im} ζ :=
      (OnePoint.continuous_coe.continuousAt).comp_continuousWithinAt
        (continuousWithinAt_const.mul hlog)
    refine h1.congr_of_eventuallyEq ?_ (if_neg h0)
    exact nhdsWithin_le_nhds (Filter.mem_of_superset (isOpen_ne.mem_nhds h0) fun z hz => if_neg hz)

theorem log_exp_strip {M : ℝ} (hM : 0 < M) {w : ℂ} (hw : w.re ∈ Icc 0 M) :
    Complex.log (Complex.exp (π*I*w/M)) = π*I*w/M := by
  have him : (π*I*w/M : ℂ).im = π*w.re/M := by
    rw [Complex.div_ofReal_im]; simp [Complex.mul_im]
  refine Complex.log_exp ?_ ?_
  · rw [him]
    have : 0 ≤ π*w.re/M := by have := hw.1; positivity
    linarith [Real.pi_pos]
  · rw [him, div_le_iff₀ hM]
    exact mul_le_mul_of_nonneg_left hw.2 Real.pi_pos.le

theorem logMap_exp {M : ℝ} (hM : 0 < M) {w : ℂ} (hw : w.re ∈ Icc 0 M) :
    logMap M (Complex.exp (π*I*w/M)) = pt w := by
  unfold logMap
  rw [if_neg (Complex.exp_ne_zero _), log_exp_strip hM hw]
  congr 1
  have h1 : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp
  rw [Complex.I_sq]; ring

theorem exp_im_strip {M : ℝ} (hM : 0 < M) {w : ℂ} (hw : w.re ∈ Icc 0 M) :
    0 ≤ (Complex.exp (π*I*w/M)).im := by
  have him : (π*I*w/M : ℂ).im = π*w.re/M := by
    rw [Complex.div_ofReal_im]; simp [Complex.mul_im]
  rw [Complex.exp_im, him]
  refine mul_nonneg (Real.exp_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
  · have := hw.1; positivity
  · rw [div_le_iff₀ hM]; exact mul_le_mul_of_nonneg_left hw.2 Real.pi_pos.le

theorem logMap_eq_pt {M : ℝ} (hM : 0 < M) {ζ w : ℂ} (h : logMap M ζ = pt w) :
    ζ = Complex.exp (π*I*w/M) := by
  unfold logMap at h
  split_ifs at h with h0
  · exact absurd h.symm (OnePoint.coe_ne_infty w)
  have e := OnePoint.coe_injective h
  have h1 : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have : (π*I*w/M : ℂ) = Complex.log ζ := by
    rw [← e]; field_simp; rw [Complex.I_sq]; ring
  rw [this, Complex.exp_log h0]

/-- The map `z ↦ (b z - a)/(z - 1)` with `b < 0 < a` preserves the signs of imaginary parts. -/
theorem moeb_im {a b : ℝ} (z : ℂ) :
    (((b:ℂ)*z - a)/(z - 1)).im = (a - b)*z.im/Complex.normSq (z - 1) := by
  rw [Complex.div_im, ← sub_div]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

noncomputable def bandChart (M a b : ℝ) : SphereMap := fun p =>
  p.elim (logMap M b) fun z => if z = 1 then pole else logMap M (((b:ℂ)*z - a)/(z - 1))

theorem bandChart_pt {M a b : ℝ} {z : ℂ} (hz : z ≠ 1) :
    bandChart M a b (pt z) = logMap M (((b:ℂ)*z - a)/(z - 1)) := if_neg hz

theorem bandChart_pole (M a b : ℝ) : bandChart M a b pole = logMap M b := rfl

theorem closure_half_eq : closure half = insert pole (pt '' {z : ℂ | 0 ≤ z.im}) := by
  apply subset_antisymm
  · refine closure_minimal ?_ ?_
    · rintro x ⟨z, hz, rfl⟩
      exact Or.inr ⟨z, le_of_lt (show 0 < z.im from hz), rfl⟩
    · rw [← isOpen_compl_iff]
      have : (insert pole (pt '' {z : ℂ | 0 ≤ z.im}))ᶜ = pt '' {z : ℂ | z.im < 0} := by
        ext x
        induction x using OnePoint.rec with
        | infty =>
          refine ⟨fun h => (h (Or.inl rfl)).elim, ?_⟩
          rintro ⟨z, _, e⟩
          exact (OnePoint.coe_ne_infty z e).elim
        | coe w =>
          constructor
          · intro h
            refine ⟨w, show w.im < 0 from lt_of_not_ge fun c => h (Or.inr ⟨w, c, rfl⟩), rfl⟩
          · rintro ⟨z, hz, e⟩ (h | ⟨z', hz', e'⟩)
            · exact OnePoint.coe_ne_infty w h
            · have : z = z' := OnePoint.coe_injective (e.trans e'.symm)
              subst this
              exact absurd (show z.im < 0 from hz) (not_lt.2 (show 0 ≤ z.im from hz'))
      rw [this]
      exact OnePoint.isOpenMap_coe _ (isOpen_lt Complex.continuous_im continuous_const)
  · have h1 : pt '' {z : ℂ | 0 ≤ z.im} ⊆ closure half := by
      rw [← Complex.closure_setOf_lt_im 0]
      exact image_closure_subset_closure_image OnePoint.continuous_coe
    refine insert_subset ?_ h1
    have h2 : Tendsto (fun t : ℝ => pt (t*I)) atTop (𝓝 pole) := by
      refine tendsto_pole fun R => ?_
      filter_upwards [eventually_gt_atTop (max R 0)] with t ht
      refine Or.inr ⟨_, rfl, ?_⟩
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg
        ((le_max_right _ _).trans ht.le)]
      exact (le_max_left _ _).trans_lt ht
    refine mem_closure_of_tendsto h2 ((eventually_gt_atTop 0).mono fun t ht => ?_)
    refine ⟨t*I, ?_, rfl⟩
    show 0 < (t*I : ℂ).im
    simpa using ht

theorem tendsto_coe_cocompact {α : Type*} {l : Filter α} {u : α → ℂ}
    (hu : Tendsto (fun a => ‖u a‖) l atTop) : Tendsto (fun a => pt (u a)) l (𝓝 pole) :=
  tendsto_pole fun R => (hu.eventually_gt_atTop R).mono fun a ha => Or.inr ⟨_, rfl, ha⟩

theorem continuousOn_bandChart {M a b : ℝ} (hM : 0 < M) (ha : 0 < a) (hb : b < 0) :
    ContinuousOn (bandChart M a b) (closure half) := by
  set m : ℂ → ℂ := fun z => ((b:ℂ)*z - a)/(z - 1) with hm
  have hmim : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (m z).im := by
    intro z hz
    rw [hm]; simp only []
    rw [moeb_im]
    exact div_nonneg (mul_nonneg (by linarith) hz) (Complex.normSq_nonneg _)
  intro x hx
  rw [closure_half_eq] at hx ⊢
  rcases hx with rfl | ⟨z, hz, rfl⟩
  · -- at the pole
    rw [continuousWithinAt_insert_self]
    unfold ContinuousWithinAt
    rw [bandChart_pole]
    refine (nhds_basis_opens _).tendsto_right_iff.2 fun V hV => ?_
    have h1 : ∀ᶠ ζ in 𝓝[{z : ℂ | 0 ≤ z.im}] (b:ℂ), logMap M ζ ∈ V :=
      (continuousWithinAt_logMap hM (by simp)).eventually (hV.2.mem_nhds hV.1)
    rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff] at h1
    obtain ⟨W, hW, hWo, hbW⟩ := h1
    have h2 : Tendsto m (cocompact ℂ) (𝓝 (b:ℂ)) := by
      have h3 : Tendsto (fun z : ℂ => (b:ℂ) + (b - a)*(z - 1)⁻¹) (cocompact ℂ) (𝓝 ((b:ℂ) + (b - a)*0)) := by
        refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
        refine tendsto_inv₀_cobounded.comp ?_
        rw [← Metric.cobounded_eq_cocompact]
        exact (tendsto_sub_const_cobounded _)
      rw [mul_zero, add_zero] at h3
      refine h3.congr' ?_
      have : ∀ᶠ z in cocompact ℂ, z ≠ 1 := by
        have := (isCompact_singleton (x := (1:ℂ))).compl_mem_cocompact
        filter_upwards [this] with z hz using hz
      filter_upwards [this] with z hz
      have : z - 1 ≠ 0 := sub_ne_zero.2 hz
      simp only [hm]; field_simp; ring
    have h4 : ∀ᶠ z in cocompact ℂ, m z ∈ W ∧ z ≠ 1 := by
      refine (h2.eventually (hWo.mem_nhds hbW)).and ?_
      have := (isCompact_singleton (x := (1:ℂ))).compl_mem_cocompact
      filter_upwards [this] with z hz using hz
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 h4
    have hN : (pt '' K)ᶜ ∈ 𝓝 pole := by
      refine (OnePoint.isOpen_compl_image_coe.2 ⟨hK.isClosed, hK⟩).mem_nhds ?_
      rintro ⟨z, _, e⟩
      exact OnePoint.coe_ne_infty z e
    filter_upwards [nhdsWithin_le_nhds hN, self_mem_nhdsWithin] with y hy1 hy2
    obtain ⟨z, hz, rfl⟩ := hy2
    have hzK : z ∈ Kᶜ := fun h => hy1 ⟨z, h, rfl⟩
    obtain ⟨h5, h6⟩ := hKs hzK
    rw [bandChart_pt h6]
    exact hW _ h5 (hmim z hz)
  · have key : ContinuousWithinAt (fun w => bandChart M a b (pt w)) {z : ℂ | 0 ≤ z.im} z := by
      by_cases h1 : z = 1
      · subst h1
        have e1 : bandChart M a b (pt 1) = pole := if_pos rfl
        show Tendsto (fun w => bandChart M a b (pt w)) _ (𝓝 (bandChart M a b (pt 1)))
        rw [e1]
        have hn : Tendsto (fun w => ‖m w‖) (𝓝[≠] (1:ℂ)) atTop := by
          have h2 : Tendsto (fun w : ℂ => ‖(w - 1)⁻¹‖) (𝓝[≠] (1:ℂ)) atTop := by
            refine tendsto_norm_cobounded_atTop.comp (tendsto_inv₀_nhdsNE_zero.comp ?_)
            refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
            · have : Tendsto (fun w : ℂ => w - 1) (𝓝 1) (𝓝 (1 - 1)) := tendsto_id.sub_const 1
              rw [sub_self] at this
              exact this.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with w hw using sub_ne_zero.2 hw
          have h3 : Tendsto (fun w : ℂ => ‖(b:ℂ)*w - a‖) (𝓝[≠] (1:ℂ)) (𝓝 ‖(b:ℂ)*1 - a‖) :=
            (((tendsto_id.const_mul (b:ℂ)).sub_const (a:ℂ)).norm).mono_left nhdsWithin_le_nhds
          have h4 : 0 < ‖(b:ℂ)*1 - a‖ := by
            rw [mul_one, norm_pos_iff, sub_ne_zero]
            exact_mod_cast (show b ≠ a by linarith)
          refine (h3.pos_mul_atTop h4 h2).congr fun w => ?_
          rw [hm]; simp only []
          rw [div_eq_mul_inv, norm_mul]
        have h5 : Tendsto (fun w => logMap M (m w)) (𝓝[≠] (1:ℂ)) (𝓝 pole) := tendsto_logMap_infty hM hn
        refine tendsto_pole fun R => ?_
        have h6 : ∀ᶠ w in 𝓝[≠] (1:ℂ), bandChart M a b (pt w) = pole ∨
            ∃ y, bandChart M a b (pt w) = pt y ∧ R < ‖y‖ := by
          filter_upwards [(Real.tendsto_log_atTop.comp hn).eventually_gt_atTop (π*R/M),
            self_mem_nhdsWithin] with w hw hw1
          rw [bandChart_pt hw1]
          exact logMap_large hM R _ (Or.inr (hw.trans_le (le_abs_self _)))
        rw [eventually_nhdsWithin_iff] at h6
        refine nhdsWithin_le_nhds (h6.mono fun w hw => ?_)
        by_cases hw1 : w = 1
        · exact Or.inl (by rw [hw1]; exact if_pos rfl)
        · exact hw hw1
      · have hmc : ContinuousAt m z :=
          ((continuousAt_const.mul continuousAt_id).sub continuousAt_const).div
            (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 h1)
        have h2 : ContinuousWithinAt (fun w => logMap M (m w)) {z : ℂ | 0 ≤ z.im} z :=
          (continuousWithinAt_logMap hM (hmim z hz)).comp hmc.continuousWithinAt fun w hw => hmim w hw
        refine h2.congr_of_eventuallyEq ?_ (bandChart_pt h1)
        exact nhdsWithin_le_nhds (Filter.mem_of_superset (isOpen_ne.mem_nhds h1) fun w hw => bandChart_pt hw)
    have h7 : ContinuousWithinAt (bandChart M a b) (pt '' {z : ℂ | 0 ≤ z.im}) (pt z) := by
      unfold ContinuousWithinAt
      show Tendsto (bandChart M a b) (𝓝[((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | 0 ≤ z.im}] (z : OnePoint ℂ))
        (𝓝 (bandChart M a b (pt z)))
      rw [OnePoint.nhdsWithin_coe_image, tendsto_map'_iff]
      exact key
    refine h7.mono_of_mem_nhdsWithin ?_
    have hfin : ({pole}ᶜ : Set Sph) ∈ 𝓝 (pt z) :=
      isOpen_compl_singleton.mem_nhds (OnePoint.coe_ne_infty z)
    filter_upwards [nhdsWithin_le_nhds hfin, self_mem_nhdsWithin] with y hy1 hy2
    exact hy2.resolve_left hy1

/-- Finite values of the band chart are taken only once in the closed half plane. -/
theorem bandChart_unique {M a b : ℝ} (hM : 0 < M) (ha : 0 < a) (hb : b < 0) {x y : Sph} {w : ℂ}
    (hx : x ∈ closure half) (hy : y ∈ closure half) (ex : bandChart M a b x = pt w)
    (ey : bandChart M a b y = pt w) : x = y := by
  have hab : (b:ℂ) ≠ a := by exact_mod_cast (show b ≠ a by linarith)
  have fin : ∀ p : Sph, p ∈ closure half → bandChart M a b p = pt w →
      (p = pole ∧ (b:ℂ) = Complex.exp (π*I*w/M)) ∨
      ∃ z : ℂ, p = pt z ∧ z ≠ 1 ∧ ((b:ℂ)*z - a)/(z - 1) = Complex.exp (π*I*w/M) := by
    intro p _ e
    induction p using OnePoint.rec with
    | infty => exact Or.inl ⟨rfl, logMap_eq_pt hM e⟩
    | coe z =>
      have h1 : z ≠ 1 := by
        intro c
        have : bandChart M a b (pt z) = pole := if_pos c
        exact OnePoint.coe_ne_infty w (e.symm.trans this)
      exact Or.inr ⟨z, rfl, h1, logMap_eq_pt hM ((bandChart_pt h1).symm.trans e)⟩
  have notb : ∀ z : ℂ, z ≠ 1 → ((b:ℂ)*z - a)/(z - 1) ≠ b := by
    intro z hz c
    rw [div_eq_iff (sub_ne_zero.2 hz)] at c
    exact hab (by linear_combination c)
  rcases fin x hx ex with ⟨rfl, e1⟩ | ⟨z, rfl, hz, e1⟩ <;>
    rcases fin y hy ey with ⟨rfl, e2⟩ | ⟨z', rfl, hz', e2⟩
  · rfl
  · exact absurd (e2.trans e1.symm) (notb z' hz')
  · exact absurd (e1.trans e2.symm) (notb z hz)
  · have e := e1.trans e2.symm
    rw [div_eq_div_iff (sub_ne_zero.2 hz) (sub_ne_zero.2 hz')] at e
    have : ((b:ℂ) - a)*(z' - z) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hab
    · rw [sub_eq_zero.1 h]

theorem bandChart_surj {M a b : ℝ} (hM : 0 < M) (ha : 0 < a) (hb : b < 0) {w : ℂ} (hw : w.re ∈ Icc 0 M) :
    ∃ x ∈ closure half, bandChart M a b x = pt w := by
  set ζ := Complex.exp (π*I*w/M) with hζ
  by_cases hc : ζ = b
  · refine ⟨pole, by rw [closure_half_eq]; exact Or.inl rfl, ?_⟩
    rw [bandChart_pole, ← hc]
    exact logMap_exp hM hw
  have hd : ζ - b ≠ 0 := sub_ne_zero.2 hc
  set z := (ζ - a)/(ζ - b) with hz
  have hab : (a:ℂ) - b ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (show a ≠ b by linarith)
  have hz1 : z - 1 = (b - a)/(ζ - b) := by rw [hz]; field_simp; ring
  have hz1' : z ≠ 1 := by
    intro c
    rw [c, sub_self, eq_comm, div_eq_zero_iff] at hz1
    rcases hz1 with h | h
    · exact hab (by linear_combination -h)
    · exact hd h
  have him : 0 ≤ z.im := by
    have e : z.im = (a - b)*ζ.im/Complex.normSq (ζ - b) := by
      rw [hz, Complex.div_im, ← sub_div]
      congr 1
      simp
      ring
    rw [e]
    exact div_nonneg (mul_nonneg (by linarith) (exp_im_strip hM hw)) (Complex.normSq_nonneg _)
  refine ⟨pt z, by rw [closure_half_eq]; exact Or.inr ⟨z, him, rfl⟩, ?_⟩
  rw [bandChart_pt hz1']
  have e : ((b:ℂ)*z - a)/(z - 1) = ζ := by
    rw [div_eq_iff (sub_ne_zero.2 hz1'), hz1, hz]
    field_simp
    ring
  rw [e]
  exact logMap_exp hM hw

theorem bandChart_extended {M a b : ℝ} (hM : 0 < M) (ha : 0 < a) (hb : b < 0) :
    Extended (bandChart M a b) half (band M) := by
  have hHo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hcont := continuousOn_bandChart hM ha hb
  set m : ℂ → ℂ := fun z => ((b:ℂ)*z - a)/(z - 1) with hm
  have hne1 : ∀ z : ℂ, 0 < z.im → z ≠ 1 := by
    intro z hz c; rw [c] at hz; simp at hz
  have hmim : ∀ z : ℂ, 0 < z.im → 0 < (m z).im := by
    intro z hz
    rw [hm]; simp only []
    rw [moeb_im]
    exact div_pos (mul_pos (by linarith) hz) (Complex.normSq_pos.2 (sub_ne_zero.2 (hne1 z hz)))
  have hval : ∀ z : ℂ, 0 < z.im → bandChart M a b (pt z) = pt (-I*(M/π)*Complex.log (m z)) := by
    intro z hz
    have h0 : m z ≠ 0 := by
      intro c
      have := hmim z hz
      rw [c] at this; simp at this
    rw [bandChart_pt (hne1 z hz)]
    exact if_neg h0
  have hre : ∀ ζ : ℂ, (-I*(M/π)*Complex.log ζ).re = M/π*ζ.arg := by
    intro ζ
    rw [show -I*(M/π)*Complex.log ζ = ((M/π : ℝ):ℂ)*(-I*Complex.log ζ) by push_cast; ring,
      Complex.re_ofReal_mul]
    simp [Complex.log_im]
  have hmaps : MapsTo (bandChart M a b) half (band M) := by
    rintro x ⟨z, hz, rfl⟩
    have hz' : 0 < z.im := hz
    refine ⟨_, ?_, (hval z hz').symm⟩
    show _ ∈ Ioo (0:ℝ) M
    rw [hre]
    have h1 := hmim z hz'
    have h2 : 0 < (m z).arg := by
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1.le) fun c => ?_
      exact h1.ne' (Complex.arg_eq_zero_iff.1 c.symm).2
    have h3 : (m z).arg < π := Complex.arg_lt_pi_iff.2 (Or.inr h1.ne')
    have h4 : 0 < M/π := by positivity
    refine ⟨mul_pos h4 h2, (mul_lt_mul_of_pos_left h3 h4).trans_le (le_of_eq ?_)⟩
    field_simp
  have hsurj : SurjOn (bandChart M a b) half (band M) := by
    rintro y ⟨w, hw, rfl⟩
    have hw' : w.re ∈ Ioo 0 M := hw
    obtain ⟨x, hx, e⟩ := bandChart_surj hM ha hb (Ioo_subset_Icc_self hw')
    refine ⟨x, ?_, e⟩
    have hsin : 0 < (Complex.exp (π*I*w/M)).im := by
      have him : (π*I*w/M : ℂ).im = π*w.re/M := by
        rw [Complex.div_ofReal_im]; simp [Complex.mul_im]
      rw [Complex.exp_im, him]
      refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
      · have := hw'.1; positivity
      · rw [div_lt_iff₀ hM]; exact mul_lt_mul_of_pos_left hw'.2 Real.pi_pos
    have hbim : (b:ℂ) ≠ Complex.exp (π*I*w/M) := by
      intro c; rw [← c] at hsin; simp at hsin
    induction x using OnePoint.rec with
    | infty => exact absurd (logMap_eq_pt hM e) hbim
    | coe z =>
      have h1 : z ≠ 1 := by
        intro c
        have : bandChart M a b (pt z) = pole := if_pos c
        exact OnePoint.coe_ne_infty w (e.symm.trans this)
      have h2 : m z = Complex.exp (π*I*w/M) := logMap_eq_pt hM ((bandChart_pt h1).symm.trans e)
      rw [← h2] at hsin
      rw [hm] at hsin; simp only [] at hsin
      rw [moeb_im] at hsin
      refine ⟨z, ?_, rfl⟩
      show 0 < z.im
      by_contra hc
      exact absurd hsin (not_lt.2 (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 hc)) (Complex.normSq_nonneg _)))
  have hinj : InjOn (bandChart M a b) half := by
    intro x hx y hy e
    obtain ⟨w, _, hw⟩ := hmaps hx
    exact bandChart_unique hM ha hb (subset_closure hx) (subset_closure hy) hw.symm (e ▸ hw.symm)
  have hbandpt : band M = pt '' {z : ℂ | z.re ∈ Ioo 0 M} := rfl
  have hbandR : IsRegion (band M) := by
    refine ⟨OnePoint.isOpenMap_coe _ (isOpen_Ioo.preimage Complex.continuous_re), ?_⟩
    refine IsConnected.image ?_ _ OnePoint.continuous_coe.continuousOn
    refine ((convex_Ioo 0 M).linear_preimage Complex.reLm).isConnected ⟨((M/2 : ℝ):ℂ), ?_⟩
    show (((M/2 : ℝ):ℂ)).re ∈ Ioo 0 M
    rw [Complex.ofReal_re]; constructor <;> linarith
  have hhalfR : IsRegion half := by
    refine ⟨isOpen_half', ?_⟩
    have : IsConnected {z : ℂ | 0 < z.im} :=
      ((convex_Ioi (0:ℝ)).linear_preimage Complex.imLm).isConnected ⟨I, by
        show (0:ℝ) < I.im
        simp⟩
    exact this.image _ OnePoint.continuous_coe.continuousOn
  refine ⟨⟨hhalfR, hbandR, ⟨hmaps, hinj, hsurj⟩, hcont.mono subset_closure, fun z hz _ => ?_⟩, hcont⟩
  have hz' : 0 < z.im := by
    obtain ⟨w, hw, e⟩ := hz
    exact OnePoint.coe_injective e ▸ hw
  have h1 : DifferentiableAt ℂ (fun w => -I*(M/π)*Complex.log (m w)) z := by
    refine (DifferentiableAt.clog ?_ (mem_slitPlane_iff.2 (Or.inr (hmim z hz').ne'))).const_mul _
    exact ((differentiableAt_id.const_mul _).sub_const _).div (differentiableAt_id.sub_const _)
      (sub_ne_zero.2 (hne1 z hz'))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hHo.mem_nhds hz'] with w hw
  simp only [localCoord, Function.comp_apply, hval w hw]
  rfl

/-- A chart of the band with prescribed values on the two edges. -/
theorem exists_bandChart {M : ℝ} (hM : 0 < M) {y0 y1 : ℂ} (h0 : y0.re = 0) (h1 : y1.re = M) :
    ∃ f : SphereMap, ChordChart f (band M) (pt y0) (pt y1) ∧
      (∀ x ∈ closure half, ∀ z ∈ closure half, ∀ w : ℂ, f x = pt w → f z = pt w → x = z) ∧
      (∀ w : ℂ, w.re ∈ Icc 0 M → ∃ x ∈ closure half, f x = pt w) := by
  have hM' : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set a := Real.exp (-(π*y0.im/M)) with ha
  set b := -Real.exp (-(π*y1.im/M)) with hb
  have ha0 : 0 < a := Real.exp_pos _
  have hb0 : b < 0 := neg_neg_of_pos (Real.exp_pos _)
  have ea : (a:ℂ) = Complex.exp (π*I*y0/M) := by
    have : (π*I*y0/M : ℂ) = ((-(π*y0.im/M) : ℝ) : ℂ) := by
      have hy : y0 = (y0.im:ℂ)*I := by
        apply Complex.ext <;> simp [h0]
      conv_lhs => rw [hy]
      push_cast
      field_simp
      rw [Complex.I_sq]; ring
    rw [this, ha, Complex.ofReal_exp]
  have eb : (b:ℂ) = Complex.exp (π*I*y1/M) := by
    have : (π*I*y1/M : ℂ) = ((-(π*y1.im/M) : ℝ) : ℂ) + π*I := by
      have hy : y1 = (M:ℂ) + (y1.im:ℂ)*I := by
        apply Complex.ext <;> simp [h1]
      conv_lhs => rw [hy]
      push_cast
      field_simp
      linear_combination (y1.im:ℂ) * Complex.I_sq
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I, hb]
    push_cast; ring
  refine ⟨bandChart M a b, ⟨bandChart_extended hM ha0 hb0, ?_, ?_⟩,
    fun x hx z hz w e1 e2 => bandChart_unique hM ha0 hb0 hx hz e1 e2,
    fun w hw => bandChart_surj hM ha0 hb0 hw⟩
  · have h01 : (0:ℂ) ≠ 1 := zero_ne_one
    rw [bandChart_pt h01]
    have : ((b:ℂ)*0 - a)/(0 - 1) = (a:ℂ) := by simp
    rw [this, ea]
    exact logMap_exp hM ⟨h0.ge, h0.le.trans hM.le⟩
  · rw [bandChart_pole, eb]
    exact logMap_exp hM ⟨hM.le.trans h1.ge, h1.le⟩

/-! ### The word and the host of a ribbon -/

theorem closure_line_subset (a : ℝ) : closure (line a) ⊆ insert pole (line a) := by
  refine closure_minimal (subset_insert _ _) ?_
  rw [← isOpen_compl_iff]
  have : (insert pole (line a))ᶜ = pt '' {z : ℂ | z.re ≠ a} := by
    ext x
    induction x using OnePoint.rec with
    | infty =>
      refine ⟨fun h => (h (Or.inl rfl)).elim, ?_⟩
      rintro ⟨z, _, e⟩
      exact (OnePoint.coe_ne_infty z e).elim
    | coe w =>
      constructor
      · intro h
        exact ⟨w, fun c => h (Or.inr ⟨w, c, rfl⟩), rfl⟩
      · rintro ⟨z, hz, e⟩ (h | ⟨z', hz', e'⟩)
        · exact OnePoint.coe_ne_infty w h
        · have : z = z' := OnePoint.coe_injective (e.trans e'.symm)
          subst this
          exact hz hz'
  rw [this]
  exact OnePoint.isOpenMap_coe _ (isOpen_compl_singleton.preimage Complex.continuous_re)

theorem closure_band_subset (M : ℝ) : closure (band M) ⊆ insert pole (pt '' {z : ℂ | z.re ∈ Icc 0 M}) := by
  refine closure_minimal ?_ ?_
  · rintro x ⟨z, hz, rfl⟩
    exact Or.inr ⟨z, Ioo_subset_Icc_self (show z.re ∈ Ioo 0 M from hz), rfl⟩
  rw [← isOpen_compl_iff]
  have : (insert pole (pt '' {z : ℂ | z.re ∈ Icc 0 M}))ᶜ = pt '' {z : ℂ | z.re ∉ Icc 0 M} := by
    ext x
    induction x using OnePoint.rec with
    | infty =>
      refine ⟨fun h => (h (Or.inl rfl)).elim, ?_⟩
      rintro ⟨z, _, e⟩
      exact (OnePoint.coe_ne_infty z e).elim
    | coe w =>
      constructor
      · intro h
        exact ⟨w, fun c => h (Or.inr ⟨w, c, rfl⟩), rfl⟩
      · rintro ⟨z, hz, e⟩ (h | ⟨z', hz', e'⟩)
        · exact OnePoint.coe_ne_infty w h
        · have : z = z' := OnePoint.coe_injective (e.trans e'.symm)
          subst this
          exact hz hz'
  rw [this]
  exact OnePoint.isOpenMap_coe _ (isClosed_Icc.preimage Complex.continuous_re).isOpen_compl

theorem pole_mem_closure_half : pole ∈ closure half := by
  rw [closure_half_eq]; exact Or.inl rfl

theorem realPt_mem_closure_half (x : ℝ) : realPt x ∈ closure half := by
  rw [closure_half_eq]
  exact Or.inr ⟨x, by simp, rfl⟩

theorem pt_zero_mem_closure_half : pt 0 ∈ closure half := by
  simpa [realPt] using realPt_mem_closure_half 0

theorem realPt_notMem_half (x : ℝ) : realPt x ∉ half := by
  rintro ⟨z, hz, e⟩
  have : z = (x:ℂ) := OnePoint.coe_injective e
  subst this
  have : (0:ℝ) < (x:ℂ).im := hz
  simp at this

theorem tendsto_realPt_pole (e : Side) :
    Tendsto (fun r : ℝ => realPt (e.sign*r)) atTop (𝓝[closure half] pole) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun r => realPt_mem_closure_half _⟩
  refine tendsto_coe_cocompact ?_
  refine tendsto_abs_atTop_atTop.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, sign_abs, one_mul]

theorem continuousOn_boundary {g : SphereMap} (hg : ContinuousOn g (closure half)) (e : Side) :
    ContinuousOn (fun r : ℝ => g (realPt (e.sign*r))) (Ici 0) :=
  hg.comp (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
    (continuous_const.mul continuous_id))).continuousOn fun r _ => realPt_mem_closure_half _

/-- The word on the boundary of a chart from `y0` on the left edge to `y1` in the receiver. -/
theorem exists_chartWord {M : ℝ} (hM : 0 < M) {Rc : Set Sph} (hRc : Rc ⊆ line M)
    (hfar : pole ∉ closure Rc) {g : SphereMap} (hg : ContinuousOn g (closure half))
    (h0 : g (pt 0) ∈ line 0) (h1 : g pole ∈ Rc) (b ρ : Side → ℝ) (hb : ∀ e, -2 < b e) :
    ∃ w : Word, w.ready ∧ ∀ e r, 0 ≤ r →
      (g (realPt (e.sign*r)) ∈ line 0 → w.cum e r = b e) ∧
      (g (realPt (e.sign*r)) ∈ Rc → w.cum e r = ρ e) := by
  have hsep : ∀ x ∈ closure Rc, x ∉ closure (line 0) := by
    intro x hx hx0
    have hxM : x ∈ line M :=
      (closure_line_subset M (closure_mono hRc hx)).resolve_left fun c => hfar (c ▸ hx)
    rcases closure_line_subset 0 hx0 with rfl | h
    · exact hfar hx
    obtain ⟨z, hz, rfl⟩ := hxM
    obtain ⟨z', hz', e⟩ := h
    have : z' = z := OnePoint.coe_injective e
    subst this
    exact hM.ne' (hz.symm.trans hz')
  have hout : g pole ∉ closure (line 0) := hsep _ (subset_closure h1)
  obtain ⟨w, hw, hc⟩ := exists_stepWord (fun e r => g (realPt (e.sign*r))) (A := closure Rc)
    (B := closure (line 0)) b ρ (continuousOn_boundary hg) isClosed_closure isClosed_closure
    (fun e => by
      have : realPt (e.sign*0) = pt 0 := by simp [realPt]
      rw [this]; exact subset_closure h0) hsep
    (fun e => by
      have : Tendsto (fun r => g (realPt (e.sign*r))) atTop (𝓝 (g pole)) :=
        (hg pole pole_mem_closure_half).tendsto.comp (tendsto_realPt_pole e)
      exact this.eventually (isClosed_closure.isOpen_compl.mem_nhds hout)) hb
  exact ⟨w, hw, fun e r hr => ⟨fun h => (hc e r hr).1 (subset_closure h),
    fun h => (hc e r hr).2 (subset_closure h)⟩⟩

/-- The band hosts a ribbon whose flanks lie on its left edge and in the receiver `Rc`: there
is a chart of the band and a word on it with the weights of the ribbon's own word, and the far
ends of the ribbon's boundary run along the right edge. -/
theorem exists_host {M : ℝ} (hM : 0 < M) {Rc : Set Sph} (hRc : ∃ O, IsOpen O ∧ Rc = O ∩ line M)
    (hfar : pole ∉ closure Rc) (Z : Ribbon) (hZ : Z.valid)
    (houter : Z.outer ⊆ band M) (hentry : Z.entry ∈ line 0) (hflank : Z.endFlanks ⊆ line 0 ∪ Rc)
    (hsector : ∃ ε > 0, ∀ᶠ t in 𝓝[<] (1:ℝ),
      connectedComponentIn (sBall Z.exit ε \ (line 0 ∪ line M)) (Z.model.run t) ⊆ Z.inner)
    (hfull : ∀ u ∈ closure half \ half, Z.chart u ∈ Z.endFlanks → ∃ δ > 0, ∀ᶠ x in 𝓝[half] u,
      connectedComponentIn (sBall (Z.chart u) δ \ (line 0 ∪ line M)) (Z.chart x) ⊆ Z.outer)
    (hm : trueLanding (line M) Rc Z.model) (b ρ : Side → ℝ) (hb : ∀ e, -2 < b e)
    (w : Word) (hw : ∀ e r, 0 ≤ r →
      (Z.chart (realPt (e.sign*r)) ∈ line 0 → w.cum e r = b e) ∧
      (Z.chart (realPt (e.sign*r)) ∈ Rc → w.cum e r = ρ e))
    (c : ℝ) (hcb : ∀ e, c < b e) (hcρ : ∀ e, c < ρ e) :
    ∃ (G : Region) (f : SphereMap) (v : Word),
      Z.sitsIn f G ∧ v.ready ∧ Disjoint (closure (line M)) G ∧
      (∃ O, IsOpen O ∧ Rc = O ∩ closure (line M) ∩ frontier G) ∧
      trueLanding (closure (line M)) Rc Z.model ∧
      (∀ᶠ r : ℝ in atTop, ∀ e : Side, Z.chart (realPt (e.sign*r)) ∈ closure (line M) ∨ -2 < w.cum e r) ∧
      (∀ (e : Side) (r t : ℝ), 0 ≤ r → 0 ≤ t → Z.chart (realPt (e.sign*r)) ∈ Z.endFlanks →
        Z.access f (realPt (e.sign*r)) (realPt (e.sign*t)) → c < w.cum e r ∧ w.cum e r = v.cum e t) := by
  obtain ⟨⟨⟨⟨_, hUR, hbij, _, hd⟩, hcont⟩, hc0, hc1⟩, hio, _, _, _, hs, hfin, htr⟩ := hZ
  have hRcM : Rc ⊆ line M := by
    obtain ⟨O, _, rfl⟩ := hRc; exact inter_subset_right
  have hexit : Z.exit ∈ Rc := hfin ▸ hm.1
  obtain ⟨y0, hy0, ey0⟩ := hentry
  obtain ⟨y1, hy1, ey1⟩ := hRcM hexit
  have hy0' : y0.re = 0 := hy0
  have hy1' : y1.re = M := hy1
  obtain ⟨f, hfc, huni, hsurj⟩ := exists_bandChart hM hy0' hy1'
  rw [ey0, ey1] at hfc
  have hfc' := hfc
  obtain ⟨⟨⟨_, _, fbij, _, _⟩, fcont⟩, f0, f1⟩ := hfc'
  have runband : ∀ t ∈ Ioo (0:ℝ) 1, Z.model.run t ∈ Z.inner := fun t ht => htr ⟨t, ht, rfl⟩
  -- access
  have acc : ∀ u ∈ closure half, ∀ x0 ∈ closure half, ∀ yv : ℂ, Z.chart u = pt yv → f x0 = pt yv →
      Z.access f u x0 := by
    intro u hu x0 hx0 yv h1 h2
    refine tendsto_inverseOn fcont fbij (x := x0)
      (fun z hz e => huni z hz x0 hx0 yv (e.trans h2) h2) (g := Z.chart) (l := 𝓝[half] u) ?_ ?_
    · rw [h2, ← h1]
      exact (hcont u hu).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
    · filter_upwards [self_mem_nhdsWithin] with a ha using houter (hbij.mapsTo ha)
  have acc_unique : ∀ u ∈ closure half, ∀ z z' : Sph, Z.access f u z → Z.access f u z' → z = z' := by
    intro u hu z z' h h'
    haveI := nhdsWithin_half_neBot hu
    exact tendsto_nhds_unique h h'
  -- boundary values on the flanks
  have flankval : ∀ u ∈ closure half, Z.chart u ∈ Z.endFlanks →
      ∃ yv : ℂ, Z.chart u = pt yv ∧ ∃ x0 ∈ closure half, f x0 = pt yv ∧ Z.access f u x0 := by
    intro u hu h
    have : ∃ yv : ℂ, yv.re ∈ Icc 0 M ∧ pt yv = Z.chart u := by
      rcases hflank h with ⟨z, hz, e⟩ | h'
      · have hz' : z.re = 0 := hz
        exact ⟨z, ⟨hz'.ge, hz'.le.trans hM.le⟩, e⟩
      · obtain ⟨z, hz, e⟩ := hRcM h'
        have hz' : z.re = M := hz
        exact ⟨z, ⟨hM.le.trans hz'.ge, hz'.le⟩, e⟩
    obtain ⟨yv, hyv, e⟩ := this
    obtain ⟨x0, hx0, ex⟩ := hsurj yv hyv
    exact ⟨yv, e.symm, x0, hx0, ex, acc u hu x0 hx0 yv e.symm ex⟩
  have hsits : Z.sitsIn f (band M) := by
    refine ⟨hfc, houter, ?_, ?_, ?_⟩
    · exact acc _ pt_zero_mem_closure_half _ pt_zero_mem_closure_half y0 (hc0.trans ey0.symm)
        (f0.trans ey0.symm)
    · exact acc _ pole_mem_closure_half _ pole_mem_closure_half y1 (hc1.trans ey1.symm)
        (f1.trans ey1.symm)
    · intro u hu z hflk hacc
      obtain ⟨yv, e, x0, hx0, ex, hx⟩ := flankval u hu.1 hflk
      obtain rfl := acc_unique u hu.1 z x0 hacc hx
      obtain ⟨δ, hδ, hfu⟩ := hfull u hu hflk
      rw [e] at hfu
      haveI := nhdsWithin_half_neBot hu.1
      have hlim : Tendsto Z.chart (𝓝[half] u) (𝓝 (pt yv)) :=
        e ▸ (hcont u hu.1).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
      obtain ⟨r, hr, hdisk⟩ := halfDisk hδ hlim
        (by filter_upwards [self_mem_nhdsWithin] with a ha using houter (hbij.mapsTo ha)) hfu
      have hflim : Tendsto f (𝓝[half] z) (𝓝 (pt yv)) :=
        ex ▸ (fcont z hx0).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
      have hnb : pt '' ball yv r ∈ 𝓝 (pt yv) :=
        (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨yv, mem_ball_self hr, rfl⟩
      filter_upwards [hflim.eventually hnb, self_mem_nhdsWithin] with x hx1 hx2
      obtain ⟨p, hp, ep⟩ := hx1
      obtain ⟨p', hp', ep'⟩ := fbij.mapsTo hx2
      have : p' = p := OnePoint.coe_injective (ep'.trans ep.symm)
      exact ep ▸ hdisk p hp (this ▸ hp')
  obtain ⟨v, hv, hvc⟩ := exists_chartWord hM hRcM hfar fcont (f0 ▸ ⟨y0, hy0, ey0⟩) (f1 ▸ hexit) b ρ hb
  have hdisj : Disjoint (closure (line M)) (band M) := by
    rw [Set.disjoint_left]
    intro x hx hxb
    rcases closure_line_subset M hx with rfl | h
    · obtain ⟨z, _, e⟩ := hxb
      exact OnePoint.coe_ne_infty z e
    · exact Set.disjoint_left.1 (disjoint_band M) hxb (Or.inr h)
  refine ⟨band M, f, v, hsits, hv, hdisj, ?_, ?_, ?_, ?_⟩
  · obtain ⟨O, hO, hRO⟩ := hRc
    refine ⟨O ∩ {pole}ᶜ, hO.inter isOpen_compl_singleton, ?_⟩
    apply subset_antisymm
    · intro x hx
      have hxM := hRcM hx
      have hxO : x ∈ O := (hRO ▸ hx : x ∈ O ∩ line M).1
      obtain ⟨z, hz, rfl⟩ := hxM
      have hz' : z.re = M := hz
      refine ⟨⟨⟨hxO, OnePoint.coe_ne_infty z⟩, subset_closure ⟨z, hz, rfl⟩⟩, ?_, ?_⟩
      · refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, ?_, rfl⟩
        have : z ∈ closure (Complex.re ⁻¹' Ioo 0 M) := by
          rw [Complex.closure_preimage_re, closure_Ioo hM.ne]
          exact ⟨hM.le.trans hz'.ge, hz'.le⟩
        exact this
      · intro h
        exact Set.disjoint_left.1 hdisj (subset_closure ⟨z, hz, rfl⟩) (interior_subset h)
    · rintro x ⟨⟨⟨hxO, hxp⟩, hxc⟩, _⟩
      rw [hRO]
      exact ⟨hxO, (closure_line_subset M hxc).resolve_left hxp⟩
  · refine ⟨hm.1, hRcM.trans subset_closure, ?_⟩
    have key : ∀ t ∈ insert (1:ℝ) {t | t ∈ unitInterval ∧ Z.model.run t ∈ closure (line M)}, (1:ℝ) ≤ t := by
      rintro t (rfl | ⟨ht, hmem⟩)
      · exact le_rfl
      by_contra hc
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h
        rw [show Z.model.run 0 = pt y0 from hs.trans ey0.symm] at hmem
        rcases closure_line_subset M hmem with h | ⟨z, hz, ez⟩
        · exact OnePoint.coe_ne_infty y0 h
        · have : z = y0 := OnePoint.coe_injective ez
          subst this
          exact hM.ne (hy0'.symm.trans hz)
      · exact Set.disjoint_left.1 hdisj hmem (houter (hio (runband t ⟨h, not_le.1 hc⟩)))
    exact le_antisymm (csInf_le ⟨1, key⟩ (mem_insert _ _)) (le_csInf (insert_nonempty _ _) key)
  · obtain ⟨ε, hε, hsec⟩ := hsector
    rw [← ey1] at hsec
    haveI : (𝓝[<] (1:ℝ)).NeBot := inferInstance
    have hIoo : ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
    have hrun : Tendsto Z.model.run (𝓝[<] (1:ℝ)) (𝓝 (pt y1)) := by
      have h1 : Z.model.run 1 = pt y1 := hfin.trans ey1.symm
      rw [← h1]
      exact (IGBlueprint.Lib.N17_2Window.continuous_run Z.model).continuousAt.mono_left nhdsWithin_le_nhds
    obtain ⟨r, hr, hdisk⟩ := halfDisk hε hrun
      (hIoo.mono fun t ht => houter (hio (runband t ht))) hsec
    have side : ∀ e : Side, ∀ᶠ s : ℝ in atTop, Z.chart (realPt (e.sign*s)) ∈ closure (line M) := by
      intro e
      have hlim : Tendsto (fun s => Z.chart (realPt (e.sign*s))) atTop (𝓝 (pt y1)) := by
        have h1 : Z.chart pole = pt y1 := hc1.trans ey1.symm
        rw [← h1]
        exact (hcont pole pole_mem_closure_half).tendsto.comp (tendsto_realPt_pole e)
      have hnb : pt '' ball y1 (min r M) ∈ 𝓝 (pt y1) :=
        (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨y1, mem_ball_self (lt_min hr hM), rfl⟩
      filter_upwards [hlim.eventually hnb] with s hs1
      obtain ⟨z, hz, ez⟩ := hs1
      have hcl : Z.chart (realPt (e.sign*s)) ∈ closure Z.outer := by
        have hu := realPt_mem_closure_half (e.sign*s)
        haveI := nhdsWithin_half_neBot hu
        exact mem_closure_of_tendsto
          ((hcont _ hu).tendsto.mono_left (nhdsWithin_mono _ subset_closure))
          (by filter_upwards [self_mem_nhdsWithin] with a ha using hbij.mapsTo ha)
      have hout := boundary_notMem hcont hbij houter hd hUR.1 (realPt_mem_closure_half (e.sign*s))
        (realPt_notMem_half _)
      rw [← ez] at hcl hout
      rcases closure_band_subset M (closure_mono houter hcl) with h | ⟨z', hz', e'⟩
      · exact (OnePoint.coe_ne_infty z h).elim
      have : z' = z := OnePoint.coe_injective e'
      subst this
      have hz'' : z'.re ∈ Icc 0 M := hz'
      have hball := mem_ball.1 hz
      have hre : |z'.re - y1.re| < M := by
        refine lt_of_le_of_lt ?_ (hball.trans_le (min_le_right _ _))
        rw [dist_eq_norm, ← Complex.sub_re]
        exact Complex.abs_re_le_norm _
      rw [hy1', abs_lt] at hre
      have h0 : 0 < z'.re := by linarith [hre.1]
      have hM' : z'.re = M := by
        refine le_antisymm hz''.2 (not_lt.1 fun hlt => hout (hio (hdisk z' ?_ ⟨h0, hlt⟩)))
        exact mem_ball.2 (hball.trans_le (min_le_left _ _))
      rw [← ez]
      exact subset_closure ⟨z', hM', rfl⟩
    filter_upwards [side .left, side .right] with s h1 h2 e
    cases e
    · exact Or.inl h1
    · exact Or.inl h2
  · intro e r t hr ht hflk hacc
    have hu := realPt_mem_closure_half (e.sign*r)
    obtain ⟨yv, ey, x0, hx0, ex, hx⟩ := flankval _ hu hflk
    have hxt := acc_unique _ hu _ _ hacc hx
    have hft : f (realPt (e.sign*t)) = Z.chart (realPt (e.sign*r)) := by rw [hxt, ex, ey]
    rcases hflank hflk with h | h
    · have a := (hw e r hr).1 h
      have a' := (hvc e t ht).1 (hft ▸ h)
      exact ⟨a ▸ hcb e, a.trans a'.symm⟩
    · have a := (hw e r hr).2 h
      have a' := (hvc e t ht).2 (hft ▸ h)
      exact ⟨a ▸ hcρ e, a.trans a'.symm⟩

/-- The law of a ready word, read through a chart and restricted, is finite. -/
theorem finite_stopped (Z : Ribbon) (U I : Region) (f : SphereMap) {q : ℝ} (hq : 0 < q) {w : Word}
    (hw : w.ready) : IsFiniteMeasure (Z.stopped U I f q w) := by
  haveI := IGBlueprint.Lib.StageLaw.isProbabilityMeasure_of_isStageLaw
    (IGBlueprint.Lib.N2_6.isStageLaw_stageLaw hq hw.1)
  unfold Ribbon.stopped inChart chordal
  infer_instance

end IGBlueprint.Lib.N78_2Host
