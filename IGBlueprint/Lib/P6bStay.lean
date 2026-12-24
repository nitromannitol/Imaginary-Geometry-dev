import IGBlueprint.Lib.N35_1Boundary
import IGBlueprint.Lib.P6bMerge

/-!
The line from a visited label escapes (`StayStmt`).

Whenever the growth is at the image of a label, it has already visited the image of every point of
the line from that label. Up to one time the growth stays in one compact part of the inverted
domain, so the line stays there too. This is the argument of `N35_1Boundary` for the round exterior:
the field near a line is read from the inverted field, where it is compared with the whole-plane
field. The statement about the whole plane is taken from there.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.P6b
open IGBlueprint IGBlueprint.Lib N21_2 N22_1 N25_2 N27_5 LQGMetric InteractingSLE.GFF
open IGBlueprint.Lib.N35_1
open private Past past_of_real real_of_past plane_past from IGBlueprint.Lib.N35_1Boundary
open private measurable_meets from IGBlueprint.Lib.N35_1Merge
open private inv_facts from IGBlueprint.Lib.P6bMerge

/-! ### The measurable property -/

/-- The traced line stays at distance `δ` from `a`, and its image is in the past of the ray. -/
private def Behind {A O : Window} {r : ℝ} (a : ℂ) (δ : ℝ) (w : ℂ) (G : ModField O r → Curve)
    (T : Fld A → ModField O r) : Set (PlaneCode × Fld A) :=
  {c | ∀ v ∈ (G (T c.2)).finiteTrace, δ ≤ ‖v+w-a‖ ∧
    Past (decodePlane c.1).η (w-a)⁻¹ (v+w-a)⁻¹}

private theorem measurableSet_behind {A O : Window} {r : ℝ} {a : ℂ} {δ : ℝ} (hδ : 0 < δ) (w : ℂ)
    {G : ModField O r → Curve} {T : Fld A → ModField O r} (hG : Measurable G)
    (hT : Measurable T) : MeasurableSet (Behind a δ w G T) := by
  set meets : Set ℂ → Set (PlaneCode × Fld A) := fun W =>
    {c | ∃ v ∈ (G (T c.2)).finiteTrace, v ∈ W} with hmeets
  have hm : ∀ W : Set ℂ, IsOpen W → MeasurableSet (meets W) := fun W hW =>
    measurableSet_setOfPred.2 (measurable_meets (hG.comp (hT.comp measurable_snd)) hW)
  set hits : ℚ → Set ℂ → Set (PlaneCode × Fld A) := fun q B =>
    {c | ∃ s : ℚ, s < q ∧ (decodePlane c.1).η s ∈ B} with hhits
  have hh : ∀ (q : ℚ) (B : Set ℂ), IsOpen B → MeasurableSet (hits q B) := by
    intro q B hB
    have e : hits q B = ⋃ s : ℚ, ⋃ _ : s < q, {c | (decodePlane c.1).η s ∈ B} := by
      ext c; simp [hhits]
    rw [e]
    exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ =>
      hB.measurableSet.preimage ((measurable_code_eta s).comp measurable_fst)
  have hsub : Continuous fun v : ℂ => v+w-a :=
    (continuous_id.add continuous_const).sub continuous_const
  set near : Set ℂ → Set ℂ := fun B => {v | v+w-a ≠ 0 ∧ (v+w-a)⁻¹ ∈ B} with hnear
  have hno : ∀ B : Set ℂ, IsOpen B → IsOpen (near B) := fun B hB =>
    (hsub.continuousOn.inv₀ (s := {v : ℂ | v+w-a ≠ 0}) fun v hv => hv).isOpen_inter_preimage
      (isOpen_ne_fun hsub continuous_const) hB
  have hbasis := TopologicalSpace.isBasis_countableBasis ℂ
  have hmem : ∀ (c : PlaneCode × Fld A) (q : ℚ) (x : ℂ),
      x ∈ closure ((fun s : ℚ => (decodePlane c.1).η s) '' Iio q) ↔
        ∀ B ∈ TopologicalSpace.countableBasis ℂ, x ∈ B → c ∈ hits q B := by
    intro c q x
    rw [hbasis.mem_closure_iff]
    refine forall₃_congr fun B _ _ => ?_
    constructor
    · rintro ⟨_, hy, s, hs, rfl⟩
      exact ⟨s, hs, hy⟩
    · rintro ⟨s, hs, hy⟩
      exact ⟨_, hy, s, hs, rfl⟩
  set S : Set (PlaneCode × Fld A) := (meets {v | ‖v+w-a‖ < δ})ᶜ ∩
    ⋂ q : ℚ, ⋂ B ∈ TopologicalSpace.countableBasis ℂ,
      ({c | (w-a)⁻¹ ∈ closure ((fun s : ℚ => (decodePlane c.1).η s) '' Iio q)} ∩
        meets (near B))ᶜ ∪ hits q B with hS
  have e : Behind a δ w G T = S := by
    ext c
    have hfarc : c ∈ (meets {v | ‖v+w-a‖ < δ})ᶜ ↔
        ∀ v ∈ (G (T c.2)).finiteTrace, δ ≤ ‖v+w-a‖ :=
      ⟨fun h v hv => le_of_not_gt fun hlt => h ⟨v, hv, hlt⟩,
        fun h ⟨v, hv, hlt⟩ => absurd hlt (not_lt.2 (h v hv))⟩
    rw [hS, mem_inter_iff, hfarc]
    simp only [mem_iInter]
    constructor
    · intro h
      refine ⟨fun v hv => (h v hv).1, fun q B hB => ?_⟩
      by_cases hc : c ∈ {c : PlaneCode × Fld A |
          (w-a)⁻¹ ∈ closure ((fun s : ℚ => (decodePlane c.1).η s) '' Iio q)} ∩ meets (near B)
      · obtain ⟨hz, v, hv, -, hvB⟩ := hc
        exact Or.inr ((hmem c q _).1 ((h v hv).2 q hz) B hB hvB)
      · exact Or.inl hc
    · rintro ⟨hfar, h⟩ v hv
      refine ⟨hfar v hv, fun q hz => (hmem c q _).2 fun B hB hvB => ?_⟩
      rcases h q B hB with h' | h'
      · exact absurd ⟨hz, v, hv, norm_pos_iff.1 (hδ.trans_le (hfar v hv)), hvB⟩ h'
      · exact h'
  rw [e, hS]
  refine (hm _ (isOpen_lt hsub.norm continuous_const)).compl.inter
    (MeasurableSet.iInter fun q => ?_)
  refine MeasurableSet.biInter (TopologicalSpace.countable_countableBasis ℂ) fun B hB => ?_
  have hBo : IsOpen B := hbasis.isOpen hB
  have hzm : MeasurableSet {c : PlaneCode × Fld A |
      (w-a)⁻¹ ∈ closure ((fun s : ℚ => (decodePlane c.1).η s) '' Iio q)} := by
    have e : {c : PlaneCode × Fld A |
        (w-a)⁻¹ ∈ closure ((fun s : ℚ => (decodePlane c.1).η s) '' Iio q)}
        = ⋂ B ∈ TopologicalSpace.countableBasis ℂ, ⋂ _ : (w-a)⁻¹ ∈ B, hits q B := by
      ext c
      simp only [mem_ofPred_eq, hmem, mem_iInter]
    rw [e]
    exact MeasurableSet.biInter (TopologicalSpace.countable_countableBasis ℂ) fun B hB =>
      MeasurableSet.iInter fun _ => hh q B (hbasis.isOpen hB)
  exact (hzm.inter (hm _ (hno B hBo))).compl.union (hh q B hBo)

private theorem points_shrink_one (V : Window) : points (shrink 1 V) = points V := by
  rw [points_shrink]
  ext u
  simp only [mem_ofPred_eq, Complex.ofReal_one, one_mul]

/-! ### The line from a visited label -/

variable {Ω : Type} [MeasurableSpace Ω] {U : Window} {a : ℂ} {m : ℂ → ℝ} {θ : ℝ} {P : Measure Ω}
  {z w : ℕ → ℂ} {A B : View U a Ω}

/-- When the growth is at the image of a label, it has already visited the image of every point of
the line from that label. -/
theorem line_behind (h1 : DomainStmt) (h2 : GrowthStmt) (d : Pair P m θ z w A B) (C : View U a Ω)
    (hC : Law P m θ z w C) :
    ∀ᵐ x ∂P, ∀ i t, At U a w (C.growth x) i t →
      ∀ v ∈ branch (C.sample.additional w x i),
        v ≠ a ∧ push a v ∈ Ray.atPoint (Dt U a) 0 (C.growth x) '' Iic t := by
  have hv := hC.1
  have hlaw := hC.2.1
  obtain ⟨hop, hprop, -⟩ := h1 U a m d.dom
  obtain ⟨hex, hgrow, hpath⟩ := h2 U a m d.dom
  set c0 := shift351 θ with hc0
  set nu0 := nu a m c0 with hnu0
  have hprop0 : properData (Dt U a) nu0 := hprop c0
  have hDt : points (Dt U a) = dt U a := hop.interior_eq
  set E : ℕ → Window := exhauster (Dt U a) with hEd
  set p := ordinaryInversion 2 with hpd
  have hp : p.good := good_inversion
  have hpr : p.r = (Seed.flow 2 0 0).r := inversion_r
  have hσ : p.σ = -(Seed.flow 2 0 0).σ := inversion_sigma
  have hn := n22_1 p (Dt U a) nu0 hp hprop0
  have hmax : Maximal p (Dt U a) nu0 E (maximal p (Dt U a) nu0) :=
    Classical.epsilon_spec (hn.2.2.1 _ hex).exists
  obtain ⟨-, -, hlevel⟩ := hmax
  have hpres : ∀ M, ExitPrescription p nu0 (E M) (exitJoint p nu0 (E M) (Dt U a)) :=
    fun M => Classical.epsilon_spec (hn.1 _ (hex.1 M).1).1.exists
  -- the windows at the seeds
  set Uw : ℕ → Window := fun i => around U (w i) with hUd
  obtain ⟨hGr, htop, hcon, hharm⟩ := hv.1
  have hwi : ∀ i, w i ∈ points U := fun i => (hv.2.2.2.2.2.2.2 i).1
  have hptU : ∀ i u, u ∈ points (Uw i) ↔ u + w i ∈ points U := by
    intro i u
    have h : points (win {u | u + w i ∈ points U}) = {u | u + w i ∈ points U} :=
      (U.isOpen.preimage (continuous_id.add continuous_const)).interior_eq
    simp only [hUd, around]
    rw [ite_eq_right htop, h, mem_ofPred_eq]
  have hexU : ∀ i, Exhausts (Uw i) (exhauster (Uw i)) := by
    intro i
    have hb : (Background.proper U m).valid := Or.inl ⟨hGr, htop, hharm, rfl⟩
    have hpdi := N25_1.properData_around hb hcon htop (hwi i) (θ * (Seed.flow 2 0 0).σ)
    exact exhausts_of hpdi.2.1 hpdi.2.2.1
  set W : ℕ → ℕ → Window := fun i n => exhauster (Uw i) n with hWd
  have hW : ∀ i n, exitWindow (W i n) (Uw i) := fun i n => ((hexU i).1 n).1
  have hOU : ∀ i n, W i (n+1) ≤ Uw i := fun i n u hu =>
    (hW i (n+1)).2.2.2 (subset_closure hu)
  have hOcl : ∀ i n, ∀ u ∈ closure (points (W i n)), u + w i - a ≠ 0 := fun i n u hu h =>
    d.dom.centre (sub_eq_zero.1 h ▸ (hptU i u).1 ((hW i n).2.2.2 hu))
  have hO : ∀ i n, ∀ u ∈ points (W i (n+1)), u + w i - a ≠ 0 := fun i n u hu =>
    hOcl i (n+1) u (subset_closure hu)
  have hwa : ∀ i, w i - a ≠ 0 := fun i h => d.dom.centre (sub_eq_zero.1 h ▸ hwi i)
  -- each window of a line keeps a distance from `a`
  have hδ : ∀ i n, ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ closure (points (W i n)), δ ≤ ‖u + w i - a‖ := by
    intro i n
    have hc : Continuous fun u : ℂ => ‖u + w i - a‖ :=
      ((continuous_id.add continuous_const).sub continuous_const).norm
    obtain ⟨u0, hu0, hmin⟩ := (hW i n).2.2.1.exists_isMinOn
      ⟨0, subset_closure (hW i n).1⟩ hc.continuousOn
    exact ⟨‖u0 + w i - a‖, norm_pos_iff.2 (hOcl i n u0 hu0), fun u hu => hmin hu⟩
  choose δ hδ0 hδ using hδ
  -- late windows of the inverted domain contain the images
  have hM0 : ∀ i n, ∃ M0, ∀ M, M0 ≤ M →
      MapsTo (fun u => (u + w i - a)⁻¹) (points (W i (n+1))) (points (E M)) := by
    intro i n
    have hf := (inv_facts (a := a) (w := w i) (hOcl i (n+1))).1
    have hK : IsCompact ((fun u => (u + w i - a)⁻¹) '' closure (points (W i (n+1)))) :=
      (hW i (n+1)).2.2.1.image_of_continuousOn hf.continuousOn
    have hmono : Monotone (fun M => points (E M)) :=
      monotone_nat_of_le_succ fun M => subset_closure.trans (hex.1 M).2.2
    have hsub : (fun u => (u + w i - a)⁻¹) '' closure (points (W i (n+1)))
        ⊆ ⋃ M, points (E M) := by
      rw [hex.2, hDt]
      rintro _ ⟨u, hu, rfl⟩
      refine Or.inr ?_
      show a + ((u + w i - a)⁻¹)⁻¹ ∈ points U
      rw [inv_inv, show a + (u + w i - a) = u + w i by ring]
      exact (hptU i u).1 ((hW i (n+1)).2.2.2 hu)
    obtain ⟨M0, hM0⟩ := hK.elim_directed_cover (fun M => points (E M))
      (fun M => (E M).isOpen) hsub hmono.directed_le
    exact ⟨M0, fun M hM u hu => hmono hM (hM0 ⟨u, subset_closure hu, rfl⟩)⟩
  choose M0 hM0 using hM0
  have hdf := fun i n => inv_facts (a := a) (w := w i) (hO i n)
  have hdisk : ∀ M : ℕ, ∃ Aw : Window, Aw ≤ Dt U a ∧ closure (points (E M)) ⊆ points Aw ∧
      ∀ Mset : Set (PlaneCode × Fld Aw), MeasurableSet Mset →
        (∀ᵐ q ∂entrance p, ∀ (j : ℤ) (g : PlaneField), reduceField p.r g = q.2 →
          (encodePlane ((liftRay q.1 j).exitRay (E M)), restrictDist Aw g) ∈ Mset) →
        ∀ J : Measure (ExitPair (Dt U a)), ExitPrescription p nu0 (E M) J →
          ∀ᵐ x ∂J, (encodePlane x.1, restrictDist Aw x.2) ∈ Mset := fun M =>
    disk_of_plane p hp (Dt U a) (E M) nu0 hprop0 (hex.1 M).1
  choose Aw hAd hAV htr using hdisk
  -- the line as a function of the local field
  have hbr := fun i n => branch_sample_scaled C.sample hv i n
  choose G hGm hGdisk hGplane using hbr
  -- the plane
  obtain ⟨Pl, Y, X, D, F, hPl, hY, hX, hFx, hpl⟩ := plane_past @IGBlueprint.n32_2
    @IGBlueprint.n32_3 @IGBlueprint.n34_5 (fun i => w i - a)
  set cc := shift351 θ + θ * (Seed.flow 2 0 0).σ with hcc
  set T : ∀ i n M, Fld (Aw M) → ModField (W i (n+1)) (Seed.flow 2 0 0).r :=
    fun i n M => localOf (Seed.flow 2 0 0).r (Aw M) (W i (n+1)) (fun u => (u + w i - a)⁻¹) cc
    with hT
  have hOA : ∀ i n M, M0 i n ≤ M →
      MapsTo (fun u => (u + w i - a)⁻¹) (points (W i (n+1))) (points (Aw M)) :=
    fun i n M hM u hu => hAV M (subset_closure (hM0 i n M hM hu))
  have hgood : ∀ i n M, M0 i n ≤ M → ∀ᵐ y ∂maximal p (Dt U a) nu0,
      (encodePlane (y.1 M), restrictDist (Aw M) y.2)
          ∈ Behind a (δ i n) (w i) (G i n) (T i n M) ∧
        y.1 M ∈ N20_0.planeCont ∧ Tendsto (y.1 M).η atBot (𝓝 0) := by
    intro i n M hM
    have hTm : Measurable (T i n M) := measurable_localOf _ _ (hdf i n).1 (hdf i n).2
      (hOA i n M hM)
    have hGs : MeasurableSet (Behind a (δ i n) (w i) (G i n) (T i n M)) :=
      measurableSet_behind (hδ0 i n) (w i) (hGm i n) hTm
    -- on the plane
    have hplane : ∀ᵐ x ∂Pl, (encodePlane (X x), restrictDist (Aw M) (D x).rep)
        ∈ Behind a (δ i n) (w i) (G i n) (T i n M) := by
      have hsc := hGplane i n Pl (w i - a) id (Y i) (hY i) 1 one_pos
      filter_upwards [hsc, hpl] with x hxs hx
      obtain ⟨hinv, hXc, hXp, hX0, hbrx⟩ := hx
      have hloc : T i n M (restrictDist (Aw M) (D x).rep) = reduceField (Seed.flow 2 0 0).r
          (restrictField (W i (n+1)) (pullAdd ⊤ (fun u => ((1:ℝ):ℂ)⁻¹*u) (fun _ => 0)
            (moveField ⊤ (w i - a) (π/2 * (Seed.flow 2 0 0).σ) x))) := by
        refine pl_local (σ := p.σ) ?_ (hO i n) (hOA i n M hM) (D x).rep (F x) x
          (by rw [← hpr]; exact hFx x) (by rw [← hpr]; exact hinv)
        have hsf : (Seed.flow 2 0 0).σ = chi 2 := rfl
        rw [hσ, hcc]
        unfold shift351
        rw [hsf]
        ring
      intro v hv'
      change v ∈ (G i n (T i n M (restrictDist (Aw M) (D x).rep))).finiteTrace at hv'
      change δ i n ≤ ‖v + w i - a‖ ∧
        Past (decodePlane (encodePlane (X x))).η (w i - a)⁻¹ (v + w i - a)⁻¹
      rw [hloc] at hv'
      set s := shrink 1 (W i n) with hs
      have hsW : points s = points (W i n) := points_shrink_one _
      have hsb : Bornology.IsBounded (points s) := by
        rw [hsW]
        exact (hW i n).2.2.1.isBounded.subset subset_closure
      have hs0 : 0 ∈ points s := by
        rw [hsW]
        exact (hW i n).1
      have hsub : ∀ᶠ k in atTop, points s ⊆ points (exhauster ⊤ k) :=
        shrink_subset_exhauster one_pos (W := W i n) (hW i n).2.2.1
      obtain ⟨k, hk⟩ := hsub.exists
      simp only [id_eq] at hxs
      rw [← hxs _ rfl k hk] at hv'
      have hv'' : v ∈ ((Y i x k).exitPath s).finiteTrace := by
        change pt v ∈ (((Y i x k).exitPath s).map (dilation 1)).trace at hv'
        rw [N30_2Trace.trace_map _ (N61_1.continuous_dilation one_ne_zero)] at hv'
        obtain ⟨q, hq, hqv⟩ := hv'
        induction q using OnePoint.rec with
        | infty => exact absurd hqv (OnePoint.infty_ne_coe v)
        | coe u =>
          have huv : ((1:ℝ):ℂ) * u = v := OnePoint.coe_injective hqv
          rw [Complex.ofReal_one, one_mul] at huv
          exact huv ▸ hq
      obtain ⟨hucl, hpast⟩ := hbrx i s hs0 hsb hsub k hk v hv''
      rw [hsW] at hucl
      refine ⟨hδ i n v hucl, ?_⟩
      have hne : v + w i - a ≠ 0 := hOcl i n v hucl
      rw [decodePlane_encode hXp]
      refine past_of_real hXc hX0 (inv_ne_zero (hwa i)) fun t ht => ?_
      have h := hpast (by rwa [← add_sub_assoc]) t ht
      rwa [← add_sub_assoc] at h
    -- the entrance law
    have hentr : ∀ᵐ q ∂entrance p, (encodePlane q.1, restrictDist (Aw M) q.2.rep)
        ∈ Behind a (δ i n) (w i) (G i n) (T i n M) := by
      have hm : Measurable (fun q : PlaneRay × WPField p.r =>
          (encodePlane q.1, restrictDist (Aw M) q.2.rep)) :=
        (N21_2.measurable_encodePlane.comp measurable_fst).prodMk
          ((measurable_restrictTop (Aw M)).comp
            ((N21_2.measurable_rep (N21_2.seed_r_pos hp)).comp measurable_snd))
      rw [← hX.2, ae_map_iff hX.1 (hGs.preimage hm)]
      exact hplane
    have hcontq : ∀ᵐ q ∂entrance p, q.1 ∈ N20_0.planeCont ∧ Tendsto q.1.η atBot (𝓝 0) := by
      have hgen : ∀ᵐ q ∂entrance p, q.1.generated :=
        (N24_5.isEntrance hp).2.2.1.mono fun q hq t => (hq.2 t).1
      filter_upwards [hgen, entrance_planeCont p hp] with q hg hc
      exact ⟨hc, (hg 0).1⟩
    have hJ := htr M _ hGs (by
      filter_upwards [hentr, hcontq] with q hq hqc j g hg
      have hTg : T i n M (restrictDist (Aw M) g) = T i n M (restrictDist (Aw M) q.2.rep) := by
        refine localOf_congr _ _ (hdf i n).1 (hdf i n).2 (hOA i n M hM) ?_
        rw [← restrictQuot_reduce, ← restrictQuot_reduce]
        congr 1
        rw [← hpr]
        exact hg.trans (N21_2.reduce_rep (N21_2.seed_r_pos hp) q.2).symm
      have hec : liftRay q.1 j ∈ N20_0.planeCont := liftRay_cont hqc.1 j
      have he0 : Tendsto (liftRay q.1 j).η atBot (𝓝 0) := hqc.2
      set y := (liftRay q.1 j).exitRay (E M) with hy
      have hyc : y ∈ N20_0.planeCont := N27_5.exitRay_mem_planeCont hec _
      intro v hv'
      dsimp only at hv'
      rw [hTg] at hv'
      obtain ⟨hfar, hpast⟩ := hq v hv'
      refine ⟨hfar, ?_⟩
      rw [decodePlane_encode hyc]
      rw [decodePlane_encode hqc.1] at hpast
      have hp0 : (v + w i - a)⁻¹ ≠ 0 := inv_ne_zero (norm_pos_iff.1 ((hδ0 i n).trans_le hfar))
      have hreal := real_of_past hqc.1.1.2 hqc.2 hp0 hpast
      refine past_of_real hyc.1.2 (tendsto_absolute he0 _) (inv_ne_zero (hwa i)) fun t ht => ?_
      set τ := (liftRay q.1 j).exitTime (E M) with hτ
      have hyη : y.η = fun t => q.1.η (min τ t) := rfl
      rw [hyη] at ht ⊢
      obtain ⟨s', hs', hsv⟩ := hreal (min τ t) ht
      refine ⟨s', (mem_Iic.1 hs').trans (min_le_right _ _), ?_⟩
      show q.1.η (min τ s') = _
      rw [min_eq_right ((mem_Iic.1 hs').trans (min_le_left _ _))]
      exact hsv) _ (hpres M)
    have hreg : ∀ᵐ x ∂exitJoint p nu0 (E M) (Dt U a),
        (encodePlane x.1, restrictDist (Aw M) x.2)
          ∈ Behind a (δ i n) (w i) (G i n) (T i n M) ∧
        x.1 ∈ N20_0.planeCont ∧ Tendsto x.1.η atBot (𝓝 0) := by
      filter_upwards [hJ, (hpres M).2.1, N22_1.exit_continuous (hpres M)] with y h1 h2 h3
      exact ⟨h1, h3, h2.2.1.1.1⟩
    rw [← (hlevel M).2] at hreg
    exact ae_of_ae_map (hlevel M).1 hreg
  have hall : ∀ᵐ x ∂P, ∀ i n M, M0 i n ≤ M →
      (encodePlane (C.growth x M), restrictDist (Aw M) (C.inv x))
        ∈ Behind a (δ i n) (w i) (G i n) (T i n M) ∧
      C.growth x M ∈ N20_0.planeCont ∧ Tendsto (C.growth x M).η atBot (𝓝 0) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => ae_all_iff.2 fun M => ?_
    refine eventually_imp_distrib_left.2 fun hM => ?_
    have h := hgood i n M hM
    rw [← hlaw.2] at h
    exact ae_of_ae_map hlaw.1 h
  filter_upwards [hall, hgrow c0 hlaw, hC.2.2,
    ae_all_iff.2 fun i => ae_all_iff.2 fun n => hGdisk i n] with x hx hreg hrel hxG i t hAt v hv'
  obtain ⟨hmonox, hatx, -, -⟩ := hpath (C.growth x) hreg.1 hreg.2
  obtain ⟨⟨m1, hm1⟩, hpt⟩ := hAt
  obtain ⟨_, ⟨n, rfl⟩, hvn⟩ := hv'
  have hvn' : ∃ v', v' + w i = v ∧
      v' ∈ ((C.sample.extra x i n).exitPath (exhauster (Uw i) n)).finiteTrace := by
    change v ∈ (((C.sample.extra x i n).exitPath (exhauster (Uw i) n)).map
      (translate (w i))).finiteTrace at hvn
    rw [N8_2Cap.finiteTrace_translate] at hvn
    obtain ⟨v', h1, h2⟩ := hvn
    exact ⟨v', h2, h1⟩
  obtain ⟨v', hv'v, hv'tr⟩ := hvn'
  set M := max m1 (M0 i n) with hMd
  have hM : M0 i n ≤ M := le_max_right _ _
  obtain ⟨hgd, hMc, hM0'⟩ := hx i n M hM
  have htM : t ≤ Ray.endTime (Dt U a) (C.growth x) M :=
    hm1.trans (hmonox m1 M (le_max_left _ _)).1
  have hloc : T i n M (restrictDist (Aw M) (C.inv x))
      = reduceField (Seed.flow 2 0 0).r (restrictField (W i (n+1))
          (moveField (Uw i) (w i) (θ * (Seed.flow 2 0 0).σ) (C.sample.field x))) :=
    dom_local hop (V := Uw i) (A := Aw M) (O := W i (n+1)) (w := w i)
      (r := (Seed.flow 2 0 0).r) (s := shift351 θ) (c := θ * (Seed.flow 2 0 0).σ)
      (hAd M) (hOU i n) (fun u hu => (hptU i u).1 hu) (hO i n) (hOA i n M hM)
      (C.sample.field x) (C.inv x) hrel
  have hG' : v' ∈ (G i n (T i n M (restrictDist (Aw M) (C.inv x)))).finiteTrace := by
    rw [hloc, ← hxG i n]
    exact hv'tr
  obtain ⟨hfar, hpast⟩ := hgd v' hG'
  dsimp only at hfar hpast
  rw [hv'v] at hfar hpast
  have hva : v - a ≠ 0 := norm_pos_iff.1 ((hδ0 i n).trans_le hfar)
  refine ⟨sub_ne_zero.1 hva, ?_⟩
  rw [decodePlane_encode hMc] at hpast
  have hreal := real_of_past hMc.1.2 hM0' (inv_ne_zero hva) hpast
  have hat : (C.growth x M).η t = (w i - a)⁻¹ := by
    rw [← hatx M t htM]
    exact hpt
  obtain ⟨s, hs, hsv⟩ := hreal t hat
  refine ⟨s, hs, ?_⟩
  rw [hatx M s ((mem_Iic.1 hs).trans htM)]
  exact hsv

/-- **S6.** The line from a visited label escapes. -/
theorem stayStmt (h1 : DomainStmt) (h2 : GrowthStmt) : StayStmt := by
  intro Ω _ U a m θ P z w A B d C hC
  obtain ⟨-, hgrow, hpath⟩ := h2 U a m d.dom
  filter_upwards [line_behind h1 h2 d C hC, hgrow (shift351 θ) hC.2.1] with x hx hreg i t hAt
  obtain ⟨-, -, hcomp, -⟩ := hpath (C.growth x) hreg.1 hreg.2
  obtain ⟨n, hn⟩ := hAt.1
  obtain ⟨K, hK, hKd, hin⟩ := hcomp n
  refine ⟨K, hK, hKd, fun k v hv => ?_⟩
  obtain ⟨hva, s, hs, hsv⟩ := hx i t hAt v (mem_iUnion.2 ⟨k, hv⟩)
  exact ⟨hva, hsv ▸ hin s ((mem_Iic.1 hs).trans hn)⟩

end IGBlueprint.Lib.P6b
