import IGBlueprint.Lib.GrownRing
import IGBlueprint.Lib.N30_1FinKoebeCharts

/-! Node 78.1, piece E0: the disc minus a continuum whose frontier is locally connected is the image
of a round ring, with boundary values on both circles and `1` fixed. The ring map is that of
`RingGrowth.goalMap`, extended by `GrownRing.exists_closed_of_chart`; the chart it asks for comes
from `SphereRiemann.exists_extended`. -/

noncomputable section

namespace IGBlueprint.Lib.N78_RingMap
open IGBlueprint Set Metric Complex Filter Topology
open scoped ComplexConjugate
open IGBlueprint.Lib.RingGrowth IGBlueprint.Lib.GrownRing
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

/-- The automorphism of the disc which sends `a` to `0`. -/
def mob (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

variable {a z : ℂ}

theorem mob_den (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - conj a * z ≠ 0 := by
  intro h
  have h1 : ‖conj a * z‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg a) hz) ha
  rw [← sub_eq_zero.1 h, norm_one] at h1
  exact lt_irrefl _ h1

theorem mob_gap (a z : ℂ) :
    normSq (1 - conj a * z) - normSq (z - a) = (1 - normSq a) * (1 - normSq z) := by
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, one_re, one_im, conj_re, conj_im]
  ring

theorem norm_mob_lt_iff (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : ‖mob a z‖ < 1 ↔ ‖z‖ < 1 := by
  have hd := norm_pos_iff.2 (mob_den ha hz)
  have h1 : normSq a < 1 := by
    rw [normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg a) ha two_ne_zero
  have key : ∀ x y : ℂ, ‖x‖ < ‖y‖ ↔ normSq x < normSq y := fun x y => by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq, pow_lt_pow_iff_left₀ (norm_nonneg x) (norm_nonneg y)
        two_ne_zero]
  have h2 : ‖z‖ < 1 ↔ normSq z < 1 := by
    have := key z 1
    rwa [norm_one, map_one] at this
  rw [mob, norm_div, div_lt_one hd, key, h2, ← sub_pos, mob_gap,
      mul_pos_iff_of_pos_left (sub_pos.2 h1), sub_pos]

theorem norm_mob_eq (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) : ‖mob a z‖ = 1 := by
  have hd := mob_den ha hz.le
  have hz' : normSq z = 1 := by rw [normSq_eq_norm_sq, hz, one_pow]
  have h := mob_gap a z
  rw [hz', sub_self, mul_zero, sub_eq_zero, normSq_eq_norm_sq, normSq_eq_norm_sq,
    pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero] at h
  rw [mob, norm_div, ← h, div_self (norm_ne_zero_iff.2 hd)]

theorem mob_neg_mob (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : mob (-a) (mob a z) = z := by
  have hd := mob_den ha hz
  have h0 : 1 - conj a * a ≠ 0 := mob_den ha ha.le
  have h1 : 1 - conj (-a) * mob a z = (1 - conj a * a) / (1 - conj a * z) := by
    rw [mob, map_neg, eq_div_iff hd]
    field_simp
    ring
  have h2 : mob a z - -a = z * (1 - conj a * a) / (1 - conj a * z) := by
    rw [mob, eq_div_iff hd, sub_neg_eq_add, add_mul, div_mul_cancel₀ _ hd]
    ring
  show (mob a z - -a) / (1 - conj (-a) * mob a z) = z
  rw [h1, h2, div_div_div_cancel_right₀ hd, mul_div_cancel_right₀ _ h0]

theorem mob_mapsTo_ball (ha : ‖a‖ < 1) : MapsTo (mob a) (ball 0 1) (ball 0 1) := fun z hz => by
  rw [mem_ball_zero_iff] at hz ⊢
  exact (norm_mob_lt_iff ha hz.le).2 hz

theorem mob_mapsTo_sphere (ha : ‖a‖ < 1) : MapsTo (mob a) (sphere 0 1) (sphere 0 1) := fun z hz =>
    by
  rw [mem_sphere_zero_iff_norm] at hz ⊢
  exact norm_mob_eq ha hz

theorem mob_differentiableAt (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ (mob a) z :=
  (differentiableAt_id.sub_const a).div ((differentiableAt_id.const_mul (conj a)).const_sub 1)
    (mob_den ha hz)

theorem mob_bijOn {S : Set ℂ} (hS : ∀ z ∈ S, ‖z‖ ≤ 1) (ha : ‖a‖ < 1)
    (h1 : MapsTo (mob a) S S) (h2 : MapsTo (mob (-a)) S S) : BijOn (mob a) S S := by
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  refine InvOn.bijOn (f' := mob (-a)) ⟨fun z hz => mob_neg_mob ha (hS z hz), fun z hz => ?_⟩ h1 h2
  have := mob_neg_mob ha' (hS z hz)
  rwa [neg_neg] at this

theorem mob_bijOn_ball (ha : ‖a‖ < 1) : BijOn (mob a) (ball 0 1) (ball 0 1) :=
  mob_bijOn (fun _ h => (mem_ball_zero_iff.1 h).le) ha (mob_mapsTo_ball ha)
    (mob_mapsTo_ball (by rwa [norm_neg]))

theorem mob_bijOn_sphere (ha : ‖a‖ < 1) : BijOn (mob a) (sphere 0 1) (sphere 0 1) :=
  mob_bijOn (fun _ h => (mem_sphere_zero_iff_norm.1 h).le) ha (mob_mapsTo_sphere ha)
    (mob_mapsTo_sphere (by rwa [norm_neg]))

/-- The complement in the sphere of a hull is connected. -/
theorem isPreconnected_compl {K : Set ℂ} (hK : Hull K) : IsPreconnected (pt '' K)ᶜ := by
  obtain ⟨M, hM0, hM1, hM⟩ := exists_radius hK.compact hK.sub
  set A : Set ℂ := ball 0 1 \ K with hA
  have h1A : (1 : ℂ) ∈ closure A := by
    have h : (1 : ℝ) ∈ closure (Ioo M 1) := by
      rw [closure_Ioo hM1.ne]; exact right_mem_Icc.2 hM1.le
    have hm : MapsTo (fun t : ℝ => (t : ℂ)) (Ioo M 1) A := by
      intro t ht
      have htn : ‖(t : ℂ)‖ = t := by
        rw [norm_real, Real.norm_of_nonneg (hM0.trans ht.1.le)]
      refine ⟨mem_ball_zero_iff.2 (htn.symm ▸ ht.2), fun htK => ?_⟩
      have := mem_closedBall_zero_iff.1 (hM htK)
      rw [htn] at this
      exact absurd ht.1 (not_lt.2 this)
    simpa using map_mem_closure continuous_ofReal h hm
  have hpt1 : pt 1 ∈ ext := by
    show pt 1 ∉ pt '' ball (0 : ℂ) 1
    rw [pt_mem, mem_ball_zero_iff, norm_one]
    exact lt_irrefl _
  have hS : IsPreconnected (insert (pt 1) (pt '' A)) := by
    refine (hK.compl.isPreconnected.image pt OnePoint.continuous_coe.continuousOn).subset_closure
      (subset_insert _ _) (insert_subset ?_ subset_closure)
    exact map_mem_closure OnePoint.continuous_coe h1A (mapsTo_image _ _)
  have heq : (pt '' K)ᶜ = insert (pt 1) (pt '' A) ∪ ext := by
    ext p
    induction p using OnePoint.rec with
    | infty => exact ⟨fun _ => Or.inr (pole_notMem _), fun _ => pole_notMem _⟩
    | coe w =>
      change pt w ∈ (pt '' K)ᶜ ↔ pt w ∈ insert (pt 1) (pt '' A) ∨ pt w ∈ (pt '' ball (0 : ℂ) 1)ᶜ
      rw [mem_compl_iff, mem_compl_iff, mem_insert_iff, pt_mem, pt_mem, pt_mem]
      constructor
      · intro h
        by_cases hw : w ∈ ball (0 : ℂ) 1
        · exact Or.inl (Or.inr ⟨hw, h⟩)
        · exact Or.inr hw
      · rintro ((h | h) | h) hwK
        · obtain rfl : w = 1 := OnePoint.coe_injective h
          exact absurd (mem_ball_zero_iff.1 (hK.sub hwK)) (by rw [norm_one]; exact lt_irrefl _)
        · exact h.2 hwK
        · exact h (hK.sub hwK)
  rw [heq]
  exact hS.union (pt 1) (mem_insert _ _) hpt1 isPreconnected_ext

/-- The ring map of a hull whose chart exists, on the closed ring. -/
theorem exists_chart {K : Set ℂ} (hK : Hull K) (hl : LocallyConnectedSpace (pt '' K)) :
    ∃ G : SphereMap, Extended G disc (pt '' K)ᶜ := by
  refine IGBlueprint.Lib.SphereRiemann.exists_extended (isCompact_pt hK.compact)
    (hK.conn.image _ OnePoint.continuous_coe.continuousOn) (hK.nt.image OnePoint.coe_injective) hl
        ?_
  have h : pole ∈ (pt '' K)ᶜ := pole_notMem _
  exact ⟨pole, h, Subset.antisymm ((isPreconnected_compl hK).subset_connectedComponentIn h
      subset_rfl)
    (connectedComponentIn_subset _ _)⟩

/-- A holomorphic injective function takes open sets to open sets. -/
theorem isOpen_image {g : ℂ → ℂ} {O s : Set ℂ} (hO : IsOpen O) (hg : DifferentiableOn ℂ g O)
    (hi : InjOn g O) (hs : IsOpen s) (hsO : s ⊆ O) : IsOpen (g '' s) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have han : AnalyticAt ℂ g z := hg.analyticAt (hO.mem_nhds (hsO hz))
  rcases han.eventually_constant_or_nhds_le_map_nhds with h | h
  · exfalso
    have h1 : ∀ᶠ w in 𝓝[≠] z, g w = g z ∧ w ∈ O :=
      nhdsWithin_le_nhds (h.and (hO.mem_nhds (hsO hz)))
    obtain ⟨w, ⟨hw, hwO⟩, hne⟩ := (h1.and self_mem_nhdsWithin).exists
    exact hne (hi hwO (hsO hz) hw)
  · exact h (image_mem_map (hs.mem_nhds hz))

/-- The inverse of a holomorphic injective function is continuous. -/
theorem continuousOn_invFunOn {g : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hg : DifferentiableOn ℂ g O)
    (hi : InjOn g O) : ContinuousOn (Function.invFunOn g O) (g '' O) := by
  rw [_root_.continuousOn_iff']
  intro t ht
  refine ⟨g '' (t ∩ O), isOpen_image hO hg hi (ht.inter hO) inter_subset_right, ?_⟩
  ext w
  constructor
  · rintro ⟨hw, hwO⟩
    exact ⟨⟨_, ⟨hw, Function.invFunOn_mem hwO⟩, Function.invFunOn_eq hwO⟩, hwO⟩
  · rintro ⟨⟨z, ⟨hzt, hzO⟩, rfl⟩, hw⟩
    refine ⟨?_, hw⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hzO]
    exact hzt

/-- The inverse of a holomorphic injective function is holomorphic. -/
theorem differentiableOn_invFunOn {g : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hg : DifferentiableOn ℂ g O)
    (hi : InjOn g O) : DifferentiableOn ℂ (Function.invFunOn g O) (g '' O) := by
  intro w hw
  have hopen := isOpen_image hO hg hi hO Subset.rfl
  have hz : Function.invFunOn g O w ∈ O := Function.invFunOn_mem hw
  have hd : HasDerivAt g (deriv g (Function.invFunOn g O w)) (Function.invFunOn g O w) :=
    (hg.differentiableAt (hO.mem_nhds hz)).hasDerivAt
  refine (HasDerivAt.of_local_left_inverse
    ((continuousOn_invFunOn hO hg hi).continuousAt (hopen.mem_nhds hw)) hd
    (QuantumZipper.CA.deriv_ne_zero_of_injOn hO hg hi hz)
        ?_).differentiableAt.differentiableWithinAt
  filter_upwards [hopen.mem_nhds hw] with y hy
  exact Function.invFunOn_eq hy

theorem isOpen_ring (r : ℝ) : IsOpen (Ann r 1) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- A conformal map of a round ring onto the disc minus a continuum, which takes the unit circle to
itself, takes the inner circle into the continuum. -/
theorem inner_mapsTo {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ ball 0 1) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {g : ℂ → ℂ} (hgc : ContinuousOn g (cAnn r)) (hgd : DifferentiableOn ℂ g (Ann r 1))
    (hgb : BijOn g (Ann r 1) (ball 0 1 \ K)) (hgs : BijOn g (sphere 0 1) (sphere 0 1)) :
    MapsTo g (sphere 0 r) K := by
  intro y hy
  have hyn : ‖y‖ = r := mem_sphere_zero_iff_norm.1 hy
  set O : Set ℂ := Ann r 1 with hO
  have hOo : IsOpen O := isOpen_ring r
  have hsubc : cAnn r ⊆ closure O := subset_closure_ann hr0 hr1
  have hOc : O ⊆ cAnn r := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hyc : y ∈ cAnn r := ⟨hyn.ge, hyn.le.trans hr1.le⟩
  have htend : ∀ x ∈ cAnn r, Tendsto g (𝓝[O] x) (𝓝 (g x)) := fun x hx => (hgc x hx).mono hOc
  have hNe : ∀ x ∈ cAnn r, NeBot (𝓝[O] x) := fun x hx =>
      mem_closure_iff_nhdsWithin_neBot.1 (hsubc hx)
  set h := Function.invFunOn g O with hh
  have hhc : ContinuousOn h (g '' O) := continuousOn_invFunOn hOo hgd hgb.injOn
  have hhg : ∀ z ∈ O, h (g z) = z := fun z hz => hgb.injOn.leftInvOn_invFunOn hz
  have himg : g '' O = ball 0 1 \ K := hgb.image_eq
  have hopen : IsOpen (ball (0 : ℂ) 1 \ K) := isOpen_ball.sdiff hK.isClosed
  have hcl : g y ∈ closedBall (0 : ℂ) 1 := by
    have : g y ∈ closure (g '' O) := ((hgc y hyc).mono hOc).mem_closure_image (hsubc hyc)
    exact closure_minimal (by rw [himg]; exact sdiff_subset.trans ball_subset_closedBall)
      isClosed_closedBall this
  by_contra hgK
  have := hNe y hyc
  rcases (mem_closedBall_zero_iff.1 hcl).lt_or_eq with hlt | heq
  · -- an inner value which the ring takes too
    have hmem : g y ∈ g '' O := himg ▸ ⟨mem_ball_zero_iff.2 hlt, hgK⟩
    have h1 : Tendsto h (𝓝 (g y)) (𝓝 (h (g y))) :=
      (hhc.continuousAt ((himg ▸ hopen).mem_nhds hmem)).tendsto
    have h2 : Tendsto (h ∘ g) (𝓝[O] y) (𝓝 (h (g y))) := h1.comp (htend y hyc)
    have h3 : Tendsto (h ∘ g) (𝓝[O] y) (𝓝 y) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr'
        (eventually_nhdsWithin_of_forall fun z hz => (hhg z hz).symm)
    have h4 := tendsto_nhds_unique h3 h2
    have h5 : h (g y) ∈ O := Function.invFunOn_mem hmem
    rw [← h4] at h5
    exact absurd h5.1 (by rw [hyn]; exact lt_irrefl _)
  · -- a value on the unit circle is reached from the outer side only
    obtain ⟨t, ht, hgt⟩ := hgs.surjOn (mem_sphere_zero_iff_norm.2 heq)
    have htn : ‖t‖ = 1 := mem_sphere_zero_iff_norm.1 ht
    have htc : t ∈ cAnn r := ⟨hr1.le.trans htn.ge, htn.le⟩
    set m : ℝ := (r + 1) / 2 with hm
    have hrm : r < m := by rw [hm]; linarith
    have hm1 : m < 1 := by rw [hm]; linarith
    set C : Set ℂ := g '' sphere 0 m with hC
    have hmO : sphere (0 : ℂ) m ⊆ O := fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      exact ⟨hz.symm ▸ hrm, hz.symm ▸ hm1⟩
    have hCc : IsCompact C := (isCompact_sphere 0 m).image_of_continuousOn
        (hgd.continuousOn.mono hmO)
    have hsC : g y ∉ K ∪ C := by
      rintro (h | ⟨z, hz, e⟩)
      · exact hgK h
      · have := mem_ball_zero_iff.1 (hgb.mapsTo (hmO hz)).1
        rw [e, heq] at this
        exact lt_irrefl _ this
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hK.union hCc).isClosed.isOpen_compl _ hsC
    set V : Set ℂ := ball (g y) δ ∩ ball 0 1 with hV
    have hVO : V ⊆ g '' O := fun w hw => by
      rw [himg]; exact ⟨hw.2, fun hk => hball hw.1 (Or.inl hk)⟩
    have hVc : IsPreconnected V := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have hWc : IsPreconnected (h '' V) := hVc.image _ (hhc.mono hVO)
    have hWm : ∀ w ∈ h '' V, ‖w‖ ≠ m := by
      rintro _ ⟨w, hw, rfl⟩ e
      refine hball hw.1 (Or.inr ⟨h w, mem_sphere_zero_iff_norm.2 e, ?_⟩)
      exact Function.invFunOn_eq (hVO hw)
    have hnear : ∀ x ∈ cAnn r, g x = g y → ∀ U ∈ 𝓝 x, ∃ z ∈ U, z ∈ h '' V := by
      intro x hx hgx U hU
      have := hNe x hx
      have h1 : ∀ᶠ z in 𝓝[O] x, g z ∈ ball (g y) δ :=
        (htend x hx).eventually (hgx ▸ ball_mem_nhds _ hδ)
      obtain ⟨z, ⟨hz1, hz2⟩, hzO⟩ :=
        ((h1.and (nhdsWithin_le_nhds hU)).and self_mem_nhdsWithin).exists
      exact ⟨z, hz2, g z, ⟨hz1, (hgb.mapsTo hzO).1⟩, hhg z hzO⟩
    obtain ⟨a, ha, haW⟩ := hnear y hyc rfl {z | ‖z‖ < m}
      ((isOpen_lt continuous_norm continuous_const).mem_nhds (by show ‖y‖ < m; rw [hyn]; exact hrm))
    obtain ⟨b, hb, hbW⟩ := hnear t htc hgt {z | m < ‖z‖}
      ((isOpen_lt continuous_const continuous_norm).mem_nhds (by show m < ‖t‖; rw [htn]; exact hm1))
    obtain ⟨c, hcW, hcm⟩ := hWc.intermediate_value haW hbW continuous_norm.continuousOn
      (show m ∈ Icc ‖a‖ ‖b‖ from ⟨ha.le, hb.le⟩)
    exact hWm c hcW hcm

/-- **E0.** -/
theorem ring_uniformization (K : Set ℂ) (hK : IsCompact K) (hKc : IsConnected K)
    (hsub : K ⊆ ball 0 1)
    (hnt : K.Nontrivial) (hD : IsConnected (ball 0 1 \ K)) (hl : LocallyConnectedSpace (frontier K))
        :
    ∃ L, 0 < L ∧ ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Ann (Real.exp (-L)) 1) ∧
      BijOn f (Ann (Real.exp (-L)) 1) (ball 0 1 \ K) ∧ ContinuousOn f (cAnn (Real.exp (-L))) ∧
      BijOn f (sphere 0 1) (sphere 0 1) ∧ f 1 = 1 ∧ MapsTo f (sphere 0 (Real.exp (-L))) K := by
  obtain ⟨a, haK⟩ := hKc.nonempty
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.1 (hsub haK)
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  have hle : ∀ z ∈ K, ‖z‖ ≤ 1 := fun z hz => (mem_ball_zero_iff.1 (hsub hz)).le
  have hmc : ContinuousOn (mob a) K := fun z hz =>
    (mob_differentiableAt ha (hle z hz)).continuousAt.continuousWithinAt
  have hinj : InjOn (mob a) K := (mob_bijOn_ball ha).injOn.mono hsub
  set K' : Set ℂ := mob a '' K with hK'
  have hcompl : mob a '' (ball 0 1 \ K) = ball 0 1 \ K' := by
    rw [(mob_bijOn_ball ha).injOn.image_diff_subset hsub, (mob_bijOn_ball ha).image_eq]
  have hull : Hull K' :=
    { compact := hK.image_of_continuousOn hmc
      conn := hKc.image _ hmc
      nt := by
        obtain ⟨x, hx, y, hy, hxy⟩ := hnt
        exact ⟨_, mem_image_of_mem _ hx, _, mem_image_of_mem _ hy, fun h => hxy (hinj hx hy h)⟩
      sub := ((mob_mapsTo_ball ha).mono_left hsub).image_subset
      zero := ⟨a, haK, by simp [mob]⟩
      compl := hcompl ▸ hD.image _ fun z hz =>
        (mob_differentiableAt ha (mem_ball_zero_iff.1 hz.1).le).continuousAt.continuousWithinAt }
  -- local connectivity goes from the frontier to `K` and on to the image in the sphere
  have hLK : LocallyConnectedSpace K := by
    refine IGBlueprint.Lib.SphereRiemann.locallyConnectedSpace_of_locConn
      (IGBlueprint.Lib.N30_1FinKoebe.locConn_of_frontier isClosed_frontier ?_
          hK.isClosed.frontier_subset
        subset_rfl)
    exact IGBlueprint.Lib.SphereRiemann.locConn_of_locallyConnectedSpace (frontier K)
  have hLK' : LocallyConnectedSpace (pt '' K') := by
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    have hm : InjOn (pt ∘ mob a) K := fun x hx y hy h => hinj hx hy (OnePoint.coe_injective h)
    have hc : Continuous fun x : K => (Equiv.Set.imageOfInjOn (pt ∘ mob a) K hm) x :=
      (OnePoint.continuous_coe.comp_continuousOn hmc).restrict.subtype_mk _
    let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn (pt ∘ mob a) K hm) hc
    rw [hK', image_image]
    exact e.symm.isOpenEmbedding.locallyConnectedSpace
  obtain ⟨G, hG⟩ := exists_chart hull hLK'
  obtain ⟨L, f0, hf⟩ := goalMap K' hull
  obtain ⟨g, hgc, hgd, hgb, hgs, -⟩ := exists_closed_of_chart K' L f0 hull hf G hG
  obtain ⟨w, hw, hgw⟩ := hgs.surjOn (mob_mapsTo_sphere ha (show (1 : ℂ) ∈ sphere 0 1 by simp))
  have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw1]; exact one_ne_zero)
  have hrot : ∀ z : ℂ, ‖w * z‖ = ‖z‖ := fun z => by rw [norm_mul, hw1, one_mul]
  have hbrot : ∀ S : Set ℂ, (∀ z z' : ℂ, ‖z‖ = ‖z'‖ → z ∈ S → z' ∈ S) →
      BijOn (fun z => w * z) S S := by
    intro S hS
    refine ⟨fun z hz => hS z _ (hrot z).symm hz, (mul_right_injective₀ hw0).injOn, fun y hy => ?_⟩
    refine ⟨w⁻¹ * y, hS y _ ?_ hy, mul_inv_cancel_left₀ hw0 y⟩
    rw [norm_mul, norm_inv, hw1, inv_one, one_mul]
  set r : ℝ := Real.exp (-L) with hr
  have hrA : BijOn (fun z => w * z) (Ann r 1) (Ann r 1) :=
    hbrot _ fun z z' h hz => ⟨h ▸ hz.1, h ▸ hz.2⟩
  have hrC : MapsTo (fun z => w * z) (cAnn r) (cAnn r) := fun z hz =>
    ⟨(hrot z).symm ▸ hz.1, (hrot z).symm ▸ hz.2⟩
  have hrS : BijOn (fun z => w * z) (sphere 0 1) (sphere 0 1) := by
    refine hbrot _ fun z z' h hz => ?_
    rw [mem_sphere_zero_iff_norm] at hz ⊢
    rw [← h, hz]
  have hback : BijOn (mob (-a)) (ball 0 1 \ K') (ball 0 1 \ K) := by
    refine InvOn.bijOn (f' := mob a) ⟨fun z hz => ?_, fun z hz => ?_⟩ ?_ ?_
    · have := mob_neg_mob ha' (mem_ball_zero_iff.1 hz.1).le
      rwa [neg_neg] at this
    · exact mob_neg_mob ha (mem_ball_zero_iff.1 hz.1).le
    · rw [← hcompl]
      rintro _ ⟨z, hz, rfl⟩
      rwa [mob_neg_mob ha (mem_ball_zero_iff.1 hz.1).le]
    · exact hcompl ▸ mapsTo_image _ _
  -- the closed ring goes into the closed disc
  have hpos : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; linarith [hf.pos]
  have hg1 : ∀ z ∈ cAnn r, ‖g z‖ ≤ 1 := by
    intro z hz
    have hcl : cAnn r ⊆ closure (Ann r 1) := subset_closure_ann hpos hr1
    have hmem : g z ∈ closure (g '' Ann r 1) :=
      (hgc z hz).mono (fun y (hy : y ∈ Ann r 1) => ⟨hy.1.le, hy.2.le⟩) |>.mem_closure_image (hcl hz)
    have : closure (g '' Ann r 1) ⊆ closedBall (0 : ℂ) 1 :=
      closure_minimal (by rw [hgb.image_eq]; exact sdiff_subset.trans ball_subset_closedBall)
          isClosed_closedBall
    exact mem_closedBall_zero_iff.1 (this hmem)
  set f : ℂ → ℂ := fun z => mob (-a) (g (w * z)) with hfdef
  have key : DifferentiableOn ℂ f (Ann r 1) ∧ BijOn f (Ann r 1) (ball 0 1 \ K) ∧
      ContinuousOn f (cAnn r) ∧
      BijOn f (sphere 0 1) (sphere 0 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz
      have hwz := hrA.mapsTo hz
      have hop : IsOpen (Ann r 1) :=
        (isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)
      refine DifferentiableAt.differentiableWithinAt ?_
      exact (mob_differentiableAt ha' (mem_ball_zero_iff.1 (hgb.mapsTo hwz).1).le).comp z
        ((hgd.differentiableAt (hop.mem_nhds hwz)).comp z (differentiableAt_id.const_mul w))
    · exact hback.comp (hgb.comp hrA)
    · refine ContinuousOn.comp (g := mob (-a)) (t := closedBall 0 1) (fun y hy => ?_)
        (hgc.comp (continuousOn_const.mul continuousOn_id) hrC) fun z hz =>
          mem_closedBall_zero_iff.2 (hg1 _ (hrC hz))
      exact (mob_differentiableAt ha' (mem_closedBall_zero_iff.1
          hy)).continuousAt.continuousWithinAt
    · exact (mob_bijOn_sphere ha').comp (hgs.comp hrS)
  refine ⟨L, hf.pos, f, key.1, key.2.1, key.2.2.1, key.2.2.2, ?_, ?_⟩
  · show mob (-a) (g (w * 1)) = 1
    rw [mul_one, hgw, mob_neg_mob ha (by simp)]
  · exact inner_mapsTo hK hsub hpos hr1 key.2.2.1 key.1 key.2.1 key.2.2.2

end IGBlueprint.Lib.N78_RingMap
