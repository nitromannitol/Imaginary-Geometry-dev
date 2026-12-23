import IGBlueprint.Lib.RingGrowthAll
import IGBlueprint.Lib.N30_1FinKoebeBoundaryFull

/-! The ring map of a hull, up to the closed ring.

The hull is the fill in the disc of `closedBall 0 q` together with a path. A ring map of `disc \ K` extends continuously
to the closed ring, takes the unit circle onto itself one to one, and can be turned so that `1` is fixed. -/

open Complex Set Metric Filter
open scoped Real Topology

namespace IGBlueprint.Lib.GrownRing
open IGBlueprint.Lib.RingGrowth
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

/-- the closed ring -/
def cAnn (r : ℝ) : Set ℂ := {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

theorem subset_closure_ann {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : cAnn a ⊆ closure (Ann a 1) := by
  intro z hz
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le ha0 hz.1
  set u : ℂ := z / (‖z‖ : ℂ) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_real, Real.norm_of_nonneg hz0.le, div_self hz0.ne']
  have hzu : (‖z‖ : ℂ) * u = z := by
    rw [hu, mul_div_cancel₀]
    exact_mod_cast hz0.ne'
  have hr : ‖z‖ ∈ closure (Ioo a 1) := by
    rw [closure_Ioo ha1.ne]; exact hz
  have hmaps : MapsTo (fun r : ℝ => (r : ℂ) * u) (Ioo a 1) (Ann a 1) := by
    intro r hr
    have : ‖(r : ℂ) * u‖ = r := by
      rw [norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (ha0.trans hr.1))]
    exact ⟨this.symm ▸ hr.1, this.symm ▸ hr.2⟩
  have := map_mem_closure (by fun_prop : Continuous fun r : ℝ => (r : ℂ) * u) hr hmaps
  simpa only [hzu] using this

/-- the exterior of the disc in the sphere -/
def ext : Set Sph := (pt '' ball (0 : ℂ) 1)ᶜ

theorem isOpen_pt {U : Set ℂ} (hU : IsOpen U) : IsOpen (pt '' U) := OnePoint.isOpenMap_coe _ hU

theorem isCompact_pt {K : Set ℂ} (hK : IsCompact K) : IsCompact (pt '' K) := hK.image OnePoint.continuous_coe

theorem pt_mem {S : Set ℂ} {z : ℂ} : pt z ∈ pt '' S ↔ z ∈ S :=
  ⟨fun ⟨_, hw, h⟩ => OnePoint.coe_injective h ▸ hw, fun h => mem_image_of_mem pt h⟩

theorem pole_notMem (S : Set ℂ) : pole ∉ pt '' S := fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h

theorem isPreconnected_ext : IsPreconnected ext := by
  set E : Set ℂ := {z | 1 ≤ ‖z‖} with hE
  have hEc : IsPreconnected E := by
    have h : E = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * I)) '' (Ici 1 ×ˢ univ) := by
      apply Subset.antisymm
      · intro z hz
        refine ⟨(‖z‖, z.arg), ⟨hz, mem_univ _⟩, ?_⟩
        exact Complex.norm_mul_exp_arg_mul_I z
      · rintro _ ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
        have hr1 : (1 : ℝ) ≤ r := hr
        show 1 ≤ ‖(r : ℂ) * Complex.exp (θ * I)‖
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact hr1
    rw [h]
    exact (isPreconnected_Ici.prod isPreconnected_univ).image _ (by fun_prop : Continuous _).continuousOn
  have heq : ext = insert pole (pt '' E) := by
    ext p
    induction p using OnePoint.rec with
    | infty => exact ⟨fun _ => Or.inl rfl, fun _ => pole_notMem _⟩
    | coe z =>
      change pt z ∈ (pt '' ball (0 : ℂ) 1)ᶜ ↔ pt z ∈ insert pole (pt '' E)
      rw [mem_compl_iff, pt_mem, mem_insert_iff, pt_mem, mem_ball_zero_iff, not_lt]
      exact ⟨fun h => Or.inr h, fun h => h.resolve_left (OnePoint.coe_ne_infty z)⟩
  rw [heq]
  refine (hEc.image pt OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert _ _) ?_
  refine insert_subset ?_ subset_closure
  refine mem_closure_of_tendsto (b := atTop) (f := fun n : ℕ => pt ((n : ℂ) + 1)) ?_ (Eventually.of_forall fun n => ?_)
  · have : Tendsto (fun n : ℕ => (n : ℂ) + 1) atTop (cocompact ℂ) := by
      rw [← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have : (fun n : ℕ => ‖(n : ℂ) + 1‖) = fun n : ℕ => (n : ℝ) + 1 := by
        funext n
        have : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_natCast]
        push_cast; ring
      rw [this]
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (OnePoint.tendsto_coe_infty.mono_left (by rw [coclosedCompact_eq_cocompact])).comp this
  · refine mem_image_of_mem pt ?_
    show 1 ≤ ‖(n : ℂ) + 1‖
    have : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_natCast]
    exact_mod_cast Nat.le_add_left 1 n

theorem extended_id : Extended id disc disc := by
  have h : IsRegion disc := IGBlueprint.Lib.SphereRiemann.isRegion_disc
  refine ⟨⟨h, h, bijOn_id _, continuousOn_id, ?_⟩, continuousOn_id⟩
  rintro z ⟨x, hx, hxz⟩ -
  obtain rfl : x = z := OnePoint.coe_injective hxz
  exact differentiableAt_id

/-- Boundary values and the normalisation at `1`, from the chart of the outer complementary domain. -/
theorem exists_closed_of_chart (K : Set ℂ) (s : ℝ) (f : ℂ → ℂ) (hK : Hull K) (hf : RingMap K s f)
    (G : SphereMap) (hG : Extended G disc (pt '' K)ᶜ) :
    ∃ g : ℂ → ℂ, ContinuousOn g (cAnn (Real.exp (-s))) ∧ DifferentiableOn ℂ g (Ann (Real.exp (-s)) 1) ∧
      BijOn g (Ann (Real.exp (-s)) 1) (ball 0 1 \ K) ∧ BijOn g (sphere 0 1) (sphere 0 1) ∧ g 1 = 1 := by
  set a : ℝ := Real.exp (-s) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := by rw [ha, Real.exp_lt_one_iff]; linarith [hf.pos]
  set O : Set ℂ := Ann a 1 with hOd
  set A : Set ℂ := ball 0 1 \ K with hAd
  have hOo : IsOpen O :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAo : IsOpen A := isOpen_ball.sdiff hK.compact.isClosed
  have hcirc : circularDomain O := by
    refine ⟨1, fun _ => 0, fun _ => a, fun _ => ⟨ha0, closedBall_subset_ball ha1⟩,
      fun i j hij => absurd (Subsingleton.elim i j) hij, ?_⟩
    ext z
    have hD : D = ball (0 : ℂ) 1 := rfl
    rw [hOd, hD, Set.mem_sdiff, mem_ball_zero_iff, mem_iUnion]
    simp only [mem_closedBall_zero_iff, exists_const, not_le]
    exact and_comm
  have hAk : IsCompact (closure A) := (isBounded_ball.subset sdiff_subset).isCompact_closure
  -- the two complementary components
  have hcompl : (pt '' A)ᶜ = ext ∪ pt '' K := by
    ext p
    induction p using OnePoint.rec with
    | infty => exact ⟨fun _ => Or.inl (pole_notMem _), fun _ => pole_notMem _⟩
    | coe z =>
      change pt z ∈ (pt '' A)ᶜ ↔ pt z ∈ (pt '' ball (0 : ℂ) 1)ᶜ ∨ pt z ∈ pt '' K
      rw [mem_compl_iff, mem_compl_iff, pt_mem, pt_mem, pt_mem, hAd, Set.mem_sdiff, not_and, not_not]
      constructor
      · intro h
        by_cases hz : z ∈ ball (0 : ℂ) 1
        · exact Or.inr (h hz)
        · exact Or.inl hz
      · rintro (h | h) hz
        · exact absurd hz h
        · exact h
  have hecl : IsClosed ext := (isOpen_pt isOpen_ball).isClosed_compl
  have hKcl : IsClosed (pt '' K) := (isCompact_pt hK.compact).isClosed
  have hdis : Disjoint ext (pt '' K) := by
    rw [ext, disjoint_compl_left_iff_subset]
    exact image_mono hK.sub
  have hcomp : ∀ C ∈ componentsOf (pt '' A)ᶜ, C = ext ∨ C = pt '' K := by
    rintro C ⟨z, hz, rfl⟩
    have hsub : connectedComponentIn (pt '' A)ᶜ z ⊆ ext ∪ pt '' K := hcompl ▸ connectedComponentIn_subset _ _
    have key : ∀ U V : Set Sph, IsClosed U → IsClosed V → Disjoint U V → IsPreconnected U → z ∈ U →
        (pt '' A)ᶜ = U ∪ V → connectedComponentIn (pt '' A)ᶜ z = U := by
      intro U V hU hV hUV hUc hzU he
      apply Subset.antisymm
      · refine isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn U V hU hV
          (he ▸ connectedComponentIn_subset _ _) ?_ |>.resolve_right fun h => ?_
        · rw [hUV.inter_eq, inter_empty]
        · exact disjoint_left.mp hUV hzU (h (mem_connectedComponentIn hz))
      · exact hUc.subset_connectedComponentIn hzU (he ▸ subset_union_left)
    rcases hcompl ▸ hz with h | h
    · exact Or.inl (key ext (pt '' K) hecl hKcl hdis isPreconnected_ext h hcompl)
    · exact Or.inr (key (pt '' K) ext hKcl hecl hdis.symm
        (hK.conn.isPreconnected.image pt OnePoint.continuous_coe.continuousOn) h (hcompl.trans (union_comm _ _)))
  have hcharts : ∀ C ∈ componentsOf (pt '' A)ᶜ, ∃ G : SphereMap, Extended G disc Cᶜ := by
    intro C hC
    rcases hcomp C hC with rfl | rfl
    · refine ⟨id, ?_⟩
      rw [ext, compl_compl]
      exact extended_id
    · exact ⟨G, hG⟩
  -- limits of `f` on the closed ring
  have hbij : BijOn f O A := hf.bij
  have hfd : DifferentiableOn ℂ f O := hf.diff
  set g : ℂ → ℂ := extendFrom O f with hg
  have hlim : ∀ x ∈ closure O, ∃ w, Tendsto f (𝓝[O] x) (𝓝 w) := by
    intro x hx
    obtain ⟨w, hw⟩ := IGBlueprint.Lib.N30_1FinKoebe.bdry_limits IGBlueprint.Lib.N30_1FinKoebe.goalReflect
      hcirc hAo hfd hbij hcharts hx
    have : NeBot (𝓝[O] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hwA : w ∈ closure (pt '' A) :=
      mem_closure_of_tendsto hw (eventually_nhdsWithin_of_forall fun y hy => mem_image_of_mem pt (hbij.mapsTo hy))
    have hwB : w ∈ pt '' closure A :=
      closure_minimal (image_mono subset_closure) (isCompact_pt hAk).isClosed hwA
    obtain ⟨v, -, rfl⟩ := hwB
    exact ⟨v, (OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff).mpr hw⟩
  have hgc : ContinuousOn g (closure O) := continuousOn_extendFrom subset_rfl hlim
  have hgf : EqOn g f O := fun x hx =>
    extendFrom_eq (subset_closure hx) (hfd.continuousOn x hx)
  have hsubc : cAnn a ⊆ closure O := subset_closure_ann ha0 ha1
  have hcl : closure O ⊆ cAnn a :=
    closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hgc' : ContinuousOn g (cAnn a) := hgc.mono hsubc
  have hgO : BijOn g O A := hbij.congr hgf.symm
  have hgd : DifferentiableOn ℂ g O := hfd.congr hgf
  -- the unit circle
  have hsc : sphere (0 : ℂ) 1 ⊆ cAnn a := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨hz.symm ▸ ha1.le, hz.le⟩
  have hNe : ∀ x ∈ cAnn a, NeBot (𝓝[O] x) := fun x hx => mem_closure_iff_nhdsWithin_neBot.mp (hsubc hx)
  have htend : ∀ x ∈ cAnn a, Tendsto g (𝓝[O] x) (𝓝 (g x)) := fun x hx =>
    (hgc x (hsubc hx)).mono subset_closure
  have hnorm_le : ∀ x ∈ cAnn a, ‖g x‖ ≤ 1 := by
    intro x hx
    have := hNe x hx
    refine le_of_tendsto (htend x hx).norm (eventually_nhdsWithin_of_forall fun y hy => ?_)
    exact (mem_ball_zero_iff.mp (hgO.mapsTo hy).1).le
  have hcirc1 : MapsTo g (sphere 0 1) (sphere 0 1) := by
    intro x hx
    have hxc := hsc hx
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm (hnorm_le x hxc) (le_of_forall_sub_le fun ε hε => ?_)
    obtain ⟨ρ, hρ, h⟩ := hf.out ε hε
    have := hNe x hxc
    refine ge_of_tendsto (htend x hxc).norm ?_
    have h1 : ∀ᶠ y in 𝓝[O] x, ρ < ‖y‖ :=
      nhdsWithin_le_nhds (continuous_norm.continuousAt.eventually (lt_mem_nhds (show ρ < ‖x‖ by rw [hx1]; exact hρ)))
    filter_upwards [h1, self_mem_nhdsWithin] with y hy hyO
    rw [hgf hyO]
    exact (h y hyO hy).le
  have hsurj : SurjOn g (sphere 0 1) (sphere 0 1) := by
    intro p hp
    have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp hp
    have hcomp' : IsCompact (cAnn a) := by
      refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) ?_
      exact fun z hz => mem_closedBall_zero_iff.mpr hz.2
    have himg : IsClosed (g '' cAnn a) := (hcomp'.image_of_continuousOn hgc').isClosed
    have hpA : p ∈ closure A := by
      obtain ⟨M, hM0, hM1, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ M < 1 ∧ K ⊆ closedBall 0 M := exists_radius hK.compact hK.sub
      have hpS : cAnn M ⊆ closure (Ann M 1) := by
        rcases hM0.eq_or_lt with h | h
        · subst h
          have h2 : cAnn (1 / 2) ⊆ closure (Ann (1 / 2) 1) := subset_closure_ann (by norm_num) (by norm_num)
          intro z hz
          rcases le_or_gt (1 / 2) ‖z‖ with hz' | hz'
          · exact closure_mono (show Ann (1 / 2 : ℝ) 1 ⊆ Ann 0 1 from
              fun w hw => ⟨lt_trans (by norm_num) hw.1, hw.2⟩) (h2 ⟨hz', hz.2⟩)
          · rcases eq_or_ne z 0 with rfl | hz0
            · refine Metric.mem_closure_iff.mpr fun ε hε => ?_
              set t : ℝ := min (ε / 2) (1 / 2) with ht
              have ht0 : 0 < t := lt_min (by positivity) (by norm_num)
              have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
              refine ⟨(t : ℂ), ⟨htn.symm ▸ ht0, htn.symm ▸ lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩, ?_⟩
              rw [dist_zero_left, htn]
              exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
            · exact subset_closure ⟨norm_pos_iff.mpr hz0, lt_trans hz' (by norm_num)⟩
        · exact subset_closure_ann h hM1
      refine closure_mono (fun z (hz : z ∈ Ann M 1) => ?_) (hpS ⟨by rw [hp1]; exact hM1.le, hp1.le⟩)
      refine ⟨mem_ball_zero_iff.mpr hz.2, fun hzK => ?_⟩
      exact absurd (mem_closedBall_zero_iff.mp (hM hzK)) (not_le.mpr hz.1)
    have : p ∈ g '' cAnn a := by
      refine himg.closure_subset_iff.mpr ?_ hpA
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hgO.surjOn hy
      exact ⟨x, ⟨hx.1.le, hx.2.le⟩, rfl⟩
    obtain ⟨x, hx, hxp⟩ := this
    refine ⟨x, ?_, hxp⟩
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm hx.2 (le_of_not_gt fun hlt => ?_)
    rcases eq_or_lt_of_le hx.1 with hin | hin
    · -- the inner circle does not reach the unit circle
      obtain ⟨r, hr, h⟩ := hf.back ((a + 1) / 2) (by linarith)
      have := hNe x hx
      have h1 : ∀ᶠ y in 𝓝[O] x, ‖y‖ < (a + 1) / 2 :=
        nhdsWithin_le_nhds (continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖x‖ < (a + 1) / 2 by rw [← hin]; linarith)))
      have h2 : ∀ᶠ y in 𝓝[O] x, r < ‖g y‖ :=
        (htend x hx).norm.eventually (lt_mem_nhds (by rw [hxp, hp1]; exact hr))
      obtain ⟨y, hy1, hy2, hyO⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
      rw [hgf hyO] at hy2
      exact absurd (h y hyO hy2) (not_lt.mpr hy1.le)
    · have := (hgO.mapsTo (show x ∈ O from ⟨hin, hlt⟩)).1
      rw [hxp, mem_ball_zero_iff, hp1] at this
      exact lt_irrefl _ this
  -- one to one on the circle, by reflection
  have hinj : InjOn g (sphere 0 1) := by
    intro x hx y hy hxy
    set u : ℂ → ℂ := fun z => g z⁻¹ with hu
    have hqa : 1 < a⁻¹ := (one_lt_inv₀ ha0).mpr ha1
    have hmapsinv : MapsTo (fun z : ℂ => z⁻¹) (Ann 1 a⁻¹) O := by
      intro z hz
      have hz0 : 0 < ‖z‖ := lt_trans one_pos hz.1
      refine ⟨?_, ?_⟩
      · rw [norm_inv, lt_inv_comm₀ ha0 hz0]; exact hz.2
      · rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz.1
    have hud : DifferentiableOn ℂ u (Ann 1 a⁻¹) := by
      refine hgd.comp (differentiableOn_inv.mono fun z hz => ?_) hmapsinv
      exact norm_pos_iff.mp (lt_trans one_pos hz.1)
    have hui : InjOn u (Ann 1 a⁻¹) := fun z hz w hw h =>
      inv_injective (hgO.injOn (hmapsinv hz) (hmapsinv hw) h)
    -- move away from the inner circle so that `u` does not vanish
    obtain ⟨M, hM0, hM1, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ M < 1 ∧ K ⊆ closedBall 0 M := exists_radius hK.compact hK.sub
    set c : ℝ := (max M (1 / 2) + 1) / 2 with hc
    have hc1 : c < 1 := by
      have : max M (1 / 2) < 1 := max_lt hM1 (by norm_num)
      rw [hc]; linarith
    have hcM : M < c := by
      have := le_max_left M (1 / 2 : ℝ)
      have : max M (1 / 2) < 1 := max_lt hM1 (by norm_num)
      rw [hc]; linarith
    have hc0 : 0 < c := lt_of_le_of_lt hM0 hcM
    obtain ⟨r, hr, hback⟩ := hf.back c hc1
    set r' : ℝ := max r c with hr'
    have hr'1 : r' < 1 := max_lt hr hc1
    have hr'0 : 0 < r' := lt_of_lt_of_le hc0 (le_max_right _ _)
    obtain ⟨ρ, hρ, hout⟩ := hf.out (1 - r') (by linarith)
    set ρ' : ℝ := max ρ (max a (1 / 2)) with hρ'
    have hρ'1 : ρ' < 1 := max_lt hρ (max_lt ha1 (by norm_num))
    have hρ'a : a ≤ ρ' := le_trans (le_max_left _ _) (le_max_right _ _)
    have hρ'0 : 0 < ρ' := lt_of_lt_of_le ha0 hρ'a
    set q : ℝ := ρ'⁻¹ with hq
    have hq1 : 1 < q := (one_lt_inv₀ hρ'0).mpr hρ'1
    have hqa' : q ≤ a⁻¹ := inv_anti₀ ha0 hρ'a
    have hsubq : Ann 1 q ⊆ Ann 1 a⁻¹ := fun z hz => ⟨hz.1, hz.2.trans_le hqa'⟩
    have hbig : ∀ z ∈ Ann 1 q, r' < ‖u z - 0‖ := by
      intro z hz
      have hz0 : 0 < ‖z‖ := lt_trans one_pos hz.1
      have hzO := hmapsinv (hsubq hz)
      have hρz : ρ < ‖z⁻¹‖ := by
        refine lt_of_le_of_lt (le_max_left ρ (max a (1 / 2))) ?_
        rw [← hρ', norm_inv, lt_inv_comm₀ hρ'0 hz0]
        exact hz.2
      have h := hout _ hzO hρz
      rw [sub_zero]
      show r' < ‖g z⁻¹‖
      rw [hgf hzO]
      linarith
    have hnear : ∀ ε > 0, ∃ t > 1, ∀ z ∈ Ann 1 t, ‖u z - 0‖ < 1 + ε := by
      intro ε hε
      refine ⟨q, hq1, fun z hz => ?_⟩
      have := (mem_ball_zero_iff.mp (hgO.mapsTo (hmapsinv (hsubq hz))).1)
      rw [sub_zero]
      show ‖g z⁻¹‖ < 1 + ε
      linarith
    have hu_one : ∀ ε > 0, ∃ t > 1, ∀ z ∈ Ann 1 t, (1 : ℝ) - ε < ‖u z‖ := by
      intro ε hε
      obtain ⟨σ, hσ, hs⟩ := hf.out ε hε
      set σ' : ℝ := max σ (max a (1 / 2)) with hσ'
      have hσ'1 : σ' < 1 := max_lt hσ (max_lt ha1 (by norm_num))
      have hσ'a : a ≤ σ' := le_trans (le_max_left _ _) (le_max_right _ _)
      have hσ'0 : 0 < σ' := lt_of_lt_of_le ha0 hσ'a
      refine ⟨σ'⁻¹, (one_lt_inv₀ hσ'0).mpr hσ'1, fun z hz => ?_⟩
      have hz0 : 0 < ‖z‖ := lt_trans one_pos hz.1
      have hzO := hmapsinv (show z ∈ Ann 1 a⁻¹ from ⟨hz.1, hz.2.trans_le (inv_anti₀ ha0 hσ'a)⟩)
      have hσz : σ < ‖z⁻¹‖ := by
        refine lt_of_le_of_lt (le_max_left σ (max a (1 / 2))) ?_
        rw [← hσ', norm_inv, lt_inv_comm₀ hσ'0 hz0]
        exact hz.2
      show 1 - ε < ‖g z⁻¹‖
      rw [hgf hzO]
      exact hs _ hzO hσz
    -- reflect `1 / u`, which maps the outer side of the circle outside the closed unit disc
    set u' : ℂ → ℂ := fun z => (u z)⁻¹ with hu'
    have hune : ∀ z ∈ Ann 1 q, u z ≠ 0 := by
      intro z hz h0
      have := hbig z hz
      rw [h0, sub_zero, norm_zero] at this
      exact absurd this (not_lt.mpr hr'0.le)
    have hu'd : DifferentiableOn ℂ u' (Ann 1 q) := (hud.mono hsubq).inv hune
    have hu'i : InjOn u' (Ann 1 q) := fun z hz w hw h => hui (hsubq hz) (hsubq hw) (inv_injective h)
    have hu'big : ∀ z ∈ Ann 1 q, (1 : ℝ) < ‖u' z - 0‖ := by
      intro z hz
      have h1 : ‖u z‖ < 1 := mem_ball_zero_iff.mp (hgO.mapsTo (hmapsinv (hsubq hz))).1
      rw [sub_zero, hu', norm_inv, one_lt_inv₀ (norm_pos_iff.mpr (hune z hz))]
      exact h1
    have hu'near : ∀ ε > 0, ∃ t > 1, ∀ z ∈ Ann 1 t, ‖u' z - 0‖ < 1 + ε := by
      intro ε hε
      have h1ε : (1 : ℝ) / (1 + ε) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      obtain ⟨t, ht1, ht⟩ := hu_one (1 - 1 / (1 + ε)) (by linarith)
      refine ⟨min t q, lt_min ht1 hq1, fun z hz => ?_⟩
      have h := ht z ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩
      have h' : 1 / (1 + ε) < ‖u z‖ := by linarith
      have hpos : (0 : ℝ) < 1 / (1 + ε) := by positivity
      rw [sub_zero, hu', norm_inv]
      have := inv_strictAnti₀ hpos h'
      rwa [one_div, inv_inv] at this
    obtain ⟨v, hvd, hvi, hveq, -⟩ := IGBlueprint.Lib.N30_1FinKoebe.goalReflect q u' 0 1 hq1 one_pos hu'd hu'i
      hu'big hu'near
    have hW : ∀ z ∈ sphere (0 : ℂ) 1, v z⁻¹ = (g z)⁻¹ := by
      intro z hz
      have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
      have hzi : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz1, inv_one]
      have hzv : z⁻¹ ∈ Ann q⁻¹ q := ⟨hzi.symm ▸ inv_lt_one_of_one_lt₀ hq1, hzi.symm ▸ hq1⟩
      have hopen : IsOpen (Ann q⁻¹ q) :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have hzcl : z⁻¹ ∈ closure (Ann 1 q) := by
          have h1 : z⁻¹ ∈ closure (Ioo (1 : ℝ) q |> fun J => (fun t : ℝ => (t : ℂ) * z⁻¹) '' J) := by
            have h2 : (1 : ℝ) ∈ closure (Ioo (1 : ℝ) q) := by
              rw [closure_Ioo hq1.ne]; exact left_mem_Icc.mpr hq1.le
            have h3 := map_mem_closure (by fun_prop : Continuous fun t : ℝ => (t : ℂ) * z⁻¹) h2
              (mapsTo_image _ (Ioo (1 : ℝ) q))
            simpa using h3
          refine closure_mono ?_ h1
          rintro _ ⟨t, ht, rfl⟩
          have : ‖(t : ℂ) * z⁻¹‖ = t := by
            rw [norm_mul, hzi, mul_one, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (one_pos.trans ht.1))]
          exact ⟨this.symm ▸ ht.1, this.symm ▸ ht.2⟩
      have : NeBot (𝓝[Ann 1 q] z⁻¹) := mem_closure_iff_nhdsWithin_neBot.mp hzcl
      have h1 : Tendsto v (𝓝[Ann 1 q] z⁻¹) (𝓝 (v z⁻¹)) :=
        ((hvd.continuousOn.continuousAt (hopen.mem_nhds hzv))).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto u' (𝓝[Ann 1 q] z⁻¹) (𝓝 (g z)⁻¹) := by
        have hgz : g z ≠ 0 := by
          have := mem_sphere_zero_iff_norm.mp (hcirc1 hz)
          exact norm_pos_iff.mp (by rw [this]; exact one_pos)
        refine Tendsto.inv₀ ?_ hgz
        have hinvt : Tendsto (fun w : ℂ => w⁻¹) (𝓝[Ann 1 q] z⁻¹) (𝓝[cAnn a] z) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hz0 : z⁻¹ ≠ 0 := norm_pos_iff.mp (by rw [hzi]; exact one_pos)
            have := (continuousAt_inv₀ hz0).tendsto
            rw [inv_inv] at this
            exact this.mono_left nhdsWithin_le_nhds
          · refine eventually_nhdsWithin_of_forall fun w hw => ?_
            have := hmapsinv (hsubq hw)
            exact ⟨this.1.le, this.2.le⟩
        exact (hgc' z (hsc hz)).tendsto.comp hinvt
      exact tendsto_nhds_unique (h1.congr' (eventually_nhdsWithin_of_forall fun w hw => hveq hw)) h2
    have hmem : ∀ z ∈ sphere (0 : ℂ) 1, z⁻¹ ∈ Ann q⁻¹ q := by
      intro z hz
      have hzi : ‖z⁻¹‖ = 1 := by rw [norm_inv, mem_sphere_zero_iff_norm.mp hz, inv_one]
      exact ⟨hzi.symm ▸ inv_lt_one_of_one_lt₀ hq1, hzi.symm ▸ hq1⟩
    have h : v x⁻¹ = v y⁻¹ := by rw [hW x hx, hW y hy, hxy]
    exact inv_injective (hvi (hmem x hx) (hmem y hy) h)
  -- turn so that `1` is fixed
  obtain ⟨e, he, he1⟩ := hsurj (show (1 : ℂ) ∈ sphere (0 : ℂ) 1 by simp)
  have he' : ‖e‖ = 1 := mem_sphere_zero_iff_norm.mp he
  have he0 : e ≠ 0 := norm_pos_iff.mp (by rw [he']; exact one_pos)
  have hrot : ∀ z : ℂ, ‖e * z‖ = ‖z‖ := fun z => by rw [norm_mul, he', one_mul]
  have hrotO : BijOn (fun z => e * z) O O := by
    refine ⟨fun z hz => ⟨(hrot z).symm ▸ hz.1, (hrot z).symm ▸ hz.2⟩, (mul_right_injective₀ he0).injOn, fun w hw => ?_⟩
    have h : ‖e⁻¹ * w‖ = ‖w‖ := by rw [norm_mul, norm_inv, he', inv_one, one_mul]
    exact ⟨e⁻¹ * w, ⟨h.symm ▸ hw.1, h.symm ▸ hw.2⟩, by simp [he0]⟩
  have hrotS : BijOn (fun z => e * z) (sphere 0 1) (sphere 0 1) := by
    refine ⟨fun z hz => ?_, (mul_right_injective₀ he0).injOn, fun w hw => ?_⟩
    · rw [mem_sphere_zero_iff_norm] at hz ⊢
      rw [hrot, hz]
    · refine ⟨e⁻¹ * w, ?_, by simp [he0]⟩
      rw [mem_sphere_zero_iff_norm] at hw ⊢
      rw [norm_mul, norm_inv, he', inv_one, one_mul, hw]
  refine ⟨fun z => g (e * z), ?_, ?_, ?_, ?_, ?_⟩
  · refine hgc'.comp (by fun_prop) fun z hz => ?_
    exact ⟨(hrot z).symm ▸ hz.1, (hrot z).symm ▸ hz.2⟩
  · exact hgd.comp (differentiable_id.const_mul e).differentiableOn hrotO.mapsTo
  · exact hgO.comp hrotO
  · exact (show BijOn g (sphere 0 1) (sphere 0 1) from ⟨hcirc1, hinj, hsurj⟩).comp hrotS
  · show g (e * 1) = 1
    rw [mul_one, he1]

/-- The piece: the hull is the fill of the small disc and a path. -/
theorem exists_closed (q T s : ℝ) (γ : ℝ → ℂ) (f : ℂ → ℂ) (hq0 : 0 < q) (hq1 : q < 1) (hT : 0 ≤ T)
    (hγc : ContinuousOn γ (Icc 0 T)) (hγm : MapsTo γ (Icc 0 T) (ball 0 1)) (hγ0 : γ 0 ∈ closedBall (0 : ℂ) q)
    (hK : Hull (fill (ball 0 1) (closedBall 0 q ∪ γ '' Icc 0 T)))
    (hf : RingMap (fill (ball 0 1) (closedBall 0 q ∪ γ '' Icc 0 T)) s f) :
    ∃ g : ℂ → ℂ, ContinuousOn g (cAnn (Real.exp (-s))) ∧ DifferentiableOn ℂ g (Ann (Real.exp (-s)) 1) ∧
      BijOn g (Ann (Real.exp (-s)) 1) (ball 0 1 \ fill (ball 0 1) (closedBall 0 q ∪ γ '' Icc 0 T)) ∧
      BijOn g (sphere 0 1) (sphere 0 1) ∧ g 1 = 1 := by
  set P : Set ℂ := closedBall 0 q ∪ γ '' Icc 0 T with hP
  set K : Set ℂ := fill (ball 0 1) P with hKd
  have hPb : P ⊆ ball 0 1 :=
    union_subset (closedBall_subset_ball hq1) (image_subset_iff.mpr hγm)
  have hPc : IsCompact P := (isCompact_closedBall _ _).union (isCompact_Icc.image_of_continuousOn hγc)
  have hPK : P ⊆ K := fun x hx => ⟨hPb hx, fun h => h.1.2 hx⟩
  -- `pt '' P` is a locally connected continuum
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) q) := (convex_closedBall _ _).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (Icc (0 : ℝ) T) := (convex_Icc _ _).locallyPathConnectedSpace
  have : CompactSpace (closedBall (0 : ℂ) q) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  set F : closedBall (0 : ℂ) q ⊕ Icc (0 : ℝ) T → Sph := Sum.elim (fun z => pt z.1) (fun t => pt (γ t.1)) with hF
  have hFc : Continuous F := by
    refine Continuous.sumElim (OnePoint.continuous_coe.comp continuous_subtype_val)
      (OnePoint.continuous_coe.comp ?_)
    exact continuousOn_iff_continuous_domRestrict.mp hγc
  have hrange : range F = pt '' P := by
    rw [hF, Sum.elim_range, hP, image_union]
    congr 1
    · exact (range_comp pt (Subtype.val : closedBall (0 : ℂ) q → ℂ)).trans (by rw [Subtype.range_coe])
    · refine (range_comp pt fun t : Icc (0 : ℝ) T => γ t.1).trans ?_
      congr 1
      exact (range_comp γ (Subtype.val : Icc (0 : ℝ) T → ℝ)).trans (by rw [Subtype.range_coe])
  have hLC : LocallyConnectedSpace (pt '' P) := by
    rw [← hrange]
    exact (Topology.IsQuotientMap.of_surjective_continuous rangeFactorization_surjective
      (hFc.subtype_mk _ : Continuous (rangeFactorization F))).isCoinducing.locallyConnectedSpace
  have hPconn : IsConnected (pt '' P) := by
    refine IsConnected.image ?_ pt OnePoint.continuous_coe.continuousOn
    refine IsConnected.union ⟨γ 0, hγ0, mem_image_of_mem γ (left_mem_Icc.mpr hT)⟩
      ((convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self hq0.le⟩)
      ((isConnected_Icc hT).image γ hγc)
  have hPnt : (pt '' P).Nontrivial := by
    refine ⟨pt 0, mem_image_of_mem pt (Or.inl (mem_closedBall_self hq0.le)),
      pt (q : ℂ), mem_image_of_mem pt (Or.inl ?_), fun h => ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    · exact hq0.ne' (by exact_mod_cast (OnePoint.coe_injective h).symm)
  -- its complementary component at infinity is the complement of the hull
  have hcompl : (pt '' K)ᶜ = ext ∪ pt '' (ball 0 1 \ K) := by
    ext p
    induction p using OnePoint.rec with
    | infty => exact ⟨fun _ => Or.inl (pole_notMem _), fun _ => pole_notMem _⟩
    | coe z =>
      change pt z ∈ (pt '' K)ᶜ ↔ pt z ∈ (pt '' ball (0 : ℂ) 1)ᶜ ∨ pt z ∈ pt '' (ball 0 1 \ K)
      rw [mem_compl_iff, mem_compl_iff, pt_mem, pt_mem, pt_mem, Set.mem_sdiff]
      constructor
      · intro h
        by_cases hz : z ∈ ball (0 : ℂ) 1
        · exact Or.inr ⟨hz, h⟩
        · exact Or.inl hz
      · rintro (h | h) hzK
        · exact h (hK.sub hzK)
        · exact h.2 hzK
  have hsub : (pt '' K)ᶜ ⊆ (pt '' P)ᶜ := compl_subset_compl.mpr (image_mono hPK)
  have hconn : IsPreconnected (pt '' K)ᶜ := by
    obtain ⟨M, hM0, hM1, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ M < 1 ∧ K ⊆ closedBall 0 M := exists_radius hK.compact hK.sub
    have h1c : (1 : ℂ) ∈ closure (ball 0 1 \ K) := by
      have h1 : (1 : ℂ) ∈ closure ((fun t : ℝ => (t : ℂ)) '' Ioo M 1) := by
        have h2 : (1 : ℝ) ∈ closure (Ioo M 1) := by
          rw [closure_Ioo hM1.ne]; exact right_mem_Icc.mpr hM1.le
        have h3 := map_mem_closure Complex.continuous_ofReal h2 (mapsTo_image _ (Ioo M 1))
        simpa using h3
      refine closure_mono ?_ h1
      rintro _ ⟨t, ht, rfl⟩
      have ht0 : 0 ≤ t := hM0.trans ht.1.le
      have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0]
      refine ⟨mem_ball_zero_iff.mpr (htn.symm ▸ ht.2), fun htK => ?_⟩
      exact absurd (mem_closedBall_zero_iff.mp (hM htK)) (not_le.mpr (htn.symm ▸ ht.1))
    have h1e : pt 1 ∈ ext := by
      show pt 1 ∉ pt '' ball (0 : ℂ) 1
      rw [pt_mem, mem_ball_zero_iff, norm_one]
      exact lt_irrefl _
    have h2 : IsPreconnected (insert (pt 1) (pt '' (ball 0 1 \ K))) := by
      refine (hK.compl.isPreconnected.image pt OnePoint.continuous_coe.continuousOn).subset_closure
        (subset_insert _ _) (insert_subset ?_ subset_closure)
      exact map_mem_closure OnePoint.continuous_coe h1c (mapsTo_image _ _)
    have h3 := isPreconnected_ext.union (pt 1) h1e (mem_insert _ _) h2
    rwa [union_insert, insert_eq_of_mem (mem_union_left _ h1e), ← hcompl] at h3
  have hpole : pole ∈ (pt '' K)ᶜ := pole_notMem _
  have hcomp : IsComp (pt '' P)ᶜ (pt '' K)ᶜ := by
    refine ⟨pole, hsub hpole, Subset.antisymm (hconn.subset_connectedComponentIn hpole hsub) ?_⟩
    intro w hw hwK
    obtain ⟨x, hx, rfl⟩ := hwK
    have hxP : x ∉ P := fun h => connectedComponentIn_subset _ _ hw (mem_image_of_mem pt h)
    have hxo : x ∉ outer (ball 0 1) P := hx.2
    have hxD : x ∈ ball (0 : ℂ) 1 \ P := ⟨hx.1, hxP⟩
    obtain ⟨C, hCc, hCb, hVC⟩ : ∃ C : Set ℂ, IsCompact C ∧ C ⊆ ball 0 1 ∧
        connectedComponentIn (ball 0 1 \ P) x ⊆ C := by
      by_contra h
      exact hxo ⟨hxD, fun C hCc hCb hVC => h ⟨C, hCc, hCb, hVC⟩⟩
    set V : Set ℂ := connectedComponentIn (ball 0 1 \ P) x with hV
    have hBo : IsOpen (ball (0 : ℂ) 1 \ P) := isOpen_ball.sdiff hPc.isClosed
    have hVo : IsOpen V := hBo.connectedComponentIn
    have hVb : closure V ⊆ ball 0 1 := (closure_minimal hVC hCc.isClosed).trans hCb
    have hVcl : closure V \ P ⊆ V := by
      rintro y ⟨hy, hyP⟩
      have hyD : y ∈ ball (0 : ℂ) 1 \ P := ⟨hVb hy, hyP⟩
      obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.mp hy _ hBo.connectedComponentIn (mem_connectedComponentIn hyD)
      have e1 := connectedComponentIn_eq hz1
      have e2 := connectedComponentIn_eq (hV ▸ hz2)
      rw [hV, e2, ← e1]
      exact mem_connectedComponentIn hyD
    have hVk : IsCompact (closure V) := hCc.of_isClosed_subset isClosed_closure (closure_minimal hVC hCc.isClosed)
    have hclo : closure (pt '' V) = pt '' closure V := by
      refine Subset.antisymm (closure_minimal (image_mono subset_closure) (isCompact_pt hVk).isClosed) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact map_mem_closure OnePoint.continuous_coe hy (mapsTo_image _ _)
    have hsplit : connectedComponentIn (pt '' P)ᶜ pole ⊆ pt '' V ∪ (closure (pt '' V))ᶜ := by
      intro p hp
      by_cases hpc : p ∈ closure (pt '' V)
      · left
        rw [hclo] at hpc
        obtain ⟨y, hy, rfl⟩ := hpc
        exact mem_image_of_mem pt (hVcl ⟨hy, fun h => connectedComponentIn_subset _ _ hp (mem_image_of_mem pt h)⟩)
      · exact Or.inr hpc
    have hsub' := isPreconnected_connectedComponentIn.subset_right_of_subset_union (isOpen_pt hVo)
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hsplit
      ⟨pole, mem_connectedComponentIn (hsub hpole), by
        show pole ∉ closure (pt '' V)
        rw [hclo]; exact pole_notMem _⟩
    exact hsub' hw (subset_closure (mem_image_of_mem pt (mem_connectedComponentIn hxD)))
  obtain ⟨G, hG⟩ := IGBlueprint.Lib.SphereRiemann.exists_extended
    (show IsCompact (pt '' P) from isCompact_pt hPc) hPconn hPnt hLC hcomp
  exact exists_closed_of_chart K s f hK hf G hG

end IGBlueprint.Lib.GrownRing
