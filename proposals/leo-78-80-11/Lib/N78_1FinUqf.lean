import IGBlueprint.Lib.N78_1FinUqe
import IGBlueprint.Lib.N78_1FinUqd

/-! Join of node 78.1, taken over from `proposals/open-pieces/78.1/CutUnique.lean` of the other group, l. 4553 to 5217, text and names unchanged, over the common
words `N78_1FinWrd`. -/

section
/-! Copies of a few chart facts and of the edge lemma of a ring map. The library files that hold them reach data modules
whose names collide with those used here, so they cannot be imported. -/

set_option autoImplicit false
noncomputable section

open Set Metric Complex Filter Topology TopologicalSpace
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Ring
open scoped Topology Real

namespace IGBlueprint.E3.Cp

/-- the closed ring -/
def cAnn (r : ℝ) : Set ℂ := {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

theorem subset_closure_ann {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : cAnn a ⊆ closure (ann a) := by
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
  have hmaps : MapsTo (fun r : ℝ => (r : ℂ) * u) (Ioo a 1) (ann a) := by
    intro r hr
    have : ‖(r : ℂ) * u‖ = r := by
      rw [norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (ha0.trans hr.1))]
    exact ⟨this.symm ▸ hr.1, this.symm ▸ hr.2⟩
  have := map_mem_closure (by fun_prop : Continuous fun r : ℝ => (r : ℂ) * u) hr hmaps
  simpa only [hzu] using this

/-- The stub with its holes, seen from the pole. -/
def stubFill (S : Curve) : Set Sph := (connectedComponentIn S.traceᶜ pole)ᶜ

/-- The stub with its holes, in the outer disk coordinate. -/
def chartSet (M : OuterObservation) (S : Curve) : Set ℂ :=
  {u | u ∈ ball (0 : ℂ) 1 ∧ M.diskChart (pt u) ∈ stubFill S}

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem pt_value {x : Sph} (hx : x ≠ pole) : pt (value x) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe z => rfl

theorem isClosed_stubFill (S : Curve) : IsClosed (stubFill S) := by
  have h : IsClosed S.trace := (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run
      S)).isClosed
  exact (h.isOpen_compl.connectedComponentIn).isClosed_compl

variable {M : OuterObservation} {S : Curve}

theorem chart_extended (hM : M.good) : Extended M.diskChart disc M.region := hM.2.2.2.1

theorem pole_notMem_region (hM : M.good) : pole ∉ M.region := by
  intro h
  refine (connectedComponentIn_subset _ _ h) (Or.inl ?_)
  exact ⟨1, unitInterval.one_mem, hM.1⟩

theorem chart_mem (hM : M.good) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : M.diskChart (pt u) ∈ M.region :=
  (chart_extended hM).1.2.2.1.mapsTo (mem_image_of_mem _ hu)

theorem chart_ne (hM : M.good) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : M.diskChart (pt u) ≠ pole :=
  fun h => pole_notMem_region hM (h ▸ chart_mem hM hu)

theorem chart_inj (hM : M.good) : InjOn (fun u => M.diskChart (pt u)) (ball 0 1) :=
    fun x hx y hy h =>
  OnePoint.coe_injective ((chart_extended hM).1.2.2.1.injOn (mem_image_of_mem _ hx)
    (mem_image_of_mem _ hy) h)

theorem chart_inverse (hM : M.good) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    InverseOn M.diskChart disc (M.diskChart (pt u)) = pt u := by
  have h : ∃ x, x ∈ disc ∧ M.diskChart x = M.diskChart (pt u) := ⟨pt u, mem_image_of_mem _ hu, rfl⟩
  have := Classical.epsilon_spec h
  exact (chart_extended hM).1.2.2.1.injOn this.1 (mem_image_of_mem _ hu) this.2

theorem image_chart (hM : M.good) (hF : stubFill S ⊆ M.region) :
    (fun u => M.diskChart (pt u)) '' (ball 0 1 \ chartSet M S) = M.region \ stubFill S := by
  apply Subset.antisymm
  · rintro _ ⟨u, ⟨hu, huK⟩, rfl⟩
    exact ⟨chart_mem hM hu, fun h => huK ⟨hu, h⟩⟩
  · rintro x ⟨hx, hxF⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := (chart_extended hM).1.2.2.1.surjOn hx
    exact ⟨u, ⟨hu, fun h => hxF h.2⟩, rfl⟩

theorem closure_ring {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : closure (pt '' ann r) = pt '' cAnn r :=
    by
  have hc : IsCompact (cAnn r) := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) ?_
    exact fun z hz => mem_closedBall_zero_iff.2 hz.2
  refine Subset.antisymm (closure_minimal (image_mono fun z hz => ⟨hz.1.le, hz.2.le⟩)
    (hc.image OnePoint.continuous_coe).isClosed) ?_
  exact (image_mono (subset_closure_ann hr0 hr1)).trans
    (image_closure_subset_closure_image OnePoint.continuous_coe)

theorem edges {r : ℝ} (hr0 : 0 < r) (hr : r < 1) {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKb : K ⊆ ball 0 1) {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ann r)) (hi : InjOn k (ann r))
    (him : k '' ann r = ball 0 1 \ K) (hbase : Tendsto k (𝓝[ann r] 1) (𝓝 1)) :
    (∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, 1 - δ < ‖z‖ → 1 - ε < ‖k z‖) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, ‖z‖ < r + δ → ∃ p ∈ K, ‖k z - p‖ < ε := by
  obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hm1 : ‖m‖ < 1 := mem_ball_zero_iff.1 (hKb hm)
  set g := Function.invFunOn k (ann r) with hg
  have hgc : ContinuousOn g (ball 0 1 \ K) :=
    him ▸ (differentiableOn_invFunOn (isOpen_ann r) hk hi).continuousOn
  have hgk : ∀ z ∈ ann r, g (k z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have hcomp : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ ball 0 1 \ K → ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
      ∀ z ∈ ann r, k z ∈ Q → z ∈ mid r δ := by
    intro Q hQ hQs δ₀ hδ₀
    have hc : IsCompact (g '' Q) := hQ.image_of_continuousOn (hgc.mono hQs)
    have hsub : g '' Q ⊆ ann r := by
      rintro _ ⟨w, hw, rfl⟩
      have : w ∈ k '' ann r := him ▸ hQs hw
      exact Function.invFunOn_mem this
    obtain ⟨δ, hδ, hle, h⟩ := subset_mid hr hc hsub hδ₀
    exact ⟨δ, hδ, hle, fun z hz hzQ => h ⟨k z, hzQ, hgk z hz⟩⟩
  have hsplit : ∀ η : ℝ, ‖m‖ < η → η < 1 → ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
      (∀ z ∈ ann r, 1 - δ < ‖z‖ → η < ‖k z‖) ∧ ∀ z ∈ ann r, ‖z‖ < r + δ → ‖k z‖ < η := by
    intro η hmη hη δ₀ hδ₀
    have hη0 : 0 < η := lt_of_le_of_lt (norm_nonneg _) hmη
    have hS : IsCompact (sphere (0 : ℂ) η) := isCompact_sphere _ _
    have hSs : sphere (0 : ℂ) η ⊆ ball 0 1 \ K := by
      intro w hw
      rw [mem_sphere_zero_iff_norm] at hw
      refine ⟨mem_ball_zero_iff.2 (hw ▸ hη), fun hwK => ?_⟩
      have h1 : ‖w‖ ≤ ‖m‖ := hmax hwK
      linarith
    obtain ⟨δ, hδ, hle, hmid⟩ := hcomp _ hS hSs (min δ₀ ((1 - r) / 3))
      (lt_min hδ₀ (by linarith))
    have hδr : δ ≤ (1 - r) / 3 := hle.trans (min_le_right _ _)
    refine ⟨δ, hδ, hle.trans (min_le_left _ _), ?_⟩
    set Co : Set ℂ := {z | 1 - δ < ‖z‖ ∧ ‖z‖ < 1} with hCo
    set Ci : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < r + δ} with hCi
    have hCoA : Co ⊆ ann r := fun z hz => ⟨by linarith [hz.1], hz.2⟩
    have hCiA : Ci ⊆ ann r := fun z hz => ⟨hz.1, by linarith [hz.2]⟩
    have hsplit' : ∀ S : Set ℂ, IsPreconnected S → S ⊆ ann r → (∀ z ∈ S, z ∉ mid r δ) →
        (∀ z ∈ S, ‖k z‖ < η) ∨ ∀ z ∈ S, η < ‖k z‖ := by
      intro S hS hSA hSm
      have hc : IsPreconnected (k '' S) := hS.image k (hk.continuousOn.mono hSA)
      have hd : Disjoint {w : ℂ | ‖w‖ < η} {w : ℂ | η < ‖w‖} :=
        disjoint_left.2 fun w (h1 : ‖w‖ < η) (h2 : η < ‖w‖) => lt_irrefl _ (h1.trans h2)
      have hcov : k '' S ⊆ {w : ℂ | ‖w‖ < η} ∪ {w : ℂ | η < ‖w‖} := by
        rintro _ ⟨z, hz, rfl⟩
        rcases lt_trichotomy ‖k z‖ η with h | h | h
        · exact Or.inl h
        · exact absurd (hmid z (hSA hz) (mem_sphere_zero_iff_norm.2 h)) (hSm z hz)
        · exact Or.inr h
      rcases hc.subset_or_subset (isOpen_lt continuous_norm continuous_const)
        (isOpen_lt continuous_const continuous_norm) hd hcov with h | h
      · exact Or.inl fun z hz => h ⟨z, hz, rfl⟩
      · exact Or.inr fun z hz => h ⟨z, hz, rfl⟩
    have hout : ∀ z ∈ Co, η < ‖k z‖ := by
      rcases hsplit' Co (isPreconnected_ring (by linarith)) hCoA
        (fun z hz hzm => absurd hz.1 (not_lt.2 hzm.2)) with h | h
      · exfalso
        have := neBot_one hr
        have h1 : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), η < ‖k z‖ :=
          hbase.norm.eventually (lt_mem_nhds (by rw [norm_one]; exact hη))
        have h2 : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), 1 - δ < ‖z‖ :=
          eventually_nhdsWithin_of_eventually_nhds
            (continuous_norm.continuousAt.eventually (lt_mem_nhds (show _ < ‖(1 : ℂ)‖ by rw [norm_one]; linarith)))
        obtain ⟨z, ⟨hz1, hz2⟩, hzA⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
        exact absurd hz1 (not_lt.2 (h z ⟨hz2, hzA.2⟩).le)
      · exact h
    have hin : ∀ z ∈ Ci, ‖k z‖ < η := by
      rcases hsplit' Ci (isPreconnected_ring hr0.le) hCiA
        (fun z hz hzm => absurd hz.2 (not_lt.2 hzm.1)) with h | h
      · exact h
      exfalso
      have hc : IsCompact (k '' mid r δ) :=
        (isCompact_mid r δ hδ).image_of_continuousOn (hk.continuousOn.mono (mid_subset hδ))
      have hsub : ball (0 : ℂ) η \ K ⊆ k '' mid r δ := by
        rintro w ⟨hw, hwK⟩
        rw [mem_ball_zero_iff] at hw
        have : w ∈ k '' ann r := him ▸ ⟨mem_ball_zero_iff.2 (hw.trans hη), hwK⟩
        obtain ⟨z, hz, rfl⟩ := this
        refine ⟨z, ?_, rfl⟩
        by_contra hzm
        have h1 : ¬1 - δ < ‖z‖ := fun h1 => absurd (hout z ⟨h1, hz.2⟩) (not_lt.2 hw.le)
        have h2 : ¬‖z‖ < r + δ := fun h2 => absurd (h z ⟨hz.1, h2⟩) (not_lt.2 hw.le)
        exact hzm ⟨not_lt.1 h2, not_lt.1 h1⟩
      obtain ⟨p, hp, hpmax⟩ := hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
      have hpη : ‖p‖ < η := lt_of_le_of_lt (hmax hp) hmη
      have hcl : p ∈ closure (ball (0 : ℂ) η \ K) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        set t := min (ε / 2) ((η - ‖p‖) / 2) with ht
        have ht0 : 0 < t := lt_min (half_pos hε) (by linarith)
        have ht1 : t ≤ ε / 2 := min_le_left _ _
        have ht2 : t ≤ (η - ‖p‖) / 2 := min_le_right _ _
        have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
        refine ⟨p + t, ⟨?_, fun hpK => ?_⟩, ?_⟩
        · rw [mem_ball_zero_iff]
          have := norm_add_le p (t : ℂ)
          rw [htn] at this
          linarith
        · have : (p + (t : ℂ)).re ≤ p.re := hpmax hpK
          rw [Complex.add_re, Complex.ofReal_re] at this
          linarith
        · rw [dist_eq_norm, show p - (p + (t : ℂ)) = -(t : ℂ) by ring, norm_neg, htn]
          linarith
      have := closure_minimal hsub hc.isClosed hcl
      obtain ⟨z, hz, rfl⟩ := this
      have : k z ∈ ball 0 1 \ K := him ▸ mem_image_of_mem k (mid_subset hδ hz)
      exact this.2 hp
    exact ⟨fun z hz h => hout z ⟨h, hz.2⟩, fun z hz h => hin z ⟨hz.1, h⟩⟩
  constructor
  · intro ε hε
    set η := max (1 - ε) ((‖m‖ + 1) / 2) with hη
    have h1 : ‖m‖ < η := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h2 : η < 1 := max_lt (by linarith) (by linarith)
    obtain ⟨δ, hδ, -, ho, -⟩ := hsplit η h1 h2 1 one_pos
    exact ⟨δ, hδ, fun z hz h => lt_of_le_of_lt (le_max_left _ _) (ho z hz h)⟩
  · intro ε hε
    set η := (‖m‖ + 1) / 2 with hη
    have h1 : ‖m‖ < η := by rw [hη]; linarith
    have h2 : η < 1 := by rw [hη]; linarith
    set Q : Set ℂ := closedBall 0 η ∩ {w | ∀ p ∈ K, ε ≤ ‖w - p‖} with hQ
    have hQc : IsCompact Q := by
      refine (isCompact_closedBall _ _).inter_right ?_
      have : {w : ℂ | ∀ p ∈ K, ε ≤ ‖w - p‖} = ⋂ p ∈ K, {w : ℂ | ε ≤ ‖w - p‖} := by
        ext w
        simp
      rw [this]
      exact isClosed_biInter fun p _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hQs : Q ⊆ ball 0 1 \ K := by
      rintro w ⟨hw, hwf⟩
      rw [mem_closedBall_zero_iff] at hw
      refine ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt hw h2), fun hwK => ?_⟩
      have := hwf w hwK
      rw [sub_self, norm_zero] at this
      linarith
    obtain ⟨d, hd, -, hmid⟩ := hcomp Q hQc hQs 1 one_pos
    obtain ⟨δ, hδ, hle, -, hin⟩ := hsplit η h1 h2 d hd
    refine ⟨δ, hδ, fun z hz h => ?_⟩
    by_contra hcon
    have hQz : k z ∈ Q := by
      refine ⟨mem_closedBall_zero_iff.2 (hin z hz h).le, fun p hp => ?_⟩
      exact not_lt.1 fun h' => hcon ⟨p, hp, h'⟩
    exact absurd h (not_lt.2 ((add_le_add_right hle r).trans (hmid z hz hQz).1))


end IGBlueprint.E3.Cp
end

section
/-! `DriverUnique` of the root of `CutUnique`. Two cuts with the same outer datum, stub, time and modulus have the same ring
map. Their two rays have the same chain up to the time of the cut, hence the same exterior map and the same driver mod one
turn. The ring map read through that exterior map moves strictly monotonically along the inner circle. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical

open IGBlueprint.Lib IGBlueprint.E3.Cp
open IGBlueprint.Lib.N79_1Ring (ann)

namespace IGBlueprint.E3

/-! ### The driver of a ray is fixed by its chain up to a time -/

theorem trace_of_eqOn {e e' : PlaneRay} {T s : ℝ} (h : EqOn e.η e'.η (Iic T)) (hs : s ≤ T) :
    e.trace s = e'.trace s := by
  unfold PlaneRay.trace
  rw [image_congr (h.mono (Iic_subset_Iic.2 hs))]

theorem inv_of_eqOn {e e' : PlaneRay} {T s : ℝ} (h : EqOn e.η e'.η (Iic T)) (hs : s ≤ T) :
    e.inv s = e'.inv s := by
  unfold PlaneRay.inv
  rw [trace_of_eqOn h hs]

/-- Two radial chains with the same maps up to a positive time have the same driver at time `0`. -/
theorem cis_eq_local {W W' : Angle} (hW : ∀ t, diskGenerated W t) (hW' : ∀ t, diskGenerated W' t) {δ : ℝ≥0}
    (hδ : 0 < δ) (h : ∀ t ≤ δ, EqOn (radialInv W t) (radialInv W' t) D) : cis (-W 0) = cis (-W' 0) := by
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ radialDomain W δ, z ≠ 0 := by
    have hinj := (hW δ).2.2.1.injOn
    have h0 : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
    have h2 : (1 / 2 : ℂ) ∈ D := by
      show (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1
      rw [Metric.mem_ball, dist_zero_right]; norm_num
    by_cases hc : radialInv W δ 0 = 0
    · refine ⟨radialInv W δ (1 / 2), (hW δ).2.2.1.mapsTo h2, fun h' => ?_⟩
      have := hinj h2 h0 (h'.trans hc.symm)
      norm_num at this
    · exact ⟨radialInv W δ 0, (hW δ).2.2.1.mapsTo h0, hc⟩
  obtain ⟨y, hy⟩ := hz
  obtain ⟨y', hy'⟩ := (IGBlueprint.Lib.N24_5.radialMap_eq_of_inv (hW δ) (hW' δ) (h δ le_rfl) ⟨y, hy⟩).1
  have hyy : EqOn y y' (Icc 0 (δ : ℝ)) := by
    intro u hu
    set t : ℝ≥0 := ⟨u, hu.1⟩
    have ht : t ≤ δ := by show u ≤ (δ : ℝ); exact hu.2
    have h1 := IGBlueprint.Lib.N21_3.radialMap_eq_of_le hy ht
    have h2 := IGBlueprint.Lib.N21_3.radialMap_eq_of_le hy' ht
    have hd := (IGBlueprint.Lib.N24_5.radialMap_eq_of_inv (hW t) (hW' t) (h t ht)
      ⟨y, IGBlueprint.Lib.N21_3.diskSol_restrict hy ht⟩).2
    rw [h1, h2] at hd
    exact hd
  have hmem : (0 : ℝ) ∈ Icc 0 (δ : ℝ) := ⟨le_rfl, δ.2⟩
  have d1 := hy.2.2 0 hmem
  have d2 := (hy'.2.2 0 hmem).congr hyy (hyy hmem)
  have huniq : UniqueDiffWithinAt ℝ (Icc 0 (δ : ℝ)) 0 :=
    uniqueDiffOn_Icc (show (0 : ℝ) < (δ : ℝ) by exact_mod_cast hδ) 0 hmem
  have heq := huniq.eq_deriv _ d1 d2
  rw [← hyy hmem, hy.1, Real.toNNReal_zero] at heq
  have hq := mul_left_cancel₀ hz0 heq
  have hzD : ‖z‖ < 1 := by
    have : z ∈ Metric.ball (0 : ℂ) 1 := IGBlueprint.Lib.N24_5.mem_D_of_radialDomain (W := W) (t := δ) ⟨y, hy⟩
    rwa [Metric.mem_ball, dist_zero_right] at this
  have hc1 : ‖z * cis (-W 0)‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact hzD
  have hc2 : ‖z * cis (-W' 0)‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact hzD
  exact mul_left_cancel₀ hz0 (IGBlueprint.Lib.N24_5.radQ_inj (IGBlueprint.Lib.N24_5.ne_one_of_mem_D hc1)
    (IGBlueprint.Lib.N24_5.ne_one_of_mem_D hc2) hq)

/-- Equal chains up to `T` give the same driver mod one turn at `T`. -/
theorem cis_w_eq {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated) {T : ℝ} (h : EqOn e.η e'.η (Iic T)) :
    cis (e.w T) = cis (e'.w T) := by
  have before : ∀ s < T, cis (e.U s) = cis (e'.U s) := by
    intro s hs
    set δ : ℝ≥0 := (T - s).toNNReal with hδ
    have hδ0 : 0 < δ := Real.toNNReal_pos.2 (by linarith)
    have hsδ : ∀ u ≤ δ, s + (u : ℝ) ≤ T := by
      intro u hu
      have h1 : (u : ℝ) ≤ T - s := by
        have h2 : (u : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hu
        rwa [hδ, Real.coe_toNNReal _ (by linarith)] at h2
      linarith
    have hstep := fun (a : PlaneRay) (ha : a.generated) (u : ℝ≥0) => IGBlueprint.Lib.N24_5.step_of_generated ha s u
    have hrad : ∀ u ≤ δ, EqOn (radialInv (e.inward s).W u) (radialInv (e'.inward s).W u) D := by
      intro u hu z hz
      have h1 := (hstep e hg u).2.2 z (subset_closure hz)
      have h2 := (hstep e' hg' u).2.2 z (subset_closure hz)
      have hd1 := (hstep e hg u).1
      have hd2 := (hstep e' hg' u).1
      rw [inv_of_eqOn h hs.le, inv_of_eqOn h (hsδ u hu)] at h1
      have hinj : InjOn (e'.inv s) disc := (IGBlueprint.Lib.N24_5Scale.inv_spec hg' s).1.1.1.2.2.1.injOn
      have hm1 : radialInv (e.inward s).W u z ∈ D :=
        IGBlueprint.Lib.N24_5.mem_D_of_radialDomain (hd1.2.2.1.mapsTo hz)
      have hm2 : radialInv (e'.inward s).W u z ∈ D :=
        IGBlueprint.Lib.N24_5.mem_D_of_radialDomain (hd2.2.2.1.mapsTo hz)
      exact OnePoint.coe_injective (hinj (mem_image_of_mem pt hm1) (mem_image_of_mem pt hm2) (h1.symm.trans h2))
    have := cis_eq_local (W := (e.inward s).W) (W' := (e'.inward s).W) (fun t => (hstep e hg t).1)
      (fun t => (hstep e' hg' t).1) hδ0 hrad
    rwa [IGBlueprint.Lib.N24_5.inward_W_zero, IGBlueprint.Lib.N24_5.inward_W_zero,
      IGBlueprint.Lib.N24_5.cis_neg_w, IGBlueprint.Lib.N24_5.cis_neg_w] at this
  have hcis : Continuous cis := by
    unfold cis
    fun_prop
  have hat : cis (e.U T) = cis (e'.U T) := by
    have hc := hcis.comp (IGBlueprint.Lib.N24_5.continuous_U_of_generated hg)
    have hc' := hcis.comp (IGBlueprint.Lib.N24_5.continuous_U_of_generated hg')
    have h1 : EqOn (cis ∘ e.U) (cis ∘ e'.U) (closure (Iio T)) :=
      EqOn.closure (fun s hs => before s hs) hc hc'
    rw [closure_Iio] at h1
    exact h1 self_mem_Iic
  rw [← IGBlueprint.Lib.N24_5.cis_neg_w e, ← IGBlueprint.Lib.N24_5.cis_neg_w e'] at hat
  have inv : ∀ x : ℝ, cis x = (cis (-x))⁻¹ := fun x => by
    unfold cis
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring
  rw [inv (e.w T), inv (e'.w T), hat]

/-! ### The inner circle of a marked cut lies in the hole -/

theorem marked_inner {I : AnnularCut} (hn : Numbers I) {z : ℂ} (hz : ‖z‖ = Real.exp (-I.modulus)) :
    I.map (pt z) ∈ I.fill := by
  obtain ⟨⟨hgood, hF, hFc, hm, hext, htip, _, ⟨e, he, hstub, _⟩, hfit⟩, _, _⟩ := hn
  set M := I.outer with hM
  set r := Real.exp (-I.modulus) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [hr, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hfill : I.fill = stubFill I.stub := rfl
  have hreg : I.region = M.region \ stubFill I.stub := rfl
  set K := chartSet M I.stub with hK
  have himg := image_chart hgood (hfill ▸ hF)
  set h : ℂ → ℂ := fun u => value (M.diskChart (pt u)) with hh
  have hhd : DifferentiableOn ℂ h (ball 0 1) := fun u hu =>
    ((chart_extended hgood).1.2.2.2.2 u (mem_image_of_mem _ hu) (chart_ne hgood hu)).differentiableWithinAt
  have hhi : InjOn h (ball 0 1) := fun a ha b hb hab =>
    chart_inj hgood ha hb (value_inj (chart_ne hgood ha) (chart_ne hgood hb) hab)
  have hgc : ContinuousOn (Function.invFunOn h (ball 0 1)) (h '' ball 0 1) :=
    (IGBlueprint.Lib.N27_5.exit_differentiableOn_inv isOpen_ball hhd hhi).continuousOn
  -- the hole in the disk coordinate is compact
  have hfp : ∀ x ∈ stubFill I.stub, x ≠ pole := fun x hx h' =>
    pole_notMem_region hgood (h' ▸ hF (hfill ▸ hx))
  have hsub : value '' stubFill I.stub ⊆ h '' ball 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := (chart_extended hgood).1.2.2.1.surjOn (hF (hfill ▸ hx))
    exact ⟨u, hu, rfl⟩
  have hKeq : K = Function.invFunOn h (ball 0 1) '' (value '' stubFill I.stub) := by
    apply Subset.antisymm
    · rintro u ⟨hu, huf⟩
      exact ⟨h u, ⟨_, huf, rfl⟩, hhi.leftInvOn_invFunOn hu⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨u, hu, hux⟩ := hsub ⟨x, hx, rfl⟩
      have h1 : M.diskChart (pt u) = x := value_inj (chart_ne hgood hu) (hfp x hx) hux
      rw [← hux, hhi.leftInvOn_invFunOn hu]
      exact ⟨hu, h1.symm ▸ hx⟩
  have hKc : IsCompact K := by
    rw [hKeq]
    refine IsCompact.image_of_continuousOn ?_ (hgc.mono hsub)
    exact (hfill ▸ hFc : IsCompact (stubFill I.stub)).image_of_continuousOn fun x hx =>
      (value_contAt (hfp x hx)).continuousWithinAt
  have hKb : K ⊆ ball 0 1 := fun u hu => hu.1
  have hKne : K.Nonempty := by
    have h0 : I.stub.run 0 ∈ stubFill I.stub := fun h' =>
      connectedComponentIn_subset _ _ h' ⟨0, unitInterval.zero_mem, rfl⟩
    rw [hKeq]
    exact ⟨_, _, ⟨_, h0, rfl⟩, rfl⟩
  -- the ring map in the disk coordinate
  set k : ℂ → ℂ := fun w => Function.invFunOn h (ball 0 1) (value (I.map (pt w))) with hk
  have hmreg : ∀ w ∈ ann r, I.map (pt w) ∈ M.region \ stubFill I.stub := fun w hw =>
    hreg ▸ hext.1.2.2.1.mapsTo ⟨w, hw, rfl⟩
  have hku : ∀ w ∈ ann r, k w ∈ ball (0 : ℂ) 1 \ K ∧ M.diskChart (pt (k w)) = I.map (pt w) := by
    intro w hw
    obtain ⟨u, hu, e1⟩ : I.map (pt w) ∈ (fun u => M.diskChart (pt u)) '' (ball 0 1 \ K) := by
      rw [hK, himg]
      exact hmreg w hw
    have h1 : k w = u := by
      show Function.invFunOn h (ball 0 1) (value (I.map (pt w))) = u
      rw [← e1]
      exact hhi.leftInvOn_invFunOn hu.1
    exact ⟨h1 ▸ hu, by rw [h1]; exact e1⟩
  have hmd : DifferentiableOn ℂ (fun w => value (I.map (pt w))) (ann r) := by
    refine fun w hw => ((hext.1.2.2.2.2 w ⟨w, hw, rfl⟩ fun h' => ?_).differentiableWithinAt)
    exact pole_notMem_region hgood (h' ▸ (hmreg w hw).1)
  have hkd : DifferentiableOn ℂ k (ann r) := by
    refine (IGBlueprint.Lib.N27_5.exit_differentiableOn_inv isOpen_ball hhd hhi).comp hmd fun w hw => ?_
    refine ⟨k w, (hku w hw).1.1, ?_⟩
    show value (M.diskChart (pt (k w))) = _
    rw [(hku w hw).2]
  have hmi : InjOn (fun w => I.map (pt w)) (ann r) := fun a ha b hb hab =>
    OnePoint.coe_injective (hext.1.2.2.1.injOn ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hab)
  have hki : InjOn k (ann r) := fun a ha b hb hab =>
    hmi ha hb (by show I.map (pt a) = I.map (pt b); rw [← (hku a ha).2, ← (hku b hb).2, hab])
  have hkim : k '' ann r = ball 0 1 \ K := by
    apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact (hku w hw).1
    · intro u hu
      have h1 : M.diskChart (pt u) ∈ I.region := by
        rw [hreg, ← himg]
        exact ⟨u, hu, rfl⟩
      obtain ⟨_, ⟨w, hw, rfl⟩, e1⟩ := hext.1.2.2.1.surjOn h1
      refine ⟨w, hw, ?_⟩
      show Function.invFunOn h (ball 0 1) (value (I.map (pt w))) = u
      rw [e1]
      exact hhi.leftInvOn_invFunOn hu.1
  -- at the outer point 1
  have hbase : Tendsto k (𝓝[ann r] 1) (𝓝 1) := by
    have hlog : Tendsto (fun w : ℂ => (I.modulus : ℂ) + Complex.log w) (𝓝[ann r] 1)
        (𝓝[I.openStrip] (I.modulus : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => ?_⟩
      · have h1 : ContinuousAt (fun w : ℂ => (I.modulus : ℂ) + Complex.log w) 1 :=
          continuousAt_const.add (continuousAt_clog (by simp))
        have h2 := h1.tendsto
        rw [Complex.log_one, add_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · have hw0 : 0 < ‖w‖ := hr0.trans hw.1
        show ((I.modulus : ℂ) + Complex.log w).re ∈ Ioo 0 I.modulus
        rw [Complex.add_re, Complex.ofReal_re, Complex.log_re]
        have h1 : Real.log ‖w‖ < 0 := Real.log_neg hw0 hw.2
        have h2 : -I.modulus < Real.log ‖w‖ := by
          have := Real.log_lt_log hr0 hw.1
          rwa [hr, Real.log_exp] at this
        exact ⟨by linarith, by linarith⟩
    refine (hfit.1.comp hlog).congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
    have hw0 : w ≠ 0 := norm_pos_iff.1 (hr0.trans hw.1)
    have h1 : I.logPoint ((I.modulus : ℂ) + Complex.log w) = I.map (pt w) := by
      unfold AnnularCut.logPoint
      rw [add_sub_cancel_left, Complex.exp_log hw0]
    show value (InverseOn M.diskChart disc (pt (value (I.logPoint ((I.modulus : ℂ) + Complex.log w))))) = k w
    rw [h1, pt_value fun h' => pole_notMem_region hgood (h' ▸ (hmreg w hw).1), ← (hku w hw).2,
      chart_inverse hgood (hku w hw).1.1]
    rfl
  have hedge := (IGBlueprint.E3.Cp.edges hr0 hr1 hKc hKne hKb hkd hki hkim hbase).2
  -- the inner circle
  have hcl : pt z ∈ closure (pt '' ann r) := by
    rw [closure_ring hr0 hr1]
    exact ⟨z, ⟨hz.ge, hz.le.trans hr1.le⟩, rfl⟩
  have hne : (𝓝[ann r] z).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
    exact hcl
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (𝓝[ann r] z)
  have hUA : ∀ᶠ w in (U : Filter ℂ), w ∈ ann r := hU self_mem_nhdsWithin
  obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds (U.map k)
    (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      filter_upwards [hUA] with w hw
      exact ball_subset_closedBall (hku w hw).1.1)
  rw [Ultrafilter.coe_map] at ha
  change Tendsto k U (𝓝 a) at ha
  have haK : a ∈ K := by
    rw [← hKc.isClosed.closure_eq]
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hd⟩ := hedge (ε / 2) (half_pos hε)
    have hn : ∀ᶠ w in (U : Filter ℂ), ‖w‖ < r + δ := by
      have h1 : ∀ᶠ w in 𝓝 z, ‖w‖ < r + δ :=
        continuous_norm.continuousAt.eventually_lt_const (show ‖z‖ < r + δ by rw [hz]; linarith)
      exact hU (nhdsWithin_le_nhds h1)
    have h2 := Metric.tendsto_nhds.1 ha (ε / 2) (half_pos hε)
    obtain ⟨w, ⟨hwA, hwn⟩, hwa⟩ := ((hUA.and hn).and h2).exists
    obtain ⟨p, hp, hpk⟩ := hd w hwA hwn
    refine ⟨p, hp, ?_⟩
    have h3 : dist a p ≤ dist (k w) a + dist (k w) p := dist_triangle_left a p (k w)
    rw [dist_eq_norm (k w) p] at h3
    linarith
  have haB : a ∈ ball (0 : ℂ) 1 := haK.1
  have t1 : Tendsto (fun w => I.map (pt w)) U (𝓝 (I.map (pt z))) := by
    have h1 : Tendsto (fun w => pt w) U (𝓝[closure (pt '' ann r)] pt z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (OnePoint.continuous_coe.tendsto z).comp ((tendsto_id'.2 (hU.trans nhdsWithin_le_nhds)))
      · filter_upwards [hUA] with w hw
        exact subset_closure ⟨w, hw, rfl⟩
    exact (hext.2 _ hcl).tendsto.comp h1
  have t2 : Tendsto (fun w => I.map (pt w)) U (𝓝 (M.diskChart (pt a))) := by
    have h1 : Tendsto (fun w => pt (k w)) U (𝓝[closure disc] pt a) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto a).comp ha, ?_⟩
      filter_upwards [hUA] with w hw
      exact subset_closure ⟨_, (hku w hw).1.1, rfl⟩
    have h2 := ((chart_extended hgood).2 _ (subset_closure ⟨a, haB, rfl⟩)).tendsto.comp h1
    refine h2.congr' ?_
    filter_upwards [hUA] with w hw
    exact (hku w hw).2
  rw [tendsto_nhds_unique t1 t2]
  exact haK.2

/-! ### The inner circle read through the exterior map of the ray -/

theorem cut_read {I : AnnularCut} (hn : Numbers I) {e : PlaneRay} (he : e.generated)
    (hstub : I.stub = e.prefixTo I.time) :
    ∃ θ : ℝ → ℝ, StrictAnti θ ∧ (∀ y, θ (y + 2 * π) = θ y - 2 * π) ∧
      ∀ d : ℝ, Tendsto (fun w => value (e.j I.time (I.logPoint w))) (𝓝[I.openStrip] ((d : ℂ) * Complex.I))
        (𝓝 (cis (θ d))) := by
  have inner := fun z hz => marked_inner hn (z := z) hz
  obtain ⟨⟨hgood, hF, _, hm, hext, _⟩, _, _⟩ := hn
  set r := Real.exp (-I.modulus) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [hr, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have htr : I.stub.trace = pt '' e.trace I.time := by
    rw [hstub]; exact IGBlueprint.Lib.N23_1.prefix_trace_eq he I.time
  have hU : unboundedComp (e.trace I.time) = connectedComponentIn I.stub.traceᶜ pole := by
    unfold unboundedComp; rw [htr]
  set m : ℂ → Sph := fun z => I.map (pt z) with hmm
  have hmreg : ∀ w ∈ ann r, m w ∈ I.region := fun w hw => hext.1.2.2.1.mapsTo ⟨w, hw, rfl⟩
  have hmp : ∀ w ∈ ann r, m w ≠ pole := fun w hw h' =>
    pole_notMem_region hgood (h' ▸ (hmreg w hw).1)
  have hmc : ContinuousOn m {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
    hext.2.comp OnePoint.continuous_coe.continuousOn fun z hz => by
      show pt z ∈ closure (pt '' ann r)
      rw [closure_ring hr0 hr1]
      exact ⟨z, hz, rfl⟩
  have hmi : InjOn m (ann r) := fun a ha b hb hab =>
    OnePoint.coe_injective (hext.1.2.2.1.injOn ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hab)
  have hmU : MapsTo m (ann r) (unboundedComp (e.trace I.time)) := fun w hw => by
    rw [hU]
    exact not_not.1 (hmreg w hw).2
  have hmd : DifferentiableOn ℂ (fun z => value (m z)) (ann r) := fun w hw =>
    (hext.1.2.2.2.2 w ⟨w, hw, rfl⟩ (hmp w hw)).differentiableWithinAt
  have hin : ∀ z : ℂ, ‖z‖ = r → m z ∉ unboundedComp (e.trace I.time) := by
    intro z hz h'
    rw [hU] at h'
    exact inner z hz h'
  obtain ⟨G, θ, hGdef, -, hθa, hθp, -, -, -, hGt⟩ :=
    IGBlueprint.Lib.N79_Arms.chart e he I.time r hr0 hr1 m hmc hmi hmU hmp hmd hin
  refine ⟨θ, hθa, hθp, fun d => ?_⟩
  have hexp : Tendsto (fun w : ℂ => Complex.exp (w - (I.modulus : ℂ))) (𝓝[I.openStrip] ((d : ℂ) * Complex.I))
      (𝓝[ann r] IGBlueprint.Lib.N79_Boundary.ringPt r d) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => ?_⟩
    · have h1 : Complex.exp ((d : ℂ) * Complex.I - (I.modulus : ℂ)) = IGBlueprint.Lib.N79_Boundary.ringPt r d := by
        unfold IGBlueprint.Lib.N79_Boundary.ringPt
        rw [sub_eq_add_neg, Complex.exp_add, mul_comm, hr, Complex.ofReal_exp, Complex.ofReal_neg]
      rw [← h1]
      have h2 : Continuous fun w : ℂ => Complex.exp (w - (I.modulus : ℂ)) := by fun_prop
      exact (h2.tendsto _).mono_left nhdsWithin_le_nhds
    · show r < ‖Complex.exp (w - (I.modulus : ℂ))‖ ∧ ‖Complex.exp (w - (I.modulus : ℂ))‖ < 1
      have h1 : w.re ∈ Ioo 0 I.modulus := hw
      rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, hr, ← Real.exp_zero]
      exact ⟨Real.exp_lt_exp.2 (by linarith [h1.1]), Real.exp_lt_exp.2 (by linarith [h1.2])⟩
  refine ((hGt d).comp hexp).congr fun w => ?_
  show G (Complex.exp (w - (I.modulus : ℂ))) = _
  rw [hGdef]
  rfl

theorem driverUnique : DriverUnique := by
  intro I I' n n' d hmod
  have n0 := n
  have n0' := n'
  obtain ⟨⟨_, _, _, hm, _, _, _, ⟨e, he, hstub, htip⟩, _⟩, _, _⟩ := n
  obtain ⟨⟨_, _, _, _, _, _, _, ⟨e', he', hstub', htip'⟩, _⟩, _, _⟩ := n'
  have hmap : I'.map = I.map := by
    unfold AnnularCut.map AnnularCut.openStrip AnnularCut.region AnnularCut.fill
    rw [d.1, d.2.1, hmod]
  have hlp : I'.logPoint = I.logPoint := by
    unfold AnnularCut.logPoint
    rw [hmap, hmod]
  have hos : I'.openStrip = I.openStrip := by
    unfold AnnularCut.openStrip
    rw [hmod]
  -- the two chains agree up to the cut
  have hη : EqOn e.η e'.η (Iic I.time) := fun s hs =>
    (IGBlueprint.Lib.N26_1Fin.match_time (he I.time) (he' I.time)
      (by rw [← hstub, ← d.2.2, ← hstub', d.2.1]) hs).2
  have hcis := cis_w_eq he he' hη
  have hj : e'.j I.time = e.j I.time := by
    unfold PlaneRay.j
    rw [inv_of_eqOn hη le_rfl]
  obtain ⟨θ, hθa, hθp, hθt⟩ := cut_read n0 he hstub
  have hne : ∀ x : ℝ, (𝓝[I.openStrip] ((x : ℂ) * Complex.I)).NeBot := by
    intro x
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have h1 : Tendsto (fun r : ℝ => (x : ℂ) * Complex.I + (r : ℂ)) (𝓝[>] 0) (𝓝 ((x : ℂ) * Complex.I)) := by
      have h2 : Continuous fun r : ℝ => (x : ℂ) * Complex.I + (r : ℂ) := by fun_prop
      have h3 := h2.tendsto 0
      rw [Complex.ofReal_zero, add_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT hm] with r hr
    show ((x : ℂ) * Complex.I + (r : ℂ)).re ∈ Ioo 0 I.modulus
    simpa using hr
  have r1 : cis (θ I.driver) = cis (e.w I.time) := by
    have := hne I.driver
    exact tendsto_nhds_unique (hθt I.driver) htip
  have r2 : cis (θ I'.driver) = cis (e'.w I.time) := by
    have := hne I'.driver
    refine tendsto_nhds_unique (hθt I'.driver) ?_
    unfold AnnularCut.readsTip at htip'
    rw [hlp, hos, d.2.2, hj] at htip'
    exact htip'
  have h12 : cis (θ I.driver - θ I'.driver) = 1 := by
    rw [sub_eq_add_neg, IGBlueprint.Lib.N24_5.cis_add, r1, hcis, ← r2, ← IGBlueprint.Lib.N24_5.cis_add,
      add_neg_cancel]
    simp [cis]
  obtain ⟨k, hk⟩ := IGBlueprint.Lib.N24_5.eq_of_cis_eq_one h12
  have hper : Function.Periodic (fun y => θ y + y) (2 * π) := fun y => by
    show θ (y + 2 * π) + (y + 2 * π) = θ y + y
    rw [hθp]
    ring
  have h3 := hper.int_mul k I.driver
  change θ (I.driver + k * (2 * π)) + (I.driver + k * (2 * π)) = θ I.driver + I.driver at h3
  have h4 : θ (I.driver + k * (2 * π)) = θ I'.driver := by linarith
  have h5 := hθa.injective h4
  refine ⟨k, ?_⟩
  rw [← h5]
  rfl


end IGBlueprint.E3
end
