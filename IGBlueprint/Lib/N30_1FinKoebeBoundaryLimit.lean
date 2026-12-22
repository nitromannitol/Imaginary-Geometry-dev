import IGBlueprint.Lib.N30_1FinKoebeDefs
import IGBlueprint.Lib.N30_1Chart

/-!
# Boundary limits on a collar (for `GoalBoundary` of node 30.1)

`ψ` is a univalent map of the annulus `1 < |ζ| < q` into an open set `A` which leaves every compact
subset of `A` as `|ζ| → 1`. The cluster set of `ψ` at the unit circle is connected, so it lies in
one component `C` of the complement of `A` on the sphere. In the chart `G` of `Cᶜ` the map becomes
`u` with `|u| → 1`, and `GoalReflect` for `1/u` gives the limits of `ψ` at the points of the circle.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N30_1FinKoebe

open IGBlueprint

theorem bdry_isConnected_ann {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : IsConnected (Ann a b) := by
  have h : Ann a b = (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) '' (Ioo a b ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, arg z), ⟨hz, trivial⟩, norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
      have h1 : ‖(t : ℂ) * exp (θ * I)‖ = t := by
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
          Real.norm_of_nonneg (ha.trans ht.1.le)]
      exact ⟨h1.symm ▸ ht.1, h1.symm ▸ ht.2⟩
  rw [h]
  exact ((isConnected_Ioo hab).prod isConnected_univ).image _
    (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)).continuousOn

theorem bdry_isOpen_ann (a b : ℝ) : IsOpen (Ann a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- A decreasing intersection of compact preconnected sets is preconnected. -/
theorem bdry_nested {X : Type*} [TopologicalSpace X] [T2Space X] {V : ℕ → Set X}
    (hV : Antitone V) (hc : ∀ n, IsCompact (V n)) (hp : ∀ n, IsPreconnected (V n)) :
    IsPreconnected (⋂ n, V n) := by
  have hK : IsCompact (⋂ n, V n) :=
    (hc 0).of_isClosed_subset (isClosed_iInter fun n => (hc n).isClosed) (iInter_subset _ 0)
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hK.isClosed]
  intro u v hu hv huv hd
  obtain ⟨U, W, hU, hW, h1, h2, h3⟩ := SeparatedNhds.of_isCompact_isCompact
    (hK.inter_right hu) (hK.inter_right hv)
    (hd.mono inter_subset_right inter_subset_right)
  have hsub : U ∪ W ∈ 𝓝ˢ (⋂ n, V n) := by
    refine (hU.union hW).mem_nhdsSet.2 fun x hx => ?_
    rcases huv hx with h | h
    · exact Or.inl (h1 ⟨hx, h⟩)
    · exact Or.inr (h2 ⟨hx, h⟩)
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact (directed_of_isDirected_le hV) hc hsub
  rcases (hp n).subset_or_subset hU hW h3 hn with h | h
  · left
    intro x hx
    rcases huv hx with h' | h'
    · exact h'
    · exact (h3.le_bot ⟨h (mem_iInter.1 hx n), h2 ⟨hx, h'⟩⟩).elim
  · right
    intro x hx
    rcases huv hx with h' | h'
    · exact (h3.le_bot ⟨h1 ⟨hx, h'⟩, h (mem_iInter.1 hx n)⟩).elim
    · exact h'

/-- The cluster set of a proper map of a collar lies in one complementary component. -/
theorem bdry_component {A : Set ℂ} (hA : IsOpen A) {q : ℝ} (hq : 1 < q) {ψ : ℂ → ℂ}
    (hd : ContinuousOn ψ (Ann 1 q))
    (hp : ∀ Q, IsCompact Q → Q ⊆ A → ∃ s > 1, ∀ ζ ∈ Ann 1 q, ‖ζ‖ < s → ψ ζ ∉ Q) :
    ∃ C ∈ componentsOf (pt '' A)ᶜ, ∀ Z : Set Sph, IsClosed Z → Disjoint Z C →
      ∃ s, 1 < s ∧ s ≤ q ∧ ∀ ζ ∈ Ann 1 s, pt (ψ ζ) ∉ Z := by
  let s : ℕ → ℝ := fun n => 1 + (q - 1) / (n + 1)
  have hs1 : ∀ n, 1 < s n := fun n => by
    have : 0 < (q - 1) / ((n : ℝ) + 1) := div_pos (by linarith) (by positivity)
    simp only [s]; linarith
  have hsq : ∀ n, s n ≤ q := fun n => by
    have : (q - 1) / ((n : ℝ) + 1) ≤ q - 1 :=
      div_le_self (by linarith) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    simp only [s]; linarith
  have hsa : Antitone s := fun m n hmn => by
    have h0 : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    have : (q - 1) / ((n : ℝ) + 1) ≤ (q - 1) / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    simp only [s]; linarith
  have hsl : Tendsto s atTop (𝓝 1) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (q - 1)).comp (tendsto_add_atTop_nat 1)
    have h' := h.const_add 1
    rw [add_zero] at h'
    refine h'.congr fun n => ?_
    simp [s]
  have hsub : ∀ n, Ann 1 (s n) ⊆ Ann 1 q := fun n ζ hζ => ⟨hζ.1, hζ.2.trans_le (hsq n)⟩
  let V : ℕ → Set Sph := fun n => closure (pt '' (ψ '' Ann 1 (s n)))
  have hVa : Antitone V := fun m n hmn => closure_mono (image_mono (image_mono
    fun ζ hζ => ⟨hζ.1, hζ.2.trans_le (hsa hmn)⟩))
  have hVc : ∀ n, IsCompact (V n) := fun n => isClosed_closure.isCompact
  have hVp : ∀ n, IsConnected (V n) := fun n =>
    (((bdry_isConnected_ann zero_le_one (hs1 n)).image ψ (hd.mono (hsub n))).image pt
      OnePoint.continuous_coe.continuousOn).closure
  have hne : (⋂ n, V n).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed V
      (fun n => hVa n.le_succ) (fun n => (hVp n).nonempty) (hVc 0) fun n => isClosed_closure
  have hLA : (⋂ n, V n) ⊆ (pt '' A)ᶜ := by
    rintro _ hx ⟨w, hw, rfl⟩
    obtain ⟨Q, hQ, hwQ, hQA⟩ := exists_compact_subset hA hw
    obtain ⟨t, ht, htQ⟩ := hp Q hQ hQA
    obtain ⟨n, hn⟩ := (hsl.eventually (gt_mem_nhds ht)).exists
    have hopen : IsOpen (pt '' interior Q) := OnePoint.isOpenMap_coe _ isOpen_interior
    obtain ⟨_, ⟨y, hy, rfl⟩, ⟨_, ⟨ζ, hζ, rfl⟩, he⟩⟩ :=
      mem_closure_iff.1 (mem_iInter.1 hx n) _ hopen (mem_image_of_mem pt hwQ)
    have he' : ψ ζ = y := OnePoint.coe_injective he
    exact htQ ζ (hsub n hζ) (hζ.2.trans hn) (he' ▸ interior_subset hy)
  obtain ⟨p, hpL⟩ := hne
  refine ⟨connectedComponentIn (pt '' A)ᶜ p, ⟨p, hLA hpL, rfl⟩, fun Z hZ hZC => ?_⟩
  have hLC : (⋂ n, V n) ⊆ connectedComponentIn (pt '' A)ᶜ p :=
    (bdry_nested hVa hVc fun n => (hVp n).isPreconnected).subset_connectedComponentIn hpL hLA
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact (directed_of_isDirected_le hVa) hVc
    (hZ.isOpen_compl.mem_nhdsSet.2 fun x hx hxZ => hZC.le_bot ⟨hxZ, hLC hx⟩)
  exact ⟨s n, hs1 n, hsq n, fun ζ hζ hz =>
    hn (subset_closure (mem_image_of_mem pt (mem_image_of_mem ψ hζ))) hz⟩

/-- A univalent map into the image of a disc chart, read in the chart. -/
theorem bdry_chart {G : SphereMap} {U : Set Sph} (hG : IsUniformization G disc U) {S : Set ℂ}
    {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ S) (hi : InjOn ψ S) (hm : ∀ ζ ∈ S, pt (ψ ζ) ∈ U) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u S ∧ InjOn u S ∧
      ∀ ζ ∈ S, ‖u ζ‖ < 1 ∧ G (pt (u ζ)) = pt (ψ ζ) := by
  obtain ⟨-, -, hb, hc, hh⟩ := hG
  let E : Set ℂ := D ∩ (G ∘ pt) ⁻¹' {pole}ᶜ
  have hcD : ContinuousOn (G ∘ pt) D :=
    hc.comp OnePoint.continuous_coe.continuousOn fun z hz => mem_image_of_mem pt hz
  have hE : IsOpen E := hcD.isOpen_inter_preimage isOpen_ball isClosed_singleton.isOpen_compl
  have hval : ∀ z ∈ E, pt (localCoord G z) = G (pt z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (show G (pt z) ≠ OnePoint.infty from hz.2)
    change pt (value (G (pt z))) = _
    rw [← hw]
    rfl
  have hgd : DifferentiableOn ℂ (localCoord G) E := fun z hz =>
    (hh z (mem_image_of_mem pt hz.1) hz.2).differentiableWithinAt
  have hgi : InjOn (localCoord G) E := by
    intro z hz w hw he
    refine OnePoint.coe_injective (hb.injOn (mem_image_of_mem pt hz.1) (mem_image_of_mem pt hw.1) ?_)
    have h := congrArg pt he
    rwa [hval z hz, hval w hw] at h
  let e := QuantumZipper.CA.univalentOPH hE hgd hgi
  have hmem : ∀ ζ ∈ S, ψ ζ ∈ localCoord G '' E := by
    intro ζ hζ
    obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hb.surjOn (hm ζ hζ)
    have hzE : z ∈ E := ⟨hz, by
      change G (pt z) ≠ pole
      rw [he]; exact OnePoint.coe_ne_infty _⟩
    exact ⟨z, hzE, OnePoint.coe_injective ((hval z hzE).trans he)⟩
  have hr : ∀ ζ ∈ S, localCoord G (e.symm (ψ ζ)) = ψ ζ := fun ζ hζ => e.right_inv (hmem ζ hζ)
  have hsE : ∀ ζ ∈ S, e.symm (ψ ζ) ∈ E := fun ζ hζ => e.map_target (hmem ζ hζ)
  refine ⟨e.symm ∘ ψ, ?_, ?_, fun ζ hζ => ⟨?_, ?_⟩⟩
  · exact (QuantumZipper.CA.differentiableOn_univalentOPH_symm hE hgd hgi).comp hd hmem
  · intro ζ hζ ξ hξ h
    refine hi hζ hξ ?_
    rw [← hr ζ hζ, ← hr ξ hξ]
    exact congrArg (localCoord G) h
  · exact mem_ball_zero_iff.1 (hsE ζ hζ).1
  · change G (pt (e.symm (ψ ζ))) = _
    rw [← hval _ (hsE ζ hζ), hr ζ hζ]

/-- **Limits at the circle.** -/
theorem bdry_limit (hR : GoalReflect) {A : Set ℂ} (hA : IsOpen A)
    (hG : ∀ C ∈ componentsOf (pt '' A)ᶜ, ∃ G : SphereMap, Extended G disc Cᶜ)
    {q : ℝ} (hq : 1 < q) {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ (Ann 1 q))
    (hi : InjOn ψ (Ann 1 q)) (hm : MapsTo ψ (Ann 1 q) A)
    (hp : ∀ Q, IsCompact Q → Q ⊆ A → ∃ s > 1, ∀ ζ ∈ Ann 1 q, ‖ζ‖ < s → ψ ζ ∉ Q)
    {x : ℂ} (hx : ‖x‖ = 1) : ∃ y, Tendsto (pt ∘ ψ) (𝓝[Ann 1 q] x) (𝓝 y) := by
  obtain ⟨C, hC, hZ⟩ := bdry_component hA hq hd.continuousOn hp
  obtain ⟨G, hGu, hGc⟩ := hG C hC
  have hCA : C ⊆ (pt '' A)ᶜ := by
    obtain ⟨p, -, rfl⟩ := hC
    exact connectedComponentIn_subset _ _
  obtain ⟨u, hud, hui, hu⟩ := bdry_chart hGu hd hi fun ζ hζ hc => hCA hc (mem_image_of_mem pt (hm hζ))
  have hcl : ∀ z : ℂ, ‖z‖ ≤ 1 → pt z ∈ closure disc := by
    intro z hz
    refine image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt ?_)
    rw [show D = ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.2 hz
  -- the modulus of `u` tends to one
  have hmod : ∀ ρ : ℝ, ρ < 1 → ∃ s, 1 < s ∧ s ≤ q ∧ ∀ ζ ∈ Ann 1 s, ρ < ‖u ζ‖ := by
    intro ρ hρ
    have hsub : pt '' closedBall 0 ρ ⊆ disc := image_mono (closedBall_subset_ball hρ)
    have hZc : IsCompact (G '' (pt '' closedBall 0 ρ)) :=
      ((isCompact_closedBall 0 ρ).image OnePoint.continuous_coe).image_of_continuousOn
        (hGc.mono (hsub.trans subset_closure))
    obtain ⟨s, h1, h2, h3⟩ := hZ _ hZc.isClosed (by
      rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hzC
      exact hGu.2.2.1.mapsTo (hsub hz) hzC)
    refine ⟨s, h1, h2, fun ζ hζ => not_le.1 fun h => h3 ζ hζ ?_⟩
    rw [← (hu ζ ⟨hζ.1, hζ.2.trans_le h2⟩).2]
    exact mem_image_of_mem G (mem_image_of_mem pt (mem_closedBall_zero_iff.2 h))
  obtain ⟨t, ht1, htq, ht⟩ := hmod 0 one_pos
  have hsub : Ann 1 t ⊆ Ann 1 q := fun ζ hζ => ⟨hζ.1, hζ.2.trans_le htq⟩
  have hne : ∀ ζ ∈ Ann 1 t, u ζ ≠ 0 := fun ζ hζ => norm_pos_iff.1 (ht ζ hζ)
  obtain ⟨v, hvd, -, hvu, -⟩ := hR t (fun ζ => (u ζ)⁻¹) 0 1 ht1 one_pos
    ((hud.mono hsub).inv hne) (fun ζ hζ ξ hξ h => hui (hsub hζ) (hsub hξ) (inv_injective h))
    (fun ζ hζ => by
      rw [sub_zero, norm_inv]
      exact (one_lt_inv₀ (ht ζ hζ)).2 (hu ζ (hsub hζ)).1)
    (fun ε hε => by
      obtain ⟨s, h1, h2, h3⟩ := hmod (1 + ε)⁻¹ (inv_lt_one_of_one_lt₀ (by linarith))
      refine ⟨s, h1, fun ζ hζ => ?_⟩
      rw [sub_zero, norm_inv]
      exact inv_lt_of_inv_lt₀ (by linarith) (h3 ζ hζ))
  have hnh : 𝓝[Ann 1 q] x ≤ 𝓝[Ann 1 t] x := by
    refine nhdsWithin_le_iff.2 ?_
    have : {ζ : ℂ | ‖ζ‖ < t} ∈ 𝓝 x :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖x‖ < t by rw [hx]; exact ht1)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds this] with ζ h1 h2 using ⟨h1.1, h2⟩
  rcases eq_or_neBot (𝓝[Ann 1 t] x) with hb | hb
  · exact ⟨pole, (tendsto_bot.mono_left hb.le).mono_left hnh⟩
  have hvx : Tendsto (fun ζ => (u ζ)⁻¹) (𝓝[Ann 1 t] x) (𝓝 (v x)) := by
    have hxm : x ∈ Ann t⁻¹ t := by
      constructor <;> rw [hx]
      · exact inv_lt_one_of_one_lt₀ ht1
      · exact ht1
    have h : Tendsto v (𝓝[Ann 1 t] x) (𝓝 (v x)) :=
      ((hvd.differentiableAt ((bdry_isOpen_ann _ _).mem_nhds hxm)).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    exact h.congr' (by filter_upwards [self_mem_nhdsWithin] with ζ hζ using hvu hζ)
  have hv1 : 1 ≤ ‖v x‖ := by
    refine ge_of_tendsto hvx.norm ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [norm_inv]
    exact ((one_lt_inv₀ (ht ζ hζ)).2 (hu ζ (hsub hζ)).1).le
  have hv0 : v x ≠ 0 := norm_pos_iff.1 (by linarith)
  have hux : Tendsto u (𝓝[Ann 1 t] x) (𝓝 (v x)⁻¹) := (hvx.inv₀ hv0).congr fun ζ => inv_inv _
  have hy : pt (v x)⁻¹ ∈ closure disc := hcl _ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hv1)
  refine ⟨G (pt (v x)⁻¹), Tendsto.mono_left ?_ hnh⟩
  have hlim : Tendsto (pt ∘ u) (𝓝[Ann 1 t] x) (𝓝[closure disc] (pt (v x)⁻¹)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp hux, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ζ hζ using hcl _ (hu ζ (hsub hζ)).1.le
  refine ((hGc _ hy).tendsto.comp hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ using (hu ζ (hsub hζ)).2

end IGBlueprint.Lib.N30_1FinKoebe
