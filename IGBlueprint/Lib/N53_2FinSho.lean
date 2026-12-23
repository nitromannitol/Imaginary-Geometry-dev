import IGBlueprint.Lib.N53_2FinAcc
import IGBlueprint.Lib.N29_5FinCross

/-!
# Node 53.2: the boundary function along one side of a line

`Sd M O O'`: the line `M` with its two sides. `Dom U E`: the set `Om U` is open and closed off the closed set `E`.
`shore_fun`: where the line is in `E` and the side `O` is locally off `E`, the inverse of the outer chart has limits from the side `O`, and they are a
continuous injective function of the time on the line. `no_both`: the limits from the two sides are different.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N45_1Fin (Chart lift)
open IGBlueprint.Lib.N29_5Fin (Diam pk pk_mem continuous_pk pk_injective)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-- A line with its two sides. -/
structure Sd (M : ℝ → ℂ) (O O' : Set ℂ) : Prop where
  line : ProperLine M
  op : IsOpen O
  op' : IsOpen O'
  disj : Disjoint O O'
  cov : O ∪ O' = (range M)ᶜ
  con : IsPreconnected O
  con' : IsPreconnected O'
  cl : range M ⊆ closure O
  cl' : range M ⊆ closure O'

theorem sd_up {M : ℝ → ℂ} (h : ProperLine M) : Sd M (upSet M) (downSet M) := by
  obtain ⟨a, b, c, d, e, g, -, -, i⟩ := h.sides'
  exact ⟨h, a, b, c, d, e, g, i.trans inter_subset_left, i.trans inter_subset_right⟩

theorem sd_down {M : ℝ → ℂ} (h : ProperLine M) : Sd M (downSet M) (upSet M) := by
  obtain ⟨a, b, c, d, e, g, -, -, i⟩ := h.sides'
  exact ⟨h, b, a, c.symm, by rw [union_comm]; exact d, g, e, i.trans inter_subset_right, i.trans inter_subset_left⟩

/-- The set `Om U` is a union of components of the complement of `E`. -/
structure Dom (U : Window) (E : Set ℂ) : Prop where
  closed : IsClosed E
  off : ∀ z ∈ Om U, z ∉ E
  comp : ∀ z ∈ closure (Om U), z ∉ E → z ∈ Om U

variable {U : Window} {s : ℝ} {f : SphereMap} {E : Set ℂ} {M : ℝ → ℂ} {O O' : Set ℂ}

theorem Dom.full (d : Dom U E) {S : Set ℂ} (hS : IsPreconnected S) (hE : ∀ z ∈ S, z ∉ E) (hn : (S ∩ Om U).Nonempty) : S ⊆ Om U :=
  hS.subset_of_closure_inter_subset isOpen_Om hn fun z hz => d.comp z hz.1 (hE z hz.2)

theorem out_pt {z : ℂ} (hz : z ∉ Om U) : expPacked (pt (pk z)) ∉ onSphere U := by
  rw [N34_5FinPrj.expPacked_pk]
  rintro ⟨w, hw, e⟩
  exact hz (show Complex.exp z ∈ points U from OnePoint.coe_injective e ▸ hw)

theorem Sd.neBot (S : Sd M O O') (t : ℝ) : (𝓝[O] (M t)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (S.cl ⟨t, rfl⟩)

theorem Sd.ne' (S : Sd M O O') : O'.Nonempty := closure_nonempty_iff.1 ⟨_, S.cl' ⟨0, rfl⟩⟩

theorem Sd.loc (S : Sd M O O') (t : ℝ) {A : Set ℂ} (hA : A ∈ 𝓝[O] (M t)) : ∃ B ∈ 𝓝[O] (M t), B ⊆ A ∩ O ∧ IsPreconnected B :=
  side_loc S.line S.op S.op' S.disj S.cov S.con S.ne' (S.cl ⟨t, rfl⟩) hA

/-- A one-sided neighbourhood of a point of the line is one of the nearby points. -/
theorem side_near (hM : Continuous M) {t : ℝ} {A : Set ℂ} (hA : A ∈ 𝓝[O] (M t)) : ∀ᶠ t' in 𝓝 t, A ∈ 𝓝[O] (M t') := by
  obtain ⟨V, hVo, ht, hV⟩ := mem_nhdsWithin.1 hA
  filter_upwards [hM.continuousAt.preimage_mem_nhds (hVo.mem_nhds ht)] with t' ht'
  exact mem_nhdsWithin.2 ⟨V, hVo, ht', hV⟩

theorem Sd.acc (S : Sd M O O') {t : ℝ} (hN : Om U ∈ 𝓝[O] (M t)) : Acc U (𝓝[O] (M t)) (pk (M t)) where
  ne := S.neBot t
  tend := (continuous_pk.tendsto _).mono_left nhdsWithin_le_nhds
  conn := fun A hA => by
    obtain ⟨B, h1, h2, h3⟩ := S.loc t hA
    exact ⟨B, h1, h2.trans inter_subset_left, h3⟩
  dom := hN

/-- A limit function along nearby points is continuous. -/
theorem limit_cont {X : Type*} [TopologicalSpace X] {F : X → Filter ℂ} {b : X → ℝ} {J : Set X} (hF : ∀ t ∈ J, (F t).NeBot)
    (hb : ∀ t ∈ J, Tendsto (psi f s) (F t) (𝓝 (b t : ℂ))) (hn : ∀ t ∈ J, ∀ A ∈ F t, ∀ᶠ t' in 𝓝[J] t, A ∈ F t') : ContinuousOn b J := by
  intro t ht
  refine Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
  have h1 : ∀ᶠ z in F t, dist (psi f s z) (b t) ≤ ε / 2 := (hb t ht).eventually (Metric.closedBall_mem_nhds _ (by linarith))
  filter_upwards [hn t ht _ h1, self_mem_nhdsWithin] with t' h2 ht'
  have := hF t' ht'
  have h3 : dist ((b t' : ℝ) : ℂ) (b t) ≤ ε / 2 := le_of_tendsto ((hb t' ht').dist tendsto_const_nhds) h2
  rw [Complex.dist_of_im_eq (by simp)] at h3
  exact lt_of_le_of_lt h3 (by linarith)

/-- **The boundary function on one side of a line.** -/
theorem shore_fun (h : Chart U s f) (d : Dom U E) (S : Sd M O O') {J : Set ℝ} (hJ : J.OrdConnected) (hE : ∀ t ∈ J, M t ∈ E)
    (hN : ∀ t ∈ J, Eᶜ ∈ 𝓝[O] (M t)) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (h0 : ∃ᶠ z in 𝓝[O] (M t₀), z ∈ Om U) :
    ∃ b : ℝ → ℝ, (∀ t ∈ J, Om U ∈ 𝓝[O] (M t) ∧ Tendsto (psi f s) (𝓝[O] (M t)) (𝓝 (b t : ℂ)) ∧ imp f s (b t) = pt (pk (M t))) ∧
      ContinuousOn b J ∧ InjOn b J := by
  -- the collar is in the domain
  have hcol : ∀ t ∈ J, Om U ∈ 𝓝[O] (M t) ∨ (Om U)ᶜ ∈ 𝓝[O] (M t) := fun t ht => by
    obtain ⟨B, h1, h2, h3⟩ := S.loc t (hN t ht)
    by_cases hn : (B ∩ Om U).Nonempty
    · exact .inl (Filter.mem_of_superset h1 (d.full h3 (fun z hz => (h2 hz).1) hn))
    · exact .inr (Filter.mem_of_superset h1 fun z hz hz' => hn ⟨z, hz, hz'⟩)
  have hopen : ∀ A : Set ℂ, IsOpen {t | A ∈ 𝓝[O] (M t)} := fun A => isOpen_iff_mem_nhds.2 fun t ht => side_near S.line.cont ht
  have hall : ∀ t ∈ J, Om U ∈ 𝓝[O] (M t) := by
    have h1 : J ⊆ {t | Om U ∈ 𝓝[O] (M t)} := by
      refine hJ.isPreconnected.subset_left_of_subset_union (hopen _) (hopen (Om U)ᶜ) ?_ hcol ⟨t₀, ht₀, ?_⟩
      · refine disjoint_left.2 fun t h1 h2 => ?_
        have := S.neBot t
        obtain ⟨z, h3, h4⟩ := Filter.nonempty_of_mem (Filter.inter_mem (show Om U ∈ 𝓝[O] (M t) from h1) (show (Om U)ᶜ ∈ 𝓝[O] (M t) from h2))
        exact h4 h3
      · exact (hcol t₀ ht₀).resolve_right fun h1 => h0 h1
    exact h1
  have hlim := fun t (ht : t ∈ J) => (S.acc (hall t ht)).lim h (pk_Pk _) (out_pt fun hz => d.off _ hz (hE t ht))
  choose! b hb1 hb2 hb3 using hlim
  refine ⟨b, fun t ht => ⟨hall t ht, hb1 t ht, hb3 t ht⟩, ?_, fun t ht t' ht' e => ?_⟩
  · exact limit_cont (F := fun t => 𝓝[O] (M t)) (fun t _ => S.neBot t) hb1 fun t _ A hA => (side_near S.line.cont hA).filter_mono nhdsWithin_le_nhds
  · have h1 := (hb3 t ht).symm.trans ((congrArg (imp f s) e).trans (hb3 t' ht'))
    exact S.line.inj (pk_injective (OnePoint.coe_injective h1))

/-- Points near a point of a line which are on the line have near times. -/
theorem line_near (hM : ProperLine M) (t : ℝ) {J : Set ℝ} (hJ : J ∈ 𝓝 t) : ∃ V ∈ 𝓝 (M t), ∀ t', M t' ∈ V → t' ∈ J := by
  obtain ⟨T₁, T₂, hT⟩ := hM.bounded_pre ((M t).re - 1) ((M t).re + 1)
  have hK : IsCompact (M '' (Icc T₁ T₂ \ interior J)) := (isCompact_Icc.diff isOpen_interior).image hM.cont
  refine ⟨(M '' (Icc T₁ T₂ \ interior J))ᶜ ∩ {z | z.re ∈ Ioo ((M t).re - 1) ((M t).re + 1)}, Filter.inter_mem (hK.isClosed.isOpen_compl.mem_nhds ?_) ?_, ?_⟩
  · rintro ⟨t', ht', e⟩
    exact ht'.2 (hM.inj e ▸ mem_interior_iff_mem_nhds.2 hJ)
  · exact (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds ⟨by linarith, by linarith⟩
  · rintro t' ⟨h1, h2⟩
    by_contra hn
    exact h1 ⟨t', ⟨hT t' (Ioo_subset_Icc_self h2), fun h3 => hn (interior_subset h3)⟩, rfl⟩

/-- **The two sides of a line in `E` have different limits.** -/
theorem no_both (h : Chart U s f) (d : Dom U E) (S : Sd M O O') {t : ℝ} (hE : ∀ᶠ t' in 𝓝 t, M t' ∈ E) {F G : Filter ℂ} [F.NeBot] [G.NeBot]
    {x : ℝ} (hx : imp f s x = pt (pk (M t))) (hF : Tendsto (psi f s) F (𝓝 (x : ℂ))) (hG : Tendsto (psi f s) G (𝓝 (x : ℂ)))
    (hFO : O ∩ Om U ∈ F) (hGO : O' ∩ Om U ∈ G) : False := by
  have hp : f (cpt x) ≠ pole := fun hp => by
    unfold imp at hx
    rw [ite_eq_left hp] at hx
    exact N29_5Fin.one_notMem_Diam (OnePoint.coe_injective hx ▸ pk_mem _)
  have hxM : lift f s x = M t := by
    unfold imp at hx
    rw [ite_eq_right hp] at hx
    exact pk_injective (OnePoint.coe_injective hx)
  obtain ⟨V, hV, hVt⟩ := line_near S.line t hE
  have hc := h.lift_cont (x : ℂ) ⟨by simp, by rw [N45_1Fin.cis_eq]; exact hp⟩
  rw [ContinuousWithinAt, hxM] at hc
  obtain ⟨ρ, hρ, h1⟩ := Metric.mem_nhdsWithin_iff.1 (hc hV)
  set Q := H ∩ ball (x : ℂ) ρ with hQ
  have hQV : ∀ z ∈ Q, lift f s z ∈ V := fun z hz => h1 ⟨hz.2, le_of_lt hz.1, h.fin_D (exp_D hz.1)⟩
  have hQc : IsPreconnected (lift f s '' Q) :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected.image _ ((lift_diff h).continuousOn.mono inter_subset_left)
  have hmem : ∀ {z}, z ∈ Om U → psi f s z ∈ ball (x : ℂ) ρ → z ∈ lift f s '' Q := fun {z} hz hz' => ⟨_, ⟨psi_mem h hz, hz'⟩, lift_psi h hz⟩
  obtain ⟨z, hz1, hz2⟩ := ((hF.eventually (ball_mem_nhds _ hρ)).and hFO).exists
  obtain ⟨w, hw1, hw2⟩ := ((hG.eventually (ball_mem_nhds _ hρ)).and hGO).exists
  have hsub : ¬ lift f s '' Q ⊆ O ∪ O' := fun hs => by
    have h2 := hQc.subset_left_of_subset_union S.op S.op' S.disj hs ⟨z, hmem hz2.2 hz1, hz2.1⟩
    exact disjoint_left.1 S.disj (h2 (hmem hw2.2 hw1)) hw2.1
  obtain ⟨y, hy, hyO⟩ := not_subset.1 hsub
  rw [S.cov, mem_compl_iff, not_not] at hyO
  obtain ⟨t', rfl⟩ := hyO
  obtain ⟨v, hv, e⟩ := hy
  exact d.off _ (e ▸ lift_mem h hv.1) (hVt t' (e ▸ hQV v hv))

end IGBlueprint.Lib.N53_2Fin
