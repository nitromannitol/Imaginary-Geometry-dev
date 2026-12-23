import IGBlueprint.Lib.N53_2FinSho

/-!
# Node 53.2: the foot of a line

`Flk`: the end of the flank at the foot `m` of the line `M`: a conformal image of the half-plane on the side `O'` of the line, which has the points of the
line before the foot on its boundary. `Flk.start`: the boundary function of the line on the other side begins with the last value of the flank.
`up_of`, `down_of`: its direction, since the values of the flank are not taken again.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N45_1Fin (Chart lift)
open IGBlueprint.Lib.N29_5Fin (Diam pk pk_mem continuous_pk pk_injective)

variable {U : Window} {s : ℝ} {f : SphereMap} {E : Set ℂ} {M : ℝ → ℂ} {O O' : Set ℂ}

/-- The two limits along accesses which small connected sets join are equal. -/
theorem lim_eq (h : Chart U s f) {q : ℂ} (hq : q ∈ Pk) (hb : expPacked (pt q) ∉ onSphere U) {F G : Filter ℂ} {x y : ℂ}
    (hx : Tendsto (psi f s) F (𝓝 x)) (hy : Tendsto (psi f s) G (𝓝 y))
    (hj : ∀ δ > 0, ∃ S, IsPreconnected S ∧ S ⊆ Om U ∧ (∀ Z ∈ S, pk Z ∈ ball q δ) ∧ (∃ᶠ Z in F, Z ∈ S) ∧ ∃ᶠ Z in G, Z ∈ S) : x = y := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨δ, hδ, h1⟩ := close h hq hb hε
  obtain ⟨S, a, b, c, d, e⟩ := hj δ hδ
  rw [dist_eq_norm]
  exact (h1 S F G x y a b c hx hy d e).le

/-- Two connected sets with a common limit point. -/
theorem link {S T : Set ℂ} {p : ℂ} (hS : IsPreconnected S) (hT : IsPreconnected T) (h1 : p ∈ closure S) (h2 : p ∈ closure T) :
    IsPreconnected (insert p (S ∪ T)) := by
  have e : insert p (S ∪ T) = insert p S ∪ insert p T := by rw [insert_union_distrib]
  rw [e]
  exact (hS.subset_closure (subset_insert _ _) (insert_subset h1 subset_closure)).union p (mem_insert _ _) (mem_insert _ _)
    (hT.subset_closure (subset_insert _ _) (insert_subset h2 subset_closure))

/-- **The end of the flank at the foot of a line.** -/
structure Flk (U : Window) (f : SphereMap) (s : ℝ) (M : ℝ → ℂ) (O' : Set ℂ) (Ψ : ℂ → ℂ) (e m X : ℝ) : Prop where
  cont : ContinuousOn Ψ H
  dom : ∀ z ∈ H, Ψ z ∈ O' ∩ Om U
  tend : Tendsto Ψ (𝓝[H] (e : ℂ)) (𝓝 (M m))
  lim : Tendsto (psi f s ∘ Ψ) (𝓝[H] (e : ℂ)) (𝓝 (X : ℂ))
  near : ∀ ρ > 0, ∀ᶠ t in 𝓝[<] m, M t ∈ closure (Ψ '' (H ∩ ball (e : ℂ) ρ))

variable {Ψ : ℂ → ℂ} {e m X : ℝ}

theorem half_conn (e ρ : ℝ) : IsPreconnected (H ∩ ball (e : ℂ) ρ) := ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected

theorem Flk.conn (k : Flk U f s M O' Ψ e m X) (ρ : ℝ) : IsPreconnected (Ψ '' (H ∩ ball (e : ℂ) ρ)) :=
  (half_conn e ρ).image _ (k.cont.mono inter_subset_left)

theorem half_neBot (e : ℝ) : (𝓝[H] (e : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  rw [show closure H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]
  simp

/-- A piece of the flank near the foot. -/
theorem Flk.piece (k : Flk U f s M O' Ψ e m X) {V : Set ℂ} (hV : V ∈ 𝓝 (M m)) : ∃ ρ > 0, Ψ '' (H ∩ ball (e : ℂ) ρ) ⊆ V := by
  obtain ⟨ρ, hρ, h1⟩ := Metric.mem_nhdsWithin_iff.1 (k.tend hV)
  refine ⟨ρ, hρ, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact h1 ⟨hz.2, hz.1⟩

theorem Flk.freq (_k : Flk U f s M O' Ψ e m X) {ρ : ℝ} (hρ : 0 < ρ) {S : Set ℂ} (hS : Ψ '' (H ∩ ball (e : ℂ) ρ) ⊆ S) :
    ∃ᶠ Z in map Ψ (𝓝[H] (e : ℂ)), Z ∈ S := by
  have := half_neBot e
  refine Eventually.frequently (Filter.eventually_map.2 ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds _ hρ)] with z h1 h2 using hS ⟨z, ⟨h1, h2⟩, rfl⟩

theorem Flk.line_mem (k : Flk U f s M O' Ψ e m X) (d : Dom U E) (ho : ∀ᶠ t in 𝓝[<] m, M t ∉ E) : ∀ᶠ t in 𝓝[<] m, M t ∈ Om U := by
  filter_upwards [k.near 1 one_pos, ho] with t h1 h2
  refine d.comp _ (closure_mono ?_ h1) h2
  rintro _ ⟨z, hz, rfl⟩; exact (k.dom z hz.1).2

theorem near_pk {z : ℂ} {δ : ℝ} (hδ : 0 < δ) : pk ⁻¹' ball (pk z) δ ∈ 𝓝 z := continuous_pk.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hδ)

theorem mem_cl_of {S A : Set ℂ} {z : ℂ} (hS : S ∈ 𝓝[A] z) (hz : z ∈ closure A) : z ∈ closure S := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hz
  exact mem_closure_iff_frequently.2 ((show ∀ᶠ y in 𝓝[A] z, y ∈ S from hS).frequently.filter_mono nhdsWithin_le_nhds)

/-- **The boundary function of a line begins with the last value of the flank.** -/
theorem Flk.start (h : Chart U s f) (d : Dom U E) (S : Sd M O O') (k : Flk U f s M O' Ψ e m X) {J : Set ℝ} (hJ : J.OrdConnected) (hm : m ∈ J)
    (hE : ∀ t ∈ J, M t ∈ E) (hN : ∀ t ∈ J, Eᶜ ∈ 𝓝[O] (M t)) (ho : ∀ᶠ t in 𝓝[<] m, M t ∉ E) :
    ∃ b : ℝ → ℝ, (∀ t ∈ J, Om U ∈ 𝓝[O] (M t) ∧ Tendsto (psi f s) (𝓝[O] (M t)) (𝓝 (b t : ℂ)) ∧ imp f s (b t) = pt (pk (M t))) ∧
      ContinuousOn b J ∧ InjOn b J ∧ b m = X := by
  have hin := k.line_mem d ho
  -- a connected collar at the foot, with a point of the line before the foot
  have hcol : ∀ V ∈ 𝓝 (M m), ∃ B ⊆ V ∩ O, IsPreconnected B ∧ B ⊆ Om U ∧ B ∈ 𝓝[O] (M m) ∧ ∀ᶠ t in 𝓝 m, M t ∈ closure B := fun V hV => by
    obtain ⟨B, h1, h2, h3⟩ := S.loc m (Filter.inter_mem (hN m hm) (nhdsWithin_le_nhds hV))
    have h4 : ∀ᶠ t in 𝓝 m, M t ∈ closure B := (side_near S.line.cont h1).mono fun t ht => mem_cl_of ht (S.cl ⟨t, rfl⟩)
    obtain ⟨t, h5, h6⟩ := (hin.and (h4.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.1 h6 _ (isOpen_Om.mem_nhds h5)
    exact ⟨B, fun z hz => ⟨(h2 hz).1.2, (h2 hz).2⟩, h3, d.full h3 (fun z hz => (h2 hz).1.1) ⟨z, hz', hz⟩, h1, h4⟩
  have h0 : ∃ᶠ z in 𝓝[O] (M m), z ∈ Om U := by
    obtain ⟨B, -, -, h1, h2, -⟩ := hcol univ univ_mem
    have := S.neBot m
    exact (show ∀ᶠ z in 𝓝[O] (M m), z ∈ Om U from Filter.mem_of_superset h2 h1).frequently
  obtain ⟨b, h1, h2, h3⟩ := shore_fun h d S hJ hE hN hm h0
  refine ⟨b, h1, h2, h3, Complex.ofReal_injective ?_⟩
  refine lim_eq h (pk_Pk _) (out_pt fun hz => d.off _ hz (hE m hm)) (h1 m hm).2.1 (tendsto_map'_iff.2 k.lim) fun δ hδ => ?_
  have hV := near_pk (z := M m) hδ
  obtain ⟨B, b1, b2, b3, b4, b5⟩ := hcol _ hV
  obtain ⟨ρ, hρ, c1⟩ := k.piece hV
  have hV' : ∀ᶠ t in 𝓝[<] m, M t ∈ pk ⁻¹' ball (pk (M m)) δ :=
    nhdsWithin_le_nhds (S.line.cont.continuousAt.preimage_mem_nhds hV)
  obtain ⟨t, t1, t2, t3, t4⟩ := (hin.and ((k.near ρ hρ).and (hV'.and (b5.filter_mono nhdsWithin_le_nhds)))).exists
  refine ⟨_, link (k.conn ρ) b2 t2 t4, ?_, ?_, ?_, ?_⟩
  · refine insert_subset t1 (union_subset ?_ b3)
    rintro _ ⟨z, hz, rfl⟩; exact (k.dom z hz.1).2
  · rintro Z (rfl | hZ | hZ)
    · exact t3
    · exact c1 hZ
    · exact (b1 hZ).1
  · have := S.neBot m
    exact (show ∀ᶠ z in 𝓝[O] (M m), z ∈ insert (M t) (Ψ '' (H ∩ ball (e : ℂ) ρ) ∪ B) from
      Filter.mem_of_superset b4 fun z hz => .inr (.inr hz)).frequently
  · exact k.freq hρ fun z hz => .inr (.inl hz)

/-- The values of the flank are not taken on the other side of the line. -/
theorem no_flank (h : Chart U s f) (d : Dom U E) (S : Sd M O O') {t x : ℝ} (hE : ∀ᶠ t' in 𝓝 t, M t' ∈ E) (hO : Om U ∈ 𝓝[O] (M t))
    (hx : Tendsto (psi f s) (𝓝[O] (M t)) (𝓝 (x : ℂ))) (hi : imp f s x = pt (pk (M t)))
    (hG : ∃ G : Filter ℂ, G.NeBot ∧ O' ∩ Om U ∈ G ∧ Tendsto (psi f s) G (𝓝 (x : ℂ))) : False := by
  obtain ⟨G, g1, g2, g3⟩ := hG
  have := S.neBot t
  exact no_both h d S hE hi hx g3 (Filter.inter_mem self_mem_nhdsWithin hO) g2

variable {b : ℝ → ℝ} {v : ℝ}

/-- A continuous injective function on `[m, v)` has one direction. -/
theorem dir (hb : ContinuousOn b (Ico m v)) (hi : InjOn b (Ico m v)) : StrictMonoOn b (Ico m v) ∨ StrictAntiOn b (Ico m v) := by
  have hs : ∀ {t}, t < v → Icc m t ⊆ Ico m v := fun {t} ht x hx => ⟨hx.1, hx.2.trans_lt ht⟩
  have hd : ∀ t, m < t → t < v → StrictMonoOn b (Icc m t) ∨ StrictAntiOn b (Icc m t) := fun t h1 h2 =>
    (hb.mono (hs h2)).strictMonoOn_of_injOn_Icc' h1.le (hi.mono (hs h2))
  by_cases hm : ∃ c, m < c ∧ c < v ∧ StrictMonoOn b (Icc m c)
  · obtain ⟨c, c1, c2, c3⟩ := hm
    left
    intro x hx y hy hxy
    set t := max c y with ht
    have h1 : m < t := c1.trans_le (le_max_left _ _)
    have h2 : t < v := max_lt c2 hy.2
    refine (hd t h1 h2).elim (fun h => h ⟨hx.1, hxy.le.trans (le_max_right _ _)⟩ ⟨hy.1, le_max_right _ _⟩ hxy) fun h => ?_
    exact absurd (h ⟨le_rfl, h1.le⟩ ⟨c1.le, le_max_left _ _⟩ c1) (c3 ⟨le_rfl, c1.le⟩ ⟨c1.le, le_rfl⟩ c1).not_gt
  · right
    intro x hx y hy hxy
    have h1 := hx.1.trans_lt hxy
    exact ((hd y h1 hy.2).resolve_left fun h => hm ⟨y, h1, hy.2, h⟩) ⟨hx.1, hxy.le⟩ ⟨hy.1, le_rfl⟩ hxy

theorem up_of (hv : m < v) (hb : ContinuousOn b (Ico m v)) (hi : InjOn b (Ico m v)) (hf : ∀ᶠ x in 𝓝[<] (b m), ∀ t ∈ Ioo m v, b t ≠ x) :
    StrictMonoOn b (Ico m v) := by
  refine (dir hb hi).resolve_right fun ha => ?_
  have hm : m ∈ Ico m v := ⟨le_rfl, hv⟩
  have h1 : Tendsto b (𝓝[>] m) (𝓝[<] (b m)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((hb m hm).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hv)).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hv] with t ht using ha hm ⟨ht.1.le, ht.2⟩ ht.1
  obtain ⟨t, h2, h3⟩ := ((h1.eventually hf).and (Ioo_mem_nhdsGT hv)).exists
  exact h2 t h3 rfl

theorem down_of (hv : m < v) (hb : ContinuousOn b (Ico m v)) (hi : InjOn b (Ico m v)) (hf : ∀ᶠ x in 𝓝[>] (b m), ∀ t ∈ Ioo m v, b t ≠ x) :
    StrictAntiOn b (Ico m v) := by
  refine (dir hb hi).resolve_left fun ha => ?_
  have hm : m ∈ Ico m v := ⟨le_rfl, hv⟩
  have h1 : Tendsto b (𝓝[>] m) (𝓝[>] (b m)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((hb m hm).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hv)).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hv] with t ht using ha hm ⟨ht.1.le, ht.2⟩ ht.1
  obtain ⟨t, h2, h3⟩ := ((h1.eventually hf).and (Ioo_mem_nhdsGT hv)).exists
  exact h2 t h3 rfl

end IGBlueprint.Lib.N53_2Fin
