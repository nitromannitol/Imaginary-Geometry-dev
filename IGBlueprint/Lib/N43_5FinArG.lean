import IGBlueprint.Lib.N43_5FinArL

/-!
# Node 43.5: the components left by a stopped chord

`Chd η S D`: a simple curve `η` in the closed half-plane, from a real point to a real point (time `S`), with the decreasing family
`D` of the domains that are still in front of it. `chord_chart`: a component `V` of the complement of the curve has a chart such
that all finite real points `x ∈ J` (`J` finite) are bank points of the complement of `η [0, q]`, for one time `q < S` with
`V ⊆ D q`. (The pole is put at the point where `V` is closed.) The time `q` is rational, or zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped Real NNReal

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N30_2Fin
open IGBlueprint.Lib.N34_5Fin (rmob rmob_pt rmob_pole rmob_half)
open IGBlueprint.Lib.N34_5FinDsk (mob hasDeriv_mob)

/-- **A chart with a given boundary point at the pole.** -/
theorem chart_at {F : Region} (hF : IsClosed F) (hc : IsConnected F) (hn : F.Nontrivial) (hl : SphereRiemann.LocConn F) {p : Sph}
    (hp : IsConnected (F \ {p})) {V : Set ℂ} (hU : IsComp Fᶜ (pt '' V)) :
    ∃ f : SphereMap, Extended f half (pt '' V) ∧ ∀ x : ℝ, f (realPt x) ≠ p := by
  obtain ⟨g, hg⟩ := SphereRiemann.exists_extended hF.isCompact hc hn (SphereRiemann.locallyConnectedSpace_of_locConn hl) hU
  have hle : (accesses g p).encard ≤ 1 := by
    have h := SectorSeparation.accesses_le hF hU hg p (by rw [N15_3Acc.componentsOf_eq hp]; exact finite_singleton _)
    rwa [N15_3Acc.componentsOf_eq hp, encard_singleton] at h
  obtain ⟨l, hl, hs⟩ : ∃ l : ℂ, ‖l‖ = 1 ∧ ∀ u ∈ accesses g p, u = pt l := by
    by_cases h : (accesses g p).Nonempty
    · obtain ⟨u, hu⟩ := h
      obtain ⟨l, hl, rfl⟩ := hu.1
      exact ⟨l, by simpa [circle] using hl, fun v hv => encard_le_one_iff.1 hle v _ hv hu⟩
    · exact ⟨1, norm_one, fun u hu => absurd ⟨u, hu⟩ h⟩
  have hl0 : l ≠ 0 := by
    rintro rfl
    simp at hl
  set T := rmob Complex.I l I_mem_H hl0 with hT
  refine ⟨g ∘ T, HydroBdry.extended_comp hg (rmob_half I_mem_H hl hl0) HydroBdry.isRegion_half' ?_, fun x hx => ?_⟩
  · intro w hw
    have hw' : w ∈ H := N6_6.mem_of_pt_mem_half hw
    refine ⟨_, rmob_pt I_mem_H hl0 (le_of_lt hw'), ?_⟩
    refine ((hasDeriv_mob I_mem_H (le_of_lt hw')).differentiableAt.const_mul l).congr_of_eventuallyEq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hw'] with v hv
    show value (rmob Complex.I l I_mem_H hl0 (pt v)) = _
    rw [rmob_pt I_mem_H hl0 (le_of_lt hv)]
    rfl
  · have h1 : T (realPt x) = pt (l * mob Complex.I x) := rmob_pt I_mem_H hl0 (by simp)
    have h2 : T (realPt x) ∈ accesses g p := by
      refine ⟨?_, hx⟩
      rw [h1]
      refine mem_image_of_mem pt ?_
      simp only [circle, mem_sphere_iff_norm, sub_zero, norm_mul, hl, norm_mob_real I_mem_H, mul_one]
    have h3 : T (realPt x) = T pole := (hs _ h2).trans (rmob_pole I_mem_H hl0).symm
    exact OnePoint.coe_ne_infty _ (T.injective h3)

/-- A stopped chord, with the domains in front of it. -/
structure Chd (η : ℝ≥0 → ℂ) (S : ℝ≥0) (D : ℝ≥0 → Set ℂ) : Prop where
  cont : Continuous η
  inj : InjOn η (Icc 0 S)
  pos : 0 < S
  left : (η 0).im = 0
  right : (η S).im = 0
  sub : ∀ u, D u ⊆ H
  zero : D 0 = H
  anti : ∀ u v, u ≤ v → D v ⊆ D u
  comp : ∀ u, 0 < u → u ≤ S → IsComp (H \ η '' Icc 0 u) (D u)
  clos : ∀ u t, u ≤ t → t ≤ S → η t ∈ closure (D u)

namespace Chd

variable {η : ℝ≥0 → ℂ} {S : ℝ≥0} {D : ℝ≥0 → Set ℂ}

/-- The piece from `u` to `v` as a curve. -/
def piece (c : Chd η S D) (u v : ℝ≥0) : Curve :=
  Curve.ofRaw ⟨fun t => pt (η (u + (t : ℝ).toNNReal * (v - u))), OnePoint.continuous_coe.comp (c.cont.comp (by fun_prop))⟩

theorem trace_piece (c : Chd η S D) {u v : ℝ≥0} (h : u ≤ v) : (c.piece u v).trace = pt '' (η '' Icc u v) := by
  unfold piece
  rw [N19_2.trace_ofRaw]
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨_, ⟨_, ⟨le_self_add, ?_⟩, rfl⟩, rfl⟩
    have h1 : (t : ℝ).toNNReal ≤ 1 := by simpa using t.2.2
    calc u + (t : ℝ).toNNReal * (v - u) ≤ u + 1 * (v - u) := by gcongr
      _ = v := by rw [one_mul, add_tsub_cancel_of_le h]
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    rcases h.eq_or_lt with h0 | h0
    · refine ⟨0, ?_⟩
      show pt (η _) = _
      have : s = u := le_antisymm (hs.2.trans h0.symm.le) hs.1
      simp [this]
    · have h2 : (0 : ℝ≥0) < v - u := tsub_pos_of_lt h0
      refine ⟨⟨((s - u) / (v - u) : ℝ≥0), NNReal.coe_nonneg _, ?_⟩, ?_⟩
      · exact_mod_cast (div_le_one h2).2 (tsub_le_tsub_right hs.2 u)
      · show pt (η (u + (((s - u) / (v - u) : ℝ≥0) : ℝ).toNNReal * (v - u))) = _
        rw [Real.toNNReal_coe, div_mul_cancel₀ _ h2.ne', add_tsub_cancel_of_le hs.1]

theorem finite_piece (c : Chd η S D) {u v : ℝ≥0} (h : u ≤ v) : (c.piece u v).finiteTrace = η '' Icc u v := by
  ext z
  show pt z ∈ (c.piece u v).trace ↔ _
  rw [c.trace_piece h]
  exact OnePoint.coe_injective.mem_set_image

/-- The real line, the pole and the lower half-plane, with the curve. -/
def wall (η : ℝ≥0 → ℂ) (S : ℝ≥0) : Region := halfᶜ ∪ pt '' (η '' Icc 0 S)

theorem compl_wall : (wall η S)ᶜ = pt '' (H \ η '' Icc 0 S) := by
  unfold wall
  rw [compl_union, compl_compl]
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    exact ⟨z, ⟨hz, fun h' => h (mem_image_of_mem _ h')⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z, hz.1, rfl⟩, ?_⟩
    rintro ⟨y, hy, he⟩
    exact hz.2 (OnePoint.coe_injective he ▸ hy)

theorem isClosed_wall (c : Chd η S D) : IsClosed (wall η S) :=
  N15_3Acc.isClosed_compl_half.union ((isCompact_Icc.image c.cont).image OnePoint.continuous_coe).isClosed

theorem locConn_wall (c : Chd η S D) : SphereRiemann.LocConn (wall η S) := by
  unfold wall
  rw [← c.trace_piece c.pos.le]
  exact HydroTrack.locConn_union N15_3Acc.isClosed_compl_half (isClosed_trace' _) N15_3Acc.locConn_compl_half
    (N77_3Fin.locConn_trace _)

theorem real_compl {z : ℂ} (h : z.im = 0) : pt z ∈ halfᶜ := N15_3Acc.mem_compl_half.2 h.le

theorem conn_wall (c : Chd η S D) : IsConnected (wall η S) :=
  N15_3Acc.isConnected_compl_half.union ⟨_, real_compl c.left, mem_image_of_mem _ (mem_image_of_mem _ ⟨le_rfl, c.pos.le⟩)⟩
    (((isConnected_Icc c.pos.le).image _ c.cont.continuousOn).image _ OnePoint.continuous_coe.continuousOn)

theorem nontrivial_wall : (wall η S).Nontrivial := by
  refine ⟨pt 0, .inl (real_compl rfl), pole, .inl N15_3Acc.pole_mem_compl_half, OnePoint.coe_ne_infty _⟩

theorem im_nonneg (c : Chd η S D) {t : ℝ≥0} (ht : t ≤ S) : 0 ≤ (η t).im := by
  have h := closure_mono (c.sub 0) (c.clos 0 t bot_le ht)
  have h1 : closure H ⊆ {z : ℂ | 0 ≤ z.im} :=
    closure_minimal (fun z hz => (show 0 < z.im from hz).le) (isClosed_le continuous_const Complex.continuous_im)
  exact h1 h

/-- **No point of the curve cuts the wall.** -/
theorem conn_diff (c : Chd η S D) {t : ℝ≥0} (ht : t ≤ S) : IsConnected (wall η S \ {pt (η t)}) := by
  have hA : IsConnected (halfᶜ \ {pt (η t)}) := by
    rcases (c.im_nonneg ht).eq_or_lt with h | h
    · have e : pt (η t) = realPt (η t).re := by
        unfold realPt
        congr 1
        exact Complex.ext (by simp) (by simp [← h])
      rw [e]
      exact N15_3Acc.isConnected_compl_half_diff _
    · rw [sdiff_singleton_eq_self (show pt (η t) ∉ halfᶜ from fun h' => h' ⟨_, h, rfl⟩)]
      exact N15_3Acc.isConnected_compl_half
  have hne : ∀ {s : ℝ≥0}, s ≤ S → s ≠ t → pt (η s) ≠ pt (η t) := fun hs h1 h2 =>
    h1 (c.inj ⟨bot_le, hs⟩ ⟨bot_le, ht⟩ (OnePoint.coe_injective h2))
  have hcl : ContinuousOn (fun s => pt (η s)) univ := (OnePoint.continuous_coe.comp c.cont).continuousOn
  -- the two parts of the curve
  have h1 : IsConnected ((halfᶜ \ {pt (η t)}) ∪ (fun s => pt (η s)) '' Iio t) := by
    rcases (bot_le : (0 : ℝ≥0) ≤ t).eq_or_lt with h | h
    · have e : Iio t = ∅ := by rw [← h]; exact Iio_bot
      rw [e, image_empty, union_empty]
      exact hA
    · refine hA.union ⟨pt (η 0), ⟨real_compl c.left, hne bot_le h.ne⟩, mem_image_of_mem _ h⟩ ?_
      exact ⟨⟨_, mem_image_of_mem _ h⟩, (isPreconnected_Iio.image _ (hcl.mono (subset_univ _)))⟩
  have h2 : IsConnected (((halfᶜ \ {pt (η t)}) ∪ (fun s => pt (η s)) '' Iio t) ∪ (fun s => pt (η s)) '' Ioc t S) := by
    rcases ht.eq_or_lt with h | h
    · rw [h, Ioc_self, image_empty, union_empty]
      rwa [h] at h1
    · refine h1.union ⟨pt (η S), .inl ⟨real_compl c.right, hne le_rfl h.ne'⟩, mem_image_of_mem _ ⟨h, le_rfl⟩⟩ ?_
      exact (isConnected_Ioc h).image _ (hcl.mono (subset_univ _))
  convert h2 using 1
  ext p
  constructor
  · rintro ⟨h3 | ⟨_, ⟨s, hs, rfl⟩, rfl⟩, h4⟩
    · exact .inl (.inl ⟨h3, h4⟩)
    · rcases lt_trichotomy s t with h5 | h5 | h5
      · exact .inl (.inr ⟨s, h5, rfl⟩)
      · exact absurd (by rw [h5]; rfl) h4
      · exact .inr ⟨s, ⟨h5, hs.2⟩, rfl⟩
  · rintro ((h3 | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact ⟨.inl h3.1, h3.2⟩
    · exact ⟨.inr ⟨_, ⟨s, ⟨bot_le, (le_of_lt hs).trans ht⟩, rfl⟩, rfl⟩, hne ((le_of_lt hs).trans ht) (ne_of_lt hs)⟩
    · exact ⟨.inr ⟨_, ⟨s, ⟨bot_le, hs.2⟩, rfl⟩, rfl⟩, hne hs.2 (ne_of_gt hs.1)⟩

/-- **After it is closed the curve does not come back to a component.** -/
theorem miss (c : Chd η S D) {V : Set ℂ} (hV : IsComp (H \ η '' Icc 0 S) V) {u t : ℝ≥0} (hu : 0 < u) (hut : u < t) (ht : t ≤ S)
    (hVu : ¬ V ⊆ D u) : η t ∉ closure V := by
  intro hcl
  have hVs : V ⊆ H \ η '' Icc 0 S := SphereTopology.isComp_subset hV
  have hVc : IsPreconnected V := by
    obtain ⟨z, -, rfl⟩ := hV
    exact isPreconnected_connectedComponentIn
  have huS := hut.le.trans ht
  have hmono : H \ η '' Icc 0 S ⊆ H \ η '' Icc 0 u := sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right huS))
  -- a connected set off the past which meets the domain is inside
  have hin : ∀ {Q : Set ℂ}, IsPreconnected Q → Q ⊆ H \ η '' Icc 0 u → (Q ∩ D u).Nonempty → Q ⊆ D u := by
    intro Q hQ hQs ⟨y, hy, hyD⟩
    obtain ⟨z, hz, e⟩ := c.comp u hu huS
    rw [e] at hyD ⊢
    rw [connectedComponentIn_eq hyD]
    exact hQ.subset_connectedComponentIn hy hQs
  have hclosed : IsClosed (η '' Icc 0 u) := (isCompact_Icc.image c.cont).isClosed
  have hnot : η t ∉ η '' Icc 0 u := by
    rintro ⟨s, hs, he⟩
    exact (hs.2.trans_lt hut).ne (c.inj ⟨bot_le, hs.2.trans huS⟩ ⟨bot_le, ht⟩ he)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl _ hnot
  have hN : IsPreconnected (H ∩ ball (η t) ε) :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  have hNs : H ∩ ball (η t) ε ⊆ H \ η '' Icc 0 u := fun y hy => ⟨hy.1, hb hy.2⟩
  obtain ⟨y, hy1, hy2⟩ := Metric.mem_closure_iff.1 (c.clos u t hut.le ht) ε hε
  have h1 : H ∩ ball (η t) ε ⊆ D u := hin hN hNs ⟨y, ⟨c.sub u hy1, by rw [mem_ball, dist_comm]; exact hy2⟩, hy1⟩
  obtain ⟨v, hv1, hv2⟩ := Metric.mem_closure_iff.1 hcl ε hε
  exact hVu (hin hVc (hVs.trans hmono) ⟨v, hv1, h1 ⟨(hVs hv1).1, by rw [mem_ball, dist_comm]; exact hv2⟩⟩)

/-- **The chart of a component left by a stopped chord.** -/
theorem chord_chart (c : Chd η S D) {V : Set ℂ} (hV : IsComp (H \ η '' Icc 0 S) V) :
    ∃ f : SphereMap, Extended f half (pt '' V) ∧ ∀ J : Finset ℝ, ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ).toNNReal < S ∧ V ⊆ D (q : ℝ).toNNReal ∧
      ∀ x ∈ J, Bank (H \ η '' Icc 0 (q : ℝ).toNNReal) (localCoord f) x := by
  have hVs : V ⊆ H \ η '' Icc 0 S := SphereTopology.isComp_subset hV
  set A : Set ℝ≥0 := {u | u ≤ S ∧ V ⊆ D u} with hA
  have hA0 : (0 : ℝ≥0) ∈ A := ⟨bot_le, by rw [c.zero]; exact hVs.trans sdiff_subset⟩
  have hAb : BddAbove A := ⟨S, fun u hu => hu.1⟩
  set τ := sSup A with hτ
  have hτS : τ ≤ S := csSup_le ⟨0, hA0⟩ fun u hu => hu.1
  have hU : IsComp (wall η S)ᶜ (pt '' V) := by rw [compl_wall]; exact isComp_pt hV
  obtain ⟨f, hf, hfτ⟩ := chart_at c.isClosed_wall c.conn_wall nontrivial_wall c.locConn_wall (c.conn_diff hτS) hU
  refine ⟨f, hf, fun J => ?_⟩
  -- the boundary values miss the later part of the curve
  have h1 : ∀ x : ℝ, ∀ t ∈ Icc τ S, f (realPt x) ≠ pt (η t) := by
    intro x t ht he
    rcases ht.1.eq_or_lt with h | h
    · exact hfτ x (by rw [he, ← h])
    · obtain ⟨u, hu1, hu2⟩ := exists_between h
      have hnu : ¬ V ⊆ D u := fun h' => not_le.2 hu1 (le_csSup hAb ⟨hu2.le.trans ht.2, h'⟩)
      refine c.miss hV (bot_le.trans_lt hu1) hu2 ht.2 hnu ?_
      have h2 : f (realPt x) ∈ closure (pt '' V) := by
        rw [N77_3Fin.closure_eq hf]
        exact mem_image_of_mem _ (N13_1Fin.realPt_mem x)
      rw [he] at h2
      have h3 := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.closure_eq_preimage_closure_image V
      rw [h3]
      exact h2
  -- one time for the finite set
  have h2 : ∀ x : ℝ, ∃ δ : ℝ≥0, 0 < δ ∧ ∀ t ≤ S, τ ≤ t + δ → f (realPt x) ≠ pt (η t) := by
    intro x
    by_contra hcon
    push Not at hcon
    have hcpt : IsCompact {t : ℝ≥0 | t ≤ S ∧ pt (η t) = f (realPt x)} := by
      refine isCompact_Icc.of_isClosed_subset (s := Icc 0 S) ?_ fun t ht => ⟨bot_le, ht.1⟩
      exact (isClosed_le continuous_id continuous_const).inter
        (isClosed_singleton.preimage (OnePoint.continuous_coe.comp c.cont))
    obtain ⟨t₀, ht₀, -⟩ := hcon 1 one_pos
    have hne : {t : ℝ≥0 | t ≤ S ∧ pt (η t) = f (realPt x)}.Nonempty := by
      obtain ⟨t, h3, -, h4⟩ := hcon 1 one_pos
      exact ⟨t, h3, h4.symm⟩
    obtain ⟨m, hm, hmax⟩ := hcpt.exists_isGreatest hne
    have hmτ : m < τ := not_le.1 fun h => h1 x m ⟨h, hm.1⟩ hm.2.symm
    obtain ⟨t, h3, h4, h5⟩ := hcon ((τ - m) / 2) (by
      have := tsub_pos_of_lt hmτ
      positivity)
    have h6 : t ≤ m := hmax ⟨h3, h5.symm⟩
    have h7 : τ ≤ m + (τ - m) / 2 := h4.trans (by gcongr)
    have h8 : (τ : ℝ) ≤ m + (τ - m) / 2 := by
      have := NNReal.coe_le_coe.2 h7
      rwa [NNReal.coe_add, NNReal.coe_div, NNReal.coe_sub hmτ.le, NNReal.coe_ofNat] at this
    have h9 : (m : ℝ) < τ := NNReal.coe_lt_coe.2 hmτ
    linarith
  choose δ hδ hδ2 using h2
  obtain ⟨d, hd, hdJ⟩ : ∃ d : ℝ≥0, 0 < d ∧ ∀ x ∈ J, d ≤ δ x := by
    by_cases hJ : J.Nonempty
    · exact ⟨J.inf' hJ δ, (Finset.lt_inf'_iff hJ).2 fun x _ => hδ x, fun x hx => Finset.inf'_le _ hx⟩
    · exact ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ hJ⟩
  obtain ⟨q, hq0, hqS, hqD, hqd⟩ : ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ).toNNReal < S ∧ V ⊆ D (q : ℝ).toNNReal ∧ τ ≤ (q : ℝ).toNNReal + d := by
    rcases (bot_le : (0 : ℝ≥0) ≤ τ).eq_or_lt with h | h
    · exact ⟨0, le_rfl, by simpa using c.pos, by simpa using hA0.2, by rw [← h]; exact bot_le⟩
    · obtain ⟨u, hu, hu2⟩ := exists_lt_of_lt_csSup ⟨0, hA0⟩ (show τ - min d τ < sSup A from
        tsub_lt_self h (lt_min hd h))
      have hu0 : τ - min d τ < u := hu2
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hu0)
      have hq0 : (0 : ℝ) ≤ q := (NNReal.coe_nonneg _).trans hq1.le
      have hqu : (q : ℝ).toNNReal < u := (Real.toNNReal_lt_iff_lt_coe hq0).2 hq2
      refine ⟨q, by exact_mod_cast hq0, hqu.trans_le hu.1, hu.2.trans (c.anti _ _ hqu.le), ?_⟩
      have h3 : τ - min d τ ≤ (q : ℝ).toNNReal := NNReal.le_toNNReal_of_coe_le hq1.le
      exact (tsub_le_iff_right.1 h3).trans (by gcongr; exact min_le_left _ _)
  refine ⟨q, hq0, hqS, hqD, fun x hx => ?_⟩
  set r := (q : ℝ).toNNReal
  have hcov : (c.piece r S).finiteTrace ∪ (c.piece 0 r).finiteTrace = η '' Icc 0 S := by
    rw [c.finite_piece hqS.le, c.finite_piece (u := 0) (v := r) bot_le, ← image_union, union_comm, Icc_union_Icc_eq_Icc (show (0 : ℝ≥0) ≤ r from bot_le) hqS.le]
  have hmiss : f (realPt x) ∉ (c.piece r S).trace := by
    rw [c.trace_piece hqS.le]
    rintro ⟨_, ⟨t, ht, rfl⟩, he⟩
    exact hδ2 x t ht.2 (hqd.trans (add_le_add ht.1 (hdJ x hx))) he.symm
  obtain ⟨ρ, hρ, h⟩ := bank_of_miss (A := c.piece r S) (B := c.piece 0 r) (by rw [hcov]; exact hV) hf hmiss
  refine ⟨ρ, hρ, ?_⟩
  unfold off at h
  rwa [c.finite_piece (u := 0) (v := r) bot_le] at h

end Chd

end IGBlueprint.Lib.N43_5Fin
