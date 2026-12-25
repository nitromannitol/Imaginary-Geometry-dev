import IGBlueprint.Lib.N76_4Rigid

/-!
# Node 76.5: gluing discs hung on a curve, on a part of the sphere

`N76_4Rigid.glue` with the closed half plane replaced by arbitrary compact models and the sphere
replaced by the union of the curve and the discs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N76_5Tail

open IGBlueprint
open IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N76_4Rigid (contOn_image)
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- Discs `G n '' H n` with interiors `G n '' I n`, hung on the curve `α`. -/
structure Discs (α : unitInterval → Sph) (J : Set ℕ) (H I : ℕ → Set Sph) (G : ℕ → Sph → Sph) :
    Prop where
  curve : Continuous α
  comp : ∀ n ∈ J, IsCompact (H n)
  sub : ∀ n ∈ J, I n ⊆ H n
  cont : ∀ n ∈ J, ContinuousOn (G n) (H n)
  inj : ∀ n ∈ J, InjOn (G n) (I n)
  bdry : ∀ n ∈ J, ∀ q ∈ H n, q ∉ I n → G n q ∈ range α
  off : ∀ n ∈ J, ∀ q ∈ I n, G n q ∉ range α
  opn : ∀ n ∈ J, IsOpen (G n '' I n)
  dis : ∀ n ∈ J, ∀ k ∈ J, (G n '' I n ∩ G k '' I k).Nonempty → n = k
  small : ∀ ε > (0 : ℝ), {n ∈ J | ∃ q ∈ H n \ I n, ∃ q' ∈ H n \ I n,
    ε ≤ dist (G n q) (G n q')}.Finite

/-- The compact set covered by the curve and the discs. -/
def body (α : unitInterval → Sph) (J : Set ℕ) (H : ℕ → Set Sph) (G : ℕ → Sph → Sph) : Set Sph :=
  range α ∪ ⋃ n ∈ J, G n '' H n

variable {α α' : unitInterval → Sph} {J : Set ℕ} {H I : ℕ → Set Sph} {G G' : ℕ → Sph → Sph}

theorem Discs.disc_compact (P : Discs α J H I G) {n : ℕ} (hn : n ∈ J) : IsCompact (G n '' H n) :=
  (P.comp n hn).image_of_continuousOn (P.cont n hn)

/-- A connected set which meets a disc and leaves it meets its boundary. -/
theorem Discs.near_bdry (P : Discs α J H I G) {V : Set Sph} (hV : IsPreconnected V) {m : ℕ}
    (hm : m ∈ J) (h1 : (V ∩ G m '' I m).Nonempty) (h2 : ∃ y ∈ V, y ∉ G m '' H m) :
    ∃ q ∈ H m, q ∉ I m ∧ G m q ∈ V := by
  have hcl : closure (G m '' I m) ⊆ G m '' H m :=
    closure_minimal (image_mono (P.sub m hm)) (P.disc_compact hm).isClosed
  by_contra hcon
  push Not at hcon
  have hsub : V ⊆ G m '' I m ∪ (closure (G m '' I m))ᶜ := by
    intro x hx
    by_cases hxc : x ∈ closure (G m '' I m)
    · obtain ⟨q, hq, rfl⟩ := hcl hxc
      by_cases hqh : q ∈ I m
      · exact Or.inl ⟨q, hqh, rfl⟩
      · exact absurd hx (hcon q hq hqh)
    · exact Or.inr hxc
  obtain ⟨y, hyV, hy⟩ := h2
  obtain ⟨x, _, hx1, hx2⟩ := hV _ _ (P.opn m hm) isClosed_closure.isOpen_compl hsub h1
    ⟨y, hyV, fun h => hy (hcl h)⟩
  exact hx2 (subset_closure hx1)

/-- Two families of discs on the same models, matched on the curves, glue to a map continuous on
the body of the first. -/
theorem glueOn (P : Discs α J H I G) (P' : Discs α' J H I G') {h : unitInterval → unitInterval}
    (hh : Continuous h) (hA : ∀ s t, α s = α t → α' (h s) = α' (h t))
    (hm : ∀ n ∈ J, ∀ q ∈ H n, q ∉ I n → ∀ u, G n q = α u → G' n q = α' (h u)) :
    ∃ Φ : Sph → Sph, ContinuousOn Φ (body α J H G) ∧ (∀ u, Φ (α u) = α' (h u)) ∧
      ∀ n ∈ J, ∀ q ∈ H n, Φ (G n q) = G' n q := by
  classical
  let Φ : Sph → Sph := fun z =>
    if hz : z ∈ range α then α' (h hz.choose) else
      if hz' : ∃ n, n ∈ J ∧ ∃ q, q ∈ I n ∧ G n q = z then G' hz'.choose hz'.choose_spec.2.choose else z
  have onCurve : ∀ u, Φ (α u) = α' (h u) := by
    intro u
    have hz : α u ∈ range α := ⟨u, rfl⟩
    simp only [Φ, dif_pos hz]
    exact hA _ _ hz.choose_spec
  have onDisc : ∀ n ∈ J, ∀ q ∈ I n, Φ (G n q) = G' n q := by
    intro n hn q hq
    have hz : G n q ∉ range α := P.off n hn q hq
    have hz' : ∃ m, m ∈ J ∧ ∃ r, r ∈ I m ∧ G m r = G n q := ⟨n, hn, q, hq, rfl⟩
    simp only [Φ, dif_neg hz, dif_pos hz']
    have key : ∀ m r, m ∈ J → r ∈ I m → G m r = G n q → G' m r = G' n q := by
      intro m r hmJ hr e
      have hmn : m = n := P.dis m hmJ n hn ⟨G n q, ⟨r, hr, e⟩, ⟨q, hq, rfl⟩⟩
      subst hmn
      rw [P.inj m hmJ hr hq e]
    exact key _ _ hz'.choose_spec.1 hz'.choose_spec.2.choose_spec.1 hz'.choose_spec.2.choose_spec.2
  have onClosed : ∀ n ∈ J, ∀ q ∈ H n, Φ (G n q) = G' n q := by
    intro n hn q hq
    by_cases hqh : q ∈ I n
    · exact onDisc n hn q hqh
    obtain ⟨u, hu⟩ := P.bdry n hn q hq hqh
    rw [hm n hn q hq hqh u hu.symm, ← hu]
    exact onCurve u
  refine ⟨Φ, ?_, onCurve, onClosed⟩
  have hcurve : ContinuousOn Φ (range α) := by
    rw [← image_univ]
    refine contOn_image isCompact_univ P.curve.continuousOn ?_
    refine ((P'.curve.comp hh).continuousOn).congr fun u _ => ?_
    exact onCurve u
  have hdisc : ∀ n ∈ J, ContinuousOn Φ (G n '' H n) := by
    intro n hn
    refine contOn_image (P.comp n hn) (P.cont n hn) ?_
    exact (P'.cont n hn).congr fun q hq => onClosed n hn q hq
  have cov : ∀ y ∈ body α J H G, y ∉ range α → ∃ n ∈ J, y ∈ G n '' I n := by
    rintro y (hy | hy) hyR
    · exact absurd hy hyR
    obtain ⟨n, hn, q, hq, rfl⟩ := mem_iUnion₂.1 hy
    refine ⟨n, hn, q, ?_, rfl⟩
    by_contra hqI
    exact hyR (P.bdry n hn q hq hqI)
  intro z _
  refine (tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_
  have hgz : (g : Filter Sph) ≤ 𝓝 z := hg.trans nhdsWithin_le_nhds
  have hK : body α J H G ∈ g := hg self_mem_nhdsWithin
  obtain ⟨w, -, hw⟩ := isCompact_univ.ultrafilter_le_nhds (g.map Φ) (by simp)
  have hw' : Tendsto Φ g (𝓝 w) := hw
  have onSet : ∀ s : Set Sph, IsClosed s → ContinuousOn Φ s → s ∈ g → Tendsto Φ g (𝓝 (Φ z)) := by
    intro s hs hc hsg
    have hzs : z ∈ s := hs.closure_eq ▸ mem_closure_iff_ultrafilter.2 ⟨g, hsg, hgz⟩
    exact (hc z hzs).mono_left (le_inf hgz (le_principal_iff.2 hsg))
  by_cases hR : range α ∈ g
  · exact onSet _ (isCompact_range P.curve).isClosed hcurve hR
  by_cases hD : ∃ n ∈ J, G n '' H n ∈ g
  · obtain ⟨n, hn, hng⟩ := hD
    exact onSet _ (P.disc_compact hn).isClosed (hdisc n hn) hng
  push Not at hD
  suffices hwz : w = Φ z by rwa [hwz] at hw'
  have claim : ∀ ε > (0 : ℝ), ∃ u, dist (α u) z < ε ∧ dist (α' (h u)) w < 3 * ε := by
    intro ε hε
    have hF := P'.small ε hε
    obtain ⟨V, hVn, hVc, hVs⟩ :=
      (locallyConnectedSpace_iff_connected_subsets.1 inferInstance) z _ (Metric.ball_mem_nhds z hε)
    obtain ⟨V', hV'n, hV'c, hV's⟩ :=
      (locallyConnectedSpace_iff_connected_subsets.1 inferInstance) w _ (Metric.ball_mem_nhds w hε)
    have hVg : V ∈ g := hgz hVn
    have hV'g : Φ ⁻¹' V' ∈ g := hw' hV'n
    have hFg : (⋃ n ∈ {n ∈ J | ∃ q ∈ H n \ I n, ∃ q' ∈ H n \ I n,
        ε ≤ dist (G' n q) (G' n q')}, G n '' H n) ∉ g := by
      intro hc
      obtain ⟨n, hn, hng⟩ := (Ultrafilter.finite_biUnion_mem_iff hF).1 hc
      exact hD n hn.1 hng
    have hT := inter_mem (inter_mem (inter_mem hVg hV'g) hK)
      (inter_mem (Ultrafilter.compl_mem_iff_notMem.2 hR) (Ultrafilter.compl_mem_iff_notMem.2 hFg))
    obtain ⟨y, ⟨⟨hyV, hyV'⟩, hyK⟩, hyR, hyF⟩ := Ultrafilter.nonempty_of_mem hT
    obtain ⟨m, hmJ, q0, hq0, rfl⟩ := cov y hyK hyR
    have hmF : ¬ ∃ q ∈ H m \ I m, ∃ q' ∈ H m \ I m, ε ≤ dist (G' m q) (G' m q') := by
      intro hc
      refine hyF (mem_biUnion (x := m) ?_ ⟨q0, P.sub m hmJ hq0, rfl⟩)
      exact ⟨hmJ, hc⟩
    obtain ⟨y1, hy1V, hy1⟩ := Ultrafilter.nonempty_of_mem
      (inter_mem hVg (Ultrafilter.compl_mem_iff_notMem.2 (hD m hmJ)))
    obtain ⟨q, hq, hqh, hqV⟩ := P.near_bdry hVc hmJ ⟨_, hyV, q0, hq0, rfl⟩ ⟨y1, hy1V, hy1⟩
    have hpre : Φ ⁻¹' (G' m '' H m) ∩ body α J H G ⊆ G m '' I m ∪ range α := by
      rintro x ⟨hx, hxK⟩
      by_cases hxR : x ∈ range α
      · exact Or.inr hxR
      obtain ⟨k, hkJ, r, hr, rfl⟩ := cov x hxK hxR
      obtain ⟨r', hr', e⟩ := hx
      rw [onDisc k hkJ r hr] at e
      have hr'h : r' ∈ I m := by
        by_contra hc
        exact P'.off k hkJ r hr (e ▸ P'.bdry m hmJ r' hr' hc)
      have hmk : m = k := P'.dis m hmJ k hkJ ⟨G' k r, ⟨r', hr'h, e⟩, ⟨r, hr, rfl⟩⟩
      subst hmk
      exact Or.inl ⟨r, hr, rfl⟩
    have hbig : Φ ⁻¹' (G' m '' H m) ∉ g := by
      intro hc
      rcases Ultrafilter.union_mem_iff.1 (mem_of_superset (inter_mem hc hK) hpre) with h1 | h1
      · exact hD m hmJ (mem_of_superset h1 (image_mono (P.sub m hmJ)))
      · exact hR h1
    obtain ⟨y2, hy2V, hy2⟩ := Ultrafilter.nonempty_of_mem
      (inter_mem hV'g (Ultrafilter.compl_mem_iff_notMem.2 hbig))
    have hyq0 : G' m q0 ∈ V' := by
      rw [← onDisc m hmJ q0 hq0]
      exact hyV'
    obtain ⟨q', hq', hq'h, hq'V⟩ :=
      P'.near_bdry hV'c hmJ ⟨_, hyq0, q0, hq0, rfl⟩ ⟨Φ y2, hy2V, hy2⟩
    obtain ⟨u, hu⟩ := P.bdry m hmJ q hq hqh
    refine ⟨u, ?_, ?_⟩
    · rw [hu]
      exact hVs hqV
    · have e : α' (h u) = G' m q := (hm m hmJ q hq hqh u hu.symm).symm
      have h1 : dist (G' m q) (G' m q') < ε :=
        not_le.1 fun hc => hmF ⟨q, ⟨hq, hqh⟩, q', ⟨hq', hq'h⟩, hc⟩
      have h2 : dist (G' m q') w < ε := hV's hq'V
      have h3 := dist_triangle (G' m q) (G' m q') w
      rw [e]
      linarith
  have hgraph : IsClosed (range fun u => (α u, α' (h u))) :=
    (isCompact_range (P.curve.prodMk (P'.curve.comp hh))).isClosed
  have hmem : (z, w) ∈ closure (range fun u => (α u, α' (h u))) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨u, h1, h2⟩ := claim (ε / 4) (by linarith)
    refine ⟨_, mem_range_self u, ?_⟩
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [dist_comm]
      show dist (α u) z < ε
      linarith
    · rw [dist_comm]
      show dist (α' (h u)) w < ε
      linarith
  rw [hgraph.closure_eq] at hmem
  obtain ⟨u, hu⟩ := hmem
  have h1 : α u = z := congrArg Prod.fst hu
  have h2 : α' (h u) = w := congrArg Prod.snd hu
  rw [← h1, onCurve, h2]

/-- The body is compact. -/
theorem Discs.body_compact (P : Discs α J H I G) : IsCompact (body α J H G) := by
  refine isClosed_closure.isCompact.of_isClosed_subset (isClosed_of_closure_subset ?_)
    subset_closure
  intro z hz
  by_contra hzK
  have hR : z ∉ range α := fun h => hzK (Or.inl h)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isCompact_range P.curve).isClosed.isOpen_compl z hR
  have hF := P.small (ε / 2) (half_pos hε)
  set F := {n ∈ J | ∃ q ∈ H n \ I n, ∃ q' ∈ H n \ I n, ε / 2 ≤ dist (G n q) (G n q')} with hFdef
  have hclosed : IsClosed (⋃ n ∈ F, G n '' H n) :=
    hF.isClosed_biUnion fun n hn => (P.disc_compact hn.1).isClosed
  have hzF : z ∉ ⋃ n ∈ F, G n '' H n := fun h => by
    obtain ⟨n, hn, hzn⟩ := mem_iUnion₂.1 h
    exact hzK (Or.inr (mem_iUnion₂.2 ⟨n, hn.1, hzn⟩))
  obtain ⟨V, hVn, hVc, hVs⟩ :=
    (locallyConnectedSpace_iff_connected_subsets.1 inferInstance) z _
      (inter_mem (Metric.ball_mem_nhds z (show (0:ℝ) < ε / 4 by linarith))
        (hclosed.isOpen_compl.mem_nhds hzF))
  obtain ⟨y, hyV, hyK⟩ := mem_closure_iff_nhds.1 hz V hVn
  have hyR : y ∉ range α := fun h =>
    hball (Metric.ball_subset_ball (by linarith) (hVs hyV).1) h
  rcases hyK with h | h
  · exact hyR h
  obtain ⟨m, hmJ, q0, hq0, rfl⟩ := mem_iUnion₂.1 h
  have hq0I : q0 ∈ I m := by
    by_contra hc
    exact hyR (P.bdry m hmJ q0 hq0 hc)
  have hzm : z ∉ G m '' H m := fun h => hzK (Or.inr (mem_iUnion₂.2 ⟨m, hmJ, h⟩))
  obtain ⟨q, hq, hqI, hqV⟩ := P.near_bdry hVc hmJ ⟨_, hyV, q0, hq0I, rfl⟩
    ⟨z, mem_of_mem_nhds hVn, hzm⟩
  exact hball (Metric.ball_subset_ball (by linarith) (hVs hqV).1) (P.bdry m hmJ q hq hqI)

end IGBlueprint.Lib.N76_5Tail
