import MoT.Pf.S01_M8
import MoT.Pf.S01_M9

/-!
# Any two sphere-like spaces are homeomorphic

Corresponding tilings of the two spaces are refined in turn in one and in the other, until the faces
of both are small. The points which lie at every stage in corresponding closed faces form the graph
of a homeomorphism.
-/

open Set Function Topology Metric MoT.Top.Moore

namespace MoT.Pf.S01_M10

/-- The second correspondence refines the first. -/
def Ext {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {𝒯 𝒯' : Tiling X}
    {𝒮 𝒮' : Tiling Y} (m : Match 𝒯 𝒮) (m' : Match 𝒯' 𝒮') : Prop :=
  𝒯.graph ⊆ 𝒯'.graph ∧ EqOn m'.g m.g 𝒯.graph ∧
    ∀ V ∈ 𝒯'.faces, ∃ W ∈ 𝒯.faces, V ⊆ W ∧ m'.σ V ⊆ m.σ W

/-- The second correspondence goes back. -/
def Inverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {𝒯 : Tiling X}
    {𝒮 : Tiling Y} (m : Match 𝒯 𝒮) (n : Match 𝒮 𝒯) : Prop :=
  (∀ x ∈ 𝒯.graph, n.g (m.g x) = x) ∧ (∀ W ∈ 𝒯.faces, n.σ (m.σ W) = W) ∧
    m.g '' 𝒯.graph = 𝒮.graph

theorem image_graph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {𝒯 : Tiling X}
    {𝒮 : Tiling Y} (m : Match 𝒯 𝒮) : m.g '' 𝒯.graph = 𝒮.graph := by
  unfold Tiling.graph
  rw [image_iUnion₂, ← m.bij.image_eq, biUnion_image]
  exact iUnion₂_congr m.bdry

theorem exists_inverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [T2Space Y] [Nonempty X] {𝒯 : Tiling X} {𝒮 : Tiling Y} (m : Match 𝒯 𝒮) :
    ∃ n : Match 𝒮 𝒯, Inverse m n ∧ Inverse n m := by
  have hg : LeftInvOn (invFunOn m.g 𝒯.graph) m.g 𝒯.graph := m.inj.leftInvOn_invFunOn
  have hσ := m.bij.invOn_invFunOn
  have himg := image_graph m
  have hσ' := m.bij.symm hσ.symm
  have hsub : ∀ W ∈ 𝒯.faces, frontier W ⊆ 𝒯.graph := fun W hW z hz => mem_iUnion₂.2 ⟨W, hW, hz⟩
  have hback : ∀ y ∈ 𝒮.graph, m.g (invFunOn m.g 𝒯.graph y) = y := by
    intro y hy
    rw [← himg] at hy
    exact invFunOn_eq hy
  have himg' : invFunOn m.g 𝒯.graph '' 𝒮.graph = 𝒯.graph := by
    rw [← himg]
    exact hg.image_image
  refine ⟨
    { σ := invFunOn m.σ 𝒯.faces
      bij := hσ'
      g := invFunOn m.g 𝒯.graph
      cont := ?_
      inj := ?_
      bdry := ?_ }, ⟨hg, hσ.1, himg⟩, ⟨hback, hσ.2, himg'⟩⟩
  · refine continuousOn_iff_isClosed.2 fun t ht => ⟨m.g '' (t ∩ 𝒯.graph), ?_, ?_⟩
    · refine (IsCompact.image_of_continuousOn ?_ (m.cont.mono inter_subset_right)).isClosed
      exact (ht.inter (MoT.Pf.S01_M7.isClosed_graph 𝒯)).isCompact
    · ext y
      constructor
      · rintro ⟨hy, hyg⟩
        refine ⟨⟨_, ⟨hy, ?_⟩, hback y hyg⟩, hyg⟩
        exact himg'.le (mem_image_of_mem _ hyg)
      · rintro ⟨⟨x, ⟨hxt, hx⟩, rfl⟩, hyg⟩
        exact ⟨show invFunOn m.g 𝒯.graph (m.g x) ∈ t from (hg hx).symm ▸ hxt, hyg⟩
  · exact fun y hy z hz e => by rw [← hback y hy, ← hback z hz, e]
  · intro U hU
    have hW := hσ'.mapsTo hU
    have e : m.σ (invFunOn m.σ 𝒯.faces U) = U := hσ.2 hU
    conv_lhs => rw [← e, ← m.bdry _ hW]
    exact (hg.mono (hsub _ hW)).image_image

theorem ext_swap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {𝒯 𝒯' : Tiling X}
    {𝒮 𝒮' : Tiling Y} {m : Match 𝒯 𝒮} {n : Match 𝒮 𝒯} {m' : Match 𝒯' 𝒮'} {n' : Match 𝒮' 𝒯'}
    (h : Inverse m n) (h' : Inverse m' n') (e : Ext m m') : Ext n n' := by
  obtain ⟨hgr, heq, hface⟩ := e
  refine ⟨?_, ?_, fun U hU => ?_⟩
  · rw [← h.2.2, ← h'.2.2]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hgr hx, heq hx⟩
  · rw [← h.2.2]
    rintro _ ⟨x, hx, rfl⟩
    rw [h.1 x hx, ← heq hx, h'.1 x (hgr hx)]
  · obtain ⟨V, hV, rfl⟩ := m'.bij.surjOn hU
    obtain ⟨W, hW, hVW, hσ⟩ := hface V hV
    refine ⟨m.σ W, m.bij.mapsTo hW, hσ, ?_⟩
    rw [h'.2.1 V hV, h.2.1 W hW]
    exact hVW

/-- A chain of steps is copied. -/
theorem copy_chain {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (hX : SphereLike X)
    (hY : SphereLike Y) {𝒯 𝒯' : Tiling X} {𝒮 : Tiling Y} (m : Match 𝒯 𝒮)
    (hs : Relation.ReflTransGen Step 𝒯 𝒯') :
    ∃ (𝒮' : Tiling Y) (m' : Match 𝒯' 𝒮'), Relation.ReflTransGen Step 𝒮 𝒮' ∧ Ext m m' := by
  induction hs with
  | refl =>
    exact ⟨𝒮, m, .refl, Subset.rfl, fun _ _ => rfl, fun V hV => ⟨V, hV, Subset.rfl, Subset.rfl⟩⟩
  | tail _ hstep ih =>
    obtain ⟨𝒮₁, m₁, h1, hgr, heq, hface⟩ := ih
    obtain ⟨𝒮₂, m₂, h2, heq₂, hσ⟩ := MoT.Pf.S01_M9.SphereLike.copy hX hY m₁ hstep
    refine ⟨𝒮₂, m₂, h1.tail h2,
      hgr.trans (MoT.Pf.S01_M8.graph_mono (.single hstep)),
      fun x hx => (heq₂ (hgr hx)).trans (heq hx), fun V hV => ?_⟩
    obtain ⟨V₁, hV₁, hsub⟩ := MoT.Pf.S01_M8.refines (.single hstep) V hV
    obtain ⟨W, hW, hVW, hσW⟩ := hface V₁ hV₁
    exact ⟨W, hW, hsub.trans hVW, (hσ V₁ hV₁ V hV hsub).trans hσW⟩

/-- A pair of corresponding tilings. -/
structure Stage (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  𝒯 : Tiling X
  𝒮 : Tiling Y
  m : Match 𝒯 𝒮

/-- The pairs of points which lie in corresponding closed faces. -/
def Stage.near {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (a : Stage X Y) :
    Set (X × Y) :=
  ⋃ W ∈ a.𝒯.faces, closure W ×ˢ closure (a.m.σ W)

/-- The faces on both sides can be made small. -/
theorem exists_stage {X Y : Type*} [MetricSpace X] [MetricSpace Y] (hX : SphereLike X)
    (hY : SphereLike Y) (a : Stage X Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Stage X Y, Ext a.m b.m ∧ (∀ V ∈ b.𝒯.faces, diam V < ε) ∧
      ∀ U ∈ b.𝒮.faces, diam U < ε := by
  have := hX.compact
  have := hY.compact
  have : Nonempty X := by
    have := hX.nontrivial
    infer_instance
  have : Nonempty Y := by
    have := hY.nontrivial
    infer_instance
  obtain ⟨𝒯₁, s1, d1⟩ := MoT.Pf.S01_M8.SphereLike.exists_small hX a.𝒯 hε
  obtain ⟨𝒮₁, m₁, -, e1⟩ := copy_chain hX hY a.m s1
  obtain ⟨n₁, -, i1⟩ := exists_inverse m₁
  obtain ⟨𝒮₂, s2, d2⟩ := MoT.Pf.S01_M8.SphereLike.exists_small hY 𝒮₁ hε
  obtain ⟨𝒯₂, n₂, -, e2⟩ := copy_chain hY hX n₁ s2
  obtain ⟨m₂, i2, -⟩ := exists_inverse n₂
  have e3 : Ext m₁ m₂ := ext_swap i1 i2 e2
  have face : ∀ V ∈ 𝒯₂.faces, ∃ W ∈ a.𝒯.faces, V ⊆ W ∧ m₂.σ V ⊆ a.m.σ W := by
    intro V hV
    obtain ⟨V₁, hV₁, h1, h2⟩ := e3.2.2 V hV
    obtain ⟨W, hW, h3, h4⟩ := e1.2.2 V₁ hV₁
    exact ⟨W, hW, h1.trans h3, h2.trans h4⟩
  refine ⟨⟨𝒯₂, 𝒮₂, m₂⟩, ⟨e1.1.trans e3.1,
    fun x hx => (e3.2.1 (e1.1 hx)).trans (e1.2.1 hx), face⟩, fun V hV => ?_, d2⟩
  obtain ⟨V₁, hV₁, h1, -⟩ := e3.2.2 V hV
  exact (diam_mono h1 (isCompact_univ.isBounded.subset (subset_univ _))).trans_lt (d1 V₁ hV₁)

/-- A point of `X` has one partner only. -/
theorem unique {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] [CompactSpace Y]
    (a : ℕ → Stage X Y) (hE : ∀ n, Ext (a n).m (a (n + 1)).m)
    (hd : ∀ n : ℕ, ∀ U ∈ (a (n + 1)).𝒮.faces, diam U < 1 / (n + 1))
    {x : X} {y y' : Y} (h : ∀ n, (x, y) ∈ (a n).near) (h' : ∀ n, (x, y') ∈ (a n).near) :
    y = y' := by
  have small : ∀ n : ℕ, ∀ W ∈ (a (n + 1)).𝒯.faces, ∀ z ∈ closure ((a (n + 1)).m.σ W),
      ∀ z' ∈ closure ((a (n + 1)).m.σ W), dist z z' ≤ 1 / (n + 1) := by
    intro n W hW z hz z' hz'
    refine (dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _)) hz hz').trans ?_
    rw [diam_closure]
    exact (hd n _ ((a (n + 1)).m.bij.mapsTo hW)).le
  have eq_of : ∀ z z' : Y, (∀ N : ℕ, ∃ n ≥ N, dist z z' ≤ 1 / (n + 1)) → z = z' := by
    intro z z' hz
    by_contra hne
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
    obtain ⟨n, hn, hle⟩ := hz N
    exact (hle.trans (Nat.one_div_le_one_div hn)).not_gt hN
  by_contra hne
  -- at a late stage the two partners lie in different faces, so `x` is on the graph
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
  obtain ⟨W, hW, hxW, hyW⟩ := mem_iUnion₂.1 (h (N + 1))
  obtain ⟨W', hW', hxW', hyW'⟩ := mem_iUnion₂.1 (h' (N + 1))
  have hWW : W ≠ W' := by
    rintro rfl
    exact (small N W hW y hyW y' hyW').not_gt hN
  have hxg : x ∈ (a (N + 1)).𝒯.graph := by
    refine mem_iUnion₂.2 ⟨W, hW, ?_⟩
    rw [((a (N + 1)).𝒯.face W hW).1.frontier_eq]
    refine ⟨hxW, fun hx => hWW ?_⟩
    have hmeet := mem_closure_iff.1 hxW' W ((a (N + 1)).𝒯.face W hW).1 hx
    exact (a (N + 1)).𝒯.disj.elim hW hW' (not_disjoint_iff_nonempty_inter.2 hmeet)
  have stable : ∀ n, N + 1 ≤ n → x ∈ (a n).𝒯.graph ∧ (a n).m.g x = (a (N + 1)).m.g x := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨hxg, rfl⟩
    | succ n _ ih => exact ⟨(hE n).1 ih.1, ((hE n).2.1 ih.1).trans ih.2⟩
  have key : ∀ z : Y, (∀ n, (x, z) ∈ (a n).near) → z = (a (N + 1)).m.g x := by
    intro z hz
    refine eq_of _ _ fun M => ⟨max M (N + 1), le_max_left _ _, ?_⟩
    set n := max M (N + 1)
    obtain ⟨V, hV, hxV, hzV⟩ := mem_iUnion₂.1 (hz (n + 1))
    obtain ⟨hg, hgx⟩ := stable (n + 1) (by omega)
    have hxf : x ∈ frontier V := by
      rw [((a (n + 1)).𝒯.face V hV).1.frontier_eq]
      exact ⟨hxV, fun hx => MoT.Pf.S01_M7.notMem_graph _ hV hx hg⟩
    refine small n V hV z hzV _ (frontier_subset_closure ?_)
    rw [← (a (n + 1)).m.bdry V hV, ← hgx]
    exact mem_image_of_mem _ hxf
  exact hne ((key y h).trans (key y' h').symm)

theorem homeomorph_aux {X Y : Type*} [MetricSpace X] [MetricSpace Y] (hX : SphereLike X)
    (hY : SphereLike Y) : Nonempty (X ≃ₜ Y) := by
  have := hX.compact
  have := hY.compact
  have : Nonempty X := by
    have := hX.nontrivial
    infer_instance
  have : Nonempty Y := by
    have := hY.nontrivial
    infer_instance
  obtain ⟨𝒯, h𝒯⟩ := MoT.Pf.S01_M7.SphereLike.exists_tiling hX
  obtain ⟨𝒮, h𝒮⟩ := MoT.Pf.S01_M7.SphereLike.exists_tiling hY
  obtain ⟨m⟩ := MoT.Pf.S01_M9.SphereLike.match_two hX hY 𝒯 𝒮 h𝒯 h𝒮
  have next : ∀ (n : ℕ) (a : Stage X Y), ∃ b : Stage X Y, Ext a.m b.m ∧
      (∀ V ∈ b.𝒯.faces, diam V < 1 / (n + 1)) ∧ ∀ U ∈ b.𝒮.faces, diam U < 1 / (n + 1) :=
    fun n a => exists_stage hX hY a Nat.one_div_pos_of_nat
  choose f hE hdX hdY using next
  set a : ℕ → Stage X Y := fun n => Nat.rec ⟨𝒯, 𝒮, m⟩ f n with ha
  have aE : ∀ n, Ext (a n).m (a (n + 1)).m := fun n => hE n (a n)
  -- the same stages seen from `Y`
  have inv : ∀ n, ∃ k : Match (a n).𝒮 (a n).𝒯, Inverse (a n).m k ∧ Inverse k (a n).m :=
    fun n => exists_inverse (a n).m
  choose k hk hk' using inv
  set b : ℕ → Stage Y X := fun n => ⟨(a n).𝒮, (a n).𝒯, k n⟩ with hb
  have bE : ∀ n, Ext (b n).m (b (n + 1)).m := fun n => ext_swap (hk n) (hk (n + 1)) (aE n)
  have swap : ∀ n x y, (x, y) ∈ (a n).near → (y, x) ∈ (b n).near := by
    intro n x y h
    obtain ⟨W, hW, hx, hy⟩ := mem_iUnion₂.1 h
    refine mem_iUnion₂.2 ⟨(a n).m.σ W, (a n).m.bij.mapsTo hW, hy, ?_⟩
    show x ∈ closure ((k n).σ ((a n).m.σ W))
    rw [(hk n).2.1 W hW]
    exact hx
  set G : Set (X × Y) := ⋂ n, (a n).near with hG
  have hclosed : ∀ n, IsClosed (a n).near := fun n =>
    (a n).𝒯.finite.isClosed_biUnion fun _ _ => isClosed_closure.prod isClosed_closure
  have hGc : IsClosed G := isClosed_iInter hclosed
  have hanti : ∀ n, (a (n + 1)).near ⊆ (a n).near := by
    intro n z hz
    obtain ⟨V, hV, h1, h2⟩ := mem_iUnion₂.1 hz
    obtain ⟨W, hW, hVW, hσ⟩ := (aE n).2.2 V hV
    exact mem_iUnion₂.2 ⟨W, hW, closure_mono hVW h1, closure_mono hσ h2⟩
  have meets : ∀ C : Set (X × Y), IsClosed C → (∀ n, ((a n).near ∩ C).Nonempty) →
      ∃ z ∈ G, z ∈ C := by
    intro C hC hne
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => (a n).near ∩ C) (fun n => inter_subset_inter_left _ (hanti n)) hne
      ((hclosed 0).inter hC).isCompact fun n => (hclosed n).inter hC
    exact ⟨z, mem_iInter.2 fun n => (mem_iInter.1 hz n).1, (mem_iInter.1 hz 0).2⟩
  have exY : ∀ x : X, ∃ y, (x, y) ∈ G := by
    intro x
    obtain ⟨z, hz, hzx⟩ := meets (Prod.fst ⁻¹' {x}) (isClosed_singleton.preimage continuous_fst)
      fun n => by
        have hcov : x ∈ ⋃ W ∈ (a n).𝒯.faces, closure W := (a n).𝒯.cover.symm ▸ mem_univ x
        obtain ⟨W, hW, hx⟩ := mem_iUnion₂.1 hcov
        obtain ⟨y, hy⟩ := ((a n).𝒮.face _ ((a n).m.bij.mapsTo hW)).2.1.nonempty
        exact ⟨(x, y), mem_iUnion₂.2 ⟨W, hW, hx, subset_closure hy⟩, rfl⟩
    obtain rfl : z.1 = x := hzx
    exact ⟨z.2, hz⟩
  have exX : ∀ y : Y, ∃ x, (x, y) ∈ G := by
    intro y
    obtain ⟨z, hz, hzy⟩ := meets (Prod.snd ⁻¹' {y}) (isClosed_singleton.preimage continuous_snd)
      fun n => by
        have hcov : y ∈ ⋃ U ∈ (a n).𝒮.faces, closure U := (a n).𝒮.cover.symm ▸ mem_univ y
        obtain ⟨U, hU, hy⟩ := mem_iUnion₂.1 hcov
        obtain ⟨W, hW, rfl⟩ := (a n).m.bij.surjOn hU
        obtain ⟨x, hx⟩ := ((a n).𝒯.face W hW).2.1.nonempty
        exact ⟨(x, y), mem_iUnion₂.2 ⟨W, hW, subset_closure hx, hy⟩, rfl⟩
    obtain rfl : z.2 = y := hzy
    exact ⟨z.1, hz⟩
  have uY : ∀ x y y', (x, y) ∈ G → (x, y') ∈ G → y = y' := fun x y y' h h' =>
    unique a aE (fun n => hdY n (a n)) (mem_iInter.1 h) (mem_iInter.1 h')
  have uX : ∀ x x' y, (x, y) ∈ G → (x', y) ∈ G → x = x' := fun x x' y h h' =>
    unique b bE (fun n => hdX n (a n)) (fun n => swap n x y (mem_iInter.1 h n))
      (fun n => swap n x' y (mem_iInter.1 h' n))
  choose φ hφ using exY
  choose ψ hψ using exX
  let e : X ≃ Y :=
    { toFun := φ
      invFun := ψ
      left_inv := fun x => uX _ _ _ (hψ (φ x)) (hφ x)
      right_inv := fun y => uY _ _ _ (hφ (ψ y)) (hψ y) }
  have hcont : Continuous e := by
    refine continuous_iff_isClosed.2 fun C hC => ?_
    have eq : e ⁻¹' C = Prod.fst '' (G ∩ Prod.snd ⁻¹' C) := by
      ext x
      constructor
      · exact fun hx => ⟨(x, φ x), ⟨hφ x, hx⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hzC⟩, rfl⟩
        show φ z.1 ∈ C
        rw [uY _ _ _ (hφ z.1) hz]
        exact hzC
    rw [eq]
    exact isClosedMap_fst_of_compactSpace _ (hGc.inter (hC.preimage continuous_snd))
  exact ⟨hcont.homeoOfEquivCompactToT2⟩

/-- **M10.** Any two sphere-like spaces are homeomorphic. -/
theorem SphereLike.homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : SphereLike X) (hY : SphereLike Y) : Nonempty (X ≃ₜ Y) := by
  have := hX.metrizable
  have := hY.metrizable
  let := TopologicalSpace.metrizableSpaceMetric X
  let := TopologicalSpace.metrizableSpaceMetric Y
  exact homeomorph_aux hX hY

end MoT.Pf.S01_M10
