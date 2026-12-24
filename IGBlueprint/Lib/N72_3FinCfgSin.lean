import IGBlueprint.Lib.N72_3FinCfgSid

/-!
# Node 72.3, `CfgStep`: a domain cut by a wall

`side_inner`: `U` is a full component off the set `P`; the line `c` is in `P` from the time `x₁` on, and before `x₁` the side `S` of the line is locally off `P`.
Then the side of the line before `x₁` is locally in `U`, and `U ∩ S` is connected.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N72_3Fin.Cfg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)

theorem half_conv (ε : ℝ) : IsPreconnected (H ∩ ball (0 : ℂ) ε) :=
  ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected

theorem half_near (ε : ℝ) (hε : 0 < ε) : H ∩ ball (0 : ℂ) ε ∈ 𝓝[H] (0 : ℂ) := inter_mem_nhdsWithin _ (ball_mem_nhds _ hε)

theorem half_ne : (𝓝[H] (0 : ℂ)).NeBot := by simpa using N43_5Fin.Two.neBot 0

/-- A half disk on a side: connected, near the point, as small as we want. -/
theorem Sch.nbd {S : Set ℂ} {p : ℂ} (h : Sch S p) {O : Set ℂ} (hO : IsOpen O) (hp : p ∈ O) : ∃ N, IsPreconnected N ∧ N ⊆ O ∩ S ∧ p ∈ closure N ∧
    ∃ O', IsOpen O' ∧ p ∈ O' ∧ O' ∩ S ⊆ N := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h
  have h5 := h3 (hO.mem_nhds hp)
  obtain ⟨ε, hε, h6⟩ := Metric.mem_nhdsWithin_iff.1 h5
  obtain ⟨O', o1, o2, o3⟩ := h4 ε hε
  refine ⟨φ '' (H ∩ ball 0 ε), (half_conv ε).image _ (h1.mono inter_subset_left), ?_, ?_, O', o1, o2, o3⟩
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨h6 ⟨hz.2, hz.1⟩, h2 hz.1⟩
  · have := half_ne
    exact mem_closure_of_tendsto h3 (by filter_upwards [half_near ε hε] with z hz using ⟨z, hz, rfl⟩)

theorem side_inner {c : ℝ → ℂ} (hc : ProperLine c) {S T U P : Set ℂ} (hS : SidePair c S T) (hs : ∀ x, Sch S (c x)) {x₁ R : ℝ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (max : ∀ G : Set ℂ, IsPreconnected G → Disjoint G P → (G ∩ U).Nonempty → G ⊆ U) (hUP : Disjoint U P)
    (far : ∀ z : ℂ, z.re < R → z ∈ U) (tail : ∀ x ≥ x₁, c x ∈ P) (loc : ∀ x < x₁, ∃ O, IsOpen O ∧ c x ∈ O ∧ Disjoint (O ∩ S) P) (hn : (U \ S).Nonempty) :
    (∀ x < x₁, ∃ O, IsOpen O ∧ c x ∈ O ∧ O ∩ S ⊆ U) ∧ IsPreconnected (U ∩ S) := by
  obtain ⟨hSo, hTo, hST, hun⟩ := hS.props hc
  have key : ∀ x : Iio x₁, ∃ N, IsPreconnected N ∧ N ⊆ S \ P ∧ c x ∈ closure N ∧ ∃ O', IsOpen O' ∧ c x ∈ O' ∧ O' ∩ S ⊆ N := fun ⟨x, hx⟩ => by
    obtain ⟨O, o1, o2, o3⟩ := loc x hx
    obtain ⟨N, n1, n2, n3, n4⟩ := (hs x).nbd o1 o2
    exact ⟨N, n1, fun z hz => ⟨(n2 hz).2, fun h => Set.disjoint_left.1 o3 (n2 hz) h⟩, n3, n4⟩
  choose N n1 n2 n3 O' o1 o2 o3 using key
  have hne : ∀ x, (N x).Nonempty := fun x => closure_nonempty_iff.1 ⟨_, n3 x⟩
  choose m hm using hne
  let K : ℂ → Set ℂ := connectedComponentIn (S \ P)
  have hNK : ∀ x, N x ⊆ K (m x) := fun x => (n1 x).subset_connectedComponentIn (hm x) (n2 x)
  have same : ∀ x y : Iio x₁, (N x ∩ N y).Nonempty → K (m x) = K (m y) := fun x y ⟨z, h1, h2⟩ =>
    (connectedComponentIn_eq (hNK x h1)).trans (connectedComponentIn_eq (hNK y h2)).symm
  have hall : ∀ x y : Iio x₁, K (m x) = K (m y) := by
    have : PreconnectedSpace (Iio x₁) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Iio
    intro x y
    refine isPreconnected_univ.induction₂ (fun x y => K (m x) = K (m y)) (fun x _ => ?_) (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ a => a.symm) (mem_univ x) (mem_univ y)
    have h1 : ∀ᶠ y : Iio x₁ in 𝓝 x, c y ∈ O' x := ((hc.cont.comp continuous_subtype_val).continuousAt (x := x)).eventually ((o1 x).mem_nhds (o2 x))
    rw [nhdsWithin_univ]
    filter_upwards [h1] with y hy
    obtain ⟨z, z1, z2⟩ := _root_.mem_closure_iff.1 (n3 y) _ (o1 x) hy
    exact same x y ⟨z, o3 x ⟨z1, (n2 y z2).1⟩, z2⟩
  -- a time far on the left
  obtain ⟨y, hy1, hy2⟩ : ∃ y < x₁, (c y).re < R := ((eventually_lt_atBot x₁).and (hc.lo.eventually (eventually_lt_atBot R))).exists
  have hKU : ∀ x, K (m x) ⊆ U := fun x => by
    rw [hall x ⟨y, hy1⟩]
    refine max _ isPreconnected_connectedComponentIn (Set.disjoint_left.2 fun z hz => (connectedComponentIn_subset _ _ hz).2) ?_
    obtain ⟨z, z1, z2⟩ := _root_.mem_closure_iff.1 (n3 ⟨y, hy1⟩) {z | z.re < R} (isOpen_lt Complex.continuous_re continuous_const) hy2
    exact ⟨z, hNK _ z2, far z z1⟩
  have hK0 : ∀ x, K (m x) ⊆ U ∩ S := fun x z hz => ⟨hKU x hz, (connectedComponentIn_subset _ _ hz).1⟩
  refine ⟨fun x hx => ⟨O' ⟨x, hx⟩, o1 _, o2 _, (o3 _).trans ((hNK _).trans (hKU _))⟩, ?_⟩
  have h1 : ∀ z ∈ U ∩ S, ∃ x, (connectedComponentIn (U ∩ S) z ∩ N x).Nonempty := by
    intro z hz
    by_contra hno
    push Not at hno
    set C := connectedComponentIn (U ∩ S) z with hC
    have hCo : IsOpen C := (hU.inter hSo).connectedComponentIn
    have hcl : ∀ w ∈ U, w ∈ closure C → w ∈ C := fun w hw h => by
      have h2 : w ∉ T := fun h3 => by
        obtain ⟨v, v1, v2⟩ := _root_.mem_closure_iff.1 h _ hTo h3
        exact Set.disjoint_left.1 hST (connectedComponentIn_subset _ _ v2).2 v1
      by_cases h3 : w ∈ S
      · have h4 : IsOpen (connectedComponentIn (U ∩ S) w) := (hU.inter hSo).connectedComponentIn
        obtain ⟨v, v1, v2⟩ := _root_.mem_closure_iff.1 h _ h4 (mem_connectedComponentIn ⟨hw, h3⟩)
        rw [hC, connectedComponentIn_eq v2, ← connectedComponentIn_eq v1]
        exact mem_connectedComponentIn ⟨hw, h3⟩
      · obtain ⟨x, rfl⟩ : w ∈ range c := by
          by_contra h4
          rw [← mem_compl_iff, ← hun] at h4
          exact h4.elim h3 h2
        rcases le_or_gt x₁ x with h4 | h4
        · exact absurd (tail x h4) fun h5 => Set.disjoint_left.1 hUP hw h5
        · obtain ⟨v, v1, v2⟩ := _root_.mem_closure_iff.1 h _ (o1 ⟨x, h4⟩) (o2 ⟨x, h4⟩)
          have h5 : v ∈ C ∩ N ⟨x, h4⟩ := ⟨v2, o3 _ ⟨v1, (connectedComponentIn_subset _ _ v2).2⟩⟩
          rw [hno] at h5; exact h5.elim
    obtain ⟨u, hu1, hu2⟩ := hn
    have h2 : U ⊆ C := by
      have := hUc.subset_left_of_subset_union hCo (isClosed_closure (s := C)).isOpen_compl (disjoint_compl_right.mono_left subset_closure) (fun w hw => by
        by_cases h : w ∈ closure C
        · exact Or.inl (hcl w hw h)
        · exact Or.inr h)
      exact this ⟨z, hz.1, mem_connectedComponentIn hz⟩
    exact hu2 (connectedComponentIn_subset _ _ (h2 hu1)).2
  have h2 : ∀ z ∈ U ∩ S, z ∈ K (m ⟨y, hy1⟩) := fun z hz => by
    obtain ⟨x, w, w1, w2⟩ := h1 z hz
    rw [hall _ x]
    have h3 : connectedComponentIn (U ∩ S) z ⊆ K w := isPreconnected_connectedComponentIn.subset_connectedComponentIn w1 fun v hv =>
      ⟨(connectedComponentIn_subset _ _ hv).2, fun h => Set.disjoint_left.1 hUP (connectedComponentIn_subset _ _ hv).1 h⟩
    show z ∈ connectedComponentIn (S \ P) (m x)
    rw [connectedComponentIn_eq (hNK x w2)]
    exact h3 (mem_connectedComponentIn hz)
  rw [show U ∩ S = K (m ⟨y, hy1⟩) from Subset.antisymm h2 (hK0 _)]
  exact isPreconnected_connectedComponentIn

end IGBlueprint.Lib.N72_3Fin.Cfg
