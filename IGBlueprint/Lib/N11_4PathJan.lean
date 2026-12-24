import IGBlueprint.Geometry
import IGBlueprint.Lib.N77_4Between

/-! # Node 11.4: Janiszewski's theorem in the half plane, and the way around the closed-up flanks

`half_janiszewski`: two closed sets which contain everything outside the half plane, and whose common part in
the closed half plane is connected.  `joinedIn_compl_flanks`: two disjoint flanks which hang from the boundary,
and a bridge between them.  A way from `p` to `q` beside each flank alone, and one which misses the bridge and
what of the flanks the bridge meets, give one which misses all of them. -/

set_option autoImplicit false
open Set Filter Topology Bornology
open scoped unitInterval

noncomputable section

namespace IGBlueprint.Lib.N11_4Path

open IGBlueprint IGBlueprint.Lib.N77_4Between

/-- The closed half plane, with the point at infinity. -/
def upper : Set Sph := pt '' {z : ℂ | 0 ≤ z.im} ∪ {pole}

theorem pole_notMem_half : pole ∉ half := by
  rintro ⟨z, -, h⟩
  exact OnePoint.coe_ne_infty z h

theorem pt_mem_half {z : ℂ} : pt z ∈ half ↔ 0 < z.im :=
  ⟨fun ⟨w, hw, h⟩ => OnePoint.coe_injective h ▸ hw, fun h => ⟨z, h, rfl⟩⟩

/-- The chart `z ↦ (z + i)⁻¹`, which keeps the closed half plane in a compact part of the plane. -/
private def chart : Sph → ℂ := fun p => OnePoint.rec 0 (fun z => (z + Complex.I)⁻¹) p

private theorem continuousOn_chart : ContinuousOn chart upper := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  induction p using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact]
    show Tendsto (fun z : ℂ => (z + Complex.I)⁻¹) (cocompact ℂ) (𝓝 0)
    refine tendsto_inv₀_cobounded.comp ?_
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_add_const_cobounded Complex.I
  | coe z =>
    have hz : 0 ≤ z.im := by
      rcases hp with ⟨w, hw, h⟩ | h
      · exact OnePoint.coe_injective h ▸ hw
      · exact absurd h (OnePoint.coe_ne_infty z)
    have hz' : z + Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
      linarith
    rw [OnePoint.continuousAt_coe]
    exact (continuousAt_id.add continuousAt_const).inv₀ hz'

/-- A way in the half plane, read in the plane. -/
private theorem lift_path {A : Set Sph} (hA : halfᶜ ⊆ A) {p q : Sph} (h : JoinedIn Aᶜ p q) :
    ∃ a b : ℂ, pt a = p ∧ pt b = q ∧
      JoinedIn {z : ℂ | 0 < z.im ∧ pt z ∉ A} a b := by
  obtain ⟨γ, hγ⟩ := h
  have hh : ∀ t, γ t ∈ half := fun t => by
    by_contra c
    exact hγ t (hA c)
  choose g hg hgt using hh
  have hgc : Continuous g := by
    refine (OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff).2 ?_
    have : ((↑) : ℂ → OnePoint ℂ) ∘ g = γ := funext hgt
    rw [this]
    exact γ.continuous
  refine ⟨g 0, g 1, (hgt 0).trans γ.source, (hgt 1).trans γ.target, ⟨⟨⟨g, hgc⟩, rfl, rfl⟩, fun t => ?_⟩⟩
  refine ⟨hg t, ?_⟩
  show pt (g t) ∉ A
  rw [show pt (g t) = γ t from hgt t]
  exact hγ t

/-- **Janiszewski's theorem in the half plane.** -/
theorem half_janiszewski {A B : Set Sph} (hA : IsClosed A) (hB : IsClosed B) (hHA : halfᶜ ⊆ A)
    (hHB : halfᶜ ⊆ B) (hc : IsPreconnected (A ∩ B ∩ upper)) {p q : Sph} (h1 : JoinedIn Aᶜ p q)
    (h2 : JoinedIn Bᶜ p q) : JoinedIn (A ∪ B)ᶜ p q := by
  set F : Set ℂ := {z | 0 ≤ z.im ∧ pt z ∈ A} with hF
  set G : Set ℂ := {z | 0 ≤ z.im ∧ pt z ∈ B} with hG
  have cl : ∀ C : Set Sph, IsClosed C → IsClosed {z : ℂ | 0 ≤ z.im ∧ pt z ∈ C} := fun C hC =>
    (isClosed_le continuous_const Complex.continuous_im).inter (hC.preimage OnePoint.continuous_coe)
  have hFc : IsClosed F := cl A hA
  have hGc : IsClosed G := cl B hB
  have hwF : -Complex.I ∉ F := fun h => by
    have := h.1
    simp at this
    linarith
  have hwG : -Complex.I ∉ G := fun h => by
    have := h.1
    simp at this
    linarith
  have real : ∀ (C : Set Sph), halfᶜ ⊆ C → ∀ z : ℂ, z.im = 0 → 0 ≤ z.im ∧ pt z ∈ C :=
    fun C hC z hz => ⟨hz.ge, hC fun h => (pt_mem_half.1 h).ne' hz⟩
  have hint : invSet (-Complex.I) F ∩ invSet (-Complex.I) G = chart '' (A ∩ B ∩ upper) := by
    have hp : pole ∈ A ∩ B ∩ upper :=
      ⟨⟨hHA pole_notMem_half, hHB pole_notMem_half⟩, Or.inr rfl⟩
    ext u
    constructor
    · rintro ⟨x, y⟩
      by_cases hu : u = 0
      · exact ⟨pole, hp, hu.symm⟩
      have x' : -Complex.I + u⁻¹ ∈ F := x.resolve_left hu
      have y' : -Complex.I + u⁻¹ ∈ G := y.resolve_left hu
      refine ⟨pt (-Complex.I + u⁻¹), ⟨⟨x'.2, y'.2⟩, Or.inl ⟨_, x'.1, rfl⟩⟩, ?_⟩
      show (-Complex.I + u⁻¹ + Complex.I)⁻¹ = u
      rw [show -Complex.I + u⁻¹ + Complex.I = u⁻¹ by ring, inv_inv]
    · rintro ⟨v, ⟨⟨va, vb⟩, vu⟩, rfl⟩
      induction v using OnePoint.rec with
      | infty => exact ⟨Or.inl rfl, Or.inl rfl⟩
      | coe z =>
        have hz : 0 ≤ z.im := by
          rcases vu with ⟨w, hw, h⟩ | h
          · exact OnePoint.coe_injective h ▸ hw
          · exact absurd h (OnePoint.coe_ne_infty z)
        have e : -Complex.I + (chart (z : OnePoint ℂ))⁻¹ = z := by
          show -Complex.I + ((z + Complex.I)⁻¹)⁻¹ = z
          rw [inv_inv]
          ring
        exact ⟨Or.inr (show _ ∈ F from e.symm ▸ ⟨hz, va⟩), Or.inr (show _ ∈ G from e.symm ▸ ⟨hz, vb⟩)⟩
  obtain ⟨a, b, ha, hb, j1⟩ := lift_path hHA h1
  obtain ⟨a', b', ha', hb', j2⟩ := lift_path hHB h2
  obtain rfl : a' = a := OnePoint.coe_injective (ha'.trans ha.symm)
  obtain rfl : b' = b := OnePoint.coe_injective (hb'.trans hb.symm)
  have m1 := mem_comp_invSet (w := -Complex.I) (F := F) (a := a') (b := b') (j1.mono fun z hz h => by
    rcases h with h | h
    · exact hz.2 h.2
    · rw [mem_singleton_iff] at h
      have := hz.1
      rw [h] at this
      simp at this
      linarith)
  have m2 := mem_comp_invSet (w := -Complex.I) (F := G) (a := a') (b := b') (j2.mono fun z hz h => by
    rcases h with h | h
    · exact hz.2 h.2
    · rw [mem_singleton_iff] at h
      have := hz.1
      rw [h] at this
      simp at this
      linarith)
  set w : ℂ := -Complex.I with hw
  have ha0 : (a' - w)⁻¹ ∉ invSet w F ∪ invSet w G := by
    rintro (h | h)
    · exact connectedComponentIn_nonempty_iff.1 ⟨_, m1⟩ h
    · exact connectedComponentIn_nonempty_iff.1 ⟨_, m2⟩ h
  have hb0 : (b' - w)⁻¹ ∉ invSet w F ∪ invSet w G := by
    rintro (h | h)
    · exact connectedComponentIn_subset _ _ m1 h
    · exact connectedComponentIn_subset _ _ m2 h
  have key := QuantumZipper.CA.Topo.janiszewski (isCompact_invSet hFc hwF) (isCompact_invSet hGc hwG)
    (by rw [hint]; exact hc.image _ (continuousOn_chart.mono inter_subset_right)) ha0 hb0 m1 m2
  have ha'' : (a' - w)⁻¹ ∈ (invSet w F ∪ invSet w G)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨_, key⟩
  have hopen : IsOpen (connectedComponentIn (invSet w F ∪ invSet w G)ᶜ (a' - w)⁻¹) :=
    ((isCompact_invSet hFc hwF).union (isCompact_invSet hGc hwG)).isClosed.isOpen_compl.connectedComponentIn
  have hconn : IsPathConnected (connectedComponentIn (invSet w F ∪ invSet w G)ᶜ (a' - w)⁻¹) :=
    hopen.isConnected_iff_isPathConnected.1
      ⟨⟨_, mem_connectedComponentIn ha''⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := hconn.joinedIn _ (mem_connectedComponentIn ha'') _ key
  have hγ' : ∀ t, γ t ∉ invSet w F ∪ invSet w G := fun t => connectedComponentIn_subset _ _ (hγ t)
  have hne : ∀ t, γ t ≠ 0 := fun t e => hγ' t (Or.inl (Or.inl e))
  set g : I → ℂ := fun t => w + (γ t)⁻¹ with hg
  have hgc : Continuous g := continuous_const.add (γ.continuous.inv₀ hne)
  have gF : ∀ t, g t ∉ F := fun t h => hγ' t (Or.inl (Or.inr h))
  have gG : ∀ t, g t ∉ G := fun t h => hγ' t (Or.inr (Or.inr h))
  have g0 : g 0 = a' := by simp [hg, γ.source]
  have g1 : g 1 = b' := by simp [hg, γ.target]
  have a0 : 0 < a'.im := j1.source_mem.1
  have gpos : ∀ t, 0 < (g t).im := by
    intro t
    by_contra c
    push Not at c
    have h0 : 0 ≤ (g 0).im := g0 ▸ a0.le
    obtain ⟨s, hs⟩ := intermediate_value_univ t 0 (Complex.continuous_im.comp hgc) ⟨c, h0⟩
    exact gF s (real A hHA _ hs)
  refine ⟨⟨⟨fun t => pt (g t), OnePoint.continuous_coe.comp hgc⟩, by simp [g0, ha], by simp [g1, hb]⟩,
    fun t h => ?_⟩
  rcases h with h | h
  · exact gF t ⟨(gpos t).le, h⟩
  · exact gG t ⟨(gpos t).le, h⟩

/-- The boundary of the half plane is connected. -/
theorem isPreconnected_boundary : IsPreconnected (upper ∩ halfᶜ) := by
  set s : Set Sph := range fun x : ℝ => pt x with hs
  have c : IsPreconnected s := isPreconnected_range (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  have sub : s ⊆ upper ∩ halfᶜ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨Or.inl ⟨x, by simp, rfl⟩, fun h => by simpa using pt_mem_half.1 h⟩
  refine c.subset_closure sub ?_
  rintro p ⟨h | h, hp⟩
  · obtain ⟨z, hz, rfl⟩ := h
    have : z.im = 0 := le_antisymm (not_lt.1 fun k => hp (pt_mem_half.2 k)) hz
    refine subset_closure ⟨z.re, ?_⟩
    show pt (z.re : ℂ) = pt z
    congr 1
    exact Complex.ext (by simp) (by simp [this])
  · rw [mem_singleton_iff.1 h]
    have t : Tendsto (fun x : ℝ => pt (x : ℂ)) atTop (𝓝 pole) := by
      have h1 : Tendsto ((↑) : ℝ → ℂ) atTop (cocompact ℂ) :=
        (Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact).mono_left atTop_le_cocompact
      have h2 : Tendsto ((↑) : ℂ → OnePoint ℂ) (cocompact ℂ) (𝓝 OnePoint.infty) := by
        rw [← coclosedCompact_eq_cocompact]
        exact OnePoint.tendsto_coe_infty
      exact h2.comp h1
    exact mem_closure_of_tendsto t (Eventually.of_forall fun x => mem_range_self x)

/-- What hangs from the boundary leaves it connected. -/
theorem isPreconnected_boundary_union {U : Set Sph} (hc : IsPreconnected U) (hu : U ⊆ upper)
    (hm : (U ∩ halfᶜ).Nonempty) : IsPreconnected (upper ∩ halfᶜ ∪ U) := by
  obtain ⟨p, hp, hp'⟩ := hm
  exact IsPreconnected.union p ⟨hu hp, hp'⟩ hp isPreconnected_boundary hc

theorem isClosed_compl_half : IsClosed (halfᶜ : Set Sph) :=
  (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_im)).isClosed_compl

/-- **The way around the closed-up flanks.**  `T₁`, `T₂` are the flanks with all their closings, `U₁`, `U₂`
the parts of them which the bridge `b` may meet, `W` what they have in common. -/
theorem joinedIn_compl_flanks {T₁ T₂ U₁ U₂ W b : Set Sph} (hT₁ : IsClosed T₁) (hT₂ : IsClosed T₂)
    (hU₁ : IsClosed U₁) (hU₂ : IsClosed U₂) (hb : IsClosed b) (s₁ : U₁ ⊆ T₁) (s₂ : U₂ ⊆ T₂)
    (c₁ : IsPreconnected U₁) (c₂ : IsPreconnected U₂) (u₁ : U₁ ⊆ upper) (u₂ : U₂ ⊆ upper)
    (m₁ : (U₁ ∩ halfᶜ).Nonempty) (m₂ : (U₂ ∩ halfᶜ).Nonempty) (cW : IsPreconnected W)
    (uW : W ⊆ upper) (mW : (W ∩ halfᶜ).Nonempty) (sW : W ⊆ T₁ ∩ T₂) (apart : T₁ ∩ T₂ ⊆ W ∪ halfᶜ)
    (meet : (T₁ ∪ T₂) ∩ b ⊆ U₁ ∪ U₂ ∪ halfᶜ) {p q : Sph}
    (j₁ : JoinedIn (halfᶜ ∪ T₁)ᶜ p q) (j₂ : JoinedIn (halfᶜ ∪ T₂)ᶜ p q)
    (j : JoinedIn (halfᶜ ∪ b ∪ U₁ ∪ U₂)ᶜ p q) : JoinedIn (halfᶜ ∪ T₁ ∪ T₂ ∪ b)ᶜ p q := by
  have hH := isClosed_compl_half
  have k : JoinedIn ((halfᶜ ∪ T₁) ∪ (halfᶜ ∪ T₂))ᶜ p q := by
    refine half_janiszewski (hH.union hT₁) (hH.union hT₂) subset_union_left subset_union_left ?_ j₁ j₂
    have e : (halfᶜ ∪ T₁) ∩ (halfᶜ ∪ T₂) ∩ upper = upper ∩ halfᶜ ∪ W := by
      rw [← union_inter_distrib_left]
      ext x
      constructor
      · rintro ⟨h | h, xu⟩
        · exact Or.inl ⟨xu, h⟩
        · exact (apart h).elim Or.inr fun k => Or.inl ⟨xu, k⟩
      · rintro (⟨xu, h⟩ | h)
        · exact ⟨Or.inl h, xu⟩
        · exact ⟨Or.inr (sW h), uW h⟩
    rw [e]
    exact isPreconnected_boundary_union cW uW mW
  have k' : JoinedIn ((halfᶜ ∪ T₁ ∪ T₂) ∪ (halfᶜ ∪ b ∪ U₁ ∪ U₂))ᶜ p q := by
    refine half_janiszewski ((hH.union hT₁).union hT₂) (((hH.union hb).union hU₁).union hU₂)
      (subset_union_left.trans subset_union_left)
      (subset_union_left.trans (subset_union_left.trans subset_union_left)) ?_
      (k.mono (compl_subset_compl.2 ?_)) j
    · have e : (halfᶜ ∪ T₁ ∪ T₂) ∩ (halfᶜ ∪ b ∪ U₁ ∪ U₂) ∩ upper =
          (upper ∩ halfᶜ ∪ U₁) ∪ (upper ∩ halfᶜ ∪ U₂) := by
        ext x
        constructor
        · rintro ⟨⟨x1, x2⟩, xu⟩
          by_cases hx : x ∈ halfᶜ
          · exact Or.inl (Or.inl ⟨xu, hx⟩)
          have xT : x ∈ T₁ ∪ T₂ := by
            rcases x1 with (h | h) | h
            exacts [absurd h hx, Or.inl h, Or.inr h]
          have xU : x ∈ U₁ ∪ U₂ := by
            rcases x2 with ((h | h) | h) | h
            · exact absurd h hx
            · exact (meet ⟨xT, h⟩).resolve_right hx
            · exact Or.inl h
            · exact Or.inr h
          exact xU.imp Or.inr Or.inr
        · rintro ((⟨xu, hx⟩ | h) | (⟨xu, hx⟩ | h))
          · exact ⟨⟨Or.inl (Or.inl hx), Or.inl (Or.inl (Or.inl hx))⟩, xu⟩
          · exact ⟨⟨Or.inl (Or.inr (s₁ h)), Or.inl (Or.inr h)⟩, u₁ h⟩
          · exact ⟨⟨Or.inl (Or.inl hx), Or.inl (Or.inl (Or.inl hx))⟩, xu⟩
          · exact ⟨⟨Or.inr (s₂ h), Or.inr h⟩, u₂ h⟩
      rw [e]
      obtain ⟨x, hx, hx'⟩ := m₁
      exact IsPreconnected.union x (Or.inl ⟨u₁ hx, hx'⟩) (Or.inl ⟨u₁ hx, hx'⟩)
        (isPreconnected_boundary_union c₁ u₁ ⟨x, hx, hx'⟩) (isPreconnected_boundary_union c₂ u₂ m₂)
    · rintro x ((h | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  refine k'.mono (compl_subset_compl.2 ?_)
  rintro x (((h | h) | h) | h)
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl (Or.inl (Or.inr h)))

/-- The chart `z ↦ w + z⁻¹` of the sphere. -/
private def unw (w : ℂ) (z : ℂ) : Sph := open Classical in if z = 0 then pole else pt (w + z⁻¹)

private def wch (w : ℂ) : Sph → ℂ := fun p => OnePoint.rec 0 (fun z => (z - w)⁻¹) p

private theorem continuous_unw (w : ℂ) : Continuous (unw w) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z = 0
  · subst hz
    rw [← continuousWithinAt_compl_self]
    have e0 : unw w 0 = pole := if_pos rfl
    have t : Tendsto (fun y : ℂ => pt (w + y⁻¹)) (𝓝[≠] 0) (𝓝 pole) := by
      have h1 : Tendsto (fun y : ℂ => w + y⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact]
        exact (tendsto_const_add_cobounded w).comp tendsto_inv₀_nhdsNE_zero
      have h2 : Tendsto ((↑) : ℂ → OnePoint ℂ) (cocompact ℂ) (𝓝 OnePoint.infty) := by
        rw [← coclosedCompact_eq_cocompact]
        exact OnePoint.tendsto_coe_infty
      exact h2.comp h1
    refine (t.congr' ?_).trans (le_of_eq (by rw [e0]))
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (if_neg hy).symm
  · have h : ContinuousAt (fun y : ℂ => pt (w + y⁻¹)) z :=
      OnePoint.continuous_coe.continuousAt.comp (continuousAt_const.add (continuousAt_inv₀ hz))
    refine h.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with y hy
    exact (if_neg hy).symm

private theorem continuousOn_wch (w : ℂ) : ContinuousOn (wch w) {pt w}ᶜ := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  induction p using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact]
    show Tendsto (fun z : ℂ => (z - w)⁻¹) (cocompact ℂ) (𝓝 0)
    refine tendsto_inv₀_cobounded.comp ?_
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_sub_const_cobounded w
  | coe z =>
    have hz : z - w ≠ 0 := fun h => hp (by rw [sub_eq_zero.1 h]; rfl)
    rw [OnePoint.continuousAt_coe]
    exact (continuousAt_id.sub continuousAt_const).inv₀ hz

private theorem unw_wch {w : ℂ} {p : Sph} (hp : p ≠ pt w) : unw w (wch w p) = p := by
  induction p using OnePoint.rec with
  | infty => exact if_pos rfl
  | coe z =>
    have hz : z - w ≠ 0 := fun h => hp (by rw [sub_eq_zero.1 h]; rfl)
    change unw w (z - w)⁻¹ = pt z
    rw [unw, if_neg (inv_ne_zero hz), inv_inv, add_sub_cancel]

private theorem wch_unw (w z : ℂ) : wch w (unw w z) = z := by
  unfold unw
  split_ifs with h
  · exact h.symm
  · change (w + z⁻¹ - w)⁻¹ = z
    rw [add_sub_cancel_left, inv_inv]

private theorem unw_ne (w z : ℂ) : unw w z ≠ pt w := by
  unfold unw
  split_ifs with h
  · exact (OnePoint.coe_ne_infty w).symm
  · intro e
    have : w + z⁻¹ = w := OnePoint.coe_injective e
    exact inv_ne_zero h (by simpa using this)

private theorem isCompact_unw {w : ℂ} {A : Set Sph} (hA : IsClosed A) (hw : pt w ∉ A) :
    IsCompact (unw w ⁻¹' A) := by
  refine Metric.isCompact_of_isClosed_isBounded (hA.preimage (continuous_unw w)) ?_
  have t : Tendsto (fun z : ℂ => pt (w + z⁻¹)) (cobounded ℂ) (𝓝 (pt w)) := by
    have h : Tendsto (fun z : ℂ => w + z⁻¹) (cobounded ℂ) (𝓝 (w + 0)) :=
      tendsto_const_nhds.add tendsto_inv₀_cobounded
    rw [add_zero] at h
    exact (OnePoint.continuous_coe.tendsto w).comp h
  have h1 : ∀ᶠ z in cobounded ℂ, pt (w + z⁻¹) ∈ Aᶜ := t (hA.isOpen_compl.mem_nhds hw)
  have h2 : ∀ᶠ z in cobounded ℂ, z ∈ (unw w ⁻¹' A)ᶜ := by
    filter_upwards [h1, eventually_ne_cobounded (0:ℂ)] with z hz hz0
    change unw w z ∉ A
    rw [unw, if_neg hz0]
    exact hz
  exact isBounded_def.2 h2

/-- **Janiszewski's theorem on the sphere**, for two ways which also miss a point outside both sets. -/
theorem sph_janiszewski {A B : Set Sph} {w : ℂ} (hA : IsClosed A) (hB : IsClosed B) (hwA : pt w ∉ A)
    (hwB : pt w ∉ B) (hc : IsPreconnected (A ∩ B)) {p q : Sph} (h1 : JoinedIn (A ∪ {pt w})ᶜ p q)
    (h2 : JoinedIn (B ∪ {pt w})ᶜ p q) : JoinedIn (A ∪ B)ᶜ p q := by
  have hpw : p ≠ pt w := fun e => h1.source_mem (Or.inr e)
  have hqw : q ≠ pt w := fun e => h1.target_mem (Or.inr e)
  have mc : ∀ C : Set Sph, JoinedIn (C ∪ {pt w})ᶜ p q →
      wch w q ∈ connectedComponentIn (unw w ⁻¹' C)ᶜ (wch w p) := by
    intro C h
    obtain ⟨γ, hγ⟩ := h
    have hne : ∀ t, γ t ≠ pt w := fun t e => hγ t (Or.inr e)
    have hcont : Continuous fun t => wch w (γ t) :=
      (continuousOn_wch w).comp_continuous γ.continuous hne
    refine (isPreconnected_range hcont).subset_connectedComponentIn ⟨0, by simp⟩ ?_ ⟨1, by simp⟩
    rintro _ ⟨t, rfl⟩ k
    exact hγ t (Or.inl (unw_wch (hne t) ▸ k))
  have m1 := mc A h1
  have m2 := mc B h2
  have hint : unw w ⁻¹' A ∩ unw w ⁻¹' B = wch w '' (A ∩ B) := by
    ext u
    constructor
    · intro h
      exact ⟨unw w u, h, wch_unw w u⟩
    · rintro ⟨v, hv, rfl⟩
      have hvw : v ≠ pt w := fun e => hwA (e ▸ hv.1)
      exact ⟨show unw w (wch w v) ∈ A by rw [unw_wch hvw]; exact hv.1,
        show unw w (wch w v) ∈ B by rw [unw_wch hvw]; exact hv.2⟩
  have ha0 : wch w p ∉ unw w ⁻¹' A ∪ unw w ⁻¹' B := by
    rintro (h | h)
    · exact connectedComponentIn_nonempty_iff.1 ⟨_, m1⟩ h
    · exact connectedComponentIn_nonempty_iff.1 ⟨_, m2⟩ h
  have hb0 : wch w q ∉ unw w ⁻¹' A ∪ unw w ⁻¹' B := by
    rintro (h | h)
    · exact connectedComponentIn_subset _ _ m1 h
    · exact connectedComponentIn_subset _ _ m2 h
  have kA := isCompact_unw hA hwA
  have kB := isCompact_unw hB hwB
  have key := QuantumZipper.CA.Topo.janiszewski kA kB
    (by rw [hint]; exact hc.image _ ((continuousOn_wch w).mono fun v hv e => hwA (e ▸ hv.1)))
    ha0 hb0 m1 m2
  have ha' := connectedComponentIn_nonempty_iff.1 ⟨_, key⟩
  have hopen : IsOpen (connectedComponentIn (unw w ⁻¹' A ∪ unw w ⁻¹' B)ᶜ (wch w p)) :=
    (kA.union kB).isClosed.isOpen_compl.connectedComponentIn
  have hconn : IsPathConnected (connectedComponentIn (unw w ⁻¹' A ∪ unw w ⁻¹' B)ᶜ (wch w p)) :=
    hopen.isConnected_iff_isPathConnected.1
      ⟨⟨_, mem_connectedComponentIn ha'⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := hconn.joinedIn _ (mem_connectedComponentIn ha') _ key
  have hγ' : ∀ t, γ t ∉ unw w ⁻¹' A ∪ unw w ⁻¹' B := fun t => connectedComponentIn_subset _ _ (hγ t)
  refine ⟨⟨⟨fun t => unw w (γ t), (continuous_unw w).comp γ.continuous⟩, by simp [γ.source, unw_wch hpw],
    by simp [γ.target, unw_wch hqw]⟩, fun t h => hγ' t h⟩

end IGBlueprint.Lib.N11_4Path
