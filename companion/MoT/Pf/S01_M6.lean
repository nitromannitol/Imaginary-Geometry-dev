import MoT.Pf.S01_M4

/-!
# General position: tame arcs in connected open sets

In a connected open set any two points are joined by an arc which meets the graph of a given
tiling in
finitely many pieces. The points joined to a given one by such an arc form an open set: near a
point of
the graph, run along a path up to its first point on the graph, and then along the frontier of a
face.
-/

open Set Function Topology Filter MoT.Top.Moore MoT.Pf.S01_M4
open scoped unitInterval Real

namespace MoT.Pf.S01_M6

variable {X : Type*} [TopologicalSpace X] {Γ O : Set X}

/-- The map `γ` meets `Γ` in finitely many pieces. -/
def TameMap (Γ : Set X) (γ : I → X) : Prop := ∃ S : Finset I, ∀ s t, s < t → (∀ u ∈ S, u ∉ Ioo s
    t) →
  γ '' Ioo s t ⊆ Γ ∨ Disjoint (γ '' Ioo s t) Γ

/-- `a` and `b` are the ends of a tame arc in `O`, or equal. -/
def Joined' (Γ O : Set X) (a b : X) : Prop := a = b ∨ ∃ γ : I → X, Continuous γ ∧ Injective γ ∧
  γ 0 = a ∧ γ 1 = b ∧ range γ ⊆ O ∧ TameMap Γ γ

omit [TopologicalSpace X] in
/-- A continuous strictly increasing change of time keeps a map tame. -/
theorem TameMap.comp_strictMono {γ : I → X} (h : TameMap Γ γ) {φ : I → I} (hφ : StrictMono φ)
    (hφc : Continuous φ) : TameMap Γ (γ ∘ φ) := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S.preimage φ hφ.injective.injOn, fun s t hst hu => ?_⟩
  have hsub : (γ ∘ φ) '' Ioo s t ⊆ γ '' Ioo (φ s) (φ t) := by
    rintro _ ⟨u, hu', rfl⟩
    exact ⟨φ u, ⟨hφ hu'.1, hφ hu'.2⟩, rfl⟩
  refine (hS (φ s) (φ t) (hφ hst) fun v hv hvI => ?_).imp hsub.trans fun h => h.mono_left hsub
  obtain ⟨u, huI, rfl⟩ := intermediate_value_Ioo hst.le hφc.continuousOn hvI
  exact hu u (Finset.mem_preimage.2 hv) huI

omit [TopologicalSpace X] in
theorem TameMap.comp_symm {γ : I → X} (h : TameMap Γ γ) : TameMap Γ (γ ∘ unitInterval.symm) := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S.image unitInterval.symm, fun s t hst hu => ?_⟩
  have hsub : (γ ∘ unitInterval.symm) '' Ioo s t ⊆
      γ '' Ioo (unitInterval.symm t) (unitInterval.symm s) := by
    rintro _ ⟨u, hu', rfl⟩
    exact ⟨_, ⟨unitInterval.strictAnti_symm hu'.2, unitInterval.strictAnti_symm hu'.1⟩, rfl⟩
  refine (hS _ _ (unitInterval.strictAnti_symm hst) fun v hv hvI => ?_).imp hsub.trans
    fun h => h.mono_left hsub
  refine hu (unitInterval.symm v) (Finset.mem_image_of_mem _ hv) ⟨?_, ?_⟩
  · have := unitInterval.strictAnti_symm hvI.2
    rwa [unitInterval.symm_symm] at this
  · have := unitInterval.strictAnti_symm hvI.1
    rwa [unitInterval.symm_symm] at this

omit [TopologicalSpace X] in
/-- A map whose range lies in `Γ` or misses it, save at the two ends, is tame. -/
theorem tameMap_of_interior {γ : I → X} (h : range γ ⊆ Γ ∨ ∀ u : I, 0 < u → u < 1 → γ u ∉ Γ) :
    TameMap Γ γ := by
  refine ⟨∅, fun s t _ _ => ?_⟩
  rcases h with h | h
  · exact Or.inl ((image_subset_range _ _).trans h)
  · refine Or.inr (disjoint_left.2 ?_)
    rintro _ ⟨u, hu, rfl⟩
    exact h u (unitInterval.nonneg'.trans_lt hu.1) (hu.2.trans_le unitInterval.le_one')

/-! ## Concatenation -/

/-- Two tame arcs which meet only where one ends and the next begins form a tame arc. -/
theorem tame_trans {a b d : X} (P : Path a b) (Q : Path b d) (hP : Injective P) (hQ : Injective Q)
    (hPQ : range P ∩ range Q ⊆ {b}) (hPt : TameMap Γ P) (hQt : TameMap Γ Q) :
    Injective (P.trans Q) ∧ TameMap Γ (P.trans Q) := by
  have hlow : ∀ u : I, (u : ℝ) ≤ 1 / 2 → ∃ v : I, (v : ℝ) = 2 * u ∧ P.trans Q u = P v := by
    intro u hu
    refine ⟨⟨2 * u, by linarith [u.2.1], by linarith⟩, rfl, ?_⟩
    rw [Path.trans_apply, dite_eq_left hu]
  have hhigh : ∀ u : I, 1 / 2 < (u : ℝ) → ∃ v : I, (v : ℝ) = 2 * u - 1 ∧ P.trans Q u = Q v := by
    intro u hu
    refine ⟨⟨2 * u - 1, by linarith, by linarith [u.2.2]⟩, rfl, ?_⟩
    rw [Path.trans_apply, dite_eq_right (not_le.2 hu)]
  constructor
  · have hmix : ∀ u v : I, (u : ℝ) ≤ 1 / 2 → 1 / 2 < (v : ℝ) → P.trans Q u ≠ P.trans Q v := by
      intro u v hu hv e
      obtain ⟨u', -, hu'⟩ := hlow u hu
      obtain ⟨v', hv'v, hv'⟩ := hhigh v hv
      rw [hu', hv'] at e
      have hb : Q v' = b := hPQ ⟨⟨u', e⟩, mem_range_self _⟩
      have h0 : v' = 0 := hQ (hb.trans Q.source.symm)
      rw [h0] at hv'v
      change (0 : ℝ) = _ at hv'v
      linarith
    intro u v e
    rcases le_or_gt (u : ℝ) (1 / 2) with hu | hu <;> rcases le_or_gt (v : ℝ) (1 / 2) with hv | hv
    · obtain ⟨u', huu, hu'⟩ := hlow u hu
      obtain ⟨v', hvv, hv'⟩ := hlow v hv
      rw [hu', hv'] at e
      rw [hP e] at huu
      exact Subtype.ext (by linarith)
    · exact absurd e (hmix u v hu hv)
    · exact absurd e.symm (hmix v u hv hu)
    · obtain ⟨u', huu, hu'⟩ := hhigh u hu
      obtain ⟨v', hvv, hv'⟩ := hhigh v hv
      rw [hu', hv'] at e
      rw [hQ e] at huu
      exact Subtype.ext (by linarith)
  · obtain ⟨S, hS⟩ := hPt
    obtain ⟨T, hT⟩ := hQt
    set half : I → I := fun u => ⟨u / 2, by linarith [u.2.1], by linarith [u.2.2]⟩ with hhalf
    set upper : I → I := fun u => ⟨(u + 1) / 2, by linarith [u.2.1], by linarith [u.2.2]⟩
      with hupper
    have hm : (1 / 2 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
    refine ⟨insert ⟨1 / 2, hm⟩ (S.image half ∪ T.image upper), fun s t hst hu => ?_⟩
    have hside : (t : ℝ) ≤ 1 / 2 ∨ 1 / 2 ≤ (s : ℝ) := by
      by_contra h
      push Not at h
      exact hu ⟨1 / 2, hm⟩ (Finset.mem_insert_self _ _) ⟨h.2, h.1⟩
    have hst' : (s : ℝ) < t := hst
    rcases hside with ht | hs
    · obtain ⟨s', hs', -⟩ := hlow s (hst'.le.trans ht)
      obtain ⟨t', ht', -⟩ := hlow t ht
      have hsub : P.trans Q '' Ioo s t ⊆ P '' Ioo s' t' := by
        rintro _ ⟨u, hu', rfl⟩
        have h1 : (s : ℝ) < u := hu'.1
        have h2 : (u : ℝ) < t := hu'.2
        obtain ⟨v, hv, e⟩ := hlow u (h2.le.trans ht)
        exact ⟨v, ⟨show (s' : ℝ) < v by linarith, show (v : ℝ) < t' by linarith⟩, e.symm⟩
      refine (hS s' t' (show (s' : ℝ) < t' by linarith) fun v hv hvI => ?_).imp hsub.trans
        fun h => h.mono_left hsub
      have h1 : (s' : ℝ) < v := hvI.1
      have h2 : (v : ℝ) < t' := hvI.2
      refine hu (half v) (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hv))) ⟨?_, ?_⟩
      · show (s : ℝ) < v / 2
        linarith
      · show (v : ℝ) / 2 < t
        linarith
    · have key : ∀ u : I, (s : ℝ) < u → ∃ v : I, (v : ℝ) = 2 * u - 1 ∧ P.trans Q u = Q v :=
        fun u h => hhigh u (hs.trans_lt h)
      have hs1 : 2 * (s : ℝ) - 1 ∈ I := ⟨by linarith, by linarith [s.2.2]⟩
      have ht1 : 2 * (t : ℝ) - 1 ∈ I := ⟨by linarith, by linarith [t.2.2]⟩
      have hsub : P.trans Q '' Ioo s t ⊆ Q '' Ioo ⟨_, hs1⟩ ⟨_, ht1⟩ := by
        rintro _ ⟨u, hu', rfl⟩
        have h1 : (s : ℝ) < u := hu'.1
        have h2 : (u : ℝ) < t := hu'.2
        obtain ⟨v, hv, e⟩ := key u h1
        exact ⟨v, ⟨show 2 * (s : ℝ) - 1 < v by linarith, show (v : ℝ) < 2 * t - 1 by linarith⟩,
          e.symm⟩
      refine (hT ⟨_, hs1⟩ ⟨_, ht1⟩ (show 2 * (s : ℝ) - 1 < 2 * t - 1 by linarith)
        fun v hv hvI => ?_).imp hsub.trans fun h => h.mono_left hsub
      have h1 : 2 * (s : ℝ) - 1 < v := hvI.1
      have h2 : (v : ℝ) < 2 * t - 1 := hvI.2
      refine hu (upper v) (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hv))) ⟨?_, ?_⟩
      · show (s : ℝ) < (v + 1) / 2
        linarith
      · show ((v : ℝ) + 1) / 2 < t
        linarith

/-- The affine change of time onto `[a, b]`. -/
theorem exists_affine {a b : I} (hab : a < b) : ∃ φ : I → I, StrictMono φ ∧ Continuous φ ∧
    φ 0 = a ∧ φ 1 = b ∧ ∀ u, φ u ∈ Icc a b := by
  have hd : (0 : ℝ) < b - a := sub_pos.2 hab
  have hmem : ∀ u : I, (a : ℝ) + u * (b - a) ∈ Icc (a : ℝ) b := fun u =>
    ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
  refine ⟨fun u => ⟨a + u * (b - a), a.2.1.trans (hmem u).1, (hmem u).2.trans b.2.2⟩,
    fun u v h => ?_, ?_, Subtype.ext (by simp), Subtype.ext (by simp), fun u => hmem u⟩
  · have h' : (u : ℝ) < v := h
    show (a : ℝ) + u * (b - a) < a + v * (b - a)
    nlinarith
  · exact Continuous.subtype_mk
      (continuous_const.add (continuous_subtype_val.mul continuous_const)) _

theorem joined_symm {a b : X} (h : Joined' Γ O a b) : Joined' Γ O b a := by
  rcases h with rfl | ⟨γ, hc, hi, h0, h1, hO, ht⟩
  · exact Or.inl rfl
  refine Or.inr ⟨γ ∘ unitInterval.symm, hc.comp unitInterval.continuous_symm,
    hi.comp unitInterval.symm_bijective.injective, by simp [h1], by simp [h0], ?_, ht.comp_symm⟩
  rw [unitInterval.symm_bijective.surjective.range_comp]
  exact hO

theorem joined_trans [T2Space X] {a b d : X} (h1 : Joined' Γ O a b) (h2 : Joined' Γ O b d) :
    Joined' Γ O a d := by
  rcases h1 with rfl | ⟨γ, hc, hi, h0, h1, hO, ht⟩
  · exact h2
  rcases h2 with rfl | ⟨δ, hc', hi', h0', h1', hO', ht'⟩
  · exact Or.inr ⟨γ, hc, hi, h0, h1, hO, ht⟩
  by_cases had : a = d
  · exact Or.inl had
  -- the last point of the second arc which lies on the first
  have hT : IsCompact (δ ⁻¹' range γ) := ((isCompact_range hc).isClosed.preimage hc').isCompact
  obtain ⟨t, ⟨s, hs⟩, htmax⟩ := hT.exists_isGreatest
    ⟨0, show δ 0 ∈ range γ from ⟨1, h1.trans h0'.symm⟩⟩
  have hP : s ≠ 0 → ∃ P : Path a (δ t), Injective P ∧ TameMap Γ P ∧ range P ⊆ range γ ∧
      range P ⊆ γ '' Icc 0 s := by
    intro hs0
    obtain ⟨φ, hm, hφc, hφ0, hφ1, hφI⟩ :=
      exists_affine (lt_of_le_of_ne unitInterval.nonneg' hs0.symm)
    refine ⟨⟨⟨γ ∘ φ, hc.comp hφc⟩, by simp [hφ0, h0], by simp [hφ1, hs]⟩, hi.comp hm.injective,
      ht.comp_strictMono hm hφc, range_comp_subset_range φ γ, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact ⟨φ u, hφI u, rfl⟩
  have hQ : t ≠ 1 → ∃ Q : Path (δ t) d, Injective Q ∧ TameMap Γ Q ∧ range Q ⊆ range δ ∧
      range Q ⊆ δ '' Icc t 1 := by
    intro ht1
    obtain ⟨φ, hm, hφc, hφ0, hφ1, hφI⟩ :=
      exists_affine (lt_of_le_of_ne unitInterval.le_one' ht1)
    refine ⟨⟨⟨δ ∘ φ, hc'.comp hφc⟩, by simp [hφ0], by simp [hφ1, h1']⟩, hi'.comp hm.injective,
      ht'.comp_strictMono hm hφc, range_comp_subset_range φ δ, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact ⟨φ u, hφI u, rfl⟩
  have hdone : ∀ {x y : X} (P : Path x y), Injective P → TameMap Γ P → range P ⊆ O →
      Joined' Γ O x y := fun P hi ht hO =>
    Or.inr ⟨P, P.continuous, hi, P.source, P.target, hO, ht⟩
  by_cases hs0 : s = 0
  · have hta : δ t = a := by rw [← hs, hs0, h0]
    have ht1 : t ≠ 1 := fun e => had (by rw [← hta, e, h1'])
    obtain ⟨Q, hQi, hQt, hQr, -⟩ := hQ ht1
    exact hta ▸ hdone Q hQi hQt (hQr.trans hO')
  by_cases ht1 : t = 1
  · have htd : δ t = d := by rw [ht1, h1']
    obtain ⟨P, hPi, hPt, hPr, -⟩ := hP hs0
    exact htd ▸ hdone P hPi hPt (hPr.trans hO)
  obtain ⟨P, hPi, hPt, hPr, hPr'⟩ := hP hs0
  obtain ⟨Q, hQi, hQt, hQr, hQr'⟩ := hQ ht1
  have hPQ : range P ∩ range Q ⊆ {δ t} := by
    rintro x ⟨hxP, hxQ⟩
    obtain ⟨v, hv, rfl⟩ := hQr' hxQ
    have hvt : v ≤ t := htmax (show δ v ∈ range γ from hPr hxP)
    rw [mem_singleton_iff, le_antisymm hvt hv.1]
  obtain ⟨hi3, ht3⟩ := tame_trans P Q hPi hQi hPQ hPt hQt
  refine hdone (P.trans Q) hi3 ht3 ?_
  rw [Path.trans_range]
  exact union_subset (hPr.trans hO) (hQr.trans hO')

/-! ## The neighbourhoods -/

/-- An arc of `range γ` as a tame join. -/
theorem joined_of_isArc {A : Set X} {a b : X} (hA : IsArc A a b) (hO : A ⊆ O)
    (h : A ⊆ Γ ∨ Disjoint A Γ) : Joined' Γ O a b := by
  obtain ⟨γ, hc, hi, h0, h1, rfl⟩ := hA
  exact Or.inr ⟨γ, hc, hi, h0, h1, hO, tameMap_of_interior (h.imp_right fun h u _ _ =>
    disjoint_left.1 h (mem_range_self u))⟩

/-- The points of a simple closed curve near a given one are joined to it by short arcs of the
curve. -/
theorem exists_short_arc [T2Space X] {J O : Set X} (hJ : IsSCC J) {x : X} (hx : x ∈ J)
    (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ N ∈ 𝓝 x, ∀ z ∈ N ∩ J, z = x ∨ ∃ A, IsArc A z x ∧ A ⊆ J ∩ O := by
  obtain ⟨e, hc, hi, rfl⟩ := hJ
  obtain ⟨w, rfl⟩ := hx
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hO.preimage (hc.comp Circle.exp.continuous)) θ hxO
  obtain ⟨δ, hδ, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ < ε :=
    ⟨min 1 (ε / 2), lt_min one_pos (by linarith), min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith)⟩
  have hπ := Real.two_le_pi
  set K := (e ∘ Circle.exp) '' Icc (θ + δ) (θ - δ + 2 * π) with hK
  have hKc : IsClosed K := (isCompact_Icc.image (hc.comp Circle.exp.continuous)).isClosed
  have hxK : e (Circle.exp θ) ∉ K := by
    rintro ⟨t, ht, h⟩
    have := angle_eq (hi h) (by linarith [ht.2]) (by linarith [ht.1])
    linarith [ht.1]
  refine ⟨Kᶜ, hKc.isOpen_compl.mem_nhds hxK, ?_⟩
  rintro z ⟨hzK, w, rfl⟩
  obtain ⟨t, ht, rfl⟩ : w ∈ Circle.exp '' Icc (θ - δ) (θ - δ + 2 * π) := by
    rw [Circle.periodic_exp.image_Icc Real.two_pi_pos]
    exact Circle.exp_surjective w
  have htδ : t < θ + δ := not_le.1 fun h => hzK ⟨t, ⟨h, ht.2⟩, rfl⟩
  have hin : ∀ u v : ℝ, θ - δ ≤ u → v ≤ θ + δ → (e ∘ Circle.exp) '' Icc u v ⊆ range e ∩ O := by
    rintro u v hu hv _ ⟨r, hr, rfl⟩
    refine ⟨mem_range_self _, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  rcases lt_trichotomy t θ with h | rfl | h
  · exact Or.inr ⟨_, isArc_circle hc hi h (by linarith [ht.1]), hin _ _ ht.1 (by linarith)⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨_, isArc_symm (isArc_circle hc hi h (by linarith)),
      hin _ _ (by linarith) htδ.le⟩

/-- Every point near a point of `O` is joined to it by a tame arc. -/
theorem joined_nhds (h : SphereLike X) (𝒯 : Tiling X) (hO : IsOpen O) {x : X} (hx : x ∈ O) :
    ∃ N ∈ 𝓝 x, ∀ y ∈ N, Joined' 𝒯.graph O y x := by
  have := h.metrizable
  have := h.locPath
  have hΓ : IsClosed 𝒯.graph := 𝒯.finite.isClosed_biUnion fun _ _ => isClosed_frontier
  have hpath : ∀ M : Set X, M ∈ 𝓝 x → ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∃ β : Path y x, range β ⊆ M := by
    intro M hM
    have hxM : x ∈ interior M := mem_interior_iff_mem_nhds.2 hM
    have ho : IsOpen (connectedComponentIn (interior M) x) := isOpen_interior.connectedComponentIn
    have hpc : IsPathConnected (connectedComponentIn (interior M) x) :=
      ho.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hxM)
    refine ⟨_, ho.mem_nhds (mem_connectedComponentIn hxM), fun y hy => ?_⟩
    have hj := hpc.joinedIn y hy x (mem_connectedComponentIn hxM)
    exact ⟨hj.somePath, range_subset_iff.2 fun u =>
      interior_subset (connectedComponentIn_subset _ _ (hj.somePath_mem u))⟩
  by_cases hxΓ : x ∈ 𝒯.graph
  swap
  · obtain ⟨N, hN, hβ⟩ := hpath (O ∩ 𝒯.graphᶜ) (inter_mem (hO.mem_nhds hx)
      (hΓ.isOpen_compl.mem_nhds hxΓ))
    refine ⟨N, hN, fun y hy => ?_⟩
    by_cases hyx : y = x
    · exact Or.inl hyx
    obtain ⟨β, hβr⟩ := hβ y hy
    obtain ⟨A, hA, hAβ⟩ := MoT.Pf.S01_M3.exists_arc_of_path hyx β
    exact joined_of_isArc hA ((hAβ.trans hβr).trans inter_subset_left)
      (Or.inr (disjoint_left.2 fun w hw => (hβr (hAβ hw)).2))
  have hface : ∀ W ∈ 𝒯.faces, ∃ N ∈ 𝓝 x, ∀ z ∈ N ∩ frontier W,
      z = x ∨ ∃ A, IsArc A z x ∧ A ⊆ frontier W ∩ O := by
    intro W hW
    by_cases hxW : x ∈ frontier W
    · exact exists_short_arc (𝒯.face W hW).2.2 hxW hO hx
    · exact ⟨_, isClosed_frontier.isOpen_compl.mem_nhds hxW, fun z hz => absurd hz.2 hz.1⟩
  choose! M hM hMz using hface
  obtain ⟨N, hN, hβ⟩ := hpath (O ∩ ⋂ W ∈ 𝒯.faces, M W)
    (inter_mem (hO.mem_nhds hx) ((biInter_mem 𝒯.finite).2 hM))
  refine ⟨N, hN, fun y hy => ?_⟩
  obtain ⟨β, hβr⟩ := hβ y hy
  -- the first point of the path on the graph
  have hT : IsCompact (β ⁻¹' 𝒯.graph) := (hΓ.preimage β.continuous).isCompact
  obtain ⟨t, htΓ, htmin⟩ := hT.exists_isLeast ⟨1, show β 1 ∈ 𝒯.graph by rwa [β.target]⟩
  have hzx : Joined' 𝒯.graph O (β t) x := by
    obtain ⟨W, hW, hzW⟩ := mem_iUnion₂.1 (show β t ∈ 𝒯.graph from htΓ)
    rcases hMz W hW (β t) ⟨mem_iInter₂.1 (hβr (mem_range_self t)).2 W hW, hzW⟩ with e | ⟨A, hA, hAs⟩
    · exact Or.inl e
    · refine joined_of_isArc hA (hAs.trans inter_subset_right) (Or.inl ?_)
      exact (hAs.trans inter_subset_left).trans
        (subset_biUnion_of_mem (u := fun W => frontier W) hW)
  refine joined_trans ?_ hzx
  by_cases hyz : y = β t
  · exact Or.inl hyz
  have hmul : Continuous fun s : I => s * t :=
    Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
  set β' : Path y (β t) :=
    ⟨⟨fun s => β (s * t), β.continuous.comp hmul⟩, by simp, by simp⟩ with hβ'
  obtain ⟨A, hA, hAβ⟩ := MoT.Pf.S01_M3.exists_arc_of_path hyz β'
  obtain ⟨γ, hc, hi, h0, h1, rfl⟩ := hA
  have hsub : range β' ⊆ range β := by
    rintro _ ⟨s, rfl⟩
    exact ⟨s * t, rfl⟩
  refine Or.inr ⟨γ, hc, hi, h0, h1, (hAβ.trans hsub).trans (hβr.trans inter_subset_left),
    tameMap_of_interior (Or.inr fun u _ hu1 hΓu => ?_)⟩
  obtain ⟨s, hs⟩ := hAβ (mem_range_self u)
  have hle : s * t ≤ t := mul_le_of_le_one_left t.2.1 s.2.2
  have hs' : β (s * t) = γ u := hs
  have hst : s * t = t := le_antisymm hle (htmin (show β (s * t) ∈ 𝒯.graph from hs' ▸ hΓu))
  rw [hst, ← h1] at hs'
  exact hu1.ne (hi hs'.symm)

/-- **M6.** General position: arcs in connected open sets can be taken tame for a given tiling. -/
theorem SphereLike.exists_tame_arc (h : SphereLike X) (𝒯 : Tiling X) {O : Set X} (hO : IsOpen O)
    (hOc : IsConnected O) {p q : X} (hp : p ∈ O) (hq : q ∈ O) (hpq : p ≠ q) :
    ∃ c, IsArc c p q ∧ c ⊆ O ∧ Tame 𝒯.graph c := by
  have := h.metrizable
  set R := {y | y ∈ O ∧ Joined' 𝒯.graph O p y} with hR
  have hRo : IsOpen R := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    obtain ⟨N, hN, hNy⟩ := joined_nhds h 𝒯 hO hy.1
    exact mem_of_superset (inter_mem (hO.mem_nhds hy.1) hN) fun z hz =>
      ⟨hz.1, joined_trans hy.2 (joined_symm (hNy z hz.2))⟩
  have hsub : O ⊆ R := by
    refine hOc.isPreconnected.subset_of_closure_inter_subset hRo ⟨p, hp, hp, Or.inl rfl⟩ ?_
    rintro y ⟨hyc, hyO⟩
    obtain ⟨N, hN, hNy⟩ := joined_nhds h 𝒯 hO hyO
    obtain ⟨z, hzN, hzR⟩ := mem_closure_iff_nhds.1 hyc N hN
    exact ⟨hyO, joined_trans hzR.2 (hNy z hzN)⟩
  rcases (hsub hq).2 with e | ⟨γ, hc, hi, h0, h1, hγO, ht⟩
  · exact absurd e hpq
  exact ⟨range γ, ⟨γ, hc, hi, h0, h1, rfl⟩, hγO, γ, hc, hi, rfl, ht⟩

end MoT.Pf.S01_M6
