import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import MoT.Pf.S01_M3

/-!
# Arcs, local access and Jordan's theorem in a sphere-like space

In a space with Janiszewski's property, without cut points, in which simple closed curves separate:
arcs do not separate; a face is connected near each point of its frontier, inside any given
neighbourhood; and the complement of a simple closed curve consists of two faces, each of which
has the
whole curve as its frontier.
-/

open Set Function Topology MoT.Top.Moore
open scoped unitInterval Real

namespace MoT.Pf.S01_M4

variable {X : Type*} [TopologicalSpace X]

/-- A connected set which misses the frontier of an open set and meets the set lies in it. -/
theorem subset_of_disjoint_frontier {W C : Set X} (hW : IsOpen W) (hC : IsPreconnected C)
    (hd : Disjoint C (frontier W)) (hne : (C ∩ W).Nonempty) : C ⊆ W := by
  refine hC.subset_left_of_subset_union hW isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun x hx => ?_) hne
  by_cases h : x ∈ closure W
  · refine Or.inl (by_contra fun hxW => disjoint_left.1 hd hx ?_)
    rw [hW.frontier_eq]
    exact ⟨h, hxW⟩
  · exact Or.inr h

/-- **M4a.** Arcs do not separate. -/
theorem SphereLike.arc_off (h : SphereLike X) {A : Set X} {p q a b : X} (hA : IsArc A p q)
    (ha : a ∉ A) (hb : b ∉ A) : Off A a b := by
  have := h.metrizable
  have := h.locPath
  obtain ⟨γ, hγc, hγi, -, -, rfl⟩ := hA
  -- each time has a neighbourhood whose image does not separate
  have hloc : ∀ u : I, ∃ U : Set I, IsOpen U ∧ u ∈ U ∧ ∀ s ⊆ U, Off (γ '' s) a b := by
    intro u
    have hau : a ∈ ({γ u}ᶜ : Set X) := fun e => ha ⟨u, (mem_singleton_iff.1 e).symm⟩
    have hbu : b ∈ ({γ u}ᶜ : Set X) := fun e => hb ⟨u, (mem_singleton_iff.1 e).symm⟩
    have hpc : IsPathConnected ({γ u}ᶜ : Set X) :=
      isOpen_compl_singleton.isConnected_iff_isPathConnected.1 ⟨⟨a, hau⟩, h.noCut _⟩
    obtain ⟨β, hβ⟩ := hpc.joinedIn a hau b hbu
    refine ⟨(γ ⁻¹' range β)ᶜ,
      ((isCompact_range β.continuous).isClosed.preimage hγc).isOpen_compl, ?_, fun s hs => ?_⟩
    · rintro ⟨t, ht⟩
      exact hβ t ht
    · refine (isPreconnected_range β.continuous).subset_connectedComponentIn
        (show a ∈ range β from ⟨0, β.source⟩) ?_ (show b ∈ range β from ⟨1, β.target⟩)
      rintro _ ⟨t, rfl⟩ ⟨v, hv, e⟩
      exact hs hv ⟨t, e.symm⟩
  choose U hUo hUu hU using hloc
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hUo
    (fun u _ => mem_iUnion.2 ⟨u, hUu u⟩)
  have key : ∀ k, Off (γ '' Icc 0 (t k)) a b := by
    intro k
    induction k with
    | zero =>
      obtain ⟨u, hu⟩ := ht 0
      rw [ht0] at hu ⊢
      exact hU u _ ((Icc_subset_Icc_right unitInterval.nonneg').trans hu)
    | succ k ih =>
      obtain ⟨u, hu⟩ := ht k
      have h0 : (0 : I) ≤ t k := unitInterval.nonneg'
      have h1 : t k ≤ t (k + 1) := htm k.le_succ
      rw [← Icc_union_Icc_eq_Icc h0 h1, image_union]
      refine h.jan _ _ (isCompact_Icc.image hγc).isClosed (isCompact_Icc.image hγc).isClosed
        ?_ _ _ ih (hU u _ hu)
      rw [← image_inter hγi, Icc_inter_Icc_eq_singleton h0 h1, image_singleton]
      exact isPreconnected_singleton
  have := key n
  rw [hn n le_rfl] at this
  have huniv : Icc (0 : I) 1 = univ :=
    eq_univ_of_forall fun x => ⟨unitInterval.nonneg', unitInterval.le_one'⟩
  rwa [huniv, image_univ] at this

/-! ## Arcs of a simple closed curve -/

theorem isArc_symm {A : Set X} {p q : X} (hA : IsArc A p q) : IsArc A q p := by
  obtain ⟨γ, hc, hi, h0, h1, hr⟩ := hA
  refine ⟨γ ∘ unitInterval.symm, hc.comp unitInterval.continuous_symm,
    hi.comp unitInterval.symm_bijective.injective, by simp [h1], by simp [h0], ?_⟩
  rw [unitInterval.symm_bijective.surjective.range_comp, hr]

/-- Two angles less than a full turn apart give the same point only if they are equal. -/
theorem angle_eq {s t : ℝ} (h : Circle.exp s = Circle.exp t) (h1 : s - t < 2 * π)
    (h2 : t - s < 2 * π) : s = t := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hπ := Real.pi_pos
  have h3 : (m : ℝ) < 1 := by nlinarith
  have h4 : (-1 : ℝ) < m := by nlinarith
  have h5 : m < 1 := by exact_mod_cast h3
  have h6 : -1 < m := by exact_mod_cast h4
  obtain rfl : m = 0 := by omega
  simpa using hm

theorem isArc_circle {e : Circle → X} (hc : Continuous e) (hi : Injective e) {α β : ℝ} (hab : α < β)
    (h2 : β < α + 2 * π) :
    IsArc ((e ∘ Circle.exp) '' Icc α β) (e (Circle.exp α)) (e (Circle.exp β)) := by
  have hd : 0 < β - α := sub_pos.2 hab
  have hmem : ∀ t : I, α + t * (β - α) ∈ Icc α β := fun t => by
    constructor
    · nlinarith [t.2.1]
    · nlinarith [t.2.2]
  refine ⟨fun t => e (Circle.exp (α + t * (β - α))), ?_, fun s t h => ?_, by simp, by simp, ?_⟩
  · exact hc.comp (Circle.exp.continuous.comp
      (continuous_const.add (continuous_subtype_val.mul continuous_const)))
  · have h' := angle_eq (hi h) (by linarith [(hmem s).2, (hmem t).1])
      (by linarith [(hmem t).2, (hmem s).1])
    exact Subtype.ext (mul_right_cancel₀ hd.ne' (by linarith))
  · apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, hmem t, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      have ht : (y - α) / (β - α) ∈ I :=
        ⟨div_nonneg (by linarith [hy.1]) hd.le, (div_le_one hd).2 (by linarith [hy.2])⟩
      refine ⟨⟨_, ht⟩, ?_⟩
      simp only [comp_apply]
      rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel]

/-- Away from a neighbourhood of one of its points, a simple closed curve lies in an arc which
misses
the point. -/
theorem exists_arc_around {J O : Set X} (hJ : IsSCC J) {x : X} (hx : x ∈ J) (hO : IsOpen O)
    (hxO : x ∈ O) : ∃ K p q, IsArc K p q ∧ K ⊆ J ∧ x ∉ K ∧ J \ O ⊆ K := by
  obtain ⟨e, hc, hi, rfl⟩ := hJ
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hO.preimage (hc.comp Circle.exp.continuous)) θ hxO
  obtain ⟨δ, hδ, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ < ε :=
    ⟨min 1 (ε / 2), lt_min one_pos (by linarith), min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith)⟩
  have hπ := Real.two_le_pi
  refine ⟨_, _, _, isArc_circle hc hi (α := θ + δ) (β := θ - δ + 2 * π) (by linarith)
    (by linarith), ?_, ?_, ?_⟩
  · rintro _ ⟨t, _, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨t, ht, h⟩
    have := angle_eq (hi h) (by linarith [ht.2]) (by linarith [ht.1])
    linarith [ht.1]
  · rintro y ⟨⟨w, rfl⟩, hyO⟩
    obtain ⟨t, ht, rfl⟩ : w ∈ Circle.exp '' Icc (θ - δ) (θ - δ + 2 * π) := by
      rw [Circle.periodic_exp.image_Icc Real.two_pi_pos]
      exact Circle.exp_surjective w
    refine ⟨t, ⟨le_of_not_ge fun h => hyO ?_, ht.2⟩, rfl⟩
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith⟩

/-- Two points cut a simple closed curve into two arcs. -/
theorem exists_two_arcs {J : Set X} (hJ : IsSCC J) {p q : X} (hp : p ∈ J) (hq : q ∈ J) (hpq : p ≠
    q) :
    ∃ J₁ J₂, IsArc J₁ p q ∧ IsArc J₂ p q ∧ J₁ ∪ J₂ = J ∧ J₁ ∩ J₂ = {p, q} := by
  obtain ⟨e, hc, hi, rfl⟩ := hJ
  obtain ⟨z, rfl⟩ := hp
  obtain ⟨w, rfl⟩ := hq
  obtain ⟨α, rfl⟩ := Circle.exp_surjective z
  obtain ⟨β, hβ, rfl⟩ : w ∈ Circle.exp '' Ioc α (α + 2 * π) := by
    rw [Circle.periodic_exp.image_Ioc Real.two_pi_pos]
    exact Circle.exp_surjective w
  have hper : Circle.exp (α + 2 * π) = Circle.exp α := Circle.periodic_exp α
  have hβ2 : β < α + 2 * π := lt_of_le_of_ne hβ.2 fun h => hpq (by rw [h, hper])
  have h1 := isArc_circle hc hi hβ.1 hβ2
  have h2 := isArc_circle hc hi hβ2 (by linarith [hβ.1] : α + 2 * π < β + 2 * π)
  rw [hper] at h2
  refine ⟨_, _, h1, isArc_symm h2, ?_, Subset.antisymm ?_ ?_⟩
  · rw [← image_union, Icc_union_Icc_eq_Icc hβ.1.le hβ2.le, image_comp,
      Circle.periodic_exp.image_Icc Real.two_pi_pos, Circle.exp_surjective.range_eq, image_univ]
  · rintro y ⟨⟨s, hs, rfl⟩, ⟨t, ht, h⟩⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hi h)
    have hπ := Real.pi_pos
    have h3 : (m : ℝ) < 2 := by nlinarith [hs.1, hs.2, ht.1, ht.2, hβ.1]
    have h4 : (-1 : ℝ) < m := by nlinarith [hs.1, hs.2, ht.1, ht.2]
    have h5 : m < 2 := by exact_mod_cast h3
    have h6 : -1 < m := by exact_mod_cast h4
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · simp only [Int.cast_zero, zero_mul, add_zero] at hm
      have : s = β := le_antisymm hs.2 (hm ▸ ht.1)
      exact Or.inr (by rw [this]; rfl)
    · simp only [Int.cast_one, one_mul] at hm
      have : s = α := le_antisymm (by linarith [ht.2]) hs.1
      exact Or.inl (by rw [this]; rfl)
  · rintro y (rfl | rfl)
    · exact ⟨⟨α, ⟨le_rfl, hβ.1.le⟩, rfl⟩, ⟨α + 2 * π, ⟨hβ2.le, le_rfl⟩, congrArg e hper⟩⟩
    · exact ⟨⟨β, ⟨hβ.1.le, le_rfl⟩, rfl⟩, ⟨β, ⟨le_rfl, hβ2.le⟩, rfl⟩⟩

theorem isClosed_of_isArc [T2Space X] {A : Set X} {p q : X} (hA : IsArc A p q) : IsClosed A := by
  obtain ⟨γ, hc, -, -, -, rfl⟩ := hA
  exact (isCompact_range hc).isClosed

theorem isPreconnected_of_isArc {A : Set X} {p q : X} (hA : IsArc A p q) : IsPreconnected A := by
  obtain ⟨γ, hc, -, -, -, rfl⟩ := hA
  exact isPreconnected_range hc

theorem ends_mem_of_isArc {A : Set X} {p q : X} (hA : IsArc A p q) : p ∈ A ∧ q ∈ A := by
  obtain ⟨γ, -, -, h0, h1, rfl⟩ := hA
  exact ⟨⟨0, h0⟩, ⟨1, h1⟩⟩

theorem interior_nonempty_of_isArc {A : Set X} {p q : X} (hA : IsArc A p q) :
    (A \ {p, q}).Nonempty := by
  obtain ⟨γ, -, hi, rfl, rfl, rfl⟩ := hA
  obtain ⟨m, hm0, hm1⟩ := exists_between (zero_lt_one : (0 : I) < 1)
  refine ⟨γ m, mem_range_self _, ?_⟩
  rintro (h | h)
  · exact hm0.ne' (hi h)
  · exact hm1.ne (hi h)

/-! ## Local access -/

/-- **M4b.** Near a point of its frontier a face is connected inside any given neighbourhood. -/
theorem SphereLike.local_access (h : SphereLike X) {W O : Set X} (hW : IsFace W) {x : X}
    (hx : x ∈ frontier W) (hO : O ∈ 𝓝 x) :
    ∃ N ∈ 𝓝 x, ∀ y ∈ N ∩ W, ∀ z ∈ N ∩ W, z ∈ connectedComponentIn (O ∩ W) y := by
  have := h.metrizable
  have := h.locPath
  obtain ⟨hWo, hWc, hJ⟩ := hW
  set J := frontier W with hJdef
  have hxO : x ∈ interior O := mem_interior_iff_mem_nhds.2 hO
  obtain ⟨K, p, q, hK, hKJ, hxK, hJK⟩ := exists_arc_around hJ hx isOpen_interior hxO
  have hKc : IsClosed K := isClosed_of_isArc hK
  set B := K ∪ (interior O)ᶜ with hB
  have hBc : IsClosed B := hKc.union isOpen_interior.isClosed_compl
  have hxB : x ∈ Bᶜ := fun h => h.elim hxK fun h => h hxO
  set N := connectedComponentIn Bᶜ x with hN
  refine ⟨N, (hBc.isOpen_compl.connectedComponentIn).mem_nhds (mem_connectedComponentIn hxB),
    fun y hy z hz => ?_⟩
  have hWJ : W ⊆ Jᶜ := fun w hw hwJ => by
    rw [hJdef, hWo.frontier_eq] at hwJ
    exact hwJ.2 hw
  have h1 : Off J y z := hWc.isPreconnected.subset_connectedComponentIn hy.2 hWJ hz.2
  have h2 : Off B y z := by
    have : N = connectedComponentIn Bᶜ y := connectedComponentIn_eq hy.1
    show z ∈ connectedComponentIn Bᶜ y
    exact this ▸ hz.1
  have hJB : J ∩ B = K := by
    apply Subset.antisymm
    · rintro w ⟨hwJ, hwK | hwO⟩
      exacts [hwK, hJK ⟨hwJ, hwO⟩]
    · exact fun w hw => ⟨hKJ hw, Or.inl hw⟩
  have h3 : Off (J ∪ B) y z :=
    h.jan J B isClosed_frontier hBc (hJB ▸ isPreconnected_of_isArc hK) y z h1 h2
  set C := connectedComponentIn (J ∪ B)ᶜ y with hC
  have hyC : y ∈ C := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, h3⟩)
  have hCsub : C ⊆ (J ∪ B)ᶜ := connectedComponentIn_subset _ _
  have hCW : C ⊆ W := subset_of_disjoint_frontier hWo isPreconnected_connectedComponentIn
    (disjoint_left.2 fun w hw hwJ => hCsub hw (Or.inl hwJ)) ⟨y, hyC, hy.2⟩
  have hCO : C ⊆ O := fun w hw =>
    interior_subset (by_contra fun hwO => hCsub hw (Or.inr (Or.inr hwO)))
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hyC
    (subset_inter hCO hCW) h3

/-! ## Jordan's theorem -/

/-- Each component of the complement of a simple closed curve is a face with the curve as
frontier. -/
theorem face_component (h : SphereLike X) {J : Set X} (hJ : IsSCC J) {y : X} (hy : y ∈ Jᶜ) :
    IsFace (connectedComponentIn Jᶜ y) ∧ frontier (connectedComponentIn Jᶜ y) = J := by
  have := h.metrizable
  have := h.locPath
  have hJc : IsClosed J := by
    obtain ⟨e, hc, -, rfl⟩ := hJ
    exact (isCompact_range hc).isClosed
  set W := connectedComponentIn Jᶜ y with hWdef
  have hWo : IsOpen W := hJc.isOpen_compl.connectedComponentIn
  have hyW : y ∈ W := mem_connectedComponentIn hy
  have hfJ : frontier W ⊆ J := by
    intro z hz
    rw [hWo.frontier_eq] at hz
    by_contra hzJ
    obtain ⟨t, htV, htW⟩ := mem_closure_iff.1 hz.1 _ hJc.isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn (show z ∈ Jᶜ from hzJ))
    have : W = connectedComponentIn Jᶜ z :=
      (connectedComponentIn_eq htW).trans (connectedComponentIn_eq htV).symm
    exact hz.2 (this ▸ mem_connectedComponentIn hzJ)
  have hfr : frontier W = J := by
    refine Subset.antisymm hfJ fun j hj => by_contra fun hjf => ?_
    obtain ⟨K, p, q, hK, hKJ, -, hJK⟩ :=
      exists_arc_around hJ hj isClosed_frontier.isOpen_compl hjf
    have hfK : frontier W ⊆ K := fun w hw => hJK ⟨hfJ hw, not_not_intro hw⟩
    obtain ⟨b, hbJ, hbW⟩ : ∃ b ∈ Jᶜ, b ∉ W := by
      by_contra hcon
      push Not at hcon
      have : Jᶜ = W := Subset.antisymm hcon (connectedComponentIn_subset _ _)
      exact h.sep J hJ (this ▸ isPreconnected_connectedComponentIn)
    have hyK : y ∉ K := fun hk => hy (hKJ hk)
    have hbK : b ∉ K := fun hk => hbJ (hKJ hk)
    have hoff : b ∈ connectedComponentIn Kᶜ y := SphereLike.arc_off h hK hyK hbK
    refine hbW (subset_of_disjoint_frontier hWo isPreconnected_connectedComponentIn
      (disjoint_left.2 fun w hw hwf => connectedComponentIn_subset Kᶜ y hw (hfK hwf))
      ⟨y, mem_connectedComponentIn hyK, hyW⟩ hoff)
  exact ⟨⟨hWo, isConnected_connectedComponentIn_iff.2 hy, hfr ▸ hJ⟩, hfr⟩

/-- Near each point of the curve there is a point of the curve which a path inside a given side
reaches. -/
theorem exists_accessible [LocallyPathConnectedSpace X] {J W U : Set X} (hWo : IsOpen W)
    (hfr : frontier W = J) {w₀ : X} (hw₀ : w₀ ∈ W) (hWc : IsPreconnected W) {j : X} (hj : j ∈ J)
    (hU : IsOpen U) (hjU : j ∈ U) : ∃ p ∈ J ∩ U, JoinedIn (insert p W) w₀ p := by
  have hWJ : ∀ w ∈ W, w ∉ J := fun w hw hwJ => by
    rw [← hfr, hWo.frontier_eq] at hwJ
    exact hwJ.2 hw
  set N := connectedComponentIn U j with hN
  have hNo : IsOpen N := hU.connectedComponentIn
  have hjN : j ∈ N := mem_connectedComponentIn hjU
  have hjW : j ∈ closure W := frontier_subset_closure (hfr ▸ hj)
  obtain ⟨w, hwN, hwW⟩ := mem_closure_iff.1 hjW N hNo hjN
  have hNp : IsPathConnected N :=
    hNo.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hjU)
  obtain ⟨β, hβ⟩ := hNp.joinedIn w hwN j hjN
  have hJc : IsClosed J := hfr ▸ isClosed_frontier
  have hT : IsCompact (β ⁻¹' J) := (hJc.preimage β.continuous).isCompact
  obtain ⟨t, htJ, htmin⟩ := hT.exists_isLeast ⟨1, show β 1 ∈ J by rw [β.target]; exact hj⟩
  have h0t : (0 : I) < t := by
    refine lt_of_le_of_ne unitInterval.nonneg' fun e => hWJ w hwW ?_
    have : β t ∈ J := htJ
    rwa [← e, β.source] at this
  have hbefore : β '' Iio t ⊆ W := by
    refine subset_of_disjoint_frontier hWo (isPreconnected_Iio.image _ β.continuous.continuousOn)
      (disjoint_left.2 ?_) ⟨w, ⟨0, h0t, β.source⟩, hwW⟩
    rintro _ ⟨s, hs, rfl⟩ hsf
    exact not_le.2 hs (htmin (show β s ∈ J from hfr ▸ hsf))
  refine ⟨β t, ⟨htJ, connectedComponentIn_subset _ _ (hβ t)⟩, ?_⟩
  have hww : JoinedIn W w₀ w :=
    (hWo.isConnected_iff_isPathConnected.1 ⟨⟨w₀, hw₀⟩, hWc⟩).joinedIn w₀ hw₀ w hwW
  refine (hww.mono (subset_insert _ _)).trans ?_
  have hmul : Continuous fun s : I => s * t :=
    Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
  refine ⟨⟨⟨fun s => β (s * t), β.continuous.comp hmul⟩, by simp, by simp⟩, fun s => ?_⟩
  have hle : s * t ≤ t := mul_le_of_le_one_left t.2.1 s.2.2
  rcases hle.eq_or_lt with e | hlt
  · exact Or.inl (congrArg β e)
  · exact Or.inr (hbefore ⟨_, hlt, rfl⟩)

/-- The complement of a simple closed curve does not have three components. -/
theorem not_three (h : SphereLike X) {J : Set X} (hJ : IsSCC J) {a b d : X} (ha : a ∈ Jᶜ)
    (hb : b ∈ Jᶜ) (hd : d ∈ Jᶜ) (hab : b ∉ connectedComponentIn Jᶜ a)
    (had : d ∉ connectedComponentIn Jᶜ a) (hbd : d ∉ connectedComponentIn Jᶜ b) : False := by
  have := h.metrizable
  have := h.locPath
  obtain ⟨⟨hao, hac, -⟩, haf⟩ := face_component h hJ ha
  obtain ⟨⟨-, hbc, -⟩, hbf⟩ := face_component h hJ hb
  obtain ⟨⟨-, hdc, -⟩, hdf⟩ := face_component h hJ hd
  -- two points of the curve which the first side reaches
  obtain ⟨j₁, hj₁, j₂, hj₂, hj⟩ : ∃ j₁ ∈ J, ∃ j₂ ∈ J, j₁ ≠ j₂ := by
    obtain ⟨e, -, hi, rfl⟩ := hJ
    exact ⟨e (Circle.exp 0), mem_range_self _, e (Circle.exp 1), mem_range_self _, fun h => by
      have := angle_eq (hi h) (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])
      exact zero_ne_one this⟩
  obtain ⟨U₁, U₂, hU₁, hU₂, h₁, h₂, hU⟩ := t2_separation hj
  obtain ⟨p, ⟨hpJ, hpU⟩, hp⟩ := exists_accessible hao haf (mem_connectedComponentIn ha)
    hac.isPreconnected hj₁ hU₁ h₁
  obtain ⟨q, ⟨hqJ, hqU⟩, hq⟩ := exists_accessible hao haf (mem_connectedComponentIn ha)
    hac.isPreconnected hj₂ hU₂ h₂
  have hpq : p ≠ q := fun e => disjoint_left.1 hU hpU (e ▸ hqU)
  set W := connectedComponentIn Jᶜ a with hWdef
  have hjoin : JoinedIn (W ∪ {p, q}) p q := by
    refine (hp.symm.mono ?_).trans (hq.mono ?_)
    · exact insert_subset (Or.inr (Or.inl rfl)) subset_union_left
    · exact insert_subset (Or.inr (Or.inr rfl)) subset_union_left
  obtain ⟨c, hc, hcsub⟩ := MoT.Pf.S01_M3.exists_arc_of_path hpq hjoin.somePath
  have hcW : c ⊆ W ∪ {p, q} := hcsub.trans (range_subset_iff.2 hjoin.somePath_mem)
  have hcJ : ∀ x ∈ c, x ∈ J → x = p ∨ x = q := by
    intro x hx hxJ
    rcases hcW hx with h | h
    · exact absurd hxJ (connectedComponentIn_subset _ _ h)
    · exact h
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hun, hint⟩ := exists_two_arcs hJ hpJ hqJ hpq
  have hpc := ends_mem_of_isArc hc
  -- neither half of `J ∪ c` separates `b` from `d`
  have hside : ∀ K L : Set X, IsArc L p q → K ⊆ J → L ⊆ J → K ∩ L = {p, q} → Off (K ∪ c) b d := by
    intro K L hL hKJ hLJ hKL
    obtain ⟨m, hm⟩ := interior_nonempty_of_isArc hL
    have hcl : ∀ y : X, IsPreconnected (connectedComponentIn Jᶜ y) →
        frontier (connectedComponentIn Jᶜ y) = J →
        IsPreconnected (connectedComponentIn Jᶜ y ∪ (L \ {p, q})) := fun y hy hf =>
      hy.subset_closure subset_union_left (union_subset subset_closure
        (sdiff_subset.trans (hLJ.trans (hf.symm.subset.trans frontier_subset_closure))))
    have hS := (hcl b hbc.isPreconnected hbf).union m (Or.inr hm) (Or.inr hm)
      (hcl d hdc.isPreconnected hdf)
    refine hS.subset_connectedComponentIn (Or.inl (Or.inl (mem_connectedComponentIn hb))) ?_
      (Or.inr (Or.inl (mem_connectedComponentIn hd)))
    -- the other sides miss `K ∪ c`
    have hout : ∀ y ∈ Jᶜ, y ∉ W → ∀ x ∈ connectedComponentIn Jᶜ y, x ∉ K ∪ c := by
      intro y hy hyW x hx hxKc
      have hxJ : x ∉ J := connectedComponentIn_subset _ _ hx
      rcases hxKc with hxK | hxc
      · exact hxJ (hKJ hxK)
      rcases hcW hxc with hxW | hxpq
      · have e1 : connectedComponentIn Jᶜ y = W :=
          (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hxW).symm
        exact hyW (e1 ▸ mem_connectedComponentIn hy)
      · rcases hxpq with rfl | rfl
        exacts [hxJ hpJ, hxJ hqJ]
    have hL' : ∀ x ∈ L \ {p, q}, x ∉ K ∪ c := by
      rintro x ⟨hxL, hxpq⟩ (hxK | hxc)
      · exact hxpq (hKL ▸ ⟨hxK, hxL⟩)
      · exact hxpq (hcJ x hxc (hLJ hxL))
    rintro x ((hx | hx) | (hx | hx))
    exacts [hout b hb hab x hx, hL' x hx, hout d hd had x hx, hL' x hx]
  have h1 := hside J₁ J₂ hJ₂ (hun ▸ subset_union_left) (hun ▸ subset_union_right) hint
  have h2 := hside J₂ J₁ hJ₁ (hun ▸ subset_union_right) (hun ▸ subset_union_left)
    (inter_comm J₁ J₂ ▸ hint)
  have hcl : IsClosed c := isClosed_of_isArc hc
  have h3 := h.jan (J₁ ∪ c) (J₂ ∪ c) ((isClosed_of_isArc hJ₁).union hcl)
    ((isClosed_of_isArc hJ₂).union hcl) (by
      rw [← inter_union_distrib_right, hint, union_eq_right.2 (insert_subset hpc.1
        (singleton_subset_iff.2 hpc.2))]
      exact isPreconnected_of_isArc hc) b d h1 h2
  have hsub : ((J₁ ∪ c) ∪ (J₂ ∪ c))ᶜ ⊆ Jᶜ := compl_subset_compl.2 (hun ▸
    union_subset_union subset_union_left subset_union_left)
  exact hbd (connectedComponentIn_mono b hsub h3)

/-- **M4c.** Jordan's theorem: two faces, each with the whole curve as frontier. -/
theorem SphereLike.jordan (h : SphereLike X) {J : Set X} (hJ : IsSCC J) :
    ∃ U V, IsFace U ∧ IsFace V ∧ frontier U = J ∧ frontier V = J ∧ Disjoint U V ∧ Jᶜ = U ∪ V := by
  obtain ⟨a, ha⟩ : (Jᶜ : Set X).Nonempty := by
    refine nonempty_iff_ne_empty.2 fun e => h.sep J hJ ?_
    rw [e]
    exact isPreconnected_empty
  obtain ⟨b, hb, hab⟩ : ∃ b ∈ Jᶜ, b ∉ connectedComponentIn Jᶜ a := by
    by_contra hcon
    push Not at hcon
    have : Jᶜ = connectedComponentIn Jᶜ a :=
      Subset.antisymm hcon (connectedComponentIn_subset _ _)
    exact h.sep J hJ (this.symm ▸ isPreconnected_connectedComponentIn)
  obtain ⟨hU, hUf⟩ := face_component h hJ ha
  obtain ⟨hV, hVf⟩ := face_component h hJ hb
  refine ⟨_, _, hU, hV, hUf, hVf, disjoint_left.2 fun x hxa hxb => hab ?_, ?_⟩
  · rw [(connectedComponentIn_eq hxa).trans (connectedComponentIn_eq hxb).symm]
    exact mem_connectedComponentIn hb
  · refine Subset.antisymm (fun d hd => ?_)
      (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _))
    by_contra hcon
    exact not_three h hJ ha hb hd hab (fun e => hcon (Or.inl e)) fun e => hcon (Or.inr e)

end MoT.Pf.S01_M4
