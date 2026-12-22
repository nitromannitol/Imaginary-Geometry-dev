import IGBlueprint.Lib.N34_3_Future
import IGBlueprint.Lib.N37_3Cross
import IGBlueprint.Lib.SphereTopology

/-!
Node 34.3, first part of Room. Two simple branches from one point to the pole bound exactly two
pockets on the sphere, and the two open sides of the contour are these pockets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

theorem continuous_run (c : Curve) : Continuous fun u : unitInterval => c.run u := by
  have h : (fun u : unitInterval => c.run u) = fun u => c.rep u := by
    funext u
    exact dif_pos u.2
  rw [h]
  exact c.rep.continuous

theorem trace_eq_range (c : Curve) : c.trace = range fun u : unitInterval => c.run u := by
  rw [Curve.trace, image_eq_range]

theorem pt_value_of_ne {p : Sph} (hp : p ≠ pole) : pt (value p) = p := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe q => rfl

/-- The complement of a Jordan curve of the sphere that misses the pole. -/
theorem sphere_pockets {Γ : Set ℂ} (hJ : LQGMetric.JordanMap.IsJordanCurve Γ) (hΓ : IsCompact Γ) :
    ∃ U V : Set Sph, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧ Disjoint U V ∧
      U ∪ V = (pt '' Γ)ᶜ := by
  obtain ⟨x₁, hx₁, x₀, hx₀, hBb, hOb, hdisj, hunion, -, -⟩ :=
    InteractingSLE.jordan_curve_components hJ
  set B := connectedComponentIn Γᶜ x₁ with hBdef
  set O := connectedComponentIn Γᶜ x₀ with hOdef
  have hΓcl : IsClosed Γ := hΓ.isClosed
  have hBo : IsOpen B := hΓcl.isOpen_compl.connectedComponentIn
  have hOo : IsOpen O := hΓcl.isOpen_compl.connectedComponentIn
  have hun : B ∪ O = Γᶜ := by
    first
      | exact hunion
      | exact hunion.symm
  have hopen : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap
  have hinj : Function.Injective pt := OnePoint.coe_injective
  have hK : (B ∪ Γ)ᶜ = O := by
    ext z
    constructor
    · intro hz
      rw [mem_compl_iff, mem_union, not_or] at hz
      have h : z ∈ B ∪ O := by
        rw [hun]
        exact hz.2
      exact h.resolve_left hz.1
    · intro hz
      rw [mem_compl_iff, mem_union, not_or]
      refine ⟨fun h => disjoint_left.1 hdisj h hz, ?_⟩
      exact connectedComponentIn_subset _ _ hz
  have hKc : IsCompact (B ∪ Γ) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ (hBb.union hΓ.isBounded)
    rw [← isOpen_compl_iff, hK]
    exact hOo
  have hV : (pt '' (B ∪ Γ))ᶜ = insert pole (pt '' O) := by
    ext p
    induction p using OnePoint.rec with
    | infty =>
      refine iff_of_true ?_ (mem_insert _ _)
      rintro ⟨w, -, hw⟩
      exact OnePoint.coe_ne_infty w hw
    | coe q =>
      change pt q ∈ (pt '' (B ∪ Γ))ᶜ ↔ pt q ∈ insert pole (pt '' O)
      rw [mem_compl_iff, mem_insert_iff, hinj.mem_set_image, hinj.mem_set_image, ← hK,
        mem_compl_iff]
      exact ⟨fun h => Or.inr h, fun h => h.resolve_left (OnePoint.coe_ne_infty q)⟩
  have hpole : pole ∈ closure (pt '' O) := by
    by_contra h
    have h' := (OnePoint.isClosed_iff_of_notMem h).1 isClosed_closure
    refine hOb (h'.2.isBounded.subset fun w hw => ?_)
    exact subset_closure (mem_image_of_mem pt hw)
  have hBc : IsConnected B := isConnected_connectedComponentIn_iff.2 hx₁
  have hOc : IsConnected O := isConnected_connectedComponentIn_iff.2 hx₀
  refine ⟨pt '' B, insert pole (pt '' O), hopen _ hBo, ?_,
    hBc.image _ OnePoint.continuous_coe.continuousOn, ?_, ?_, ?_⟩
  · rw [← hV]
    exact (hKc.image OnePoint.continuous_coe).isClosed.isOpen_compl
  · exact (hOc.image _ OnePoint.continuous_coe.continuousOn).subset_closure
      (subset_insert _ _) (insert_subset hpole subset_closure)
  · rw [disjoint_left]
    rintro p ⟨w, hw, rfl⟩ (h | h)
    · exact OnePoint.coe_ne_infty w h
    · exact disjoint_left.1 hdisj hw ((hinj.mem_set_image).1 h)
  · rw [← hV]
    ext p
    constructor
    · rintro (⟨w, hw, rfl⟩ | h) ⟨u, hu, he⟩
      · have : u = w := hinj he
        have hw' : w ∈ Γᶜ := connectedComponentIn_subset _ _ hw
        exact hw' (this ▸ hu)
      · exact h ⟨u, Or.inr hu, he⟩
    · intro h
      by_cases hp : p ∈ pt '' B
      · exact Or.inl hp
      · refine Or.inr fun ⟨u, hu, he⟩ => ?_
        rcases hu with hu | hu
        · exact hp ⟨u, hu, he⟩
        · exact h ⟨u, hu, he⟩

/-- Two simple curves from `p` to the pole, meeting only at their ends, bound two pockets. -/
theorem two_pockets (A B : Curve) (p : Sph) (hA : A.Simple) (hB : B.Simple)
    (hAs : A.start = p) (hBs : B.start = p) (hAf : A.finish = pole) (hBf : B.finish = pole)
    (hp : p ≠ pole) (hAB : A.trace ∩ B.trace = {p,pole})
    (w₀ : ℂ) (hw₀ : pt w₀ ∉ A.trace ∪ B.trace) :
    ∃ U V : Set Sph, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧ Disjoint U V ∧
      U ∪ V = (A.trace ∪ B.trace)ᶜ := by
  set M := SphereTopology.toPole w₀ with hM
  have hne : ∀ x ∈ A.trace ∪ B.trace, M x ≠ pole := fun x hx h => by
    have h0 : M (pt w₀) = pole := SphereTopology.toPole_self w₀
    exact hw₀ (M.injective (h.trans h0.symm) ▸ hx)
  set a : unitInterval → ℂ := fun u => value (M (A.run u)) with ha
  set b : unitInterval → ℂ := fun u => value (M (B.run u)) with hb
  have hmemA : ∀ u : unitInterval, A.run u ∈ A.trace := fun u => ⟨u, u.2, rfl⟩
  have hmemB : ∀ u : unitInterval, B.run u ∈ B.trace := fun u => ⟨u, u.2, rfl⟩
  have hpa : ∀ u, pt (a u) = M (A.run u) := fun u =>
    pt_value_of_ne (hne _ (Or.inl (hmemA u)))
  have hpb : ∀ u, pt (b u) = M (B.run u) := fun u =>
    pt_value_of_ne (hne _ (Or.inr (hmemB u)))
  have hcont : ∀ (c : Curve), (∀ u : unitInterval, M (c.run u) ≠ pole) →
      Continuous fun u : unitInterval => value (M (c.run u)) := fun c hc =>
    continuous_iff_continuousAt.2 fun u =>
      (N4_5.continuousAt_value (hc u)).comp (f := fun v : unitInterval => M (c.run v))
        (M.continuous.comp (continuous_run c)).continuousAt
  have hac : Continuous a := hcont A fun u => hne _ (Or.inl (hmemA u))
  have hbc : Continuous b := hcont B fun u => hne _ (Or.inr (hmemB u))
  have hai : Function.Injective a := fun u v h => by
    have h' := congrArg pt h
    rw [hpa, hpa] at h'
    exact Subtype.ext (hA u.2 v.2 (M.injective h'))
  have hbi : Function.Injective b := fun u v h => by
    have h' := congrArg pt h
    rw [hpb, hpb] at h'
    exact Subtype.ext (hB u.2 v.2 (M.injective h'))
  have h0 : a 0 = b 0 := by
    change value (M A.start) = value (M B.start)
    rw [hAs, hBs]
  have h1 : a 1 = b 1 := by
    change value (M A.finish) = value (M B.finish)
    rw [hAf, hBf]
  have hab : range a ∩ range b = {a 0, a 1} := by
    ext z
    constructor
    · rintro ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
      have h' := congrArg pt hv
      rw [hpb, hpa] at h'
      have h'' : B.run v = A.run u := M.injective h'
      have hx : A.run u ∈ A.trace ∩ B.trace := ⟨hmemA u, h'' ▸ hmemB v⟩
      rw [hAB] at hx
      rcases hx with hx | hx
      · left
        have : A.run u = A.run (0 : ℝ) := hx.trans hAs.symm
        have hu0 : u = 0 := Subtype.ext (hA u.2 (by simp) this)
        rw [hu0]
      · right
        have : A.run u = A.run (1 : ℝ) := (mem_singleton_iff.1 hx).trans hAf.symm
        have hu1 : u = 1 := Subtype.ext (hA u.2 (by simp) this)
        rw [hu1]
        exact mem_singleton _
    · rintro (rfl | rfl)
      · exact ⟨mem_range_self _, h0 ▸ mem_range_self _⟩
      · exact ⟨mem_range_self _, h1 ▸ mem_range_self _⟩
  have hJ : LQGMetric.JordanMap.IsJordanCurve (range a ∪ range b) :=
    InteractingSLE.Supp7.ArcUnion.jordanCurve_union_of_arcs hac hai hbc hbi h0 h1 hab
  obtain ⟨U, V, hUo, hVo, hUc, hVc, hdisj, hun⟩ :=
    sphere_pockets hJ ((isCompact_range hac).union (isCompact_range hbc))
  have himage : pt '' (range a ∪ range b) = M '' (A.trace ∪ B.trace) := by
    rw [image_union, image_union, trace_eq_range A, trace_eq_range B, ← range_comp,
      ← range_comp, ← range_comp, ← range_comp]
    congr 1
    · exact congrArg range (funext hpa)
    · exact congrArg range (funext hpb)
  refine ⟨M.symm '' U, M.symm '' V, M.symm.isOpenMap _ hUo, M.symm.isOpenMap _ hVo,
    hUc.image _ M.symm.continuous.continuousOn, hVc.image _ M.symm.continuous.continuousOn,
    (disjoint_image_iff M.symm.injective).2 hdisj, ?_⟩
  rw [← image_union, hun, himage, image_compl_eq M.symm.bijective]
  exact congrArg compl (M.toEquiv.symm_image_image _)

/-- The past side is met in every earlier time interval. -/
theorem dense_past {c : Contour} (hc : c.atArea) (z : ℂ) (A B : Curve)
    (hcb : c.commonBoundary z A B) :
    ∃ t : ℝ, t ≤ c.through z ∧ c.η t ∈ points (c.openSide z .left) := by
  by_contra hcon
  have hcont : Continuous c.η := hc.1.1
  set t0 := c.through z with ht0
  set a := t0 - 3 with ha
  have hsub : c.interval (t0-2) (t0-1) ⊆
      ⋃ n : ℕ, c.interval a t0 ∩ c.interval t0 (t0 + n) := by
    rintro _ ⟨t, ht, rfl⟩
    have htt : t ≤ t0 := by linarith [ht.2]
    have hni : c.η t ∉ interior (c.side z .left).finiteTrace := by
      intro h
      exact hcon ⟨t, htt, h⟩
    have hmem : pt (c.η t) ∈ (c.side z .left).trace := by
      rw [side_trace hc.1 z .left]
      set s := t0 - t with hs
      have hs0 : 0 ≤ s := sub_nonneg.2 htt
      have h1 : (0:ℝ) < 1+s := by linarith
      have hlt : s/(1+s) < 1 := (div_lt_one h1).2 (by linarith)
      refine ⟨s/(1+s), ⟨div_nonneg hs0 h1.le, hlt.le⟩, ?_⟩
      have h2 : 1 - s/(1+s) = 1/(1+s) := by
        rw [eq_div_iff h1.ne', sub_mul, one_mul, div_mul_cancel₀ _ h1.ne']
        ring
      have h3 : c.through z + (-1)*(s/(1+s))/(1-s/(1+s)) = t := by
        rw [h2, ← ht0]
        have : (-1)*(s/(1+s))/(1/(1+s)) = -s := by field_simp
        rw [this, hs]
        ring
      change (if s/(1+s) < 1 then _ else _) = _
      change (if s/(1+s) < 1 then pt (c.η (c.through z + (-1)*(s/(1+s))/(1-s/(1+s))))
        else pole) = _
      rw [if_pos hlt, h3]
    have hfr : c.η t ∈ frontier (pt ⁻¹' (c.side z .left).trace) :=
      ⟨subset_closure hmem, hni⟩
    have hopen : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap
    rw [← hopen.preimage_frontier_eq_frontier_preimage OnePoint.continuous_coe] at hfr
    have hS : pt (c.η t) ∈ frontier (c.side z .right).trace := by
      rw [hcb.2.1 .right, ← hcb.2.1 .left]
      exact hfr
    have hclosed : IsClosed (c.side z .right).trace := by
      rw [side_trace hc.1 z .right]
      exact (isCompact_Icc.image_of_continuousOn
        (continuousOn_sideRun hc.1 z (Or.inl rfl))).isClosed
    have hr : pt (c.η t) ∈ (c.side z .right).trace := hclosed.frontier_subset hS
    rw [side_trace hc.1 z .right] at hr
    rcases sideRun_right c z hr with h | ⟨w, ⟨s, hs, hsw⟩, hw⟩
    · exact absurd h (OnePoint.coe_ne_infty _)
    have hwt : w = c.η t := OnePoint.coe_injective hw
    obtain ⟨n, hn⟩ := exists_nat_ge (s - t0)
    refine mem_iUnion.2 ⟨n, ⟨t, ⟨by rw [ha]; linarith [ht.1], htt⟩, rfl⟩,
      ⟨s, ⟨hs, by linarith⟩, hsw.trans hwt⟩⟩
  have hnull : volume (⋃ n : ℕ, c.interval a t0 ∩ c.interval t0 (t0 + n)) = 0 := by
    refine measure_iUnion_null fun n => volume_past_future hc ?_ ?_
    · rw [ha]
      linarith
    · have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  have h0 := measure_mono_null hsub hnull
  rw [hc.2.2 (t0-2) (t0-1) (by linarith), ENNReal.ofReal_eq_zero] at h0
  linarith

theorem onSphere_win {F : Set Sph} (h : pole ∉ interior F) :
    onSphere (win (pt ⁻¹' F)) = interior F := by
  have hopen : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap
  change pt '' interior (pt ⁻¹' F) = interior F
  rw [← hopen.preimage_interior_eq_interior_preimage OnePoint.continuous_coe]
  refine image_preimage_eq_of_subset fun p hp => ?_
  induction p using OnePoint.rec with
  | infty => exact absurd hp h
  | coe q => exact mem_range_self q

/-- The two open sides of the contour are the two pockets of its branches. -/
theorem side_pockets {c : Contour} (hc : c.atArea) (z : ℂ) (A B : Curve)
    (hcb : c.commonBoundary z A B) (hpole : pole ∈ A.trace)
    (U V : Set Sph) (hUc : IsPreconnected U) (hVc : IsPreconnected V)
    (hun : U ∪ V = (A.trace ∪ B.trace)ᶜ) :
    (onSphere (c.openSide z .right) = U ∧ onSphere (c.openSide z .left) = V) ∨
      (onSphere (c.openSide z .right) = V ∧ onSphere (c.openSide z .left) = U) := by
  set S : Set Sph := A.trace ∪ B.trace with hS
  have hSi : insert pole S = S := insert_eq_of_mem (Or.inl hpole)
  set F := (c.side z .right).trace with hF
  set G := (c.side z .left).trace with hG
  have hfrF : frontier F = S := (hcb.2.1 .right).trans hSi
  have hfrG : frontier G = S := (hcb.2.1 .left).trans hSi
  have hGF : G ∩ F = S := hcb.2.2.trans hSi
  have hFcl : IsClosed F := by
    rw [hF, side_trace hc.1 z .right]
    exact (isCompact_Icc.image_of_continuousOn
      (continuousOn_sideRun hc.1 z (Or.inl rfl))).isClosed
  have hGcl : IsClosed G := by
    rw [hG, side_trace hc.1 z .left]
    exact (isCompact_Icc.image_of_continuousOn
      (continuousOn_sideRun hc.1 z (Or.inr rfl))).isClosed
  have hcover : ∀ p : Sph, p ∈ F ∨ p ∈ G := by
    intro p
    induction p using OnePoint.rec with
    | infty =>
      have h : pole ∈ S := Or.inl hpole
      rw [← hGF] at h
      exact Or.inl h.2
    | coe q =>
      obtain ⟨t, rfl⟩ := hc.2.1 q
      rcases le_total (c.through z) t with h | h
      · left
        rw [hF, side_trace hc.1 z .right]
        exact mem_sideRun_right c z h
      · right
        rw [hG, side_trace hc.1 z .left]
        set s := c.through z - t with hs
        have hs0 : 0 ≤ s := sub_nonneg.2 h
        have h1 : (0:ℝ) < 1+s := by linarith
        have hlt : s/(1+s) < 1 := (div_lt_one h1).2 (by linarith)
        refine ⟨s/(1+s), ⟨div_nonneg hs0 h1.le, hlt.le⟩, ?_⟩
        have h2 : 1 - s/(1+s) = 1/(1+s) := by
          rw [eq_div_iff h1.ne', sub_mul, one_mul, div_mul_cancel₀ _ h1.ne']
          ring
        have h3 : c.through z + (-1)*(s/(1+s))/(1-s/(1+s)) = t := by
          rw [h2]
          have : (-1)*(s/(1+s))/(1/(1+s)) = -s := by field_simp
          rw [this, hs]
          ring
        change (if s/(1+s) < 1 then pt (c.η (c.through z + (-1)*(s/(1+s))/(1-s/(1+s))))
          else pole) = _
        rw [if_pos hlt, h3]
        rfl
  have hint : ∀ {X Y : Set Sph}, IsClosed X → IsClosed Y → frontier X = S → frontier Y = S →
      Y ∩ X = S → (∀ p, p ∈ X ∨ p ∈ Y) → interior X = Yᶜ := by
    intro X Y hX hY hfX hfY hYX hco
    ext p
    constructor
    · intro hp hpY
      have hpS : p ∈ S := hYX ▸ ⟨hpY, interior_subset hp⟩
      rw [← hfX] at hpS
      exact hpS.2 hp
    · intro hp
      exact interior_maximal (fun q hq => (hco q).resolve_right hq) hY.isOpen_compl hp
  have hiF : interior F = Gᶜ := hint hFcl hGcl hfrF hfrG hGF hcover
  have hiG : interior G = Fᶜ :=
    hint hGcl hFcl hfrG hfrF (by rw [inter_comm]; exact hGF) fun p => (hcover p).symm
  have hdisj : Disjoint (interior F) (interior G) := by
    rw [hiF, disjoint_left]
    intro p hp hpG
    exact hp (interior_subset hpG)
  have hunion : interior F ∪ interior G = U ∪ V := by
    rw [hun, hiF, hiG, ← compl_inter, hGF]
  have hpF : pole ∉ interior F := by
    intro h
    have hpS : pole ∈ S := Or.inl hpole
    rw [← hfrF] at hpS
    exact hpS.2 h
  have hpG : pole ∉ interior G := by
    intro h
    have hpS : pole ∈ S := Or.inl hpole
    rw [← hfrG] at hpS
    exact hpS.2 h
  have hR : onSphere (c.openSide z .right) = interior F := onSphere_win hpF
  have hL : onSphere (c.openSide z .left) = interior G := onSphere_win hpG
  have hFne : (interior F).Nonempty := by
    have h0 : c.through z < c.through z + 1 := by linarith
    obtain ⟨t, -, ht⟩ := dense_future hc z A B hcb _ _ le_rfl h0
    exact ⟨pt (c.η t), hR ▸ mem_image_of_mem pt ht⟩
  have hGne : (interior G).Nonempty := by
    obtain ⟨t, -, ht⟩ := dense_past hc z A B hcb
    exact ⟨pt (c.η t), hL ▸ mem_image_of_mem pt ht⟩
  have hside : ∀ {W : Set Sph}, IsPreconnected W → W ⊆ U ∪ V →
      W ⊆ interior F ∨ W ⊆ interior G := fun hW h =>
    hW.subset_or_subset isOpen_interior isOpen_interior hdisj (by rw [hunion]; exact h)
  rw [hR, hL]
  have hU := hside hUc subset_union_left
  have hV := hside hVc subset_union_right
  have hsub : interior F ∪ interior G ⊆ U ∪ V := hunion.subset
  rcases hU with hU | hU <;> rcases hV with hV | hV
  · obtain ⟨p, hp⟩ := hGne
    rcases hsub (Or.inr hp) with h | h
    · exact absurd hp (disjoint_left.1 hdisj (hU h))
    · exact absurd hp (disjoint_left.1 hdisj (hV h))
  · refine Or.inl ⟨subset_antisymm (fun p hp => ?_) hU,
      subset_antisymm (fun p hp => ?_) hV⟩
    · exact (hsub (Or.inl hp)).resolve_right fun h => disjoint_left.1 hdisj hp (hV h)
    · exact (hsub (Or.inr hp)).resolve_left fun h => disjoint_left.1 hdisj (hU h) hp
  · refine Or.inr ⟨subset_antisymm (fun p hp => ?_) hV,
      subset_antisymm (fun p hp => ?_) hU⟩
    · exact (hsub (Or.inl hp)).resolve_left fun h => disjoint_left.1 hdisj hp (hU h)
    · exact (hsub (Or.inr hp)).resolve_right fun h => disjoint_left.1 hdisj (hV h) hp
  · obtain ⟨p, hp⟩ := hFne
    rcases hsub (Or.inl hp) with h | h
    · exact absurd (hU h) (disjoint_left.1 hdisj hp)
    · exact absurd (hV h) (disjoint_left.1 hdisj hp)

end IGBlueprint.Lib.N34_3
