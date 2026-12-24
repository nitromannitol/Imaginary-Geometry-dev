import IGBlueprint.Lib.N11_4TgdJoi
import IGBlueprint.Lib.N11_4TgdGer

/-! # Node 11.4, the readings of the alternative chord: a way to the goal

`escape`: in the chart `f` of `V`, let `γ` be a compact set of the closed half plane off the closed set `G`, whose points on the line are not on the side `s` beyond `x'`. Then the points near
`s x`, `x' < x`, are joined to the goal in the component `W` of `V \ G`, off `γ` (Janiszewski). -/

set_option autoImplicit false
open Set Filter Topology Metric Complex

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Rch (pt_half)

/-- The preimage of a connected part of the domain. -/
theorem pre_conn {f : SphereMap} {V : Region} (hf : Extended f half V) {W : Set Sph} (hW : IsPreconnected W) (h : W ⊆ V) : IsPreconnected (half ∩ f ⁻¹' W) := by
  have inh : ∀ x ∈ closure half, f x ∈ V → x ∈ half := fun x hx h1 => by_contra fun k => N77_3Fin.Sup.ext_out hf hx k h1
  have h1 := N11_4Rga.conn_pre (A := closure half) (f := f) isClosed_closure.isCompact hf.2 hW
    (fun p hp => by have h2 := h hp; rw [← hf.1.2.2.1.image_eq] at h2; exact image_mono subset_closure h2)
    fun x hx y hy hxC e => hf.1.2.2.1.injOn (inh y hy (e ▸ h hxC)) (inh x hx (h hxC)) e
  have e : closure half ∩ f ⁻¹' W = half ∩ f ⁻¹' W := by
    ext p; exact ⟨fun hp => ⟨inh p hp.1 (h hp.2), hp.2⟩, fun hp => ⟨subset_closure hp.1, hp.2⟩⟩
  rwa [e] at h1

theorem pre_open {f : SphereMap} {V : Region} (hf : Extended f half V) {W : Set Sph} (hW : IsOpen W) : IsOpen (half ∩ f ⁻¹' W) :=
  (hf.2.mono subset_closure).isOpen_inter_preimage half_open hW

theorem near_pole {O : Set Sph} (hO : O ∈ 𝓝 (pole : Sph)) : ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R < ‖z‖ → pt z ∈ O := by
  obtain ⟨O', hs, ho, hp⟩ := mem_nhds_iff.1 hO
  have h1 : IsCompact (pt ⁻¹' O')ᶜ := (OnePoint.isOpen_iff_of_mem hp).1 ho |>.2
  obtain ⟨R, hR⟩ := h1.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨max R 1, lt_max_of_lt_right one_pos, fun z hz => by_contra fun k => ?_⟩
  have : z ∈ closedBall (0 : ℂ) R := hR fun h => k (hs h)
  rw [mem_closedBall_zero_iff] at this
  exact absurd (this.trans (le_max_left _ _)) (not_le.2 hz)

/-- **A way to the goal.** -/
theorem escape {f : SphereMap} {V : Region} (hf : Extended f half V) {G W : Set Sph} {b : Sph} (hG : IsClosed G)
    (hW : W = connectedComponentIn (V \ G) b) (hfar : ∀ᶠ w in 𝓝[half] pole, f w ∈ W) {γ : Set ℂ} (cγ : IsCompact γ)
    (γG : ∀ z ∈ γ, 0 < z.im → f (pt z) ∉ G) {s : Side} {x x' : ℝ} (hxx : x' < x) (hr : ∀ z ∈ γ, x' ≤ s.sign * z.re → 0 < z.im)
    (hx : ∀ᶠ z in 𝓝[half] (realPt (s.sign * x)), f z ∈ W) :
    ∀ᶠ z in 𝓝[half] (realPt (s.sign * x)), ∃ E, IsPreconnected E ∧ z ∈ E ∧ E ⊆ half ∧ (∀ w ∈ E, w ∉ pt '' γ) ∧ MapsTo f E W ∧ pole ∈ closure E := by
  have WV : W ⊆ V \ G := hW ▸ connectedComponentIn_subset _ _
  obtain ⟨η, hη, hoff⟩ := strip_off cγ hr
  -- the end of the strip
  obtain ⟨O, hO, hpO, hOs⟩ := mem_nhdsWithin.1 hfar
  obtain ⟨R, hR, hRO⟩ := near_pole (hO.mem_nhds hpO)
  set M : ℝ := max R x' with hM
  have aux : ∀ z : ℂ, M < s.sign * z.re → R < ‖z‖ := fun z hz => by
    have h1 := abs_re_le_norm z
    have h2 : s.sign * z.re ≤ |z.re| := by
      rcases sgn s with h | h <;> rw [h]
      · rw [one_mul]; exact le_abs_self _
      · rw [neg_one_mul]; exact neg_le_abs _
    linarith [le_max_left R x']
  have N1 : ∀ z ∈ strip s M η, z ∈ strip s x' η ∧ f (pt z) ∈ W := fun z hz =>
    ⟨⟨(le_max_right R x').trans_lt hz.1, hz.2⟩, hOs ⟨hRO z (aux z hz.1), pt_half.2 hz.2.1⟩⟩
  have Np := strip_pole s M hη
  obtain ⟨_, z₁, hz₁, rfl⟩ : (pt '' strip s M η).Nonempty := by
    rw [← closure_nonempty_iff]; exact ⟨_, Np⟩
  -- the points near `s x` lie in the strip
  have hs1 : ∀ᶠ z in 𝓝[half] (realPt (s.sign * x)), z ∈ pt '' strip s x' η := by
    have o1 : IsOpen {z : ℂ | x' < s.sign * z.re ∧ z.im < η} :=
      (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)).inter (isOpen_lt Complex.continuous_im continuous_const)
    have m1 : ((s.sign * x : ℝ) : ℂ) ∈ {z : ℂ | x' < s.sign * z.re ∧ z.im < η} := by
      refine ⟨?_, ?_⟩
      · rw [ofReal_re, sgn_sgn]; exact hxx
      · rw [ofReal_im]; exact hη
    have h2 := (OnePoint.isOpenEmbedding_coe.isOpenMap _ o1).mem_nhds (mem_image_of_mem _ m1)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with z hz hz'
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨w, ⟨hw.1, pt_half.1 hz', hw.2⟩, rfl⟩
  filter_upwards [hs1, hx, self_mem_nhdsWithin] with z hz hzW hzh
  -- Janiszewski
  have cl1 : IsClosed (halfᶜ ∪ pt '' γ) := N15_3Acc.isClosed_compl_half.union (cγ.image OnePoint.continuous_coe).isClosed
  have cl2 : IsClosed (halfᶜ ∪ closure half ∩ f ⁻¹' G) := N15_3Acc.isClosed_compl_half.union (hf.2.preimage_isClosed_of_isClosed isClosed_closure hG)
  have eAB : (halfᶜ ∪ pt '' γ) ∩ (halfᶜ ∪ closure half ∩ f ⁻¹' G) = halfᶜ := by
    refine Subset.antisymm ?_ (subset_inter subset_union_left subset_union_left)
    rintro p ⟨h1 | ⟨w, hw, rfl⟩, h2 | h2⟩
    · exact h1
    · exact h1
    · exact h2
    · exact fun k => γG w hw (pt_half.1 k) h2.2
  obtain ⟨E, e1, e2, e3, e4⟩ := N11_4Rba.jan_join cl1 cl2 (by rw [eAB]; exact N15_3Acc.isConnected_compl_half.isPreconnected)
    (P := pt '' strip s x' η) (Q := half ∩ f ⁻¹' W) ((strip_conv s x' η).isPreconnected.image _ OnePoint.continuous_coe.continuousOn)
    (pre_conn hf (hW ▸ isPreconnected_connectedComponentIn) (WV.trans sdiff_subset)) (disjoint_left.2 fun p hp h => by
      rcases h with h | ⟨w, hw, e⟩
      · exact h (strip_up _ _ _ hp)
      · obtain ⟨w', hw', e'⟩ := hp
        rw [OnePoint.coe_injective (e.trans e'.symm)] at hw
        exact hoff _ hw hw')
    (disjoint_left.2 fun p hp h => h.elim (fun h => h hp.1) fun h => (WV hp.2).2 h.2) hz ⟨z₁, (N1 z₁ hz₁).1, rfl⟩ ⟨hzh, hzW⟩
    ⟨pt_half.2 hz₁.2.1, (N1 z₁ hz₁).2⟩
  have Eh : E ⊆ half := fun p hp => by_contra fun k => disjoint_left.1 e4 hp (Or.inl (Or.inl k))
  have EW : f '' E ⊆ W := by
    rw [hW, connectedComponentIn_eq (hW ▸ hzW)]
    refine (e1.image f (hf.2.mono (Eh.trans subset_closure))).subset_connectedComponentIn ⟨z, e2, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hf.1.2.2.1.mapsTo (Eh hp), fun k => disjoint_left.1 e4 hp (Or.inr (Or.inr ⟨subset_closure (Eh hp), k⟩))⟩
  refine ⟨E ∪ pt '' strip s M η, e1.union _ e3 ⟨z₁, hz₁, rfl⟩ ((strip_conv s M η).isPreconnected.image _ OnePoint.continuous_coe.continuousOn), Or.inl e2,
    union_subset Eh (strip_up _ _ _), ?_, ?_, closure_mono subset_union_right Np⟩
  · rintro w (hw | ⟨w, hw, rfl⟩) k
    · exact disjoint_left.1 e4 hw (Or.inl (Or.inr k))
    · obtain ⟨w', hw', e'⟩ := k
      rw [OnePoint.coe_injective e'] at hw'
      exact hoff _ hw' (N1 w hw).1
  · rintro _ (hw | ⟨w, hw, rfl⟩)
    · exact EW ⟨_, hw, rfl⟩
    · exact (N1 w hw).2

end IGBlueprint.Lib.N11_4Tgd
