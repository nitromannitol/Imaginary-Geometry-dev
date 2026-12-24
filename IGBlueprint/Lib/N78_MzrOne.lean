import IGBlueprint.Lib.N78_MzrTxt
import IGBlueprint.Lib.N78_MzaCho

/-!
# Node 78.1, `JoinBackStep`, 2: one side of the arc

`near_conn`: the points of the disk near an arc of the circle are a connected set. `seen_eq`: a point which is approached by points seen near the angle `θ` is the boundary point of `θ`.
**`one_side`**: if the boundary points of the angles between `θ₁` and `θ₂` are read by `f` on the arc of `L` between `s₁` and `s₂`, and `Xᵢ` is seen near `θᵢ` before `tᵢ`, then `OneSide`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mzr
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N78_Mza (Seen circle_off disc_cont)

attribute [-instance] IGBlueprint.curveTopology

theorem cis_norm (θ : ℝ) : ‖cis θ‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I θ

theorem cis_cont : Continuous cis := by unfold cis; fun_prop

/-- The points of the disk nearer than `ε` to the arc from `a` to `b`. -/
def nearArc (a b ε : ℝ) : Set ℂ := {ζ | ‖ζ‖ < 1 ∧ ∃ θ ∈ Icc a b, ‖ζ - cis θ‖ < ε}

theorem near_conn {a b ε : ℝ} (h1 : ε ≤ 1) : IsPreconnected (nearArc a b ε) := by
  refine isPreconnected_of_forall_pair fun ζ hζ ζ' hζ' => ?_
  obtain ⟨n, θ, hθ, hd⟩ := hζ
  obtain ⟨n', θ', hθ', hd'⟩ := hζ'
  have h0 : 0 < ε := (norm_nonneg _).trans_lt hd
  let c : ℝ → ℂ := fun t => ((1 - ε / 2 : ℝ) : ℂ) * cis t
  have hc : Continuous c := continuous_const.mul cis_cont
  have hcn : ∀ t, ‖c t‖ < 1 ∧ ‖c t - cis t‖ < ε := fun t => by
    constructor
    · show ‖((1 - ε / 2 : ℝ) : ℂ) * cis t‖ < 1
      rw [norm_mul, cis_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
    · have : c t - cis t = ((-(ε / 2) : ℝ) : ℂ) * cis t := by simp only [c]; push_cast; ring
      rw [this, norm_mul, cis_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos h0)]; linarith
  have piece : ∀ t ∈ Icc a b, ball (cis t) ε ∩ ball 0 1 ⊆ nearArc a b ε := fun t ht z hz =>
    ⟨mem_ball_zero_iff.1 hz.2, t, ht, mem_ball_iff_norm.1 hz.1⟩
  have pc : ∀ t, IsPreconnected (ball (cis t) ε ∩ ball (0 : ℂ) 1) := fun t => ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have mid : c '' Icc a b ⊆ nearArc a b ε := by rintro _ ⟨t, ht, rfl⟩; exact ⟨(hcn t).1, t, ht, (hcn t).2⟩
  have mem : ∀ t, c t ∈ ball (cis t) ε ∩ ball (0 : ℂ) 1 := fun t => ⟨mem_ball_iff_norm.2 (hcn t).2, mem_ball_zero_iff.2 (hcn t).1⟩
  have u1 : IsPreconnected (c '' Icc a b ∪ (ball (cis θ) ε ∩ ball (0 : ℂ) 1)) :=
    (isPreconnected_Icc.image _ hc.continuousOn).union (c θ) ⟨θ, hθ, rfl⟩ (mem θ) (pc θ)
  refine ⟨(c '' Icc a b ∪ (ball (cis θ) ε ∩ ball (0 : ℂ) 1)) ∪ (ball (cis θ') ε ∩ ball (0 : ℂ) 1), union_subset (union_subset mid (piece θ hθ)) (piece θ' hθ'),
    Or.inl (Or.inr ⟨mem_ball_iff_norm.2 hd, mem_ball_zero_iff.2 n⟩), Or.inr ⟨mem_ball_iff_norm.2 hd', mem_ball_zero_iff.2 n'⟩,
    u1.union (c θ') (Or.inl ⟨θ', hθ', rfl⟩) (mem θ') (pc θ')⟩

theorem seen_eq {o : OuterObservation} (ho : o.good) {θ : ℝ} {x : Sph} (h : ∀ n, ∀ U ∈ 𝓝 x, ∃ y ∈ U, Seen o θ n y) : x = o.diskChart (pt (cis θ)) := by
  by_contra hne
  obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation hne
  have hc := disc_cont ho (cis θ) (by simp [cis_norm θ])
  obtain ⟨ε, h0, hε⟩ := Metric.mem_nhdsWithin_iff.1 (hc (hV.mem_nhds hy))
  obtain ⟨n, hn'⟩ := exists_nat_one_div_lt h0
  obtain ⟨y, hyU, z, h1, h2, rfl⟩ := h n U (hU.mem_nhds hx)
  exact disjoint_left.1 hd hyU (hε ⟨mem_ball_iff_norm.2 (h2.trans_lt hn'), mem_closedBall_zero_iff.2 h1.le⟩)

/-- **One side.** -/
theorem one_side {o : OuterObservation} (ho : o.good) {f : SphereMap} (hinj : InjOn f half) (hop : ∀ U ⊆ half, IsOpen U → IsOpen (f '' U))
    {L X₁ X₂ : Curve} {s₁ s₂ t₁ t₂ θ₁ θ₂ : ℝ} (hL : ∀ v ∈ Ico (0:ℝ) 1, f (L.run v) ∉ o.region) (hL1 : L.run 1 ∉ half) (hlh : ∀ s ∈ uIcc s₁ s₂, L.run s ∈ half)
    (hθ : ∀ θ ∈ uIcc θ₁ θ₂, ∃ s ∈ uIcc s₁ s₂, o.diskChart (pt (cis θ)) = f (L.run s)) (m₁ : t₁ ∈ Ioo (0:ℝ) 1) (m₂ : t₂ ∈ Ioo (0:ℝ) 1) (e₁ : X₁.run t₁ = L.run s₁)
    (e₂ : X₂.run t₂ = L.run s₂) (h₁ : ∀ n, ∃ᶠ r in 𝓝[<] t₁, Seen o θ₁ n (f (X₁.run r))) (h₂ : ∀ n, ∃ᶠ r in 𝓝[<] t₂, Seen o θ₂ n (f (X₂.run r))) :
    OneSide L X₁ X₂ s₁ s₂ t₁ t₂ := by
  intro O hO hOL
  have hH : IsOpen (O ∩ H) := hO.inter (isOpen_lt continuous_const Complex.continuous_im)
  set P : Set Sph := pt '' (O ∩ H) with hP
  have hPo : IsOpen P := OnePoint.isOpenEmbedding_coe.isOpenMap _ hH
  have hPh : P ⊆ half := image_mono inter_subset_right
  have hLP : ∀ s ∈ uIcc s₁ s₂, L.run s ∈ P := fun s hs => by
    obtain ⟨z, hz, e⟩ := hOL s hs
    obtain ⟨w, hw, e'⟩ := hlh s hs
    exact ⟨z, ⟨hz, by rw [← OnePoint.coe_injective (e'.trans e)]; exact hw⟩, e.symm⟩
  have hV := hop P hPh hPo
  set F : ℂ → Sph := fun z => o.diskChart (pt z) with hF
  -- the width
  have hQ : IsCompact (cis '' uIcc θ₁ θ₂) := isCompact_uIcc.image cis_cont
  obtain ⟨N, hN, hN'⟩ := continuousOn_iff'.1 (disc_cont ho) _ hV
  have hQN : cis '' uIcc θ₁ θ₂ ⊆ N := by
    rintro _ ⟨θ, h, rfl⟩
    obtain ⟨s, hs, e⟩ := hθ θ h
    have : cis θ ∈ (fun z => o.diskChart (pt z)) ⁻¹' (f '' P) ∩ closedBall 0 1 := ⟨⟨_, hLP s hs, e.symm⟩, by simp [cis_norm θ]⟩
    rw [hN'] at this; exact this.1
  obtain ⟨ε, h0, hε⟩ := hQ.exists_thickening_subset_open hN hQN
  set η := min ε 1 with hη
  have hη0 : 0 < η := lt_min h0 one_pos
  set K := nearArc (min θ₁ θ₂) (max θ₁ θ₂) η with hK
  have hKV : ∀ ζ ∈ K, F ζ ∈ f '' P := fun ζ hζ => by
    obtain ⟨n, θ, hθ', hd⟩ := hζ
    have : ζ ∈ N ∩ closedBall 0 1 := ⟨hε (mem_thickening_iff.2 ⟨_, ⟨θ, hθ', rfl⟩, by rw [dist_eq_norm]; exact hd.trans_le (min_le_left _ _)⟩), mem_closedBall_zero_iff.2 n.le⟩
    rw [← hN'] at this; exact this.1
  have hKc : IsPreconnected (F '' K) := (near_conn (min_le_right _ _)).image _ ((disc_cont ho).mono fun ζ hζ => mem_closedBall_zero_iff.2 hζ.1.le)
  let ψ : ↥(O ∩ H) → Sph := fun z => f (pt z)
  have hψi : Function.Injective ψ := fun z w e => Subtype.ext (OnePoint.coe_injective (hinj (hPh ⟨z, z.2, rfl⟩) (hPh ⟨w, w.2, rfl⟩) e))
  have hψo : IsOpenMap ψ := fun U hU => by
    have h1 : IsOpen (pt '' (Subtype.val '' U)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (hH.isOpenEmbedding_subtypeVal.isOpenMap _ hU)
    have h2 : ψ '' U = f '' (pt '' (Subtype.val '' U)) := by rw [image_image, image_image]
    rw [h2]
    refine hop _ ?_ h1
    rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩
    exact hPh ⟨z, z.2, rfl⟩
  have hr : F '' K ⊆ range ψ := by
    rintro _ ⟨ζ, hζ, rfl⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hKV ζ hζ
    exact ⟨⟨z, hz⟩, e⟩
  have hpre := (hKc.preimage_of_isOpenMap hψi hψo hr).image _ continuous_subtype_val.continuousOn
  set W : Set ℂ := Subtype.val '' (ψ ⁻¹' (F '' K)) with hW
  have hWm : ∀ z ∈ O ∩ H, f (pt z) ∈ F '' K → z ∈ W := fun z hz h => ⟨⟨z, hz⟩, h, rfl⟩
  -- the visits
  have visit : ∀ {X : Curve} {t s θ : ℝ}, t ∈ Ioo (0:ℝ) 1 → s ∈ uIcc s₁ s₂ → θ ∈ uIcc θ₁ θ₂ → X.run t = L.run s → (∀ n, ∃ᶠ r in 𝓝[<] t, Seen o θ n (f (X.run r))) →
      ∃ᶠ r in 𝓝[<] t, ∃ z ∈ W, X.run r = pt z := fun {X t s θ} ht hs hθ' e h => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη0
    have hc : Tendsto X.run (𝓝[<] t) (𝓝 (X.run t)) := (((N1_2.continuousOn_run X) t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)).tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ r in 𝓝[<] t, X.run r ∈ P := hc.eventually (hPo.mem_nhds (e ▸ hLP s hs))
    refine ((h n).and_eventually hev).mono fun r ⟨⟨ζ, z1, z2, z3⟩, z, hz, ez⟩ => ⟨z, hWm z hz ?_, ez.symm⟩
    exact ⟨ζ, ⟨z1, θ, hθ', z2.trans_lt hn⟩, by show o.diskChart (pt ζ) = _; rw [z3, ez]⟩
  have v₁ := visit m₁ left_mem_uIcc left_mem_uIcc e₁ h₁
  refine ⟨W, ?_, ⟨?_, hpre⟩, fun z hz hzL => ?_, v₁, visit m₂ right_mem_uIcc right_mem_uIcc e₂ h₂⟩
  · rintro _ ⟨z, -, rfl⟩; exact z.2
  · obtain ⟨r, z, hz, -⟩ := v₁.exists; exact ⟨z, hz⟩
  · obtain ⟨⟨z, hz⟩, ⟨ζ, hζ, e⟩, rfl⟩ := hz
    obtain ⟨v, hv, ev⟩ := hzL
    have hreg : f (pt z) ∈ o.region := by
      have h1 : pt ζ ∈ disc := ⟨ζ, mem_ball_zero_iff.2 hζ.1, rfl⟩
      have h2 := ho.2.2.2.1.1.2.2.1.mapsTo h1
      rw [show f (pt z) = o.diskChart (pt ζ) from e.symm]; exact h2
    rcases hv.2.eq_or_lt with h1 | h1
    · rw [h1] at ev; exact hL1 (ev ▸ hPh ⟨z, hz, rfl⟩)
    · exact hL v ⟨hv.1, h1⟩ (ev ▸ hreg)

end IGBlueprint.Lib.N78_Mzr
