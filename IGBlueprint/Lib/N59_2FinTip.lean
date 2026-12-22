import IGBlueprint.Lib.N59_2FinChart
import InteractingSLE.Foundations.Topology.JaniszewskiHalfPlane
import InteractingSLE.Foundations.Loewner.YuanCharacterisationArc
import QuantumZipper.Proofs.Complex.TopoJaniszewski

/-!
# Node 59.2: the tip of a slit

`TipArc S a γ R`: the compact set `S` ends at `a` with the simple arc `γ`, which leaves the rest `R`.
`TipArc.local_conn`: near `a` the complement of `S` has one local component (Janiszewski).
`single_access`: hence `a` is the value of a hydrodynamic chart at one real point only.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N59_2Fin

open InteractingSLE InteractingSLE.HalfPlaneSep

structure TipArc (S : Set ℂ) (a : ℂ) (γ : ℝ → ℂ) (R : Set ℂ) : Prop where
  comp : IsCompact R
  cont : ContinuousOn γ (Icc 0 1)
  inj : InjOn γ (Icc 0 1)
  fin : γ 1 = a
  eq : S = R ∪ γ '' Icc 0 1
  off : ∀ r ∈ Ioc (0 : ℝ) 1, γ r ∉ R

variable {S : Set ℂ} {a : ℂ} {γ : ℝ → ℂ} {R : Set ℂ}

theorem TipArc.isCompact (h : TipArc S a γ R) : IsCompact S := by
  rw [h.eq]; exact h.comp.union (isCompact_Icc.image_of_continuousOn h.cont)

theorem TipArc.mem (h : TipArc S a γ R) : a ∈ S := by
  rw [h.eq, ← h.fin]; exact Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- **One local component at the tip.** -/
theorem TipArc.local_conn (h : TipArc S a γ R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' > 0, δ' ≤ δ ∧ ∀ p ∈ ball a δ' \ S, ∀ q ∈ ball a δ' \ S,
      q ∈ connectedComponentIn (ball a δ \ S) p := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the end piece of the arc
  obtain ⟨s, hs0, hs1, hs⟩ : ∃ s, 0 < s ∧ s < 1 ∧ ∀ r ∈ Icc s 1, γ r ∈ ball a δ := by
    have h1 := (h.cont 1 h11).eventually (by rw [h.fin]; exact ball_mem_nhds a hδ)
    obtain ⟨η, hη, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨max (1/2) (1 - η/2), by positivity, max_lt (by norm_num) (by linarith), fun r hr => ?_⟩
    have h3 := (le_max_left _ _).trans hr.1
    have h4 := (le_max_right _ _).trans hr.1
    refine h2 ⟨?_, ⟨by linarith, hr.2⟩⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.2]
  set K₁ := γ '' Icc s 1 with hK₁
  set K₂ := (R ∪ γ '' Icc 0 s) ∪ sphere a δ with hK₂
  have hsub1 : Icc s 1 ⊆ Icc 0 1 := Icc_subset_Icc hs0.le le_rfl
  have hsub2 : Icc 0 s ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hs1.le
  have hc₁ : IsCompact K₁ := isCompact_Icc.image_of_continuousOn (h.cont.mono hsub1)
  have hc₂ : IsCompact K₂ :=
    (h.comp.union (isCompact_Icc.image_of_continuousOn (h.cont.mono hsub2))).union (isCompact_sphere _ _)
  have ha₂ : a ∉ K₂ := by
    rintro ((h1 | ⟨r, hr, h1⟩) | h1)
    · exact h.off 1 ⟨one_pos, le_rfl⟩ (by rw [h.fin]; exact h1)
    · have := h.inj (hsub2 hr) h11 (h1.trans h.fin.symm)
      linarith [hr.2]
    · rw [mem_sphere, dist_self] at h1; exact hδ.ne h1
  have hint : IsPreconnected (K₁ ∩ K₂) := by
    refine Set.Subsingleton.isPreconnected ?_
    have : ∀ z ∈ K₁ ∩ K₂, z = γ s := by
      rintro _ ⟨⟨r, hr, rfl⟩, (h1 | ⟨r', hr', h1⟩) | h1⟩
      · exact absurd h1 (h.off r ⟨hs0.trans_le hr.1, hr.2⟩)
      · have := h.inj (hsub2 hr') (hsub1 hr) h1
        rw [this] at hr'
        rw [le_antisymm hr'.2 hr.1]
      · have := hs r hr
        rw [mem_ball, mem_sphere.1 h1] at this
        exact absurd this (lt_irrefl _)
    exact fun z hz w hw => (this z hz).trans (this w hw).symm
  have hU : S ⊆ K₁ ∪ K₂ := by
    rw [h.eq]
    rintro z (h1 | ⟨r, hr, rfl⟩)
    · exact Or.inr (Or.inl (Or.inl h1))
    · rcases le_total r s with h2 | h2
      · exact Or.inr (Or.inl (Or.inr ⟨r, ⟨hr.1, h2⟩, rfl⟩))
      · exact Or.inl ⟨r, ⟨h2, hr.2⟩, rfl⟩
  obtain ⟨δ', hδ', hd⟩ := Metric.isOpen_iff.1 hc₂.isClosed.isOpen_compl a ha₂
  refine ⟨min δ' δ, lt_min hδ' hδ, min_le_right _ _, fun p hp q hq => ?_⟩
  have hd' : ball a (min δ' δ) ⊆ K₂ᶜ := (ball_subset_ball (min_le_left _ _)).trans hd
  have hK₁S : K₁ ⊆ S := by
    rw [h.eq]; exact (image_mono hsub1).trans subset_union_right
  have hnot : ∀ z ∈ ball a (min δ' δ) \ S, z ∉ K₁ ∪ K₂ := fun z hz hz' =>
    hz'.elim (fun h1 => hz.2 (hK₁S h1)) (hd' hz.1)
  have e1 : q ∈ connectedComponentIn K₁ᶜ p := by
    have := (InteractingSLE.YuanCharacterisation.isConnected_compl_image_Icc hs1 (h.cont.mono hsub1)
      (h.inj.mono hsub1)).isPreconnected
    exact this.subset_connectedComponentIn (fun h1 => hnot p hp (Or.inl h1)) Subset.rfl
      (fun h1 => hnot q hq (Or.inl h1))
  have e2 : q ∈ connectedComponentIn K₂ᶜ p :=
    (convex_ball a _).isPreconnected.subset_connectedComponentIn hp.1 hd' hq.1
  have e3 := QuantumZipper.CA.Topo.janiszewski hc₁ hc₂ hint (hnot p hp) (hnot q hq) e1 e2
  set C := connectedComponentIn (K₁ ∪ K₂)ᶜ p
  have hC : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCs : C ⊆ (K₁ ∪ K₂)ᶜ := connectedComponentIn_subset _ _
  have hpC : p ∈ C := mem_connectedComponentIn (hnot p hp)
  have hpδ : p ∈ ball a δ := ball_subset_ball (min_le_right _ _) hp.1
  have hCb : C ⊆ ball a δ := by
    refine hC.subset_left_of_subset_union isOpen_ball (isClosed_closedBall (x := a) (ε := δ)).isOpen_compl
      (Set.disjoint_left.2 fun z hz hz' => hz' (ball_subset_closedBall hz)) ?_
      (show (C ∩ ball a δ).Nonempty from ⟨p, hpC, hpδ⟩)
    intro z hz
    by_cases h1 : z ∈ closedBall a δ
    · refine Or.inl ?_
      rw [← sphere_union_ball] at h1
      exact h1.resolve_left fun h2 => hCs hz (Or.inr (Or.inr h2))
    · exact Or.inr h1
  have hCS : C ⊆ ball a δ \ S := fun z hz => ⟨hCb hz, fun h1 => hCs hz (hU h1)⟩
  exact hC.subset_connectedComponentIn hpC hCS e3

section
variable {f g : ℂ → ℂ} {M : ℝ}

/-- The chart takes the value of a point of the slit only at real points, and it is proper: limits
of points whose images tend to `a` are preimages of `a`. -/
theorem exists_access (hS : a ∈ S) (hSc : IsCompact S) (hc : ContinuousOn f Hc)
    (hgm : MapsTo g (H \ fillH S) H) (hr : ∀ w ∈ H \ fillH S, f (g w) = w)
    (hfm : MapsTo f H (H \ fillH S)) (hM : ∀ z ∈ H, ‖f z - z‖ ≤ M)
    {T : Set ℂ} (hT : IsClosed T) (hcl : ∀ δ > 0, ∃ w ∈ ball a δ, w ∈ H \ fillH S ∧ g w ∈ T) :
    ∃ x : ℝ, f x = a ∧ (x : ℂ) ∈ T := by
  have hw : ∀ n : ℕ, ∃ w ∈ ball a (1 / ((n:ℝ) + 1)), w ∈ H \ fillH S ∧ g w ∈ T := fun n =>
    hcl _ Nat.one_div_pos_of_nat
  choose w hwb hwE hwT using hw
  have hwl : Tendsto w atTop (𝓝 a) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.1 (hwb n)).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hb : ∀ n, g (w n) ∈ closedBall (0:ℂ) (‖a‖ + 1 + M) := by
    intro n
    have h1 := hM _ (hgm (hwE n))
    rw [hr _ (hwE n)] at h1
    have h2 := (mem_ball.1 (hwb n)).le
    have h3 : 1 / ((n:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    rw [dist_eq_norm] at h2
    rw [mem_closedBall_zero_iff]
    calc ‖g (w n)‖ = ‖a + (w n - a) - (w n - g (w n))‖ := by ring_nf
      _ ≤ ‖a‖ + ‖w n - a‖ + ‖w n - g (w n)‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ _ := by linarith
  obtain ⟨z, -, φ, hφ, hz⟩ := (isCompact_closedBall (0:ℂ) (‖a‖ + 1 + M)).tendsto_subseq hb
  have hzc : z ∈ Hc := (isClosed_le continuous_const Complex.continuous_im).mem_of_tendsto hz
    (Eventually.of_forall fun n => H_sub (hgm (hwE _)))
  have hzT : z ∈ T := hT.mem_of_tendsto hz (Eventually.of_forall fun n => hwT _)
  have h1 : Tendsto (fun n => f (g (w (φ n)))) atTop (𝓝 (f z)) :=
    (hc z hzc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hz, Eventually.of_forall fun n =>
      H_sub (hgm (hwE _))⟩)
  have h2 : f z = a := tendsto_nhds_unique (h1.congr fun n => hr _ (hwE _))
    (hwl.comp hφ.tendsto_atTop)
  have hz0 : z.im = 0 := by
    by_contra h3
    have h4 := hfm (show z ∈ H from lt_of_le_of_ne hzc (Ne.symm h3))
    rw [h2] at h4
    exact (H_diff_fillH_subset_H_diff hSc.isClosed h4).2 hS
  have h5 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hz0])
  exact ⟨z.re, by rw [← h5]; exact h2, by rw [← h5]; exact hzT⟩

/-- **The tip has one access.** -/
theorem single_access (h : TipArc S a γ R) (ha : 0 < a.im) (hc : ContinuousOn f Hc)
    (hd : DifferentiableOn ℂ f H) (hgc : ContinuousOn g (H \ fillH S))
    (hgm : MapsTo g (H \ fillH S) H) (hl : ∀ z ∈ H, g (f z) = z) (hr : ∀ w ∈ H \ fillH S, f (g w) = w)
    (hfm : MapsTo f H (H \ fillH S)) (hM : ∀ z ∈ H, ‖f z - z‖ ≤ M) {x y : ℝ}
    (hx : f x = a) (hy : f y = a) : x = y := by
  wlog hxy : x < y generalizing x y
  · by_contra hne
    exact hne (this hy hx (lt_of_le_of_ne (not_lt.1 hxy) (Ne.symm hne))).symm
  exfalso
  refine N4_5ZB.not_const_on_interval (F := f) hc hd (fun z hz w hw e => by
    rw [← hl z hz, e, hl w hw]) hxy (p := a) fun c hc' => ?_
  have hSc := h.isCompact
  have hTc : IsClosed {z : ℂ | z.re = c} := isClosed_eq Complex.continuous_re continuous_const
  obtain ⟨x', hx', hx'c⟩ := exists_access (f := f) (g := g) h.mem hSc hc hgm hr hfm hM hTc (by
    intro δ₀ hδ₀
    set δ := min δ₀ a.im
    have hδ : 0 < δ := lt_min hδ₀ ha
    have hδH : ball a δ ⊆ H := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      have h1 := (Complex.abs_im_le_norm (z - a)).trans_lt (hz.trans_le (min_le_right _ _))
      rw [Complex.sub_im, abs_lt] at h1
      show 0 < z.im
      linarith [h1.1]
    obtain ⟨δ', hδ', hδδ, hconn⟩ := h.local_conn hδ
    have near : ∀ t : ℝ, f t = a → ∀ η > 0, ∃ z ∈ H, |z.re - t| < η ∧ f z ∈ ball a δ' := by
      intro t ht η hη
      have h1 : ∀ᶠ z in 𝓝[H] (t:ℂ), f z ∈ ball a δ' :=
        ((hc t (by show (0:ℝ) ≤ (t:ℂ).im; simp)).mono H_sub).eventually
          (by rw [ht]; exact ball_mem_nhds a hδ')
      have := neBot_uh t
      obtain ⟨z, h2, h3, h4⟩ := (h1.and (Filter.Eventually.and self_mem_nhdsWithin
        (nhdsWithin_le_nhds (ball_mem_nhds (t:ℂ) hη)))).exists
      refine ⟨z, h3, ?_, h2⟩
      have := (Complex.abs_re_le_norm (z - t)).trans_lt (by rw [← dist_eq_norm]; exact h4)
      simpa using this
    obtain ⟨z₁, hz₁, hz₁r, hz₁b⟩ := near x hx (c - x) (by linarith [hc'.1])
    obtain ⟨z₂, hz₂, hz₂r, hz₂b⟩ := near y hy (y - c) (by linarith [hc'.2])
    have hE : ∀ z ∈ H, f z ∉ S := fun z hz => (H_diff_fillH_subset_H_diff hSc.isClosed (hfm hz)).2
    set C := connectedComponentIn (ball a δ \ S) (f z₁)
    have hpm : f z₁ ∈ ball a δ \ S := ⟨ball_subset_ball hδδ hz₁b, hE z₁ hz₁⟩
    have hC₂ : f z₂ ∈ C := hconn _ ⟨hz₁b, hE z₁ hz₁⟩ _ ⟨hz₂b, hE z₂ hz₂⟩
    have hCE : C ⊆ H \ fillH S := by
      refine Subset.trans ?_ (connectedComponentIn_subset_H_diff_fillH hSc.isClosed (hfm hz₁))
      exact connectedComponentIn_mono _ (diff_subset_diff_left hδH)
    have hgC : IsPreconnected (g '' C) :=
      isPreconnected_connectedComponentIn.image _ (hgc.mono hCE)
    have hre := hgC.image Complex.re Complex.continuous_re.continuousOn
    have h1 : z₁.re ∈ Complex.re '' (g '' C) := ⟨z₁, ⟨f z₁, mem_connectedComponentIn hpm, hl z₁ hz₁⟩, rfl⟩
    have h2 : z₂.re ∈ Complex.re '' (g '' C) := ⟨z₂, ⟨f z₂, hC₂, hl z₂ hz₂⟩, rfl⟩
    have h3 := (abs_lt.1 hz₁r).2
    have h4 := (abs_lt.1 hz₂r).1
    obtain ⟨_, ⟨w, hw, rfl⟩, hwc⟩ := hre.Icc_subset h1 h2 (show c ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
    exact ⟨w, ball_subset_ball (min_le_left _ _) (connectedComponentIn_subset _ _ hw).1, hCE hw, hwc⟩)
  have : x' = c := by simpa using hx'c
  rw [← this]; exact hx'

end

end IGBlueprint.Lib.N59_2Fin
