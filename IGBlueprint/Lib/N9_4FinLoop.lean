import IGBlueprint.Lib.ExtPommerenke
import QuantumZipper.Proofs.Complex.KernelTheorem

/-!
# Node 9.4: uniform local connectivity along converging Jordan curves

`ulc_loops`: if the frontiers of the open sets `G n` lie on injective loops that converge uniformly
to an injective loop, the complements of the `G n` are uniformly locally connected.
`kernel_uniform`: the normalized conformal maps of such domains converge uniformly on the disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexOrder

namespace IGBlueprint.Lib.N9_4Fin

/-- Close points of the circle are joined by a small arc. -/
theorem circle_arc {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ u v : Circle, dist u v < ρ →
    ∃ A : Set Circle, IsCompact A ∧ IsConnected A ∧ u ∈ A ∧ v ∈ A ∧ ∀ a ∈ A, dist a u < η := by
  have hc : ContinuousAt Complex.arg 1 := Complex.continuousAt_arg (by simp [Complex.slitPlane])
  have hE : ContinuousAt (fun t : ℝ => Circle.exp t) 0 := Circle.exp.continuous.continuousAt
  obtain ⟨θ, hθ, h1⟩ := Metric.continuousAt_iff.1 hE η hη
  obtain ⟨ρ, hρ, h2⟩ := Metric.continuousAt_iff.1 hc θ hθ
  refine ⟨ρ, hρ, fun u v huv => ?_⟩
  set w : Circle := v * u⁻¹ with hw
  have hw1 : dist (w : ℂ) 1 < ρ := by
    rw [dist_eq_norm]
    have h3 : (w : ℂ) - 1 = ((v : ℂ) - u) * (u⁻¹ : Circle) := by
      rw [hw, Circle.coe_mul, sub_mul]
      congr 1
      rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    rw [h3, norm_mul, Circle.norm_coe, mul_one, ← dist_eq_norm, dist_comm]
    exact huv
  have h4 := h2 hw1
  rw [Complex.arg_one, dist_zero_right, Real.norm_eq_abs] at h4
  set ψ := Complex.arg w
  have hexp : Circle.exp ψ = w := Circle.exp_arg w
  refine ⟨(fun t : ℝ => Circle.exp (t * ψ) * u) '' Icc 0 1, isCompact_Icc.image (by fun_prop),
    (isConnected_Icc zero_le_one).image _ (by fun_prop), ⟨0, by simp, by simp⟩,
    ⟨1, by simp, by simp [hexp, hw]⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have h5 : dist (Circle.exp (t * ψ)) 1 < η := by
    have h6 := h1 (x := t * ψ) (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
      calc t * |ψ| ≤ 1 * |ψ| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
        _ < θ := by rwa [one_mul])
    simpa using h6
  calc dist (Circle.exp (t * ψ) * u) u = dist (Circle.exp (t * ψ)) 1 := by
        change dist ((Circle.exp (t * ψ) * u : Circle) : ℂ) (u : ℂ) =
          dist ((Circle.exp (t * ψ) : Circle) : ℂ) ((1 : Circle) : ℂ)
        rw [dist_eq_norm, dist_eq_norm, Circle.coe_mul, Circle.coe_one, show ((Circle.exp (t * ψ) : ℂ) * u - u) = ((Circle.exp (t * ψ) : ℂ) - 1) * u by
            ring, norm_mul, Circle.norm_coe, mul_one]
    _ < η := h5

variable {γ : ℕ → C(Circle, ℂ)} {g : C(Circle, ℂ)}

/-- A uniform modulus for the inverses of converging injective loops. -/
theorem inv_modulus (hlim : Tendsto γ atTop (𝓝 g)) (hi : ∀ n, Function.Injective (γ n))
    (hg : Function.Injective g) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ n u v, dist (γ n u) (γ n v) < δ → dist u v < η := by
  have hK := hlim.isCompact_insert_range
  set K := (insert g (range γ)) ×ˢ {p : Circle × Circle | η ≤ dist p.1 p.2} with hKdef
  have hKc : IsCompact K := hK.prod (isClosed_le continuous_const (by fun_prop)).isCompact
  have hcont : Continuous fun q : C(Circle, ℂ) × (Circle × Circle) => dist (q.1 q.2.1) (q.1 q.2.2) := by
    fun_prop
  have hpos : ∀ q ∈ K, 0 < dist (q.1 q.2.1) (q.1 q.2.2) := by
    rintro ⟨f, u, v⟩ ⟨hf, huv⟩
    have hne : u ≠ v := fun h => by
      have : η ≤ dist u v := huv
      rw [h, dist_self] at this
      linarith
    refine dist_pos.2 fun h => hne ?_
    rcases hf with rfl | ⟨n, rfl⟩
    · exact hg h
    · exact hi n h
  by_cases hne : K.Nonempty
  · obtain ⟨q, hq, hmin⟩ := hKc.exists_isMinOn hne hcont.continuousOn
    refine ⟨_, hpos q hq, fun n u v h => ?_⟩
    by_contra h1
    exact absurd h (not_lt.2 (hmin (show (γ n, (u, v)) ∈ K from ⟨Or.inr ⟨n, rfl⟩, not_lt.1 h1⟩)))
  · refine ⟨1, one_pos, fun n u v _ => ?_⟩
    by_contra h1
    exact hne ⟨(γ n, (u, v)), Or.inr ⟨n, rfl⟩, not_lt.1 h1⟩

/-- A uniform modulus of continuity. -/
theorem modulus (hlim : Tendsto γ atTop (𝓝 g)) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ n u v, dist u v < ρ → dist (γ n u) (γ n v) < η := by
  have hK := hlim.isCompact_insert_range
  have hcont : Continuous fun q : C(Circle, ℂ) × (Circle × Circle) => dist (q.1 q.2.1) (q.1 q.2.2) := by
    fun_prop
  set K := ((insert g (range γ)) ×ˢ (univ : Set (Circle × Circle))) ∩
    {q | η ≤ dist (q.1 q.2.1) (q.1 q.2.2)} with hKdef
  have hKc : IsCompact K := (hK.prod isCompact_univ).inter_right (isClosed_le continuous_const hcont)
  have hd : Continuous fun q : C(Circle, ℂ) × (Circle × Circle) => dist q.2.1 q.2.2 := by fun_prop
  by_cases hne : K.Nonempty
  · obtain ⟨q, hq, hmin⟩ := hKc.exists_isMinOn hne hd.continuousOn
    refine ⟨dist q.2.1 q.2.2, dist_pos.2 fun h => ?_, fun n u v h => ?_⟩
    · have h1 : η ≤ dist (q.1 q.2.1) (q.1 q.2.2) := hq.2
      rw [h, dist_self] at h1
      linarith
    · by_contra h1
      exact absurd h (not_lt.2 (hmin (show (γ n, (u, v)) ∈ K from
        ⟨⟨Or.inr ⟨n, rfl⟩, mem_univ _⟩, not_lt.1 h1⟩)))
  · refine ⟨1, one_pos, fun n u v _ => ?_⟩
    by_contra h1
    exact hne ⟨(γ n, (u, v)), ⟨Or.inr ⟨n, rfl⟩, mem_univ _⟩, not_lt.1 h1⟩

/-- The first point of a segment on the frontier of an open set which it meets. -/
theorem first_frontier {G : Set ℂ} (hG : IsOpen G) {x y : ℂ} (hx : x ∉ G)
    (hm : ∃ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x y t ∈ G) :
    ∃ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x y t ∈ frontier G ∧
      ∀ s ∈ Icc 0 t, AffineMap.lineMap x y s ∉ G := by
  have hc : Continuous fun t : ℝ => AffineMap.lineMap x y t := AffineMap.lineMap_continuous
  set S := {t ∈ Icc (0 : ℝ) 1 | AffineMap.lineMap x y t ∈ G} with hS
  obtain ⟨t₀, ht₀, ht₀G⟩ := hm
  have hSne : S.Nonempty := ⟨t₀, ht₀, ht₀G⟩
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set t := sInf S
  have h0 : 0 ≤ t := le_csInf hSne fun s hs => hs.1.1
  have h1 : t ≤ 1 := (csInf_le hbdd ⟨ht₀, ht₀G⟩).trans ht₀.2
  have hbef : ∀ s ∈ Ico 0 t, AffineMap.lineMap x y s ∉ G := fun s hs h =>
    absurd (csInf_le hbdd (show s ∈ S from ⟨⟨hs.1, hs.2.le.trans h1⟩, h⟩)) (not_le.2 hs.2)
  have hnot : AffineMap.lineMap x y t ∉ G := by
    intro h
    rcases h0.eq_or_lt with h2 | h2
    · rw [← h2, AffineMap.lineMap_apply_zero] at h
      exact hx h
    · have h3 : ∀ᶠ s in 𝓝[<] t, AffineMap.lineMap x y s ∈ G :=
        ((hc.tendsto t).eventually (hG.mem_nhds h)).filter_mono nhdsWithin_le_nhds
      have h4 : ∀ᶠ s in 𝓝[<] t, s ∈ Ico 0 t := by
        filter_upwards [Ioo_mem_nhdsLT h2] with s hs using ⟨hs.1.le, hs.2⟩
      obtain ⟨s, h5, h6⟩ := (h3.and h4).exists
      exact hbef s h6 h5
  refine ⟨t, ⟨h0, h1⟩, ⟨?_, by rwa [hG.interior_eq]⟩, fun s hs => ?_⟩
  · have h2 : t ∈ closure S := csInf_mem_closure hSne hbdd
    exact closure_mono (by rintro _ ⟨s, hs, rfl⟩; exact hs.2) (hc.continuousOn.image_closure ⟨t, h2, rfl⟩)
  · rcases hs.2.eq_or_lt with h | h
    · rw [h]; exact hnot
    · exact hbef s ⟨hs.1, h⟩

/-- **Uniform local connectivity of the complements.** -/
theorem ulc_loops {G : ℕ → Set ℂ} (hlim : Tendsto γ atTop (𝓝 g))
    (hi : ∀ n, Function.Injective (γ n)) (hg : Function.Injective g) (hGo : ∀ n, IsOpen (G n))
    (hfr : ∀ n, frontier (G n) ⊆ range (γ n)) (hoff : ∀ n, Disjoint (range (γ n)) (G n)) :
    ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ a ∈ (G n)ᶜ, ∀ b ∈ (G n)ᶜ, ‖a - b‖ < δ →
      ∃ B ⊆ (G n)ᶜ, IsCompact B ∧ IsConnected B ∧ B.Nontrivial ∧ a ∈ B ∧ b ∈ B ∧ diam B < ε := by
  intro ε hε
  obtain ⟨ρ, hρ, h1⟩ := modulus hlim (η := ε / 16) (by positivity)
  obtain ⟨σ, hσ, h2⟩ := circle_arc hρ
  obtain ⟨δ, hδ, h3⟩ := inv_modulus hlim hi hg hσ
  -- two different points
  have main : ∀ n, ∀ a ∈ (G n)ᶜ, ∀ b ∈ (G n)ᶜ, a ≠ b → ‖a - b‖ < min δ (ε / 16) →
      ∃ B ⊆ (G n)ᶜ, IsCompact B ∧ IsConnected B ∧ B.Nontrivial ∧ a ∈ B ∧ b ∈ B ∧
        B ⊆ closedBall a (ε / 4) := by
    intro n a ha b hb hab hd
    have hda : dist a b < ε / 16 := by rw [dist_eq_norm]; exact hd.trans_le (min_le_right _ _)
    have hseg : ∀ {x y : ℂ} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → dist (AffineMap.lineMap x y t) x ≤ dist x y :=
      fun {x y t} ht => by
        rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left dist_nonneg ht.2
    have himg : ∀ (x y : ℂ) {t : ℝ}, 0 ≤ t → IsCompact ((fun s : ℝ => AffineMap.lineMap x y s) '' Icc 0 t) ∧
        IsConnected ((fun s : ℝ => AffineMap.lineMap x y s) '' Icc 0 t) := fun x y t ht =>
      ⟨isCompact_Icc.image AffineMap.lineMap_continuous,
        (isConnected_Icc ht).image _ AffineMap.lineMap_continuous.continuousOn⟩
    by_cases hm : ∃ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b t ∈ G n
    · obtain ⟨t, ht, htf, htb⟩ := first_frontier (hGo n) ha hm
      have hm' : ∃ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap b a t ∈ G n := by
        obtain ⟨s, hs, h⟩ := hm
        exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by
          rwa [AffineMap.lineMap_apply_one_sub]⟩
      obtain ⟨t', ht', htf', htb'⟩ := first_frontier (hGo n) hb hm'
      obtain ⟨u, hu⟩ := hfr n htf
      obtain ⟨v, hv⟩ := hfr n htf'
      have e1 : AffineMap.lineMap b a t' = AffineMap.lineMap a b (1 - t') := by
        rw [AffineMap.lineMap_apply_one_sub]
      have huv : dist (γ n u) (γ n v) < δ := by
        rw [hu, hv, e1, dist_lineMap_lineMap]
        refine lt_of_le_of_lt ?_ (hd.trans_le (min_le_left _ _))
        rw [← dist_eq_norm]
        refine mul_le_of_le_one_left dist_nonneg ?_
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
      obtain ⟨A, hAc, hAconn, huA, hvA, hA⟩ := h2 u v (h3 n u v huv)
      set B₁ := (fun s : ℝ => AffineMap.lineMap a b s) '' Icc 0 t
      set B₂ := (fun s : ℝ => AffineMap.lineMap b a s) '' Icc 0 t'
      obtain ⟨c1, d1⟩ := himg a b ht.1
      obtain ⟨c2, d2⟩ := himg b a ht'.1
      have m1 : γ n u ∈ B₁ := ⟨t, ⟨ht.1, le_rfl⟩, hu.symm⟩
      have m2 : γ n v ∈ B₂ := ⟨t', ⟨ht'.1, le_rfl⟩, hv.symm⟩
      have a1 : a ∈ B₁ := ⟨0, ⟨le_rfl, ht.1⟩, by simp⟩
      have b1 : b ∈ B₂ := ⟨0, ⟨le_rfl, ht'.1⟩, by simp⟩
      refine ⟨B₁ ∪ γ n '' A ∪ B₂, ?_, (c1.union (hAc.image (γ n).continuous)).union c2, ?_, ?_,
        .inl (.inl a1), .inr b1, ?_⟩
      · rintro z ((⟨s, hs, rfl⟩ | ⟨w, -, rfl⟩) | ⟨s, hs, rfl⟩)
        · exact htb s hs
        · exact fun h => disjoint_left.1 (hoff n) ⟨w, rfl⟩ h
        · exact htb' s hs
      · refine IsConnected.union ⟨γ n v, .inr ⟨v, hvA, rfl⟩, m2⟩ ?_ d2
        exact IsConnected.union ⟨γ n u, m1, ⟨u, huA, rfl⟩⟩ d1
          (hAconn.image _ (γ n).continuous.continuousOn)
      · exact ⟨a, .inl (.inl a1), b, .inr b1, hab⟩
      · have q1 : dist (γ n u) a ≤ ε / 16 := by rw [hu]; exact (hseg ht).trans hda.le
        rintro z ((⟨s, hs, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨s, hs, rfl⟩)
        · exact mem_closedBall.2 ((hseg ⟨hs.1, hs.2.trans ht.2⟩).trans (hda.le.trans (by linarith)))
        · refine mem_closedBall.2 ((dist_triangle _ (γ n u) _).trans ?_)
          linarith [(h1 n w u (hA w hw)).le]
        · refine mem_closedBall.2 ((dist_triangle _ b _).trans ?_)
          have := hseg (x := b) (y := a) (t := s) ⟨hs.1, hs.2.trans ht'.2⟩
          rw [dist_comm b a] at this ⊢
          linarith
    · push Not at hm
      obtain ⟨c1, d1⟩ := himg a b zero_le_one
      refine ⟨_, ?_, c1, d1, ?_, ⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩, ?_⟩
      · rintro _ ⟨s, hs, rfl⟩
        exact hm s hs
      · exact ⟨a, ⟨0, by simp, by simp⟩, b, ⟨1, by simp, by simp⟩, hab⟩
      · rintro _ ⟨s, hs, rfl⟩
        exact mem_closedBall.2 ((hseg hs).trans (hda.le.trans (by linarith)))
  have hsmall : ∀ {B : Set ℂ} {a : ℂ}, B ⊆ closedBall a (ε / 4) → diam B < ε := fun {B a} h => by
    refine (diam_le_of_subset_closedBall (by positivity) h).trans_lt ?_
    linarith
  refine ⟨min δ (ε / 16), by positivity, fun n a ha b hb hd => ?_⟩
  by_cases hab : a = b
  · subst hab
    -- another point of the complement
    obtain ⟨b, hb', hne, hdb⟩ : ∃ b ∈ (G n)ᶜ, a ≠ b ∧ ‖a - b‖ < min δ (ε / 16) := by
      have hr : 0 < min δ (ε / 16) := by positivity
      by_cases hin : a ∈ range (γ n)
      · obtain ⟨u, rfl⟩ := hin
        have h5 : (𝓝[≠] u).NeBot := by
          have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
          have : Nontrivial Circle := ⟨1, Circle.exp Real.pi, fun h => by
            have := congrArg (fun c : Circle => (c : ℂ)) h
            simp [Circle.coe_exp] at this
            norm_num [Complex.ext_iff] at this⟩
          exact ConnectedSpace.neBot_nhdsWithin_compl_of_nontrivial_of_t1space u
        have h6 : ∀ᶠ v in 𝓝[≠] u, dist (γ n v) (γ n u) < min δ (ε / 16) :=
          ((γ n).continuous.tendsto u).mono_left nhdsWithin_le_nhds |>.eventually (ball_mem_nhds _ hr)
        obtain ⟨v, h7, h8⟩ := (h6.and self_mem_nhdsWithin).exists
        exact ⟨γ n v, fun h => disjoint_left.1 (hoff n) ⟨v, rfl⟩ h, fun h => h8 (hi n h).symm, by
          rwa [← dist_eq_norm, dist_comm]⟩
      · have h5 : a ∉ closure (G n) := fun h => hin (hfr n ⟨h, by rwa [(hGo n).interior_eq]⟩)
        have h6 : ∀ᶠ z in 𝓝[≠] a, z ∈ (closure (G n))ᶜ ∧ dist z a < min δ (ε / 16) :=
          nhdsWithin_le_nhds (Filter.inter_mem (isClosed_closure.isOpen_compl.mem_nhds h5)
            (ball_mem_nhds _ hr))
        obtain ⟨z, h7, h8⟩ := (h6.and self_mem_nhdsWithin).exists
        exact ⟨z, fun h => h7.1 (subset_closure h), fun h => h8 h.symm, by
          rw [← dist_eq_norm, dist_comm]; exact h7.2⟩
    obtain ⟨B, c1, c2, c3, c4, c5, -, c7⟩ := main n a ha b hb' hne hdb
    exact ⟨B, c1, c2, c3, c4, c5, c5, hsmall c7⟩
  · obtain ⟨B, c1, c2, c3, c4, c5, c6, c7⟩ := main n a ha b hb hab hd
    exact ⟨B, c1, c2, c3, c4, c5, c6, hsmall c7⟩

/-- **Uniform convergence of the normalized maps of Jordan domains.** -/
theorem kernel_uniform {G : ℕ → Set ℂ} {D : Set ℂ} {φ : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {r R : ℝ} (hr : 0 < r)
    (hrR : r < R) (hG : ∀ n, IsOpen (G n) ∧ IsConnected (G n))
    (hB : ∀ n, ball 0 r ⊆ G n ∧ G n ⊆ ball 0 R)
    (hlim : Tendsto γ atTop (𝓝 g)) (hi : ∀ n, Function.Injective (γ n)) (hg : Function.Injective g)
    (hfr : ∀ n, frontier (G n) ⊆ range (γ n)) (hoff : ∀ n, Disjoint (range (γ n)) (G n))
    (hφd : ∀ n, DifferentiableOn ℂ (φ n) (ball 0 1)) (hφi : ∀ n, InjOn (φ n) (ball 0 1))
    (hφim : ∀ n, φ n '' ball 0 1 = G n) (hφ0 : ∀ n, φ n 0 = 0) (hφ' : ∀ n, 0 < deriv (φ n) 0)
    (hgd : DifferentiableOn ℂ f (ball 0 1)) (hgi : InjOn f (ball 0 1))
    (hgim : f '' ball 0 1 = D) (hg0 : f 0 = 0) (hg' : 0 < deriv f 0)
    (hker : QuantumZipper.CA.Kernel.KernelConvergesTo G D 0) :
    TendstoUniformlyOn φ f atTop (ball 0 1) := by
  have hloc := QuantumZipper.CA.Kernel.caratheodory_kernel_theorem hφd hφi hφim hφ0 hφ' hgd hgi
    hgim hg0 hg' hker
  exact ExtPommerenke.cor_2_4 G φ f r R hr hrR
    (fun n => ⟨(hG n).1, (hG n).2, isBounded_ball.subset (hB n).2⟩) hB
    (ulc_loops hlim hi hg (fun n => (hG n).1) hfr hoff)
    (fun n => ⟨hφd n, hφi n, hφim n, hφ0 n⟩) fun z hz => hloc.tendsto_at hz

end IGBlueprint.Lib.N9_4Fin
