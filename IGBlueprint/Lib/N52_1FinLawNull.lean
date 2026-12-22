import IGBlueprint.Lib.N52_1FinLawDim
import IGBlueprint.Lib.N52_1FinLawSide

/-!
# Node 52.1, step 5: the contacts are not seen from the outer sides

`local_null`: the blindness of a gate line at a contact, moved to the logarithmic plane. `lawNull`: the contacts with earlier
contacts close by are treated by `local_null`; the other ones are countably many points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N52_1Fin

open IGBlueprint
open QuantumZipper (H)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)
open IGBlueprint.Lib.N29_5Fin (Below)

/-- **Blindness at a contact, in the logarithmic plane.** -/
theorem local_null {a b c e : ℝ → ℂ} {C : Set (ℝ × ℝ)} {V : Set ℂ} {φ : ℂ → ℂ} {s t s₀ s₁ t₀ t₁ : ℝ} {τ σ : ℝ → ℝ}
    (ha : ProperLine a) (hb : ProperLine b) {S S' : Set ℂ} (hS : SidePair a S S') (op : IsOpen V) (hol : DifferentiableOn ℂ φ V)
    (inj : InjOn φ V) (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁) (cτ : ContinuousOn τ (Icc s₀ s₁))
    (mτ : StrictMonoOn τ (Icc s₀ s₁)) (cσ : ContinuousOn σ (Icc t₀ t₁))
    (first : ∀ r ∈ Ioc s₀ s₁, c (τ r) ∈ V ∧ φ (c (τ r)) = Complex.exp (a r))
    (second : ∀ r ∈ Ioc t₀ t₁, e (σ r) ∈ V ∧ φ (e (σ r)) = Complex.exp (b r))
    (con : ∀ r ∈ Ioc s₀ s₁, ∀ r' ∈ Ioc t₀ t₁, a r = b r' → (τ r, σ r') ∈ C) (hst : a s = b t)
    (off : ∃ᶠ r in 𝓝 t, b r ∈ S) (hB : Blind C c e (τ s, σ t)) {f : SphereMap} {U : Region} (hf : Extended f half U)
    (hU : U ⊆ pt '' S) {x₀ : ℝ} (hx : f (realPt x₀) = pt (a s)) :
    ∃ u ∈ 𝓝 x₀, volume {x ∈ u | f (realPt x) ∈ pt '' (range a ∩ range b)} = 0 := by
  -- the inverse of the chart, read in the logarithmic plane
  set G := (QuantumZipper.CA.univalentOPH op hol inj).symm with hG
  have hGl : ∀ v ∈ V, G (φ v) = v := fun v hv => QuantumZipper.CA.univalentOPH_symm_apply_apply op hol inj hv
  have hφV : IsOpen (φ '' V) := (QuantumZipper.CA.univalentOPH op hol inj).open_target
  have hGr : ∀ y ∈ φ '' V, φ (G y) = y := by rintro _ ⟨v, hv, rfl⟩; rw [hGl v hv]
  let Ψ : ℂ → ℂ := fun w => G (Complex.exp w)
  set P : Set ℂ := Complex.exp ⁻¹' (φ '' V) with hP
  have hPo : IsOpen P := hφV.preimage Complex.continuous_exp
  have hΨd : DifferentiableOn ℂ Ψ P := (QuantumZipper.CA.differentiableOn_univalentOPH_symm op hol inj).comp
    Complex.differentiable_exp.differentiableOn fun w hw => hw
  have hΨa : ∀ r ∈ Ioc s₀ s₁, Ψ (a r) = c (τ r) := fun r hr => by
    show G (Complex.exp (a r)) = _; rw [← (first r hr).2, hGl _ (first r hr).1]
  have hΨb : ∀ r ∈ Ioc t₀ t₁, Ψ (b r) = e (σ r) := fun r hr => by
    show G (Complex.exp (b r)) = _; rw [← (second r hr).2, hGl _ (second r hr).1]
  have hs' : s ∈ Ioc s₀ s₁ := Ioo_subset_Ioc_self hs
  have hsP : a s ∈ P := ⟨c (τ s), (first s hs').1, (first s hs').2⟩
  -- the size of the pieces
  obtain ⟨δ₀, hδ₀, hB⟩ := hB
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.1 (ha.cont.continuousAt (x := s)) 1 one_pos
  have m0 : max s₀ (s - η / 2) < s := max_lt hs.1 (by linarith)
  have m1 : s < min s₁ (s + η / 2) := lt_min hs.2 (by linarith)
  have msub : Icc (max s₀ (s - η / 2)) (min s₁ (s + η / 2)) ⊆ Icc s₀ s₁ := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  obtain ⟨ε₁, hε₁, hsurj⟩ := mono_surj (cτ.mono msub) (mτ.mono msub) ⟨m0, m1⟩
  set δ := min ε₁ (δ₀ / 2) with hδ
  have hδ0 : 0 < δ := lt_min hε₁ (by linarith)
  obtain ⟨ε, hε, hblind⟩ := hB δ hδ0 ((min_le_right _ _).trans_lt (by linarith))
  -- the half neighbourhood
  have hΨc : ContinuousAt Ψ (a s) := hΨd.continuousOn.continuousAt (hPo.mem_nhds hsP)
  have hO : P ∩ ball (a s) 1 ∩ Ψ ⁻¹' ball (c (τ s)) ε ∈ 𝓝 (a s) :=
    inter_mem (inter_mem (hPo.mem_nhds hsP) (ball_mem_nhds _ one_pos))
      (hΨc.preimage_mem_nhds (by rw [hΨa s hs']; exact ball_mem_nhds _ hε))
  obtain ⟨W, hWO, hWc, O', hO', hWO'⟩ := half_near ha hS s hO
  have hSa : ∀ r, a r ∉ S := fun r hr => by
    have h1 : a r ∈ (range a)ᶜ := by rw [← (hS.props ha).2.2.2]; exact Or.inl hr
    exact h1 ⟨r, rfl⟩
  have hM := hblind (Ψ '' W) (by rintro _ ⟨w, hw, rfl⟩; exact (hWO hw).1.2)
    (hWc.image Ψ (hΨd.continuousOn.mono fun w hw => (hWO hw).1.1.1)) (fun u hu => ?_) ?_
  rotate_left
  · rintro ⟨w, hw, he⟩
    obtain ⟨q, hq, rfl⟩ := hsurj u (hu.trans_le (min_le_left _ _))
    have hq' : q ∈ Ioc s₀ s₁ := ⟨(le_max_left _ _).trans_lt hq.1, (hq.2.trans_le (min_le_left _ _)).le⟩
    have h1 : Complex.exp w = Complex.exp (a q) := by
      rw [← (first q hq').2, ← he]; exact (hGr _ (hWO hw).1.1.1).symm
    have h2 : a q ∈ ball (a s) 1 := hball (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hq.1, hq.2, le_max_right s₀ (s - η / 2), min_le_right s₁ (s + η / 2)])
    exact hSa q (N29_1.exp_injOn_ball (a s) (hWO hw).1.1.2 h2 h1 ▸ (hWO hw).2)
  · have h1 : ∀ᶠ r in 𝓝 t, b r ∈ O' ∧ r ∈ Ioo t₀ t₁ ∧ |σ r - σ t| < δ :=
      (hb.cont.continuousAt.eventually_mem (by rwa [← hst])).and ((show ∀ᶠ r in 𝓝 t, r ∈ Ioo t₀ t₁ from
        Ioo_mem_nhds ht.1 ht.2).and ((cσ.continuousAt (Icc_mem_nhds ht.1 ht.2)).eventually_mem (ball_mem_nhds _ hδ0)))
    obtain ⟨r, hr, h2, h3, h4⟩ := (off.and_eventually h1).exists
    exact ⟨σ r, h4, b r, hWO' ⟨hr, h2⟩, hΨb r (Ioo_subset_Ioc_self h3)⟩
  -- the times near the contact
  have nA : Ioo s₀ s₁ ∩ τ ⁻¹' ball (τ s) δ ∈ 𝓝 s := inter_mem (Ioo_mem_nhds hs.1 hs.2)
    ((cτ.continuousAt (Icc_mem_nhds hs.1 hs.2)).preimage_mem_nhds (ball_mem_nhds _ hδ0))
  have nB : Ioo t₀ t₁ ∩ σ ⁻¹' ball (σ t) δ ∈ 𝓝 t := inter_mem (Ioo_mem_nhds ht.1 ht.2)
    ((cσ.continuousAt (Icc_mem_nhds ht.1 ht.2)).preimage_mem_nhds (ball_mem_nhds _ hδ0))
  obtain ⟨Q₁, hQ₁, h1⟩ := line_near ha nA
  obtain ⟨Q₂, hQ₂, h2⟩ := line_near hb nB
  rw [← hst] at hQ₂
  obtain ⟨r, hr, hnear⟩ := ext_near hf hx (inter_mem (inter_mem (hPo.mem_nhds hsP) hO') (inter_mem hQ₁ hQ₂))
  have hHc : ∀ w ∈ H, w ∈ Hc := fun w (hw : 0 < w.im) => hw.le
  have hsub : H ∩ ball (x₀ : ℂ) r ⊆ Hc ∩ ball (x₀ : ℂ) r := fun w hw => ⟨hHc w hw.1, hw.2⟩
  have hnull := hM x₀ r (Ψ ∘ localCoord f) hr
    (hΨd.comp (ext_diff hf inter_subset_left fun w hw => (hnear w (hsub hw)).1) fun w hw => (hnear w (hsub hw)).2.1.1)
    (hΨd.continuousOn.comp (ext_cont hf inter_subset_left fun w hw => (hnear w hw).1) fun w hw => (hnear w hw).2.1.1)
    fun w hw => by
      obtain ⟨v, hv, he⟩ := hU (hf.1.2.2.1.mapsTo ⟨w, hw.1, rfl⟩)
      rw [(hnear w (hsub hw)).1] at he
      exact ⟨localCoord f w, hWO' ⟨OnePoint.coe_injective he ▸ hv, (hnear w (hsub hw)).2.1.2⟩, rfl⟩
  refine ⟨ball x₀ r, ball_mem_nhds _ hr, measure_mono_null ?_ hnull⟩
  rintro x ⟨hxr, y, ⟨⟨r₁, rfl⟩, r₂, h3⟩, h4⟩
  have hxr' : |x - x₀| < r := hxr
  have hxm : (x : ℂ) ∈ Hc ∩ ball (x₀ : ℂ) r := ⟨by show 0 ≤ (x : ℂ).im; simp, by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact hxr'⟩
  have h5 : localCoord f x = a r₁ := by show value (f (realPt x)) = _; rw [← h4]; rfl
  obtain ⟨-, -, h6, h7⟩ := hnear x hxm
  rw [h5] at h6 h7
  obtain ⟨g1, g2⟩ := h1 r₁ h6
  obtain ⟨g3, g4⟩ := h2 r₂ (by rw [h3]; exact h7)
  refine ⟨hxr', τ r₁, ⟨(τ r₁, σ r₂), ⟨con r₁ (Ioo_subset_Ioc_self g1) r₂ (Ioo_subset_Ioc_self g3) h3.symm, g2, g4⟩, rfl⟩, ?_⟩
  show c (τ r₁) = Ψ (localCoord f x)
  rw [h5, hΨa r₁ (Ioo_subset_Ioc_self g1)]

/-- **The contacts are not seen from above the lower line or from below the upper line.** -/
theorem lawNull : LawNull := by
  intro D a b ha hb hB hcell U f hf hU
  set P : Set ℝ := {s | a s ∈ range b} with hP
  set I : Set ℝ := {s ∈ P | 𝓝[P ∩ Iio s] s = ⊥} with hI
  have hIc : I.Countable := countable_setOfPred_isolated_left_within
  have h1 : volume (⋃ s ∈ I, {x : ℝ | f (realPt x) = pt (a s)}) = 0 := by
    refine (measure_biUnion_null_iff hIc).2 fun s hs => ?_
    obtain ⟨t, ht⟩ := hs.1
    rcases hU with h | h
    · exact point_null hf h (N29_5Fin.range_notMem_sides ha s).1
    · exact point_null hf h (ht ▸ (N29_5Fin.range_notMem_sides hb t).2)
  have h2 : volume {x : ℝ | ∃ s ∈ P \ I, f (realPt x) = pt (a s)} = 0 := by
    refine measure_null_of_locally_null _ ?_
    rintro x₀ ⟨s, ⟨⟨t, ht⟩, hsI⟩, hx⟩
    obtain ⟨c, e, C, V, φ, s₀, s₁, t₀, t₁, τ, σ, K⟩ := hcell s t ht.symm 1 one_pos
    have hsP : s ∈ P := ⟨t, ht⟩
    have hne : (𝓝[P ∩ Iio s] s).NeBot := ⟨fun h => hsI ⟨hsP, h⟩⟩
    obtain ⟨O, hO, h3⟩ := line_near hb (Ioo_mem_nhds K.t₀t K.tt₁)
    have h4 : ∀ᶠ r in 𝓝[P ∩ Iio s] s, r ∈ P ∩ Iio s ∧ r ∈ Ioo s₀ s₁ ∧ a r ∈ O :=
      (eventually_mem_nhdsWithin).and (((show ∀ᶠ r in 𝓝 s, r ∈ Ioo s₀ s₁ from Ioo_mem_nhds K.s₀s K.ss₁).and
        (ha.cont.continuousAt.eventually_mem (by rwa [← ht]))).filter_mono nhdsWithin_le_nhds)
    obtain ⟨s', ⟨⟨t', ht'⟩, hlt⟩, hs1, hs2⟩ := h4.exists
    have hq : ∃ q ∈ C, q.1 < τ s := ⟨(τ s', σ t'), K.mem (Ioo_subset_Ioc_self hs1)
      (Ioo_subset_Ioc_self (h3 t' (by rw [ht']; exact hs2))) ht'.symm,
        K.mτ (Ioo_subset_Icc_self hs1) ⟨K.s₀s.le, K.ss₁.le⟩ hlt⟩
    have key : ∃ u ∈ 𝓝 x₀, volume {x ∈ u | f (realPt x) ∈ pt '' (range a ∩ range b)} = 0 := by
      rcases hU with h | h
      · refine local_null ha hb (Or.inl ⟨rfl, rfl⟩) K.op K.hol K.inj ⟨K.s₀s, K.ss₁⟩ ⟨K.t₀t, K.tt₁⟩ K.cτ K.mτ K.cσ K.first
          K.second (fun r hr r' hr' => K.mem hr hr') ht.symm (K.off₁.mono fun r hr => ?_) (K.blind₁ hq) hf h hx
        by_contra h5
        exact hr (N29_5Fin.mem_range_of_notMem ha h5 (hB.up hb r))
      · rw [inter_comm]
        have hcon : ∀ r ∈ Ioc t₀ t₁, ∀ r' ∈ Ioc s₀ s₁, b r = a r' → (σ r, τ r') ∈ Prod.swap '' C := fun r hr r' hr' h5 =>
          ⟨(τ r', σ r), K.mem hr' hr h5.symm, rfl⟩
        refine local_null hb ha (Or.inr ⟨rfl, rfl⟩) K.op K.hol K.inj ⟨K.t₀t, K.tt₁⟩ ⟨K.s₀s, K.ss₁⟩ K.cσ K.mσ K.cτ K.second
          K.first hcon ht (K.off₂.mono fun r hr => ?_)
          (K.blind₂ hq) hf h (by rw [hx, ht])
        by_contra h5
        exact hr (N29_5Fin.mem_range_of_notMem hb (hB.down ha r) h5)
    obtain ⟨u, hu, h6⟩ := key
    refine ⟨{x | ∃ s ∈ P \ I, f (realPt x) = pt (a s)} ∩ u, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hu),
      measure_mono_null ?_ h6⟩
    rintro x ⟨⟨r, hr, h7⟩, hxu⟩
    exact ⟨hxu, a r, ⟨⟨r, rfl⟩, hr.1⟩, h7.symm⟩
  refine measure_mono_null ?_ (measure_union_null h1 h2)
  rintro x ⟨y, ⟨⟨s, rfl⟩, hs⟩, he⟩
  by_cases hsI : s ∈ I
  · exact Or.inl (mem_iUnion₂.2 ⟨s, hsI, he.symm⟩)
  · exact Or.inr ⟨s, ⟨hs, hsI⟩, he.symm⟩

end IGBlueprint.Lib.N52_1Fin
