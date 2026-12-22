import IGBlueprint.Lib.N27_5BankDefs
import IGBlueprint.Lib.N4_6Component
import InteractingSLE.Foundations.Complex.Kernel
import InteractingSLE.Foundations.Complex.RiemannMap
import InteractingSLE.Foundations.Topology.SimplyConnected

/-! The bank chart of a pocket of the past: the normalized disk map is the only
one, pockets of a past rooted outside the disk are simply connected, and the
chart is measurable for any σ-field which observes the path. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ComplexOrder

namespace IGBlueprint.Lib.N27_5

open IGBlueprint InteractingSLE SupercriticalConformalCovariance

/-- `riemannAt` is the normalized disk map whenever there is one. -/
theorem riemannAt_eqOn {U : Set ℂ} (hUo : IsOpen U) {a : ℂ} {F : ℂ → ℂ}
    (hF : IsConformalBijection F (ball 0 1) U) (h0 : F 0 = a) (hd : 0 < deriv F 0) :
    EqOn (riemannAt U a) F (ball 0 1) := by
  have hex : ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 1) ∧ BijOn φ (ball 0 1) U ∧ φ 0 = a ∧
      0 < (deriv φ 0).re ∧ (deriv φ 0).im = 0 :=
    ⟨F, hF.1, hF.2, h0, (Complex.lt_def.1 hd).1, (Complex.lt_def.1 hd).2.symm⟩
  have hs := Classical.epsilon_spec hex
  change DifferentiableOn ℂ (riemannAt U a) (ball 0 1) ∧ BijOn (riemannAt U a) (ball 0 1) U ∧
    riemannAt U a 0 = a ∧ 0 < (deriv (riemannAt U a) 0).re ∧
    (deriv (riemannAt U a) 0).im = 0 at hs
  obtain ⟨hφd, hφb, hφ0, hφre, hφim⟩ := hs
  set φ := riemannAt U a
  have hφ : IsConformalBijection φ (ball 0 1) U := ⟨hφd, hφb⟩
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have ha : a ∈ U := h0 ▸ hF.2.mapsTo h00
  have key : ∀ f : ℂ → ℂ, IsConformalBijection f (ball 0 1) U → f 0 = a →
      0 < (deriv f 0).re → (deriv f 0).im = 0 →
      IsConformalBijection (Function.invFunOn f (ball 0 1)) U (ball 0 1) ∧
        Function.invFunOn f (ball 0 1) a = 0 ∧
        0 < (deriv (Function.invFunOn f (ball 0 1)) a).re ∧
        (deriv (Function.invFunOn f (ball 0 1)) a).im = 0 := by
    intro f hf hf0 hre him
    have hg := isConformalBijection_invFunOn isOpen_ball hf
    set g := Function.invFunOn f (ball (0 : ℂ) 1) with hgdef
    have hleft : ∀ z ∈ ball (0 : ℂ) 1, g (f z) = z := fun z hz =>
      hf.2.injOn.leftInvOn_invFunOn hz
    have hga : g a = 0 := by rw [← hf0]; exact hleft 0 h00
    have hdg : DifferentiableAt ℂ g (f 0) := by
      rw [hf0]; exact hg.1.differentiableAt (hUo.mem_nhds ha)
    have hdf : DifferentiableAt ℂ f 0 := hf.1.differentiableAt (ball_mem_nhds _ one_pos)
    have hcomp := deriv_comp (0 : ℂ) hdg hdf
    have hid : g ∘ f =ᶠ[𝓝 (0 : ℂ)] id := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz using hleft z hz
    rw [hid.deriv_eq, deriv_id, hf0] at hcomp
    have hr : deriv f 0 = ((deriv f 0).re : ℂ) := Complex.ext (by simp) (by simp [him])
    have hinv : deriv g a = (((deriv f 0).re)⁻¹ : ℝ) := by
      rw [Complex.ofReal_inv, ← hr]
      exact eq_inv_of_mul_eq_one_left hcomp.symm
    refine ⟨hg, hga, ?_, ?_⟩
    · rw [hinv, Complex.ofReal_re]; exact inv_pos.2 hre
    · rw [hinv, Complex.ofReal_im]
  obtain ⟨hG, hG0, hGre, hGim⟩ := key F hF h0 (Complex.lt_def.1 hd).1 (Complex.lt_def.1 hd).2.symm
  obtain ⟨hH, hH0, hHre, hHim⟩ := key φ hφ hφ0 hφre hφim
  have he := isConformalBijection_unique_of_deriv_pos hUo ha hG hH hG0 hH0 hGre hGim hHre hHim
  intro z hz
  have hz' : φ z ∈ U := hφ.2.mapsTo hz
  have h1 : Function.invFunOn F (ball 0 1) (φ z) = z := by
    rw [he hz']
    exact hφ.2.injOn.leftInvOn_invFunOn hz
  have h2 : F (Function.invFunOn F (ball 0 1) (φ z)) = φ z :=
    hF.2.surjOn.rightInvOn_invFunOn hz'
  rw [h1] at h2
  exact h2.symm

/-- The outside of an open disk is connected. -/
theorem preconnected_outside_ball (c : ℂ) {r : ℝ} (hr : 0 < r) : IsPreconnected (ball c r)ᶜ := by
  have he : (ball c r)ᶜ = (fun p : ℝ × ℂ => c + p.1 • p.2) '' (Ici r ×ˢ sphere 0 1) := by
    ext z
    constructor
    · intro hz
      have h : r ≤ ‖z - c‖ := by simpa [mem_ball, dist_eq_norm] using hz
      have h0 : 0 < ‖z - c‖ := hr.trans_le h
      refine ⟨(‖z - c‖, ‖z - c‖⁻¹ • (z - c)), ⟨h, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
      · simp only [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
        ring
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      have ht' : r ≤ t := ht
      rw [mem_compl_iff, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_eq_abs, not_lt]
      exact ht'.trans (le_abs_self t)
  rw [he]
  refine (isPreconnected_Ici.prod (isPreconnected_sphere ?_ 0 1)).image _ ?_
  · rw [Complex.rank_real_complex]; norm_num
  · exact (by fun_prop : Continuous fun p : ℝ × ℂ => c + p.1 • p.2).continuousOn

/-- A pocket of a connected closed past rooted outside the disk is simply connected. -/
theorem isSimplyConnected_pocket {K : Set ℂ} (hKc : IsClosed K) (hK : IsPreconnected K) {z0 : ℂ}
    (hz0 : z0 ∈ K) (i : BankIndex) (hz : z0 ∉ i.disk) (ha : qpt i.a ∈ i.disk \ K) :
    IsSimplyConnected (pocket K i) := by
  have hρ : (0 : ℝ) < i.ρ := by
    have h : qpt i.a ∈ ball (qpt i.c) (i.ρ : ℝ) := ha.1
    exact lt_of_le_of_lt dist_nonneg (mem_ball.1 h)
  have hWo : IsOpen (i.disk \ K) := isOpen_ball.sdiff hKc
  set S : Set ℂ := K ∪ (i.disk)ᶜ with hS
  have hSpre : IsPreconnected S :=
    hK.union z0 hz0 hz (preconnected_outside_ball _ hρ)
  have hSsub : S ⊆ (pocket K i)ᶜ := by
    intro w hw h
    have hw' := connectedComponentIn_subset _ _ h
    rcases hw with h' | h'
    · exact hw'.2 h'
    · exact h' hw'.1
  have hSunb : ¬ Bornology.IsBounded S := by
    intro h
    have h1 : Bornology.IsBounded (i.disk)ᶜ := h.subset subset_union_right
    have h2 : Bornology.IsBounded (univ : Set ℂ) := by
      rw [← union_compl_self i.disk]
      exact Bornology.IsBounded.union isBounded_ball h1
    exact NormedSpace.unbounded_univ ℝ ℂ h2
  refine isSimplyConnected_of_forall_not_isBounded hWo.connectedComponentIn
    (isConnected_connectedComponentIn_iff.2 ha) fun b hb hbd => ?_
  have hbig : ∀ T : Set ℂ, IsPreconnected T → b ∈ T → T ⊆ (pocket K i)ᶜ → S ⊆ T → False := by
    intro T hT hbT hTsub hST
    exact hSunb (hbd.subset (hST.trans (hT.subset_connectedComponentIn hbT hTsub)))
  by_cases hbS : b ∈ S
  · exact hbig S hSpre hbS hSsub Subset.rfl
  have hbW : b ∈ i.disk \ K := by
    simp only [hS, mem_union, not_or, mem_compl_iff, not_not] at hbS
    exact ⟨hbS.2, hbS.1⟩
  set C := connectedComponentIn (i.disk \ K) b with hC
  have hCo : IsOpen C := hWo.connectedComponentIn
  have hbC : b ∈ C := mem_connectedComponentIn hbW
  have hCsub : C ⊆ (pocket K i)ᶜ := by
    intro w hw h
    apply hb
    have h1 := connectedComponentIn_eq hw
    have h2 := connectedComponentIn_eq (show w ∈ connectedComponentIn (i.disk \ K) (qpt i.a) from h)
    have h3 : pocket K i = C := h2.trans h1.symm
    rw [h3]; exact hbC
  obtain ⟨p, hpcl, hpC⟩ : ∃ p, p ∈ closure C ∧ p ∉ C := by
    by_contra h
    push Not at h
    have hcl : IsClosed C := isClosed_of_closure_subset h
    have hu : C = univ := IsClopen.eq_univ ⟨hcl, hCo⟩ ⟨b, hbC⟩
    have h0 : z0 ∈ C := by rw [hu]; trivial
    exact hz (connectedComponentIn_subset _ _ h0).1
  have hpW : p ∉ i.disk \ K := by
    intro hp
    have hn : connectedComponentIn (i.disk \ K) p ∈ 𝓝 p :=
      hWo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hp)
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.1 hpcl _ hn
    have h1 := connectedComponentIn_eq hw1
    have h2 := connectedComponentIn_eq (show w ∈ connectedComponentIn (i.disk \ K) b from hw2)
    apply hpC
    rw [hC, h2.trans h1.symm]
    exact mem_connectedComponentIn hp
  have hpS : p ∈ S := by
    by_cases h : p ∈ i.disk
    · exact Or.inl (by_contra fun h' => hpW ⟨h, h'⟩)
    · exact Or.inr h
  have hCp : IsPreconnected (insert p C) :=
    (isPreconnected_connectedComponentIn (F := i.disk \ K) (x := b)).subset_closure
      (subset_insert _ _) (insert_subset hpcl subset_closure)
  refine hbig (insert p C ∪ S) (hCp.union p (mem_insert _ _) hpS hSpre)
    (Or.inl (mem_insert_of_mem _ hbC)) ?_ subset_union_right
  exact union_subset (insert_subset (hSsub hpS) hCsub) hSsub

/-! ### The past of a path started at a point -/

def pastSet (η : ℝ → ℂ) (z0 : ℂ) (q : ℝ) : Set ℂ :=
  closure (insert z0 ((fun t => η t + z0) '' Iic q))

theorem isPreconnected_pastSet {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0))
    (z0 : ℂ) (q : ℝ) : IsPreconnected (pastSet η z0 q) := by
  refine IsPreconnected.closure ?_
  have hpre : IsPreconnected ((fun t => η t + z0) '' Iic q) :=
    isPreconnected_Iic.image _ (hη.add continuous_const).continuousOn
  refine hpre.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  have ht : Tendsto (fun t => η t + z0) atBot (𝓝 z0) := by
    simpa using h0.add_const z0
  exact mem_closure_of_tendsto ht ((eventually_le_atBot q).mono fun t ht => mem_image_of_mem _ ht)

/-- A continuous path is approximated at every earlier time by earlier rational times. -/
theorem mem_closure_rat {η : ℝ → ℂ} (hη : Continuous η) (z0 : ℂ) (q : ℚ) {t : ℝ}
    (ht : t ≤ q) :
    η t + z0 ∈ closure ((fun s : ℚ => η s + z0) '' Iic q) := by
  have hc : Continuous fun s : ℝ => η s + z0 := hη.add continuous_const
  have h1 : Iic (q : ℝ) ⊆ closure ((fun s : ℚ => (s : ℝ)) '' Iic q) := by
    have h2 : Iio (q : ℝ) ⊆ closure ((fun s : ℚ => (s : ℝ)) '' Iic q) := by
      intro x hx
      have := Rat.denseRange_cast.open_subset_closure_inter (isOpen_Iio (a := (q : ℝ))) hx
      refine closure_mono ?_ this
      rintro y ⟨hy, s, rfl⟩
      have hy' : (s : ℝ) < q := hy
      exact ⟨s, le_of_lt (by exact_mod_cast hy'), rfl⟩
    have h3 := closure_minimal h2 isClosed_closure
    rwa [closure_Iio] at h3
  have h4 := image_closure_subset_closure_image hc (mem_image_of_mem _ (h1 ht))
  rwa [image_image] at h4

theorem disjoint_pastSet_iff {η : ℝ → ℂ} (hη : Continuous η) (z0 : ℂ) (q : ℚ) {C : Set ℂ}
    (hC : IsCompact C) (hne : C.Nonempty) :
    C ⊆ (pastSet η z0 q)ᶜ ↔
      ∃ n : ℕ, (1 : ℝ) / (n + 1) ≤ infDist z0 C ∧
        ∀ s : ℚ, s ≤ q → (1 : ℝ) / (n + 1) ≤ infDist (η s + z0) C := by
  constructor
  · intro h
    have hd : Disjoint C (pastSet η z0 q) := disjoint_left.2 fun w hw => h hw
    obtain ⟨δ, hδ, hsep⟩ := hd.exists_thickenings hC isClosed_closure
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    have key : ∀ w ∈ pastSet η z0 q, δ ≤ infDist w C := by
      intro w hw
      refine (le_infDist hne).2 fun y hy => le_of_not_gt fun hlt => ?_
      exact disjoint_left.1 hsep (mem_thickening_iff.2 ⟨y, hy, hlt⟩) (self_subset_thickening hδ _ hw)
    refine ⟨n, hn.le.trans (key z0 (subset_closure (mem_insert _ _))), fun s hs => ?_⟩
    refine hn.le.trans (key _ (subset_closure (mem_insert_of_mem _ ?_)))
    exact ⟨s, (show (s : ℝ) ≤ q by exact_mod_cast hs), rfl⟩
  · rintro ⟨n, h0, hs⟩ w hwC hwK
    have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
    have hcl : IsClosed {y : ℂ | (1 : ℝ) / (n + 1) ≤ infDist y C} :=
      isClosed_le continuous_const (continuous_infDist_pt C)
    have hsub : pastSet η z0 q ⊆ {y : ℂ | (1 : ℝ) / (n + 1) ≤ infDist y C} := by
      refine closure_minimal (insert_subset h0 ?_) hcl
      rintro y ⟨t, ht, rfl⟩
      have h1 := mem_closure_rat hη z0 q ht
      refine closure_minimal ?_ hcl h1
      rintro y ⟨s, hsq, rfl⟩
      exact hs s hsq
    have := hsub hwK
    rw [mem_ofPred_eq, infDist_zero_of_mem hwC] at this
    exact absurd this (not_le.2 hpos)

theorem measurableSet_disjoint_pastSet {Ω : Type} [MeasurableSpace Ω] {η : Ω → ℝ → ℂ}
    (hη : ∀ x, Continuous (η x)) (hm : ∀ t, Measurable fun x => η x t) (z0 : ℂ) (q : ℚ)
    {C : Set ℂ} (hC : IsCompact C) : MeasurableSet {x | C ⊆ (pastSet (η x) z0 q)ᶜ} := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  have he : {x | C ⊆ (pastSet (η x) z0 q)ᶜ} =
      ⋃ n : ℕ, {x | (1 : ℝ) / (n + 1) ≤ infDist z0 C} ∩
        ⋂ s : ℚ, ⋂ _ : s ≤ q, {x | (1 : ℝ) / (n + 1) ≤ infDist (η x s + z0) C} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter]
    exact disjoint_pastSet_iff (hη x) z0 q hC hne
  rw [he]
  refine MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter
    (MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => ?_)
  exact measurableSet_le measurable_const
    ((continuous_infDist_pt C).measurable.comp ((hm s).add_const z0))

/-! ### The chart -/

def cayleyAt (i : BankIndex) (w : ℂ) : ℂ :=
  Complex.exp (((i.rot : ℝ) : ℂ) * Complex.I) *
    ((((i.sc : ℝ) : ℂ) * w - Complex.I) / (((i.sc : ℝ) : ℂ) * w + Complex.I))

theorem bankMap_apply (K : Set ℂ) (i : BankIndex) (w : ℂ) :
    bankMap K i w = riemannAt (pocket K i) (qpt i.a) (cayleyAt i w) := rfl

theorem cayleyAt_mem (i : BankIndex) (hsc : (0 : ℝ) < i.sc) {w : ℂ} (hw : 0 < w.im) :
    cayleyAt i w ∈ ball (0 : ℂ) 1 := by
  set v : ℂ := ((i.sc : ℝ) : ℂ) * w with hv
  have him : 0 < v.im := by rw [hv, Complex.im_ofReal_mul]; exact mul_pos hsc hw
  have hlt : ‖v - Complex.I‖ < ‖v + Complex.I‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re,
      Complex.I_im, sub_zero, add_zero]
    nlinarith [him]
  rw [mem_ball_zero_iff, cayleyAt, ← hv, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_div, div_lt_one ((norm_nonneg _).trans_lt hlt)]
  exact hlt

/-- The bank chart of the past has a version which is measurable for any σ-field observing
the path, wherever the anchor lies off the past. -/
theorem exists_measurable_bankMap {Ω : Type} [MeasurableSpace Ω] {η : Ω → ℝ → ℂ}
    (hη : ∀ x, Continuous (η x)) (h0 : ∀ x, Tendsto (η x) atBot (𝓝 0))
    (hm : ∀ t, Measurable fun x => η x t) (z0 : ℂ) (q : ℚ) (i : BankIndex)
    (hsc : (0 : ℝ) < i.sc) (hz : z0 ∉ i.disk) :
    ∃ g : Ω → ℂ → ℂ, Measurable g ∧
      MeasurableSet {x | qpt i.a ∈ i.disk \ pastSet (η x) z0 q} ∧
      ∀ x, qpt i.a ∈ i.disk \ pastSet (η x) z0 q →
        EqOn (g x) (bankMap (pastSet (η x) z0 q) i) (halfDisk 1) := by
  classical
  set a : ℂ := qpt i.a with ha
  set K : Ω → Set ℂ := fun x => pastSet (η x) z0 q with hK
  have hKc (x) : IsClosed (K x) := isClosed_closure
  have hobs : ∀ C : Set ℂ, IsCompact C → MeasurableSet {x | C ⊆ i.disk \ K x} := by
    intro C hC
    by_cases hCd : C ⊆ i.disk
    · have he : {x | C ⊆ i.disk \ K x} = {x | C ⊆ (K x)ᶜ} := by
        ext x
        exact ⟨fun h w hw => (h hw).2, fun h w hw => ⟨hCd hw, h hw⟩⟩
      rw [he]
      exact measurableSet_disjoint_pastSet hη hm z0 q hC
    · have he : {x | C ⊆ i.disk \ K x} = ∅ :=
        eq_empty_iff_forall_notMem.2 fun x h => hCd (h.trans sdiff_subset)
      rw [he]
      exact MeasurableSet.empty
  have hE : MeasurableSet {x | a ∈ i.disk \ K x} := by
    have he : {x | a ∈ i.disk \ K x} = {x | {a} ⊆ i.disk \ K x} := by
      ext x
      change a ∈ i.disk \ K x ↔ {a} ⊆ i.disk \ K x
      exact singleton_subset_iff.symm
    rw [he]
    exact hobs _ isCompact_singleton
  set V : Ω → Set ℂ := fun x => if a ∈ i.disk \ K x then pocket (K x) i else ball a 1 with hV
  have hVyes {x} (h : a ∈ i.disk \ K x) : V x = pocket (K x) i := if_pos h
  have hVno {x} (h : a ∉ i.disk \ K x) : V x = ball a 1 := if_neg h
  have hVo (x) : IsOpen (V x) := by
    by_cases h : a ∈ i.disk \ K x
    · rw [hVyes h]
      exact (isOpen_ball.sdiff (hKc x)).connectedComponentIn
    · rw [hVno h]; exact isOpen_ball
  have hVa (x) : a ∈ V x := by
    by_cases h : a ∈ i.disk \ K x
    · rw [hVyes h]; exact mem_connectedComponentIn h
    · rw [hVno h]; exact mem_ball_self one_pos
  have hVc (x) : IsConnected (V x) := by
    by_cases h : a ∈ i.disk \ K x
    · rw [hVyes h]; exact isConnected_connectedComponentIn_iff.2 h
    · rw [hVno h]; exact (convex_ball a 1).isConnected ⟨a, mem_ball_self one_pos⟩
  have hVs (x) : IsSimplyConnected (V x) := by
    by_cases h : a ∈ i.disk \ K x
    · rw [hVyes h]
      exact isSimplyConnected_pocket (hKc x) (isPreconnected_pastSet (hη x) (h0 x) z0 q)
        (subset_closure (mem_insert _ _)) i hz h
    · rw [hVno h]
      refine isSimplyConnected_of_forall_not_isBounded isOpen_ball
        ((convex_ball a 1).isConnected ⟨a, mem_ball_self one_pos⟩) fun b hb hbd => ?_
      have h1 : (ball a 1)ᶜ ⊆ connectedComponentIn (ball a 1)ᶜ b :=
        (preconnected_outside_ball a one_pos).subset_connectedComponentIn hb Subset.rfl
      have h2 : Bornology.IsBounded (univ : Set ℂ) := by
        rw [← union_compl_self (ball a 1)]
        exact Bornology.IsBounded.union isBounded_ball (hbd.subset h1)
      exact NormedSpace.unbounded_univ ℝ ℂ h2
  have hVne (x) : V x ≠ univ := by
    intro h
    have hb : Bornology.IsBounded (V x) := by
      by_cases hx : a ∈ i.disk \ K x
      · rw [hVyes hx]
        exact isBounded_ball.subset ((connectedComponentIn_subset _ _).trans sdiff_subset)
      · rw [hVno hx]; exact isBounded_ball
    rw [h] at hb
    exact NormedSpace.unbounded_univ ℝ ℂ hb
  have hmeas : ∀ (c : ℂ) (r : ℝ), MeasurableSet {x | closedBall c r ⊆ V x} := by
    intro c r
    have he : {x | closedBall c r ⊆ V x} =
        ({x | a ∈ i.disk \ K x} ∩ {x | closedBall c r ⊆ connectedComponentIn (i.disk \ K x) a}) ∪
          ({x | a ∈ i.disk \ K x}ᶜ ∩ {_x | closedBall c r ⊆ ball a 1}) := by
      ext x
      by_cases hx : a ∈ i.disk \ K x
      · simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, hVyes hx, hx,
          not_true_eq_false, false_and, or_false, true_and]
        rfl
      · simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, hVno hx, hx,
          not_false_eq_true, false_and, false_or, true_and]
    rw [he]
    exact (hE.inter (N4_6Component.measurable_compact_component
      (fun x => isOpen_ball.sdiff (hKc x)) hobs a (isCompact_closedBall c r))).union
      (hE.compl.inter (MeasurableSet.const _))
  obtain ⟨F, hF, hFm, -⟩ := exists_measurable_normalizedRiemannMap hVo hVc hVs hVne hVa hmeas
  have hH : IsOpen (halfDisk 1) := QuantumZipper.isOpen_H.inter isOpen_ball
  refine ⟨fun x w => if w ∈ halfDisk 1 then F x (cayleyAt i w) else 0, ?_, hE, fun x hx w hw => ?_⟩
  · refine measurable_pi_iff.2 fun w => ?_
    by_cases hw : w ∈ halfDisk 1
    · simp only [if_pos hw]
      exact hFm _ (cayleyAt_mem i hsc hw.1)
    · simp only [if_neg hw]
      exact measurable_const
  · simp only [if_pos hw]
    rw [bankMap_apply]
    have h := riemannAt_eqOn (hVo x) (hF x).1 (hF x).2.1 (hF x).2.2 (cayleyAt_mem i hsc hw.1)
    rw [hVyes hx] at h
    exact h.symm

end IGBlueprint.Lib.N27_5
