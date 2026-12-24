import IGBlueprint.Lib.N11_4TrimCutPoint
import IGBlueprint.Lib.N11_4ChartChange
import IGBlueprint.Lib.N11_4CupMap
import IGBlueprint.Lib.N14_2FinReturn
import IGBlueprint.Lib.SphereTopology

/-!
# Node 11.4: a chart of a cut half plane along a crossing

The chart is that of the component of a point in the half plane cut along a closed set `T ∪ A`, where `T` is a crossing which hangs on the rest
`A` at one point `q` only, and `A` is an arc near `q`.  Each half of the line runs along `T` up to its first visit of `q`, and never comes back.
-/

set_option autoImplicit false
open Set Filter Topology Metric Complex

noncomputable section

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib

/-- The boundary values of the chart of a component of a cut half plane are in the cut. -/
theorem bdry_mem_cut {f : SphereMap} {G : Set Sph} {b : Sph} (hG : IsClosed G) (hb : halfᶜ ⊆ G)
    (hf : Extended f half (connectedComponentIn (half \ G) b)) (x : ℝ) : f (realPt x) ∈ G := by
  by_contra hx
  have hc : realPt x ∈ closure half := N1_1.pt_mem_cl (by simp)
  have hh : f (realPt x) ∈ half := by
    by_contra h
    exact hx (hb h)
  have hO : IsOpen (half \ G) := N17_2Far.isOpen_half.sdiff hG
  have hpV : pole ∉ connectedComponentIn (half \ G) b := fun h =>
    pole_notMem_half (connectedComponentIn_subset _ _ h).1
  have hcl : f (realPt x) ∈ closure (connectedComponentIn (half \ G) b) := by
    have h1 : ContinuousWithinAt f half (realPt x) := (hf.2 _ hc).mono subset_closure
    exact h1.mem_closure hc hf.1.2.2.1.mapsTo
  have hp : f (realPt x) ∈ half \ G := ⟨hh, hx⟩
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hcl _ hO.connectedComponentIn (mem_connectedComponentIn hp)
  have hV : f (realPt x) ∈ connectedComponentIn (half \ G) b := by
    rw [connectedComponentIn_eq hy2, ← connectedComponentIn_eq hy1]
    exact mem_connectedComponentIn hp
  exact Lib.N14_2Fin.boundary_notMem hpV hf (fun h => pole_notMem_half (h ▸ hh)) hV

theorem injOn_cayInv : InjOn cayInv (closure half) := by
  have ne : ∀ w : ℂ, pt w ∈ closure half → w + I ≠ 0 := fun w hw h =>
    not_mem_closure_half_negI (eq_neg_of_add_eq_zero_left h ▸ hw)
  intro p hp q hq h
  rcases closure_half_cases hp with rfl | ⟨z, -, rfl⟩ <;> rcases closure_half_cases hq with rfl | ⟨w, -, rfl⟩
  · rfl
  · exact absurd (show (0 : ℂ) = (w + I)⁻¹ from h).symm (inv_ne_zero (ne w hq))
  · exact absurd (show (z + I)⁻¹ = (0 : ℂ) from h) (inv_ne_zero (ne z hp))
  · have e : (z + I)⁻¹ = (w + I)⁻¹ := h
    rw [add_right_cancel (inv_injective e)]

/-- A connected set of points of an arc which contains its end and another point contains all the arc from that point on. -/
theorem arc_tail {γ : ℝ → Sph} (hγ : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) {K : Set Sph} (hK : IsPreconnected K)
    (hsub : K ⊆ γ '' Icc 0 1) (h1 : γ 1 ∈ K) {u₁ : ℝ} (hu : u₁ ∈ Icc (0:ℝ) 1) (h2 : γ u₁ ∈ K) :
    ∀ u ∈ Icc u₁ 1, γ u ∈ K := by
  have : CompactSpace (Icc (0:ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  set g : Icc (0:ℝ) 1 → Sph := (Icc (0:ℝ) 1).domRestrict γ with hg
  have emb : Topology.IsClosedEmbedding g :=
    (continuousOn_iff_continuous_domRestrict.1 hγ).isClosedEmbedding hi.injective
  set A : Set (Icc (0:ℝ) 1) := g ⁻¹' K with hA
  have hr : K ⊆ range g := by
    rw [hg, range_domRestrict]
    exact hsub
  have himg : g '' A = K := image_preimage_eq_of_subset hr
  have hAc : IsPreconnected A := emb.isInducing.isPreconnected_image.1 (by rw [himg]; exact hK)
  have hv : IsPreconnected ((↑) '' A : Set ℝ) := hAc.image _ continuous_subtype_val.continuousOn
  have m1 : (1:ℝ) ∈ ((↑) '' A : Set ℝ) := ⟨⟨1, zero_le_one, le_rfl⟩, h1, rfl⟩
  have m2 : u₁ ∈ ((↑) '' A : Set ℝ) := ⟨⟨u₁, hu⟩, h2, rfl⟩
  intro u hu'
  obtain ⟨v, hvA, rfl⟩ := hv.ordConnected.out m2 m1 hu'
  exact hvA

variable {f : SphereMap} {T A : Set Sph} {b q : Sph}

/-- **Each half of the line runs along the crossing up to its first visit of the point where the crossing hangs, and never comes back.** -/
theorem first_visit (hT : IsClosed T) (hA : IsClosed A) (hTh : T ⊆ half) (hTA : T ∩ A ⊆ {q}) (hbA : halfᶜ ⊆ A)
    (hf : Extended f half (connectedComponentIn (half \ (T ∪ A)) b)) (hTq : IsPreconnected (T \ {q}))
    (h0T : f (pt 0) ∈ T) (h0A : f (pt 0) ∉ A) (hinf : f pole ∉ T)
    {γ : ℝ → Sph} (hγ : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1)) (hγ1 : γ 1 = q)
    {U : Set Sph} (hU : IsOpen U) (hqU : q ∈ U) (hUA : U ∩ A ⊆ γ '' Icc 0 1) :
    ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ rc : ℝ, 0 < rc ∧ f (realPt (σ * rc)) = q ∧
      (∀ r, 0 ≤ r → r < rc → f (realPt (σ * r)) ∈ T ∧ f (realPt (σ * r)) ∉ A) ∧
      (∀ r, rc < r → f (realPt (σ * r)) ∈ A ∧ f (realPt (σ * r)) ∉ T) := by
  set V := connectedComponentIn (half \ (T ∪ A)) b with hVdef
  have hVh : V ⊆ half := (connectedComponentIn_subset _ _).trans sdiff_subset
  have hVG : ∀ p ∈ V, p ∉ T ∪ A := fun p hp => (connectedComponentIn_subset _ _ hp).2
  have hG : IsClosed (T ∪ A) := hT.union hA
  have hbd : ∀ x : ℝ, f (realPt x) ∈ T ∪ A := bdry_mem_cut hG (hbA.trans subset_union_right) hf
  have hcl : ∀ x : ℝ, realPt x ∈ closure half := fun x => N1_1.pt_mem_cl (by simp)
  have hmaps : MapsTo f (closure half) (closure half) := fun p hp =>
    closure_mono (hf.1.2.2.1.mapsTo.image_subset.trans hVh) (hf.2.image_closure (mem_image_of_mem f hp))
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hpc : Continuous fun x : ℝ => f (realPt x) :=
    hf.2.comp_continuous (hpt.comp continuous_ofReal) hcl
  -- the first visit on one side
  have visit : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ rc : ℝ, 0 < rc ∧ f (realPt (σ * rc)) = q ∧ q ∈ A ∧ q ∈ T ∧
      (∀ r, 0 ≤ r → r < rc → f (realPt (σ * r)) ∈ T ∧ f (realPt (σ * r)) ∉ A) := by
    intro σ hσ
    have hσ0 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    set p : ℝ → Sph := fun r => f (realPt (σ * r)) with hp
    have pc : Continuous p := hpc.comp (continuous_const.mul continuous_id)
    have lim : Tendsto (fun r : ℝ => realPt (σ * r)) atTop (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun r => hcl _⟩
      have h1 : Tendsto (fun r : ℝ => ((σ * r : ℝ) : ℂ)) atTop (coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_id.congr' ?_
        filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
        rw [norm_real, Real.norm_eq_abs, abs_mul, hσ0, one_mul, abs_of_nonneg hr]
        rfl
      exact OnePoint.tendsto_coe_infty.comp h1
    have hpole : pole ∈ closure half := by
      refine mem_closure_of_tendsto (lim.mono_right nhdsWithin_le_nhds) (Eventually.of_forall fun r => hcl _) |> fun h => ?_
      rwa [closure_closure] at h
    have far : ∀ᶠ r in atTop, p r ∉ T :=
      (Tendsto.comp (hf.2 pole hpole) lim).eventually (hT.isOpen_compl.mem_nhds hinf)
    set S : Set ℝ := Ici 0 ∩ p ⁻¹' A with hS
    have Sc : IsClosed S := isClosed_Ici.inter (hA.preimage pc)
    have Sne : S.Nonempty := by
      obtain ⟨r, h1, h2⟩ := (far.and (eventually_ge_atTop 0)).exists
      exact ⟨r, h2, (hbd (σ * r)).resolve_left h1⟩
    have Sb : BddBelow S := ⟨0, fun r hr => hr.1⟩
    have mem := Sc.csInf_mem Sne Sb
    have before : ∀ r, 0 ≤ r → r < sInf S → p r ∈ T ∧ p r ∉ A := fun r h0 hr => by
      have n : p r ∉ A := fun h => (csInf_le Sb ⟨h0, h⟩).not_gt hr
      exact ⟨(hbd _).resolve_right n, n⟩
    have p0 : p 0 = f (pt 0) := by
      show f (realPt (σ * 0)) = _
      rw [mul_zero]
      rfl
    have rc0 : 0 < sInf S := by
      refine lt_of_le_of_ne mem.1 fun e => h0A ?_
      have := mem.2
      rw [← e] at this
      rwa [← p0]
    have inT : p (sInf S) ∈ T := by
      have h1 : sInf S ∈ closure (Ico 0 (sInf S)) := by
        rw [closure_Ico rc0.ne]
        exact right_mem_Icc.2 rc0.le
      exact (hT.preimage pc).closure_subset_iff.2 (fun r hr => (before r hr.1 hr.2).1) h1
    have eq : p (sInf S) = q := hTA ⟨inT, mem.2⟩
    exact ⟨sInf S, rc0, eq, eq ▸ mem.2, eq ▸ inT, before⟩
  -- the chart on the closed half plane
  set F : ℂ → ℂ := fun z => cayInv (f (pt z)) with hF
  have hbar : ∀ z : ℂ, 0 ≤ z.im → pt z ∈ closure half := fun z hz => mem_closure_pt.2 hz
  have ne : ∀ p ∈ closure half, p ≠ pt (-I) := fun p hp h => not_mem_closure_half_negI (h ▸ hp)
  have Fc : ContinuousOn F {z : ℂ | 0 ≤ z.im} := by
    intro z hz
    refine ContinuousAt.comp_continuousWithinAt (g := cayInv) (f := fun z => f (pt z))
      (continuousAt_cayInv (ne _ (hmaps (hbar z hz)))) ?_
    exact (hf.2 _ (hbar z hz)).comp hpt.continuousWithinAt fun v hv => hbar v hv
  have hfV : ∀ z : ℂ, 0 < z.im → f (pt z) ∈ V := fun z hz => hf.1.2.2.1.mapsTo (mem_image_of_mem pt hz)
  have Fd : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} := by
    intro z hz
    have fin : ∀ y : ℂ, 0 < y.im → ∃ w : ℂ, 0 < w.im ∧ f (pt y) = pt w := fun y hy => by
      obtain ⟨w, hw, e⟩ := hVh (hfV y hy)
      exact ⟨w, hw, e.symm⟩
    obtain ⟨w, hw, e⟩ := fin z hz
    have hdz : DifferentiableAt ℂ (localCoord f) z :=
      hf.1.2.2.2.2 z (mem_image_of_mem pt hz) (by rw [e]; exact OnePoint.coe_ne_infty w)
    have hne : localCoord f z + I ≠ 0 := by
      have : localCoord f z = w := by
        show value (f (pt z)) = w
        rw [e]
        rfl
      rw [this]
      intro h0
      have := congrArg Complex.im h0
      rw [add_im, I_im, zero_im] at this
      linarith
    refine ((hdz.add_const I).inv hne).congr_of_eventuallyEq ?_ |>.differentiableWithinAt
    filter_upwards [N1_1.isOpen_H.mem_nhds hz] with y hy
    obtain ⟨w', -, e'⟩ := fin y hy
    show cayInv (f (pt y)) = (value (f (pt y)) + I)⁻¹
    rw [e']
    rfl
  have Fi : InjOn F {z : ℂ | 0 < z.im} := by
    intro z hz w hw h
    have h' := injOn_cayInv (hmaps (hbar z hz.le)) (hmaps (hbar w hw.le)) h
    exact OnePoint.coe_injective (hf.1.2.2.1.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hw) h')
  have off : ∀ (p : Sph), p ∈ closure half → p ∈ T ∪ A → cayInv p ∉ F '' {z : ℂ | 0 < z.im} := by
    rintro p hp hpG ⟨z, hz, h⟩
    have h' := injOn_cayInv (hmaps (hbar z hz.le)) hp h
    exact hVG _ (hfV z hz) (h' ▸ hpG)
  have Fb : ∀ x : ℝ, F x ∉ F '' {z : ℂ | 0 < z.im} := fun x => off _ (hmaps (hcl x)) (hbd x)
  have TAcl : T ∪ A ⊆ halfᶜ ∪ half := fun p _ => (em (p ∈ half)).symm
  have cl : ∀ x : ℝ, f (realPt x) ∈ closure half := fun x => hmaps (hcl x)
  have val : ∀ x : ℝ, F x = cayInv (f (realPt x)) := fun _ => rfl
  have noarc : ∀ x y y' : ℝ, f (realPt x) = q → q ∈ T ∪ A → ∀ x' : ℝ, f (realPt x') = q →
      y ∈ Ioo (min x x') (max x x') → y' ∉ Icc (min x x') (max x x') → x ≠ x' →
      ∀ C : Set ℂ, IsPreconnected C → F y ∈ C → F y' ∈ C → cayInv q ∉ C →
      Disjoint C (F '' {z : ℂ | 0 < z.im}) → False := by
    intro x y y' hx _ x' hx' hy hy' hne C hC h1 h2 h3 h4
    have e : ∀ t : ℝ, t = x ∨ t = x' → F t = cayInv q := by
      rintro t (rfl | rfl)
      · rw [val, hx]
      · rw [val, hx']
    have m1 : min x x' = x ∨ min x x' = x' := min_choice _ _
    have m2 : max x x' = x ∨ max x x' = x' := max_choice _ _
    exact N11_4CutPoint.cut_point Fc Fd Fi Fb (min_lt_max.2 hne) (by rw [e _ m1, e _ m2]) hy hy' hC h1 h2
      (by rw [e _ m1]; exact h3) h4
  intro σ hσ
  have hσ' : -σ = 1 ∨ -σ = -1 := by
    rcases hσ with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg 1)
  obtain ⟨rc, rc0, hq, qA, qT, before⟩ := visit σ hσ
  obtain ⟨rc', rc0', hq', -, -, before'⟩ := visit (-σ) hσ'
  refine ⟨rc, rc0, hq, before, ?_⟩
  -- the order on the line between the two sides
  have between : ∀ a b c : ℝ, 0 < a → 0 ≤ b → 0 ≤ c → ∀ τ : ℝ, τ = 1 ∨ τ = -1 →
      (a < c → τ * c ∉ Icc (min (-τ * b) (τ * a)) (max (-τ * b) (τ * a))) := by
    intro a b c ha hb hc τ hτ hac h
    rcases hτ with rfl | rfl
    · rw [one_mul, one_mul, neg_one_mul, max_eq_right (by linarith)] at h
      linarith [h.2]
    · rw [neg_neg, one_mul, neg_one_mul, neg_one_mul, min_eq_right (by linarith)] at h
      linarith [h.1]
  -- no return to the crossing off `q`, on either side
  have noT : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ a a' : ℝ, 0 < a → 0 < a' → f (realPt (τ * a)) = q → f (realPt (-τ * a')) = q →
      ∀ r, a < r → f (realPt (τ * r)) ∈ T → f (realPt (τ * r)) = q := by
    intro τ hτ a a' ha ha' h1 h2 r hr hrT
    by_contra hne
    have h00 : (0 : ℝ) ∈ Ioo (min (τ * a) (-τ * a')) (max (τ * a) (-τ * a')) := by
      rcases hτ with rfl | rfl
      · rw [one_mul, neg_one_mul, min_eq_right (by linarith), max_eq_left (by linarith)]
        exact ⟨by linarith, ha⟩
      · rw [neg_neg, one_mul, neg_one_mul, min_eq_left (by linarith), max_eq_right (by linarith)]
        exact ⟨by linarith, ha'⟩
    have hout : τ * r ∉ Icc (min (τ * a) (-τ * a')) (max (τ * a) (-τ * a')) := by
      rw [min_comm, max_comm]
      exact between a a' r ha ha'.le (ha.trans hr).le τ hτ hr
    have hne' : τ * a ≠ -τ * a' := by
      rcases hτ with rfl | rfl <;> intro h <;> linarith
    have v0 : f (realPt 0) = f (pt 0) := rfl
    refine noarc (τ * a) 0 (τ * r) h1 (Or.inl (h1 ▸ ?_)) (-τ * a') h2 h00 hout hne' (cayInv '' (T \ {q}))
      (hTq.image _ ?_) ?_ ?_ ?_ ?_
    · exact (show f (realPt (τ * a)) ∈ T by
        rw [h1]
        obtain ⟨-, -, -, -, qT', -⟩ := visit τ hτ
        exact qT')
    · exact fun p hp => (continuousAt_cayInv (ne _ (subset_closure (hTh hp.1)))).continuousWithinAt
    · refine ⟨_, ⟨?_, fun h => h0A (?_ : f (pt 0) ∈ A)⟩, (val 0).symm⟩
      · rw [v0]; exact h0T
      · rw [← v0, show f (realPt 0) = q from h]; exact qA
    · exact ⟨_, ⟨hrT, hne⟩, (val _).symm⟩
    · rintro ⟨p, hp, e⟩
      have hpq := injOn_cayInv (subset_closure (hTh hp.1)) (subset_closure (hTh qT)) e
      exact hp.2 hpq
    · rw [disjoint_left]
      rintro _ ⟨p, hp, rfl⟩
      exact off p (subset_closure (hTh hp.1)) (Or.inl hp.1)
  have inA : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ a a' : ℝ, 0 < a → 0 < a' → f (realPt (τ * a)) = q → f (realPt (-τ * a')) = q →
      ∀ r, a ≤ r → f (realPt (τ * r)) ∈ A := by
    intro τ hτ a a' ha ha' h1 h2 r hr
    rcases hr.lt_or_eq with hr | rfl
    swap
    · rw [h1]; exact qA
    rcases hbd (τ * r) with h | h
    · rw [noT τ hτ a a' ha ha' h1 h2 r hr h]; exact qA
    · exact h
  have other : f (realPt (-(-σ) * rc)) = q := by rw [neg_neg]; exact hq
  -- no second visit of `q`
  have notq : ∀ r, rc < r → f (realPt (σ * r)) ≠ q := by
    intro r hr hrq
    have side : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ a a' d : ℝ, 0 < a → 0 < a' → 0 < d → f (realPt (τ * a)) = q →
        f (realPt (-τ * a')) = q → ∃ u₁ ∈ Ico (0:ℝ) 1, ∀ u ∈ Ico u₁ 1, ∃ t ∈ Ioo a (a + d), f (realPt (τ * t)) = γ u := by
      intro τ hτ a a' d ha ha' hd h1 h2
      have hcont : Continuous fun t : ℝ => f (realPt (τ * t)) := hpc.comp (continuous_const.mul continuous_id)
      have hUo : ∀ᶠ t in 𝓝 a, f (realPt (τ * t)) ∈ U :=
        hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds (by rw [h1]; exact hqU))
      obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hUo
      set d' := min d (e / 2) with hd'
      have d0 : 0 < d' := lt_min hd (half_pos he)
      obtain ⟨t₁, ht1, hne1⟩ : ∃ t ∈ Ioo a (a + d'), f (realPt (τ * t)) ≠ q := by
        obtain ⟨s, hs, hs'⟩ := fibre_no_interval hf hVh q (x₀ := τ * (a + d' / 2)) (half_pos d0)
        rcases hτ with rfl | rfl
        · rw [one_mul] at hs
          refine ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
          rwa [one_mul]
        · rw [neg_one_mul] at hs
          refine ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
          rwa [neg_one_mul, neg_neg]
      set K : Set Sph := (fun t => f (realPt (τ * t))) '' Icc a t₁ with hK
      have Kc : IsPreconnected K := isPreconnected_Icc.image _ hcont.continuousOn
      have Ksub : K ⊆ γ '' Icc 0 1 := by
        rintro _ ⟨t, ht, rfl⟩
        refine hUA ⟨hball ?_, inA τ hτ a a' ha ha' h1 h2 t ht.1⟩
        rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
        have := min_le_right d (e / 2)
        linarith [ht.2, ht1.2]
      have K1 : γ 1 ∈ K := ⟨a, left_mem_Icc.2 ht1.1.le, by rw [hγ1]; exact h1⟩
      obtain ⟨u₁, hu₁, eu⟩ := Ksub (mem_image_of_mem _ (right_mem_Icc.2 ht1.1.le))
      have u1 : u₁ ≠ 1 := fun h => hne1 (by rw [← hγ1, ← h]; exact eu.symm)
      refine ⟨u₁, ⟨hu₁.1, lt_of_le_of_ne hu₁.2 u1⟩, fun u hu => ?_⟩
      have mem : γ u ∈ K := arc_tail hγ hγi Kc Ksub K1 hu₁
        (by rw [eu]; exact mem_image_of_mem _ (right_mem_Icc.2 ht1.1.le)) u ⟨hu.1, hu.2.le⟩
      obtain ⟨t, ht, et⟩ := mem
      have ne1 : γ u ≠ q := fun h => by
        have := hγi ⟨hu₁.1.trans hu.1, hu.2.le⟩ (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩) (h.trans hγ1.symm)
        exact hu.2.ne this
      have ta : t ≠ a := fun h => ne1 (by rw [← et, h]; exact h1)
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 ta.symm, ?_⟩, et⟩
      have := min_le_left d (e / 2)
      linarith [ht.2, ht1.2]
    obtain ⟨u₁, hu₁, h₁⟩ := side σ hσ rc rc' (r - rc) rc0 rc0' (sub_pos.2 hr) hq hq'
    obtain ⟨u₂, hu₂, h₂⟩ := side (-σ) hσ' rc' rc 1 rc0' rc0 one_pos hq' other
    set u := (max u₁ u₂ + 1) / 2 with hu
    have m1 : max u₁ u₂ < 1 := max_lt hu₁.2 hu₂.2
    have mu : max u₁ u₂ ≤ u := by rw [hu]; linarith
    have u1 : u < 1 := by rw [hu]; linarith
    obtain ⟨t, ht, et⟩ := h₁ u ⟨(le_max_left _ _).trans mu, u1⟩
    obtain ⟨t', ht', et'⟩ := h₂ u ⟨(le_max_right _ _).trans mu, u1⟩
    have gq : γ u ≠ q := fun h => by
      have := hγi ⟨(hu₁.1.trans (le_max_left _ _)).trans mu, u1.le⟩ (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
        (h.trans hγ1.symm)
      exact u1.ne this
    have tr : t < r := by linarith [ht.2]
    have t0 : 0 < t := rc0.trans ht.1
    have t0' : 0 < t' := rc0'.trans ht'.1
    have r0 : 0 < r := rc0.trans hr
    have hy : σ * t ∈ Ioo (min (σ * rc) (σ * r)) (max (σ * rc) (σ * r)) := by
      rcases hσ with rfl | rfl
      · simp only [one_mul]
        rw [min_eq_left hr.le, max_eq_right hr.le]
        exact ⟨ht.1, tr⟩
      · simp only [neg_one_mul]
        rw [min_eq_right (neg_le_neg hr.le), max_eq_left (neg_le_neg hr.le)]
        exact ⟨neg_lt_neg tr, neg_lt_neg ht.1⟩
    have hy' : -σ * t' ∉ Icc (min (σ * rc) (σ * r)) (max (σ * rc) (σ * r)) := by
      intro h
      rcases hσ with rfl | rfl
      · rw [neg_one_mul] at h
        simp only [one_mul] at h
        rw [min_eq_left hr.le] at h
        linarith [h.1]
      · rw [neg_neg, one_mul] at h
        simp only [neg_one_mul] at h
        rw [max_eq_left (neg_le_neg hr.le)] at h
        linarith [h.2]
    have hne' : σ * rc ≠ σ * r := by
      rcases hσ with rfl | rfl <;> intro h <;> linarith
    have gG : γ u ∈ T ∪ A := et ▸ hbd _
    have gcl : γ u ∈ closure half := et ▸ cl _
    have qcl : q ∈ closure half := subset_closure (hTh qT)
    refine noarc (σ * rc) (σ * t) (-σ * t') hq (Or.inl qT) (σ * r) hrq hy hy' hne' {cayInv (γ u)}
      isPreconnected_singleton ?_ ?_ ?_ ?_
    · rw [val, et]; rfl
    · rw [val, et']; rfl
    · intro h
      exact gq (injOn_cayInv qcl gcl h).symm
    · rw [disjoint_singleton_left]
      exact off _ gcl gG
  intro r hr
  refine ⟨inA σ hσ rc rc' rc0 rc0' hq hq' r hr.le, fun h => ?_⟩
  exact notq r hr (noT σ hσ rc rc' rc0 rc0' hq hq' r hr h)

end IGBlueprint.Lib.N11_4
