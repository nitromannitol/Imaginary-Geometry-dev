import IGBlueprint.Lib.N46_1CarriedDefs
import IGBlueprint.Lib.N46_1BandOrder
import IGBlueprint.Lib.N46_1ArmSimple
import IGBlueprint.Lib.N46_1Visit
import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N34_3_SepTools
import IGBlueprint.Lib.N59_2SimpleJoin
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N10_7FinVis
import IGBlueprint.Lib.N6_3Iso

/-! # Node 46.1: the image of a chart curve is the arm up to its first contact with the wall

`side_exit_of`: if the arm, until it leaves any window of the plane image of the lens, lies on the image of the
chart curve, then the image of the chart curve is the arm up to its first exit from the gap, which is on the wall
of that side. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint
open IGBlueprint.Lib.N43_1Fin (Pair Basis)

/-- A point whose compressed image is a limit of the compressed points of `G` is in the closure of `G`. -/
private theorem mem_closure_of_packed_mem {G : Set ℂ} {q : ℂ} (h : packed q ∈ closure (packed '' G)) :
    q ∈ closure G := by
  have e : packed '' G = pt '' (N34_3.packedC '' G) := by
    rw [image_image]
    exact image_congr fun z _ => N34_3.packed_eq z
  rw [e, N34_3.packed_eq] at h
  have h1 : N34_3.packedC q ∈ closure (N34_3.packedC '' G) := by
    have h2 := OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image (N34_3.packedC '' G)
    rw [h2]
    exact h
  have h3 := (N34_3.continuousAt_unpackC q).continuousWithinAt.mem_closure_image h1
  rw [image_image, N34_3.unpackC_packedC] at h3
  simpa only [N34_3.unpackC_packedC, image_id'] using h3

/-- The exponential of a boundary point of an open set on which it is injective is not taken on the set. -/
private theorem exp_boundary_ne {G : Set ℂ} (hG : IsOpen G) (hinj : InjOn Complex.exp G) {q g : ℂ}
    (hq : q ∈ closure G) (hqG : q ∉ G) (hg : g ∈ G) : Complex.exp q ≠ Complex.exp g := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  set c : ℂ := (n : ℂ) * (2 * π * Complex.I) with hc
  have ho : IsOpen {z : ℂ | z - c ∈ G} := hG.preimage (continuous_id.sub continuous_const)
  have hqo : q ∈ {z : ℂ | z - c ∈ G} := by
    show q - c ∈ G
    rw [hn, add_sub_cancel_right]
    exact hg
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hq _ ho hqo
  have he : Complex.exp z = Complex.exp (z - c) :=
    Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by rw [← hc, sub_add_cancel]⟩
  have h0 : c = 0 := sub_eq_self.1 (hinj hz2 hz1 he).symm
  rw [h0, add_zero] at hn
  exact hqG (hn ▸ hg)

private theorem tendsto_squeeze_atTop' : Tendsto squeeze atTop (𝓝 1) := by
  have h : Tendsto Real.arctan atTop (𝓝 (π / 2)) := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have h2 := (h.const_mul 2).div_const π
  have e : 2 * (π / 2) / π = 1 := by
    rw [mul_div_cancel₀ π two_ne_zero, div_self Real.pi_ne_zero]
  rw [e] at h2
  exact h2

/-- One arm: if it lies on the image of the curve `L` until it leaves any window of the plane image, then the image
of `L` is the arm up to its first exit from the gap of the lens, and that exit is on the wall `w`. -/
private theorem exit_of_lens (l : Lens) (hl : l.valid) (hone : l.exit = pt 1)
    (hinj : InjOn Complex.exp (points l.dom))
    (W : ℕ → Window × Window) (hW : Basis univ W) (a : ℝ → ℂ) (hac : Continuous a)
    (hinja : ArmEscapes a → InjOn a (Ici 0))
    (hnolim : ∀ z : ℂ, z ≠ 0 → ¬Tendsto (fun t => Complex.exp (a t)) atTop (𝓝 z))
    (h0 : a 0 ∈ points l.dom)
    (L : Curve) (hstart : (l.chart ∘ exchange) L.start = packed (a 0))
    (hsimple : L.Simple) (hsub : L.trace ⊆ closure half)
    (honly : ∀ y ∈ L.trace, y ∉ half → y = L.finish)
    (f : ℝ) (hf : f ≠ 0) (hfin : L.finish = realPt f)
    (w : Passage) (hwd : Disjoint (range w.pos) (points l.dom))
    (hwall : (l.chart ∘ exchange) L.finish ∈ packed '' range w.pos)
    (hexit : ∀ m, Pair (l.project '' H) (W m) → Complex.exp (a 0) ∈ points (W m).1 →
      ∃ T : ℝ, 0 < T ∧ (∀ t ∈ Ico 0 T, Complex.exp (a t) ∈ points (W m).1) ∧
        Complex.exp (a T) ∈ frontier (points (W m).1) ∧
        (fun t => pt (Complex.exp (a t))) '' Icc 0 T ⊆ atInfinity (fun v => l.project (-v⁻¹)) '' L.trace) :
    ∃ T : ℝ, 0 < T ∧ (l.chart ∘ exchange) '' L.trace = packed '' (a '' Icc 0 T) ∧
      (l.chart ∘ exchange) L.finish = packed (a T) ∧ (∀ t ∈ Ico 0 T, a t ∈ points l.dom) ∧
      a T ∈ range w.pos := by
  obtain ⟨hFc, hFi, hroom, -⟩ := push_disk l hl
  set F : SphereMap := l.chart ∘ exchange with hF
  set G : Set ℂ := points l.dom with hG
  have hGo : IsOpen G := l.dom.isOpen
  have hroom' : F '' half = packed '' G := hroom
  have hneg : ∀ v : ℂ, v ∈ H → -v⁻¹ ∈ H := by
    intro v hv
    have hv' : 0 < v.im := hv
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv'
    show 0 < (-v⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hv' (Complex.normSq_pos.2 hv0)
  have hne : ∀ v : ℂ, v ∈ H → v ≠ 0 := by
    intro v hv h
    have hv' : 0 < v.im := hv
    rw [h] at hv'
    simp at hv'
  have hFv : ∀ v : ℂ, v ≠ 0 → F (pt v) = l.chart (pt (-v⁻¹)) := by
    intro v hv
    rw [hF, Function.comp_apply, N6_3.exchange_pt hv]
  have hlens : ∀ v : ℂ, v ≠ 0 → l.project (-v⁻¹) = Complex.exp (unpack (F (pt v))) := by
    intro v hv
    rw [hFv v hv]
    rfl
  have hhalf : ∀ v : ℂ, v ∈ H → ∃ g ∈ G, F (pt v) = packed g ∧ l.project (-v⁻¹) = Complex.exp g := by
    intro v hv
    obtain ⟨g, hg, he⟩ : F (pt v) ∈ packed '' G := hroom' ▸ mem_image_of_mem F (mem_image_of_mem pt hv)
    refine ⟨g, hg, he.symm, ?_⟩
    rw [hlens v (hne v hv), ← he, N34_3.unpack_packed]
  have hN : l.project '' H = Complex.exp '' G := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨g, hg, -, he⟩ := hhalf (-y⁻¹) (hneg y hy)
      rw [inv_neg, inv_inv, neg_neg] at he
      exact ⟨g, hg, he.symm⟩
    · rintro _ ⟨g, hg, rfl⟩
      obtain ⟨x, ⟨v, hv, rfl⟩, he⟩ : packed g ∈ F '' half := hroom' ▸ mem_image_of_mem packed hg
      refine ⟨-v⁻¹, hneg v hv, ?_⟩
      rw [hlens v (hne v hv), he, N34_3.unpack_packed]
  have hfinmem : L.finish ∈ L.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  -- the end of `L` lies over a wall point, which is not taken on the gap
  obtain ⟨q, hqw, hq⟩ := hwall
  have hqc : q ∈ closure G := by
    refine mem_closure_of_packed_mem ?_
    rw [hq, ← hroom']
    exact hFc.image_closure (mem_image_of_mem F (hsub hfinmem))
  have hqG : q ∉ G := fun h => hwd.le_bot ⟨hqw, h⟩
  -- while the arm is in the gap a window holds it and it leaves that window
  have hwin : ∀ t : ℝ, 0 ≤ t → (∀ s ∈ Icc (0 : ℝ) t, a s ∈ G) → ∃ m,
      (∀ s ∈ Icc (0 : ℝ) t, Complex.exp (a s) ∈ points (W m).1) ∧ ∃ T : ℝ, t < T ∧
        Complex.exp (a T) ∉ points (W m).1 ∧
        (fun s => pt (Complex.exp (a s))) '' Icc 0 T ⊆ atInfinity (fun v => l.project (-v⁻¹)) '' L.trace := by
    intro t ht hin
    have hKD : Complex.exp '' (a '' Icc 0 t) ⊆ Complex.exp '' G :=
      image_mono (image_subset_iff.2 hin)
    obtain ⟨m, hm1, hm2⟩ := hW.ex (Complex.exp '' (a '' Icc 0 t)) (Complex.exp '' G)
      ((isCompact_Icc.image hac).image Complex.continuous_exp)
      (((isConnected_Icc ht).image a hac.continuousOn).image _ Complex.continuous_exp.continuousOn)
      (Complex.isOpenMap_exp _ hGo) hKD (subset_univ _)
    have hP : Pair (l.project '' H) (W m) := (hW.pair m).mono (hN ▸ hm2)
    have hmemK : ∀ s ∈ Icc (0 : ℝ) t, Complex.exp (a s) ∈ points (W m).1 := fun s hs =>
      hm1 (mem_image_of_mem _ (mem_image_of_mem a hs))
    obtain ⟨T, hTpos, -, hfr, himg⟩ := hexit m hP (hmemK 0 ⟨le_rfl, ht⟩)
    rw [(show IsOpen (points (W m).1) from (W m).1.isOpen).frontier_eq] at hfr
    refine ⟨m, hmemK, T, ?_, hfr.2, himg⟩
    by_contra h
    exact hfr.2 (hmemK T ⟨hTpos.le, not_lt.1 h⟩)
  -- while the arm is in the gap it lies on the image of `L`
  have hkey : ∀ t : ℝ, 0 ≤ t → (∀ s ∈ Icc (0 : ℝ) t, a s ∈ G) → packed (a t) ∈ F '' L.trace := by
    intro t ht hin
    obtain ⟨m, -, T, htT, -, himg⟩ := hwin t ht hin
    obtain ⟨y, hy, he⟩ := himg (mem_image_of_mem _ (show t ∈ Icc 0 T from ⟨ht, htT.le⟩))
    have hexp : Complex.exp (a t) ∈ Complex.exp '' G := mem_image_of_mem _ (hin t ⟨ht, le_rfl⟩)
    by_cases hyh : y ∈ half
    · obtain ⟨v, hv, rfl⟩ := hyh
      obtain ⟨g, hg, hFg, hpr⟩ := hhalf v hv
      have h1 : Complex.exp g = Complex.exp (a t) := by
        rw [← hpr]
        exact OnePoint.coe_injective he
      rw [← hinj hg (hin t ⟨ht, le_rfl⟩) h1, ← hFg]
      exact mem_image_of_mem F hy
    · rw [honly y hy hyh, hfin] at he
      have h1 : Complex.exp q = Complex.exp (a t) := by
        have h2 : l.project (-(f : ℂ)⁻¹) = Complex.exp (a t) := OnePoint.coe_injective he
        rw [hlens _ (Complex.ofReal_ne_zero.2 hf)] at h2
        have h3 : F (pt (f : ℂ)) = packed q := by
          rw [hq, hfin]
          rfl
        rwa [h3, N34_3.unpack_packed] at h2
      exact (exp_boundary_ne hGo hinj hqc hqG (hin t ⟨ht, le_rfl⟩) h1).elim
  -- the image of `L` is compact and does not reach the right end
  have hC : IsCompact (F '' L.trace) :=
    (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run L)).image_of_continuousOn (hFc.mono hsub)
  -- the first exit
  set B : Set ℝ := Ici 0 ∩ a ⁻¹' Gᶜ with hB
  have hBne : B.Nonempty := by
    by_contra hemp
    have hall : ∀ t : ℝ, 0 ≤ t → a t ∈ G := by
      intro t ht
      by_contra h
      exact hemp ⟨t, ht, h⟩
    have hesc : ArmEscapes a := by
      intro s t hs hst
      obtain ⟨m, hm, T, htT, hout, -⟩ := hwin t (hs.trans hst.le) fun r hr => hall r hr.1
      refine ⟨T, htT.le, ?_⟩
      rintro ⟨r, hr, he⟩
      exact hout (he ▸ hm r ⟨hs.trans hr.1, hr.2⟩)
    have hai := hinja hesc
    -- the arm moves along the image of `L` one way, so it has a limit there
    set g : Icc (0 : ℝ) 1 → Sph := fun s => F (L.run s) with hg
    have hgc : Continuous g := by
      have h1 : ContinuousOn (fun s => F (L.run s)) (Icc (0 : ℝ) 1) :=
        hFc.comp (N1_2.continuousOn_run L) fun s hs => hsub (mem_image_of_mem _ hs)
      exact h1.restrict
    have hgi : Function.Injective g := fun s t h => Subtype.ext
      (hsimple s.2 t.2 (hFi (hsub (mem_image_of_mem _ s.2)) (hsub (mem_image_of_mem _ t.2)) h))
    have hge := (hgc.isClosedEmbedding hgi).isEmbedding
    have hex : ∀ x : ℝ, ∃ s : Icc (0 : ℝ) 1, g s = packed (a (Real.exp x)) := by
      intro x
      obtain ⟨y, ⟨r, hr, rfl⟩, he⟩ := hkey (Real.exp x) (Real.exp_pos x).le fun s hs => hall s hs.1
      exact ⟨⟨r, hr⟩, he⟩
    choose σ hσ using hex
    have hσc : Continuous σ := by
      rw [hge.continuous_iff, show g ∘ σ = fun x => packed (a (Real.exp x)) from funext hσ]
      exact N34_3.continuous_packed.comp (hac.comp Real.continuous_exp)
    have hσi : Function.Injective σ := by
      intro x y h
      have h1 : packed (a (Real.exp x)) = packed (a (Real.exp y)) := by rw [← hσ, ← hσ, h]
      exact Real.exp_injective (hai (Real.exp_pos x).le (Real.exp_pos y).le (N34_3.packed_injective h1))
    have hτ : StrictMono (fun x => (σ x : ℝ)) ∨ StrictAnti (fun x => (σ x : ℝ)) :=
      (continuous_subtype_val.comp hσc).strictMono_of_inj (Subtype.val_injective.comp hσi)
    obtain ⟨s1, hs1⟩ : ∃ s1 : ℝ, Tendsto (fun x => (σ x : ℝ)) atTop (𝓝 s1) := by
      rcases hτ with h | h
      · exact ⟨_, tendsto_atTop_ciSup h.monotone ⟨1, by rintro _ ⟨x, rfl⟩; exact (σ x).2.2⟩⟩
      · exact ⟨_, tendsto_atTop_ciInf h.antitone ⟨0, by rintro _ ⟨x, rfl⟩; exact (σ x).2.1⟩⟩
    have hs1m : s1 ∈ Icc (0 : ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto hs1 (Eventually.of_forall fun x => (σ x).2)
    have hlim : Tendsto (fun t => packed (a t)) atTop (𝓝 (g ⟨s1, hs1m⟩)) := by
      have h1 : Tendsto σ atTop (𝓝 ⟨s1, hs1m⟩) := tendsto_subtype_rng.2 hs1
      have h2 : Tendsto (fun x => packed (a (Real.exp x))) atTop (𝓝 (g ⟨s1, hs1m⟩)) :=
        ((hgc.tendsto _).comp h1).congr hσ
      refine (h2.comp Real.tendsto_log_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp only [Function.comp_apply, Real.exp_log ht]
    have hfinite : ∀ w : ℂ, packed w = g ⟨s1, hs1m⟩ → Tendsto a atTop (𝓝 w) := by
      intro w hw
      rw [← hw, N34_3.packed_eq] at hlim
      have h1 : Tendsto (fun t => N34_3.packedC (a t)) atTop (𝓝 (N34_3.packedC w)) := by
        refine OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 (hlim.congr fun t => ?_)
        exact N34_3.packed_eq (a t)
      have h2 := (N34_3.continuousAt_unpackC w).tendsto.comp h1
      rw [N34_3.unpackC_packedC] at h2
      exact h2.congr fun t => N34_3.unpackC_packedC (a t)
    have hmem : L.run s1 ∈ L.trace := mem_image_of_mem _ hs1m
    by_cases hyh : L.run s1 ∈ half
    · -- an inner point of the gap: the arm would stay in one window
      obtain ⟨g0, hg0, hFg⟩ : F (L.run s1) ∈ packed '' G := hroom' ▸ mem_image_of_mem F hyh
      have hto := hfinite g0 hFg
      have hcomp : IsCompact (insert g0 (range fun t : ℝ => a (t ^ 2))) := by
        refine Tendsto.isCompact_insert_range_of_cocompact ?_ (hac.comp (continuous_pow 2))
        refine hto.comp ?_
        rw [cocompact_eq_atBot_atTop, tendsto_sup]
        exact ⟨(((tendsto_pow_atTop two_ne_zero).comp (tendsto_neg_atBot_atTop (G := ℝ))).congr fun t => neg_sq t :
          Tendsto (fun t : ℝ => t ^ 2) atBot atTop),
          tendsto_pow_atTop two_ne_zero⟩
      have hrange : (range fun t : ℝ => a (t ^ 2)) = a '' Ici 0 := by
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨t, rfl⟩
          exact mem_image_of_mem a (sq_nonneg t)
        · rintro _ ⟨t, ht, rfl⟩
          exact ⟨Real.sqrt t, by simp only [Real.sq_sqrt (mem_Ici.1 ht)]⟩
      rw [hrange] at hcomp
      have hKG : insert g0 (a '' Ici 0) ⊆ G := insert_subset hg0 (image_subset_iff.2 hall)
      have hKc : IsConnected (insert g0 (a '' Ici 0)) := by
        have h1 : IsConnected (a '' Ici 0) := (isConnected_Ici).image a hac.continuousOn
        refine h1.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
        exact mem_closure_of_tendsto hto ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => mem_image_of_mem a ht)
      obtain ⟨m, hm1, hm2⟩ := hW.ex (Complex.exp '' insert g0 (a '' Ici 0)) (Complex.exp '' G)
        (hcomp.image Complex.continuous_exp) (hKc.image _ Complex.continuous_exp.continuousOn)
        (Complex.isOpenMap_exp _ hGo) (image_mono hKG) (subset_univ _)
      have hin : ∀ t : ℝ, 0 ≤ t → Complex.exp (a t) ∈ points (W m).1 := fun t ht =>
        hm1 (mem_image_of_mem _ (mem_insert_of_mem _ (mem_image_of_mem a ht)))
      obtain ⟨T, hTpos, -, hfr, -⟩ := hexit m ((hW.pair m).mono (hN ▸ hm2)) (hin 0 le_rfl)
      rw [(show IsOpen (points (W m).1) from (W m).1.isOpen).frontier_eq] at hfr
      exact hfr.2 (hin T hTpos.le)
    · -- the end of `L`: the arm would have a finite limit
      have hfe : L.run s1 = L.finish := honly _ hmem hyh
      have hto := hfinite q (by rw [hq, hg, ← hfe])
      exact hnolim _ (Complex.exp_ne_zero q) ((Complex.continuous_exp.tendsto q).comp hto)
  have hBc : IsClosed B := isClosed_Ici.inter (hGo.isClosed_compl.preimage hac)
  have hBb : BddBelow B := ⟨0, fun t ht => ht.1⟩
  set T := sInf B with hT
  have hTB : T ∈ B := hBc.csInf_mem hBne hBb
  have hT0 : 0 < T := by
    refine lt_of_le_of_ne hTB.1 fun h => hTB.2 ?_
    show a T ∈ G
    rw [← h]
    exact h0
  have hlt : ∀ t ∈ Ico (0 : ℝ) T, a t ∈ G := by
    intro t ht
    by_contra h
    exact not_le.2 ht.2 (csInf_le hBb ⟨ht.1, h⟩)
  have hkey' : ∀ t ∈ Ico (0 : ℝ) T, packed (a t) ∈ F '' L.trace := fun t ht =>
    hkey t ht.1 fun s hs => hlt s ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hTC : packed (a T) ∈ F '' L.trace := by
    have h1 : T ∈ closure (Ico (0 : ℝ) T) := by
      rw [closure_Ico hT0.ne]
      exact ⟨hT0.le, le_rfl⟩
    have h2 := map_mem_closure (N34_3.continuous_packed.comp hac) h1 (t := F '' L.trace) hkey'
    rwa [hC.isClosed.closure_eq] at h2
  have hend : F L.finish = packed (a T) := by
    obtain ⟨y, hy, he⟩ := hTC
    by_cases hyh : y ∈ half
    · obtain ⟨g, hg, h⟩ : F y ∈ packed '' G := hroom' ▸ mem_image_of_mem F hyh
      exact (hTB.2 (N34_3.packed_injective (h.trans he) ▸ hg)).elim
    · rw [← honly y hy hyh]
      exact he
  have haw : a T ∈ range w.pos := by
    have : q = a T := N34_3.packed_injective (hq.trans hend)
    exact this ▸ hqw
  -- the image of `L` is the arm up to the exit
  have hP : packed '' (a '' Icc 0 T) ⊆ F '' L.trace := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rcases ht.2.lt_or_eq with h | h
    · exact hkey' t ⟨ht.1, h⟩
    · rw [h]
      exact hTC
  refine ⟨T, hT0, Subset.antisymm ?_ hP, hend, hlt, haw⟩
  have hrun : ∀ s ∈ unitInterval, L.run s ∈ closure half := fun s hs => hsub ⟨s, hs, rfl⟩
  set e : unitInterval → Sph := fun s => F (L.run s) with he
  have hec : Continuous e :=
    hFc.comp_continuous (N1_2.continuousOn_run L).domRestrict fun s => hrun s s.2
  have hei : Function.Injective e := fun s t h =>
    Subtype.ext (hsimple s.2 t.2 (hFi (hrun s s.2) (hrun t t.2) h))
  have hPr : packed '' (a '' Icc 0 T) ⊆ range e := by
    refine hP.trans ?_
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨⟨s, hs⟩, rfl⟩
  have hpre : IsPreconnected (e ⁻¹' (packed '' (a '' Icc 0 T))) := by
    refine (hec.isClosedEmbedding hei).isInducing.isPreconnected_image.1 ?_
    rw [image_preimage_eq_of_subset hPr]
    exact ((isPreconnected_Icc.image a hac.continuousOn).image _ N34_3.continuous_packed.continuousOn)
  have h00 : (0 : unitInterval) ∈ e ⁻¹' (packed '' (a '' Icc 0 T)) :=
    ⟨a 0, ⟨0, ⟨le_rfl, hT0.le⟩, rfl⟩, hstart.symm⟩
  have h11 : (1 : unitInterval) ∈ e ⁻¹' (packed '' (a '' Icc 0 T)) :=
    ⟨a T, ⟨T, ⟨hT0.le, le_rfl⟩, rfl⟩, hend.symm⟩
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  exact hpre.Icc_subset h00 h11 (show (⟨s, hs⟩ : unitInterval) ∈ Icc 0 1 from ⟨hs.1, hs.2⟩)

/-- Off the half plane the two curves of a chart picture have only their own ends. -/
private theorem picture_ends {z : ℂ} {c L R : Curve} (hz : z ∈ H) (h : ChartPicture z c L R) :
    (∀ y ∈ L.trace, y ∉ half → y = L.finish) ∧ (∀ y ∈ R.trace, y ∉ half → y = R.finish) ∧
      L.trace ⊆ closure half ∧ R.trace ⊆ closure half := by
  obtain ⟨A, hLs, hRs, hLf, hRf, hLsim, hRsim, hLR, hcross, -, hA, hfr, -, -⟩ := h
  have hzhalf : (pt z : Sph) ∈ half := mem_image_of_mem pt hz
  have hreal : ∀ (s : Side) (y : Sph), y ∈ s.physicalRay → y ∉ half := by
    rintro s _ ⟨x, -, rfl⟩ ⟨v, hv, h⟩
    have hv' : 0 < v.im := hv
    rw [show v = (x : ℂ) from OnePoint.coe_injective h] at hv'
    simp at hv'
  have hjoin : L.rev.finish = R.start := by rw [N31_6.finish_rev, hLs, hRs]
  obtain ⟨-, hs, hf, htr⟩ := N59_2.simple_join_trace (N14_1.simple_rev hLsim) hRsim hjoin (by
    rw [N10_7Fin.rev_trace, N31_6.finish_rev, hLs]
    exact hLR)
  have hcorner : ∀ y ∈ L.trace ∪ R.trace, y ∉ half → y = L.finish ∨ y = R.finish := by
    intro y hy hyh
    rw [← N10_7Fin.rev_trace L, ← htr] at hy
    obtain ⟨s, hsI, rfl⟩ := hy
    rcases hsI.1.lt_or_eq with h0 | h0
    · rcases hsI.2.lt_or_eq with h1 | h1
      · exact (hyh (hcross.2.1 ⟨s, ⟨h0, h1⟩, rfl⟩)).elim
      · right
        rw [h1]
        exact hf
    · left
      rw [← h0]
      exact hs.trans (N31_6.start_rev L)
  refine ⟨fun y hy hyh => ?_, fun y hy hyh => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · refine (hcorner y (Or.inl hy) hyh).resolve_right fun h => ?_
    have h1 : y ∈ L.trace ∩ R.trace := ⟨hy, h ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
    rw [hLR] at h1
    exact hyh ((show y = pt z from h1) ▸ hzhalf)
  · refine (hcorner y (Or.inr hy) hyh).resolve_left fun h => ?_
    have h1 : y ∈ L.trace ∩ R.trace := ⟨h ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, hy⟩
    rw [hLR] at h1
    exact hyh ((show y = pt z from h1) ▸ hzhalf)
  · refine closure_mono hA (frontier_subset_closure ?_)
    rw [hfr]
    exact Or.inl (Or.inr hy)
  · refine closure_mono hA (frontier_subset_closure ?_)
    rw [hfr]
    exact Or.inr hy

/-- The piece `side_exit` of `tasks/46.1/CarriedRoot.lean`, in its words. -/
theorem side_exit_of (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (W : ℕ → Window × Window) (hW : Basis univ W)
    (hshape : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep))
    (h29 : type_of% @IGBlueprint.n29_12) :
    ∀ᵐ x ∂wpField p.r, stripInside p u x.rep → ∀ z ∈ H,
      ((stripLens p x.rep).chart ∘ exchange) (pt z) = packed u →
      ∀ L R : Curve, ChartPicture z (chartChord K p x.rep) L R → ∀ s : Side,
        let a := s.select (regularArms p x.rep u).1 (regularArms p x.rep u).2
        (∀ m, Pair ((stripLens p x.rep).project '' H) (W m) → Complex.exp u ∈ points (W m).1 →
          ∃ T : ℝ, 0 < T ∧ (∀ t ∈ Ico 0 T, a.pos t ∈ points (W m).1) ∧ a.pos T ∈ frontier (points (W m).1) ∧
            (fun t => pt (a.pos t)) '' Icc 0 T ⊆
              atInfinity (lensMap (stripLens p x.rep)) '' (s.select L R).trace) →
        ∃ T : ℝ, ChartSide ((stripLens p x.rep).chart ∘ exchange) p (sectorWalls p x.rep) a
          (s.select (wallLines p (sectorWalls p x.rep)).1 (wallLines p (sectorWalls p x.rep)).2)
          (s.select L R) T := by
  have hq4 : p.q < 4 := by
    rw [hp.2.1]
    unfold dual
    rw [div_lt_iff₀ (by linarith)]
    linarith
  filter_upwards [hshape, ae_arms_simple_escape K p hK hp u, ae_arms_continuation p hp.2.2.1 hq4 u h29]
    with x hs ha hc hin z hz hzu L R hpic s
  intro a hexit
  obtain ⟨hocc, hval, hdom⟩ := lens_of_shape K p hK _ hs
  obtain ⟨hl1, hl2, -, hinj, -, h8, -⟩ := hs
  obtain ⟨⟨hc1, h01, hi1⟩, ⟨hc2, h02, hi2⟩⟩ := ha
  have hn1 : ∀ z : ℂ, z ≠ 0 → ¬Tendsto (fun t => Complex.exp ((regularArms p x.rep u).1.u t)) atTop (𝓝 z) :=
    fun z hz => hc.1.1.2.2.2.2 z ⟨mem_univ z, hz⟩
  have hn2 : ∀ z : ℂ, z ≠ 0 → ¬Tendsto (fun t => Complex.exp ((regularArms p x.rep u).2.u t)) atTop (𝓝 z) :=
    fun z hz => hc.2.1.2.2.2.2 z ⟨mem_univ z, hz⟩
  set d := sectorWalls p x.rep with hd
  set l : Lens := stripLens p x.rep with hl
  have hval' : l.valid := hval
  have hdom' : points l.dom = sectorInterior p d := hdom
  have hP1 : N34_3.ProperLine (wallLines p d).1 := ⟨hl1.2.1, hl1.2.2.1, hl1.2.2.2.1, hl1.2.2.2.2⟩
  have hP2 : N34_3.ProperLine (wallLines p d).2 := ⟨hl2.2.1, hl2.2.2.1, hl2.2.2.2.1, hl2.2.2.2.2⟩
  have hrd : Disjoint (range (wallLines p d).1.pos) (range (wallLines p d).2.pos) :=
    disjoint_iff_inter_eq_empty.2 (h8 hK).1
  have hwalls : l.walls (wallLines p d).1.packedLine (wallLines p d).2.packedLine := hocc.1.2.2
  have hends := N34_3.entry_exit hP1 hP2 hrd hval' hwalls
  have hbank : ∀ {w : Passage}, N34_3.ProperLine w →
      (w.packedLine.between l.entry l.exit).openTrace = packed '' range w.pos := by
    intro w hw
    rw [hends.1, hends.2, ← N34_3.packedLine_start hw, ← N34_3.packedLine_finish hw,
      N34_3.between_ends (N34_3.packedLine_simple hw), N34_3.packedLine_openTrace hw]
  have hbr : bank l.chart .right = packed '' range (wallLines p d).1.pos :=
    hwalls.2.2.1.symm.trans (hbank hP1)
  have hbl : bank l.chart .left = packed '' range (wallLines p d).2.pos :=
    hwalls.2.2.2.symm.trans (hbank hP2)
  have hda : Disjoint (range (wallLines p d).1.pos) (points l.dom) := by
    rw [hdom']
    refine disjoint_left.2 fun y hy hg => ?_
    obtain ⟨b, hb⟩ := (show ∀ᶠ b : ℝ in atTop, _ from hg.1).exists
    exact connectedComponentIn_subset _ _ hb hy
  have hdb : Disjoint (range (wallLines p d).2.pos) (points l.dom) := by
    rw [hdom']
    refine disjoint_left.2 fun y hy hg => ?_
    obtain ⟨b, hb⟩ := (show ∀ᶠ b : ℝ in atBot, _ from hg.2).exists
    exact connectedComponentIn_subset _ _ hb hy
  have hu : u ∈ points l.dom := by
    obtain ⟨-, -, hroom, -⟩ := push_disk l hval'
    have h : packed u ∈ packed '' points l.dom := by
      change packed u ∈ l.room
      rw [← hroom, ← hzu]
      exact mem_image_of_mem _ (mem_image_of_mem pt hz)
    obtain ⟨v, hv, e⟩ := h
    exact N34_3.packed_injective e ▸ hv
  obtain ⟨hLe, hRe, hLc, hRc⟩ := picture_ends hz hpic
  obtain ⟨A, hLs, hRs, hLf, hRf, hLsim, hRsim, -⟩ := hpic
  have hexit_end : ∀ (v : ℝ), v ≠ 0 → (l.chart ∘ exchange) (realPt v) = l.chart (realPt (-v⁻¹)) := by
    intro v hv
    show l.chart (exchange (pt (v : ℂ))) = l.chart (pt ((-v⁻¹ : ℝ) : ℂ))
    rw [N6_3.exchange_pt (Complex.ofReal_ne_zero.2 hv)]
    push_cast
    rfl
  have hinj' : InjOn Complex.exp (points l.dom) := hdom' ▸ hinj
  cases s
  · obtain ⟨f, hf, hfe⟩ := hLf
    have hf0 : f < 0 := by
      have h : 0 < (-1 : ℝ) * f := hf
      linarith
    have hwall : (l.chart ∘ exchange) L.finish ∈ packed '' range (wallLines p d).1.pos := by
      rw [← hfe, hexit_end f hf0.ne, ← hbr]
      refine mem_image_of_mem _ (mem_image_of_mem realPt (show 0 < (1 : ℝ) * -f⁻¹ from ?_))
      rw [one_mul, neg_pos]
      exact inv_lt_zero.2 hf0
    obtain ⟨T, hT, himg, hend, hlt, haw⟩ := exit_of_lens l hval' hends.2 hinj' W hW
      (regularArms p x.rep u).1.u hc1 hi1 hn1 (h01.symm ▸ hu) L (by rw [hLs, h01]; exact hzu) hLsim hLc hLe
      f hf0.ne hfe.symm _ hda hwall (by rw [h01]; exact hexit)
    refine ⟨T, hT, himg, hend, fun t ht => hdom' ▸ hlt t ht, ?_⟩
    show (regularArms p x.rep u).1.u T ∈ (wallLines p d).1.pos '' (wallLines p d).1.I
    rw [hl1.1, image_univ]
    exact haw
  · obtain ⟨f, hf, hfe⟩ := hRf
    have hf0 : 0 < f := by
      have h : 0 < (1 : ℝ) * f := hf
      linarith
    have hwall : (l.chart ∘ exchange) R.finish ∈ packed '' range (wallLines p d).2.pos := by
      rw [← hfe, hexit_end f hf0.ne', ← hbl]
      refine mem_image_of_mem _ (mem_image_of_mem realPt (show 0 < (-1 : ℝ) * -f⁻¹ from ?_))
      rw [neg_one_mul, neg_neg]
      exact inv_pos.2 hf0
    obtain ⟨T, hT, himg, hend, hlt, haw⟩ := exit_of_lens l hval' hends.2 hinj' W hW
      (regularArms p x.rep u).2.u hc2 hi2 hn2 (h02.symm ▸ hu) R (by rw [hRs, h02]; exact hzu) hRsim hRc hRe
      f hf0.ne' hfe.symm _ hdb hwall (by rw [h02]; exact hexit)
    refine ⟨T, hT, himg, hend, fun t ht => hdom' ▸ hlt t ht, ?_⟩
    show (regularArms p x.rep u).2.u T ∈ (wallLines p d).2.pos '' (wallLines p d).2.I
    rw [hl2.1, image_univ]
    exact haw

end IGBlueprint.Lib.N46_1
