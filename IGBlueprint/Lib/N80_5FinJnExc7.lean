import IGBlueprint.Lib.N80_5FinJnExc6

/-! # Node 80.5: `ExitField` from the coupled chain, the level cuts and the exterior uniqueness (7 of 8)

Taken over from the other group, `80.5/RootExitCoupled.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

section

set_option autoImplicit false

section

set_option autoImplicit false

section

set_option autoImplicit false

open IGBlueprint.Lib.N79_2

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

open scoped NNReal ENNReal Real Classical

noncomputable section

set_option autoImplicit false

noncomputable section

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Root80_5

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

open scoped NNReal ENNReal Real Classical

/-- The stubs of the chain are nested. (A step of `chainCoupling_of`.) -/
theorem chain_hpre (p : PairParameters) {M : OuterObservation} {s : ℕ → ℝ} {ν : ℕ → Measure AnnularCut}
    {Q : Measure (ℕ → AnnularCut)}
    (hGν : ∀ n, ∀ᵐ I ∂ν n, ∀ i < n, IsProbabilityMeasure (I.growthLaw p (s i)) ∧
      ∀ᵐ J ∂I.growthLaw p (s i), (J.marked ∧ J.separated ∧ J.outer = M ∧ J.modulus = s i) ∧
        I.stub.StrictPrefix J.stub)
    (hpair' : ∀ i n, i < n → ∀ (Φ : AnnularCut × AnnularCut → ℝ≥0∞), Measurable Φ →
      ∫⁻ x, Φ (x n, x i) ∂Q = ∫⁻ I, ∫⁻ J, Φ (I, J) ∂I.growthLaw p (s i) ∂ν n) :
    ∀ i n, i < n → ∀ᵐ x ∂Q, (x n).stub.StrictPrefix (x i).stub := by
  intro i n hin
  have hT : MeasurableSet {a : AnnularCut × AnnularCut | a.1.stub.StrictPrefix a.2.stub}ᶜ :=
    (((Free.cut_stub.comp measurable_fst).prodMk (Free.cut_stub.comp measurable_snd) :
      Measurable (fun a : AnnularCut × AnnularCut => (a.1.stub, a.2.stub)))
        Free.measurable_strictPrefix).compl
  have h1 := hpair' i n hin _ (measurable_one.indicator hT)
  have h2 : ∫⁻ I, ∫⁻ J, ({a : AnnularCut × AnnularCut | a.1.stub.StrictPrefix a.2.stub}ᶜ).indicator
      (1 : AnnularCut × AnnularCut → ℝ≥0∞) (I, J) ∂I.growthLaw p (s i) ∂ν n = 0 := by
    rw [← lintegral_zero (μ := ν n)]
    refine lintegral_congr_ae ?_
    filter_upwards [hGν n] with I hI
    rw [← lintegral_zero (μ := I.growthLaw p (s i))]
    refine lintegral_congr_ae ?_
    filter_upwards [(hI i hin).2] with J hJ
    exact indicator_of_notMem (fun h : (I, J) ∈ {a : AnnularCut × AnnularCut | a.1.stub.StrictPrefix a.2.stub}ᶜ =>
      h hJ.2) _
  rw [h2, lintegral_eq_zero_iff (by
    exact (measurable_one.indicator hT).comp
      ((measurable_pi_apply n).prodMk (measurable_pi_apply i)))] at h1
  filter_upwards [h1] with x hx
  by_contra hc
  have : (x n, x i) ∈ {a : AnnularCut × AnnularCut | a.1.stub.StrictPrefix a.2.stub}ᶜ := hc
  rw [indicator_of_mem this] at hx
  exact one_ne_zero hx

/-- The support of the chain. (A step of `chainCoupling_of`.) -/
theorem chain_hsupp {M : OuterObservation} (hM : M.good) {s : ℕ → ℝ} {ν : ℕ → Measure AnnularCut} {Q : Measure (ℕ → AnnularCut)}
    (hstop : Tendsto s atTop atTop) (n0 : ℕ)
    (hQae : ∀ (n : ℕ) (P : AnnularCut → Prop), (∀ᵐ I ∂ν n, P I) → ∀ᵐ x ∂Q, P (x n))
    (hGood : ∀ n, ∀ᵐ I ∂ν n, I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s n)
    (hpre : ∀ i n, i < n → ∀ᵐ x ∂Q, (x n).stub.StrictPrefix (x i).stub)
    (hzero : ∀ I : AnnularCut, I.marked → pt 0 ∈ I.fill)
    (hgeom : ∀ (n : ℕ) (I : AnnularCut), n0 ≤ n → I.marked → I.outer = M → I.modulus = s n →
      pt 0 ∈ I.fill ∧ I.fill ⊆ M.region ∧ ∀ z ∈ I.fill, ∃ v : ℂ, v ∈ D ∧
        ‖v‖ ≤ 8*Real.exp (-I.modulus) ∧ M.diskChart (pt v) = z) :
    ∀ᵐ x ∂Q, (∀ n, (x n).marked ∧ (x n).separated ∧ (x n).outer = M ∧ (x n).modulus = s n) ∧
    (⋃ n, (x n).region) = M.region \ {pt 0} ∧ ∀ i n, i < n → (x n).stub.StrictPrefix (x i).stub := by
  have h1 : ∀ᵐ x ∂Q, ∀ n, (x n).marked ∧ (x n).separated ∧ (x n).outer = M ∧ (x n).modulus = s n :=
    ae_all_iff.2 fun n => hQae n _ (hGood n)
  have h2 : ∀ᵐ x ∂Q, ∀ i n, i < n → (x n).stub.StrictPrefix (x i).stub := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => ?_
    by_cases h : i < n
    · exact (hpre i n h).mono fun x hx _ => hx
    · exact ae_of_all _ fun x h' => absurd h' h
  filter_upwards [h1, h2] with x hx hx2
  refine ⟨hx, ?_, hx2⟩
  have hreg : ∀ n, (x n).region = M.region \ (x n).fill := fun n => by
    unfold AnnularCut.region
    rw [(hx n).2.2.1]
  apply Subset.antisymm
  · refine iUnion_subset fun n => ?_
    rw [hreg n]
    intro z hz
    refine ⟨hz.1, fun h => hz.2 ?_⟩
    rw [mem_singleton_iff.1 h]
    exact hzero _ (hx n).1
  · rintro z ⟨hz, hz0⟩
    have hbij : BijOn M.diskChart disc M.region := hM.2.2.2.1.1.2.2.1
    obtain ⟨y, ⟨v, hv, rfl⟩, hfy⟩ := hbij.surjOn hz
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hz0 (mem_singleton_iff.2 (hfy.symm.trans hM.2.2.1))
    have htend : Tendsto (fun n => 8*Real.exp (-s n)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hstop).const_mul 8
    obtain ⟨n, hn, hn'⟩ := ((htend.eventually_lt_const (norm_pos_iff.2 hv0)).and
      (eventually_ge_atTop n0)).exists
    refine mem_iUnion.2 ⟨n, ?_⟩
    rw [hreg n]
    refine ⟨hz, fun hzf => ?_⟩
    obtain ⟨v', hv', hnv', hfv'⟩ := (hgeom n _ hn' (hx n).1 (hx n).2.2.1 (hx n).2.2.2).2.2 z hzf
    have : pt v' = pt v := hbij.injOn ⟨v', hv', rfl⟩ ⟨v, hv, rfl⟩ (hfv'.trans hfy.symm)
    rw [OnePoint.coe_injective this, (hx n).2.2.2] at hnv'
    exact absurd (hnv'.trans_lt hn) (lt_irrefl _)

/-- `xc_given_tower` when only the law of the coarser datum is σ-finite. (A step of `chainCoupling_of`.) -/
theorem xw_given_tower {Ω τ α β : Type} [MeasurableSpace Ω] [MeasurableSpace τ]
    [StandardBorelSpace τ] [Nonempty τ] [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] (P : Measure Ω) {T : Ω → τ} {G : Ω → β}
    (hT : Measurable T) (hG : Measurable G) {e : τ → α} (he : Measurable e)
    (hσ : SigmaFinite (P.map fun ω => e (T ω)))
    (K : Kernel τ β) [IsMarkovKernel K] (hK : Given P T G K) {P' : τ → Prop}
    (hP' : ∀ᵐ t ∂P.map T, P' t) :
    ∃ K' : Kernel α β, Given P (fun ω => e (T ω)) G K' ∧
      ∀ᵐ a ∂P.map (fun ω => e (T ω)), ∃ σ : Measure τ, IsProbabilityMeasure σ ∧
        K' a = σ.bind K ∧ ∀ᵐ t ∂σ, e t = a ∧ P' t := by
  have hE : Measurable (fun ω => e (T ω)) := he.comp hT
  obtain ⟨g, hg0, hgm, hgi⟩ :=
    exists_pos_lintegral_lt_of_sigmaFinite (P.map fun ω => e (T ω)) (ε := 1) one_ne_zero
  set ρ : α → ℝ≥0∞ := fun J => (g J : ℝ≥0∞) with hρ
  have hρm : Measurable ρ := hgm.coe_nnreal_ennreal
  set w : τ → ℝ≥0∞ := fun t => ρ (e t) with hw
  have hwm : Measurable w := hρm.comp he
  set Q := P.withDensity (fun x => w (T x)) with hQ
  have : IsFiniteMeasure Q := by
    refine isFiniteMeasure_withDensity (ne_of_lt ?_)
    have e1 : ∫⁻ x, w (T x) ∂P = ∫⁻ J, ρ J ∂P.map (fun ω => e (T ω)) := (lintegral_map hρm hE).symm
    rw [e1]
    exact hgi.trans ENNReal.one_lt_top
  have hG2 : Given Q T G K := xw_given_withDensity hK hT hG hwm
  have hac : Q.map T ≪ P.map T := by
    rw [hQ, xw_map_withDensity P hT hwm.aemeasurable]
    exact withDensity_absolutelyContinuous _ _
  obtain ⟨K2, hK2, hK2a⟩ := xc_given_tower Q hT hG he K hG2 (hac.ae_le hP')
  have hback : Q.withDensity (fun x => (ρ (e (T x)))⁻¹) = P := by
    have e1 : (fun x => (ρ (e (T x)))⁻¹) = (fun x => w (T x))⁻¹ := rfl
    rw [e1, hQ]
    refine withDensity_inv_same (hwm.comp hT) (ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ENNReal.coe_ne_top)
    exact ENNReal.coe_ne_zero.2 (hg0 _).ne'
  have hG3 : Given (Q.withDensity (fun x => (ρ (e (T x)))⁻¹)) (fun x => e (T x)) G K2 :=
    xw_given_withDensity (F := fun x => e (T x)) (w := fun J => (ρ J)⁻¹) hK2 hE hG hρm.inv
  rw [hback] at hG3
  have hQn : Q.map (fun x => e (T x)) = (P.map fun ω => e (T ω)).withDensity ρ :=
    xw_map_withDensity P hE hρm.aemeasurable
  have hequiv : (P.map fun ω => e (T ω)) ≪ Q.map (fun x => e (T x)) := by
    rw [hQn]
    exact withDensity_absolutelyContinuous' hρm.aemeasurable
      (ae_of_all _ fun J => ENNReal.coe_ne_zero.2 (hg0 J).ne')
  exact ⟨K2, hG3, hequiv.ae_le hK2a⟩

/-- The conditional law of the field given one cut. (A step of `chainCoupling_of`.) -/
theorem chain_hfield (p : PairParameters) {M : OuterObservation} {s : ℕ → ℝ} {ν : ℕ → Measure AnnularCut}
    [Nonempty AnnularCut] [Nonempty (markedHistory M)]
    {R : Measure (markedHistory M)} (hx : ∀ k, Measurable (fun x : markedHistory M => x.1 k))
    (hν : ∀ m, SigmaFinite (ν m)) (hRn : ∀ n, R.map (fun x : markedHistory M => x.1 n) = ν n)
    (hcut : ∀ m, ∀ᵐ I ∂ν m, I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s m)
    (hTf : ∀ n, Conditional R (fun x => fun k => x.1 (n + k)) id
      (fun T Q => HasLawOn Q (fun x => restrictField (T 0).window x.2) ((T 0).gaussian p))) :
    ∀ n, Conditional R (fun x => x.1 n) id
    (fun J P => HasLawOn P (fun x => restrictField J.window x.2) (J.gaussian p)) := by
  intro n
  obtain ⟨K, hK, hKP⟩ := hTf n
  have hTm : Measurable fun (x : markedHistory M) (k : ℕ) => x.1 (n + k) := Measurable.of_eval fun k => hx (n + k)
  obtain ⟨K1, hK1m, hK1⟩ := xw_kernel _ K hK.2.2.1 hK.2.2.2.1
  have hP' : ∀ᵐ t ∂ R.map (fun (x : markedHistory M) (k : ℕ) => x.1 (n + k)),
      HasLawOn (K1 t) (fun x => restrictField (t 0).window x.2) ((t 0).gaussian p) := by
    filter_upwards [hKP, hK1] with t a b
    rw [b]; exact a
  obtain ⟨K2, hK2, hK2a⟩ := xw_given_tower R hTm measurable_id (e := fun t : ℕ → AnnularCut => t 0)
    (measurable_pi_apply 0) (by rw [show R.map (fun x : markedHistory M => x.1 (n + 0)) = ν n from hRn n]; exact hν n)
    K1 (xc_given_congr hK hK1) hP'
  refine ⟨K2, hK2, ?_⟩
  have hcut' : ∀ᵐ J ∂ R.map (fun x : markedHistory M => x.1 n), J.marked ∧ J.outer = M := by
    rw [hRn n]; exact (hcut n).mono fun J h => ⟨h.1, h.2.2.1⟩
  filter_upwards [hK2a, hcut'] with a ha haM
  obtain ⟨σ, hσ, e, hσa⟩ := ha
  have hf : Measurable (fun y : markedHistory M => restrictField a.window y.2) :=
    (IGBlueprint.Lib.N2_3R.measurable_restrictField (xc_cut_window M haM.1 haM.2).2).comp measurable_snd
  refine ⟨hf.aemeasurable, ?_⟩
  rw [e]
  refine xc_bind_map_const σ K1 hf ?_
  filter_upwards [hσa] with t ht
  rw [← ht.1]; exact ht.2.2

/-- The growth given the whole tail. (A step of `chainCoupling_of`.) -/
theorem chain_hgrowtail (p : PairParameters) {M : OuterObservation} {s : ℕ → ℝ} {ν : ℕ → Measure AnnularCut}
    {Q : Measure (ℕ → AnnularCut)}
    [Nonempty AnnularCut] {R : Measure (markedHistory M)}
    (hx : ∀ k, Measurable (fun x : markedHistory M => x.1 k)) (hν : ∀ m, SigmaFinite (ν m)) (hRQ : R.map Prod.fst = Q) (hQn : ∀ n, Q.map (fun I => I n) = ν n)
    (hgiv : ∀ i n, i < n → Given Q (fun x => x n) (fun x => x i) (fun J => J.growthLaw p (s i)))
    (hQm : ∀ i (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (fun k => x (i+1+k), x i) ∂Q =
        ∫⁻ x, ∫⁻ J, f (fun k => x (i+1+k), J) ∂(x (i+1)).growthLaw p (s i) ∂Q) :
    ∀ i n, i < n → Given R (fun x => fun k => x.1 (n + k)) (fun x => x.1 i)
    (fun T => (T 0).growthLaw p (s i)) := by
  intro i n hin
  have hκ : ∀ j, ∃ κ : Kernel AnnularCut AnnularCut, IsMarkovKernel κ ∧
      ∀ᵐ J ∂ν (j+1), κ J = J.growthLaw p (s j) := by
    intro j
    have h := hgiv j (j+1) (Nat.lt_succ_self j)
    refine xw_kernel _ _ ?_ ?_
    · rw [← hQn (j+1)]; exact h.2.2.1
    · rw [← hQn (j+1)]; exact h.2.2.2.1
  choose κ hκm hκ using hκ
  have hchain : ∀ j (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
      ∫⁻ I, f (fun k => I (j+1+k), I j) ∂Q
        = ∫⁻ I, ∫⁻ J, f (fun k => I (j+1+k), J) ∂κ j (I (j+1)) ∂Q := by
    intro j f hf
    rw [hQm j f hf]
    refine lintegral_congr_ae ?_
    have h : ∀ᵐ I ∂Q, κ j (I (j+1)) = (I (j+1)).growthLaw p (s j) :=
      ae_of_ae_map (f := fun I : ℕ → AnnularCut => I (j+1))
        (p := fun J => κ j J = J.growthLaw p (s j))
        (measurable_pi_apply (j+1)).aemeasurable (by rw [hQn (j+1)]; exact hκ j)
    filter_upwards [h] with I hI
    rw [hI]
  obtain ⟨d, rfl⟩ : ∃ d, n = i + d := ⟨n - i, by omega⟩
  have hpair := hgiv i (i+d) hin
  set T : (ℕ → AnnularCut) → (ℕ → AnnularCut) := fun I k => I (i + d + k) with hTdef
  have hTm : Measurable T := Measurable.of_eval fun k => measurable_pi_apply (i + d + k)
  have hmapT : R.map (fun x => fun k => x.1 (i + d + k)) = Q.map T := by
    rw [← hRQ, Measure.map_map hTm measurable_fst]
    rfl
  have hmap0 : (Q.map T).map (fun t => t 0) = ν (i+d) := by
    rw [Measure.map_map (measurable_pi_apply 0) hTm]
    exact hQn (i+d)
  have hgl : AEMeasurable (fun J : AnnularCut => J.growthLaw p (s i))
      (ν (i+d)) := by rw [← hQn (i+d)]; exact hpair.2.2.1
  have hgp : ∀ᵐ J ∂ν (i+d), IsProbabilityMeasure (J.growthLaw p (s i)) := by
    rw [← hQn (i+d)]; exact hpair.2.2.2.1
  have hKT : AEMeasurable (fun t : ℕ → AnnularCut => (t 0).growthLaw p (s i)) (Q.map T) := by
    refine AEMeasurable.comp_measurable (f := fun t : ℕ → AnnularCut => t 0)
      (g := fun J : AnnularCut => J.growthLaw p (s i)) ?_ (measurable_pi_apply 0)
    rw [hmap0]; exact hgl
  refine ⟨(Measurable.of_eval fun k => hx (i + d + k)).aemeasurable, (hx i).aemeasurable,
    by rw [hmapT]; exact hKT, ?_, fun A B hA hB => ?_⟩
  · rw [hmapT]
    refine ae_of_ae_map (f := fun t : ℕ → AnnularCut => t 0)
      (p := fun J => IsProbabilityMeasure (J.growthLaw p (s i)))
      (measurable_pi_apply 0).aemeasurable ?_
    rw [hmap0]; exact hgp
  obtain ⟨h', h'm, H⟩ := xw_descend Q κ hchain d i (B.indicator 1) (measurable_one.indicator hB)
  have hν' := hν (i+d)
  obtain ⟨κ2, hκ2m, hκ2⟩ := xw_kernel _ _ hgl hgp
  -- the law of the cut `i` given the cut `i + d`, read through the chain and read from the pair
  have hone : ∀ φ : AnnularCut → ℝ≥0∞, Measurable φ →
      ∫⁻ I, φ (I (i+d)) * B.indicator 1 (I i) ∂Q
        = ∫⁻ J, φ J * κ2 J B ∂ν (i+d) := by
    intro φ hφ
    have h1 := xw_given_lintegral hpair (measurable_pi_apply (i+d)) (measurable_pi_apply i) hφ hB
    rw [hQn (i+d), ← lintegral_indicator ((measurable_pi_apply i) hB)] at h1
    have h2 : ∫⁻ J, φ J * J.growthLaw p (s i) B ∂ν (i+d)
        = ∫⁻ J, φ J * κ2 J B ∂ν (i+d) :=
      lintegral_congr_ae (hκ2.mono fun J h => by simp only [h])
    rw [← h2, ← h1]
    refine lintegral_congr fun I => ?_
    by_cases h : I i ∈ B
    · rw [indicator_of_mem h, indicator_of_mem (show I ∈ (fun I : ℕ → AnnularCut => I i) ⁻¹' B from h)]
      simp
    · rw [indicator_of_notMem h,
        indicator_of_notMem (show I ∉ (fun I : ℕ → AnnularCut => I i) ⁻¹' B from h)]
      simp
  have hh' : h' =ᵐ[ν (i+d)] fun J => κ2 J B := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite h'm (Kernel.measurable_coe κ2 hB)
      fun S hS _ => ?_
    have a := H (fun t => S.indicator 1 (t 0))
      ((measurable_one.indicator hS).comp (measurable_pi_apply 0))
    have b := hone (S.indicator 1) (measurable_one.indicator hS)
    have c : ∫⁻ I, S.indicator 1 (I (i+d)) * h' (I (i+d)) ∂Q
        = ∫⁻ J, S.indicator 1 J * h' J ∂ν (i+d) := by
      have hf : Measurable fun J : AnnularCut => S.indicator (1 : AnnularCut → ℝ≥0∞) J * h' J :=
        (measurable_one.indicator hS).mul h'm
      rw [← hQn (i+d)]
      exact (lintegral_map hf (measurable_pi_apply (i+d))).symm
    have ind : ∀ u : AnnularCut → ℝ≥0∞, ∫⁻ J, S.indicator 1 J * u J ∂ν (i+d)
        = ∫⁻ J in S, u J ∂ν (i+d) := by
      intro u
      rw [← lintegral_indicator hS]
      refine lintegral_congr fun J => ?_
      by_cases hJ : J ∈ S
      · simp [hJ]
      · simp [hJ]
    rw [← ind h', ← ind (fun J => κ2 J B), ← c, ← b]
    exact a.symm
  have hA1 : Measurable (A.indicator (1 : (ℕ → AnnularCut) → ℝ≥0∞)) := measurable_one.indicator hA
  have l : R {x | (fun k => x.1 (i + d + k)) ∈ A ∧ x.1 i ∈ B}
      = ∫⁻ I, A.indicator 1 (T I) * B.indicator 1 (I i) ∂Q := by
    have hm : MeasurableSet (T ⁻¹' A ∩ (fun I : ℕ → AnnularCut => I i) ⁻¹' B) :=
      (hTm hA).inter ((measurable_pi_apply i) hB)
    have e : R {x | (fun k => x.1 (i + d + k)) ∈ A ∧ x.1 i ∈ B}
        = Q (T ⁻¹' A ∩ (fun I : ℕ → AnnularCut => I i) ⁻¹' B) := by
      rw [← hRQ, Measure.map_apply measurable_fst hm]
      rfl
    rw [e, ← lintegral_indicator_one hm]
    refine lintegral_congr fun I => ?_
    by_cases h1 : T I ∈ A
    · by_cases h2 : I i ∈ B
      · rw [indicator_of_mem (show I ∈ T ⁻¹' A ∩ (fun I : ℕ → AnnularCut => I i) ⁻¹' B from ⟨h1, h2⟩),
          indicator_of_mem h1, indicator_of_mem h2]
        simp
      · rw [indicator_of_notMem (show I ∉ T ⁻¹' A ∩ (fun I : ℕ → AnnularCut => I i) ⁻¹' B from
          fun h => h2 h.2), indicator_of_notMem h2, mul_zero]
    · rw [indicator_of_notMem (show I ∉ T ⁻¹' A ∩ (fun I : ℕ → AnnularCut => I i) ⁻¹' B from
        fun h => h1 h.1), indicator_of_notMem h1, zero_mul]
  have r : ∫⁻ x in (fun x : markedHistory M => fun k => x.1 (i + d + k)) ⁻¹' A,
        (x.1 (i + d + 0)).growthLaw p (s i) B ∂ R
      = ∫⁻ I, A.indicator 1 (T I) * κ2 (I (i+d)) B ∂Q := by
    have h1 : ∀ᵐ I ∂Q, κ2 (I (i+d)) = (I (i+d)).growthLaw p (s i) :=
      ae_of_ae_map (f := fun I : ℕ → AnnularCut => I (i+d))
        (p := fun J => κ2 J = J.growthLaw p (s i))
        (measurable_pi_apply (i+d)).aemeasurable (by rw [hQn (i+d)]; exact hκ2)
    have h2 : ∀ᵐ x ∂ R, κ2 (x.1 (i+d)) = (x.1 (i+d)).growthLaw p (s i) := by
      refine ae_of_ae_map measurable_fst.aemeasurable (p := fun I : ℕ → AnnularCut =>
        κ2 (I (i+d)) = (I (i+d)).growthLaw p (s i)) ?_
      rw [hRQ]; exact h1
    have hF : Measurable (fun x : markedHistory M => fun k => x.1 (i + d + k)) :=
      Measurable.of_eval fun k => hx (i + d + k)
    have e : ∫⁻ x in (fun x : markedHistory M => fun k => x.1 (i + d + k)) ⁻¹' A,
          (x.1 (i + d + 0)).growthLaw p (s i) B ∂ R
        = ∫⁻ x, A.indicator 1 (fun k => x.1 (i + d + k)) * κ2 (x.1 (i+d)) B ∂ R := by
      rw [← lintegral_indicator (hF hA)]
      refine lintegral_congr_ae ?_
      filter_upwards [h2] with x hx2
      by_cases h : (fun k => x.1 (i + d + k)) ∈ A
      · rw [indicator_of_mem (show x ∈ (fun x : markedHistory M => fun k => x.1 (i + d + k)) ⁻¹' A from h),
          indicator_of_mem h, Pi.one_apply, one_mul, hx2]
        rfl
      · rw [indicator_of_notMem (show x ∉ (fun x : markedHistory M => fun k => x.1 (i + d + k)) ⁻¹' A from h),
          indicator_of_notMem h, zero_mul]
    rw [e, ← hRQ, lintegral_map _ measurable_fst]
    exact (hA1.comp hTm).mul ((Kernel.measurable_coe κ2 hB).comp (measurable_pi_apply (i+d)))
  refine l.trans (Eq.trans ?_ r.symm)
  have a := H (fun t => A.indicator 1 t) hA1
  refine a.trans (lintegral_congr_ae ?_)
  have h1 : ∀ᵐ I ∂Q, h' (I (i+d)) = κ2 (I (i+d)) B :=
    ae_of_ae_map (f := fun I : ℕ → AnnularCut => I (i+d)) (p := fun J => h' J = κ2 J B)
      (measurable_pi_apply (i+d)).aemeasurable (by rw [hQn (i+d)]; exact hh')
  filter_upwards [h1] with I hI
  rw [hI]

/-- The clauses of the entrance law. (A step of `chainCoupling_of`.) -/
theorem chain_hent (p : PairParameters) {M : OuterObservation} {s : ℕ → ℝ} {μ : ℕ → Measure AnnularCut}
    {Q : Measure (ℕ → AnnularCut)} {R R₀ : Measure (markedHistory M)}
    (hx : ∀ k, Measurable (fun x : markedHistory M => x.1 k)) (hR : unselectedEntrance p M s μ R₀)
    (hRQ : R.map Prod.fst = Q) (hQn : ∀ n, Q.map (fun I => I n) = removeSelection p (μ n))
    (hRn : ∀ n, R.map (fun x : markedHistory M => x.1 n) = removeSelection p (μ n))
    (hgiv : ∀ i n, i < n → Given Q (fun x => x n) (fun x => x i) (fun J => J.growthLaw p (s i)))
    (hac : ∀ m, removeSelection p (μ m) ≪ μ m)
    (hsp : ∀ n, AEMeasurable (fun I : AnnularCut => I.successProbability p) (μ n))
    (hsupp : ∀ᵐ x ∂Q, (∀ n, (x n).marked ∧ (x n).separated ∧ (x n).outer = M ∧ (x n).modulus = s n) ∧
      (⋃ n, (x n).region) = M.region \ {pt 0} ∧ ∀ i n, i < n → (x n).stub.StrictPrefix (x i).stub)
    (hfield : ∀ n, Conditional R (fun x => x.1 n) id
      (fun J P => HasLawOn P (fun x => restrictField J.window x.2) (J.gaussian p))) :
    unselectedEntrance p M s μ R := by
  refine ⟨fun n => ⟨hRn n, (hR.1 n).2.1, hfield n⟩, fun i n hin => ?_, ?_, fun n => ?_⟩
  · have hmap : R.map (fun x => x.1 n) = Q.map (fun I => I n) := by rw [hRn n, hQn n]
    have h := hgiv i n hin
    refine ⟨(hx n).aemeasurable, (hx i).aemeasurable, by rw [hmap]; exact h.2.2.1,
      by rw [hmap]; exact h.2.2.2.1, fun A B hA hB => ?_⟩
    have e1 : R {x | x.1 n ∈ A ∧ x.1 i ∈ B} = Q {I | I n ∈ A ∧ I i ∈ B} := by
      have hSm : MeasurableSet {I : ℕ → AnnularCut | I n ∈ A ∧ I i ∈ B} :=
        (hA.preimage (measurable_pi_apply n)).inter (hB.preimage (measurable_pi_apply i))
      rw [← hRQ, Measure.map_apply measurable_fst hSm]
      rfl
    have hKB : AEMeasurable (fun J : AnnularCut => J.growthLaw p (s i) B)
        ((Q.map fun I => I n).restrict A) :=
      ((Measure.measurable_coe hB).comp_aemeasurable h.2.2.1).restrict
    have e2 : ∫⁻ I in (fun I : ℕ → AnnularCut => I n) ⁻¹' A, (I n).growthLaw p (s i) B ∂Q
        = ∫⁻ J in A, J.growthLaw p (s i) B ∂Q.map (fun I => I n) := by
      rw [Measure.restrict_map (measurable_pi_apply n) hA, lintegral_map' _
        (measurable_pi_apply n).aemeasurable]
      rw [← Measure.restrict_map (measurable_pi_apply n) hA]
      exact hKB
    have e3 : ∫⁻ x in (fun x : markedHistory M => x.1 n) ⁻¹' A, (x.1 n).growthLaw p (s i) B ∂ R
        = ∫⁻ J in A, J.growthLaw p (s i) B ∂ R.map (fun x => x.1 n) := by
      rw [Measure.restrict_map (hx n) hA, lintegral_map' _ (hx n).aemeasurable]
      rw [← Measure.restrict_map (hx n) hA, hmap]
      exact hKB
    rw [e1, e3, hmap, ← e2]
    exact h.2.2.2.2 A B hA hB
  · have h : ∀ᵐ x ∂ R, (∀ n, (x.1 n).marked ∧ (x.1 n).separated ∧ (x.1 n).outer = M ∧
        (x.1 n).modulus = s n) ∧ (⋃ n, (x.1 n).region) = M.region \ {pt 0} ∧
        ∀ i n, i < n → (x.1 n).stub.StrictPrefix (x.1 i).stub := by
      refine ae_of_ae_map measurable_fst.aemeasurable
        (p := fun I : ℕ → AnnularCut => (∀ n, (I n).marked ∧ (I n).separated ∧ (I n).outer = M ∧
          (I n).modulus = s n) ∧ (⋃ n, (I n).region) = M.region \ {pt 0} ∧
          ∀ i n, i < n → (I n).stub.StrictPrefix (I i).stub) ?_
      rw [hRQ]; exact hsupp
    exact h.mono fun x h => ⟨fun n => (h.1 n).2.2.2, h.2.1, h.2.2⟩
  · have hf : AEMeasurable (fun I : AnnularCut => I.successProbability p)
        (removeSelection p (μ n)) := (hsp n).mono_ac (hac n)
    have e : ∀ P : Measure (markedHistory M), P.map (fun x => x.1 n) = removeSelection p (μ n) →
        (P.withDensity (fun x => (x.1 n).successProbability p)).map (fun x => x.1 n)
          = (removeSelection p (μ n)).withDensity (fun I => I.successProbability p) := by
      intro P hP
      rw [← hP]
      refine xw_map_withDensity P (hx n) (w := fun I : AnnularCut => I.successProbability p) ?_
      rw [hP]; exact hf
    rw [e R (hRn n), ← e R₀ (hR.1 n).1]
    exact hR.2.2.2 n

/-- The increments are independent Gaussian from the level `n0` on. (A step of `chainCoupling_of`.) -/
theorem chain_hinc (p : PairParameters) {s : ℕ → ℝ} {Q : Measure (ℕ → AnnularCut)} [SigmaFinite Q] (n0 : ℕ) (u : ℕ → ℝ)
    (g : ℕ → AnnularCut → ℝ) (hg : ∀ n, Measurable (g n))
    (hstep : ∀ k, n0 ≤ k → ∀ᵐ x ∂Q, ((x (k+1)).growthLaw p (s k)).map (fun J => g k J - g (k+1) (x (k+1))) =
      gaussianReal 0 (u k - u (k+1)).toNNReal)
    (hQmarkov : ∀ i (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (fun k => x (i+1+k), x i) ∂Q =
        ∫⁻ x, ∫⁻ J, f (fun k => x (i+1+k), J) ∂(x (i+1)).growthLaw p (s i) ∂Q) :
    ∀ d i, n0 ≤ i → ∀ (f : ℝ × (Fin d → ℝ) → ℝ≥0∞), Measurable f →
    ∫⁻ x, f (g (i+d) (x (i+d)), fun j : Fin d => g (i+j) (x (i+j)) - g (i+j+1) (x (i+j+1))) ∂Q =
      ∫⁻ x, ∫⁻ y, f (g (i+d) (x (i+d)), y)
        ∂(Measure.pi fun j : Fin d => gaussianReal 0 (u (i+j) - u (i+j+1)).toNNReal) ∂Q := by
  intro d
  induction d with
  | zero =>
    intro i _ f hf
    refine lintegral_congr fun x => ?_
    have : ∀ y : Fin 0 → ℝ, f (g (i+0) (x (i+0)), y) =
        f (g (i+0) (x (i+0)), fun j : Fin 0 => g (i+j) (x (i+j)) - g (i+j+1) (x (i+j+1))) := by
      intro y
      congr 2
      exact Subsingleton.elim _ _
    simp only [this, lintegral_const, measure_univ, mul_one]
  | succ d ih =>
    intro i hi f hf
    have hcons : Measurable (fun a : ℝ × (Fin d → ℝ) => (Fin.cons a.1 a.2 : Fin (d+1) → ℝ)) := by
      refine measurable_pi_iff.2 fun j => ?_
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]; exact measurable_fst
      · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd
    have hid : i+(d+1) = i+1+d := by omega
    set c : (ℕ → AnnularCut) → ℝ := fun x => g (i+1+d) (x (i+1+d)) with hc
    set Δ : (ℕ → AnnularCut) → (Fin d → ℝ) := fun x j =>
      g (i+1+j) (x (i+1+j)) - g (i+1+j+1) (x (i+1+j+1)) with hΔ
    have hcm : Measurable c := (hg _).comp (measurable_pi_apply _)
    have hΔm : Measurable Δ := measurable_pi_iff.2 fun j =>
      ((hg _).comp (measurable_pi_apply _)).sub ((hg _).comp (measurable_pi_apply _))
    set γ0 := gaussianReal 0 (u i - u (i+1)).toNNReal with hγ0
    set π1 := Measure.pi fun j : Fin d => gaussianReal 0 (u (i+1+j) - u (i+1+j+1)).toNNReal with hπ1
    have hsplit : ∀ (x : ℕ → AnnularCut),
        (fun j : Fin (d+1) => g (i+j) (x (i+j)) - g (i+j+1) (x (i+j+1))) =
          Fin.cons (g i (x i) - g (i+1) (x (i+1))) (Δ x) := by
      intro x
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero, Fin.val_zero, Nat.add_zero]
      · have e : i + (j.succ : ℕ) = i+1+(j : ℕ) := by
          rw [Fin.val_succ]; omega
        simp only [Fin.cons_succ, hΔ, e]
    let F : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞ := fun a =>
      f (g (i+1+d) (a.1 d), Fin.cons (g i a.2 - g (i+1) (a.1 0))
        (fun j : Fin d => g (i+1+j) (a.1 j) - g (i+1+j+1) (a.1 (j+1))))
    have hFm : Measurable F := by
      refine hf.comp (Measurable.prodMk ((hg _).comp ((measurable_pi_apply d).comp measurable_fst)) ?_)
      refine hcons.comp (Measurable.prodMk
        (((hg _).comp measurable_snd).sub ((hg _).comp ((measurable_pi_apply 0).comp measurable_fst)))
        (measurable_pi_iff.2 fun j => ?_))
      exact ((hg _).comp ((measurable_pi_apply (j : ℕ)).comp measurable_fst)).sub
        ((hg _).comp ((measurable_pi_apply ((j : ℕ)+1)).comp measurable_fst))
    have hF : ∀ (x : ℕ → AnnularCut) (y : AnnularCut), F (fun k => x (i+1+k), y) =
        f (c x, Fin.cons (g i y - g (i+1) (x (i+1))) (Δ x)) := by
      intro x y
      simp only [F, hc, hΔ, Nat.add_zero, Nat.add_assoc]
    have hm2 : Measurable (fun a : (ℕ → AnnularCut) × ℝ => f (c a.1, Fin.cons a.2 (Δ a.1))) :=
      hf.comp ((hcm.comp measurable_fst).prodMk
        (hcons.comp (measurable_snd.prodMk (hΔm.comp measurable_fst))))
    have step1 : ∫⁻ x, f (g (i+(d+1)) (x (i+(d+1))),
          fun j : Fin (d+1) => g (i+j) (x (i+j)) - g (i+j+1) (x (i+j+1))) ∂Q =
        ∫⁻ x, ∫⁻ z, f (c x, Fin.cons z (Δ x)) ∂γ0 ∂Q := by
      have h1 := hQmarkov i F hFm
      have e1 : ∫⁻ x, f (g (i+(d+1)) (x (i+(d+1))),
            fun j : Fin (d+1) => g (i+j) (x (i+j)) - g (i+j+1) (x (i+j+1))) ∂Q =
          ∫⁻ x, F (fun k => x (i+1+k), x i) ∂Q := by
        refine lintegral_congr fun x => ?_
        rw [hF, hsplit, hc]
        simp only [hid]
      rw [e1, h1]
      refine lintegral_congr_ae ?_
      filter_upwards [hstep i hi] with x hx
      have hym : Measurable (fun J : AnnularCut => g i J - g (i+1) (x (i+1))) :=
        (hg _).sub measurable_const
      have hzm : Measurable (fun z : ℝ => f (c x, Fin.cons z (Δ x))) :=
        hm2.comp (measurable_prodMk_left (x := x))
      simp only [hF]
      rw [← lintegral_map hzm hym, hx]
    have step2 : ∫⁻ x, ∫⁻ z, f (c x, Fin.cons z (Δ x)) ∂γ0 ∂Q =
        ∫⁻ x, ∫⁻ z, ∫⁻ y, f (c x, Fin.cons z y) ∂π1 ∂γ0 ∂Q := by
      have hm3 : Measurable (fun a : ((ℕ → AnnularCut) × ℝ) × (Fin d → ℝ) =>
          f (c a.1.1, Fin.cons a.1.2 a.2)) :=
        hf.comp ((hcm.comp (measurable_fst.comp measurable_fst)).prodMk
          (hcons.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
      have hm4 : Measurable (fun a : (ℕ → AnnularCut) × ℝ => ∫⁻ y, f (c a.1, Fin.cons a.2 y) ∂π1) :=
        hm3.lintegral_prod_right'
      rw [lintegral_lintegral_swap (f := fun x z => f (c x, Fin.cons z (Δ x))) hm2.aemeasurable,
        lintegral_lintegral_swap (f := fun x z => ∫⁻ y, f (c x, Fin.cons z y) ∂π1) hm4.aemeasurable]
      refine lintegral_congr fun z => ?_
      exact ih (i+1) (by omega) (fun a => f (a.1, Fin.cons z a.2))
        (hf.comp (measurable_fst.prodMk (hcons.comp (measurable_const.prodMk measurable_snd))))
    rw [step1, step2]
    refine lintegral_congr fun x => ?_
    have hcx : g (i+(d+1)) (x (i+(d+1))) = c x := by simp only [hc, hid]
    rw [hcx]
    have hmp := measurePreserving_piFinSuccAbove (n := d) (α := fun _ => ℝ)
      (fun j : Fin (d+1) => gaussianReal 0 (u (i+j) - u (i+j+1)).toNNReal) 0
    have h0 : gaussianReal 0 (u (i+((0 : Fin (d+1)) : ℕ)) - u (i+((0 : Fin (d+1)) : ℕ)+1)).toNNReal = γ0 := by
      rw [hγ0]
      simp only [Fin.val_zero, Nat.add_zero]
    have h1 : (Measure.pi fun j : Fin d => gaussianReal 0
        (u (i+((Fin.succAbove 0 j : Fin (d+1)) : ℕ)) -
          u (i+((Fin.succAbove 0 j : Fin (d+1)) : ℕ)+1)).toNNReal) = π1 := by
      rw [hπ1]
      congr 1
      funext j
      have e : i + ((Fin.succAbove (0 : Fin (d+1)) j : Fin (d+1)) : ℕ) = i+1+(j : ℕ) := by
        rw [Fin.zero_succAbove, Fin.val_succ]; omega
      rw [e]
    rw [h0, h1] at hmp
    have hfm : Measurable (fun a : ℝ × (Fin d → ℝ) => f (c x, Fin.cons a.1 a.2)) :=
      hf.comp (measurable_const.prodMk hcons)
    have h2' := hmp.symm.lintegral_comp (f := fun w : Fin (d+1) → ℝ => f (c x, w))
      (hf.comp (measurable_const.prodMk measurable_id))
    rw [← h2', lintegral_prod _ (by
      exact (hf.comp (measurable_const.prodMk (measurable_id.comp
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm.measurable))).aemeasurable)]
    refine lintegral_congr fun z => lintegral_congr fun y => ?_
    congr 2
    change Fin.cons z y = Fin.insertNth (α := fun _ : Fin (d+1) => ℝ) (0 : Fin (d+1)) z y
    rw [Fin.insertNth_zero']

theorem chainCoupling_of (p : PairParameters) (hp : p.good) (h79 : N79_1) (h801 : N80_1)
    (h802 : N80_2) (hEnt : Entrance) (hEdge : EdgeAngleBorel) (hCE : CoupledExtension p) :
    ChainCoupling p := by
  intro M hM hm s μ hs R₀ hR _ _
  have : StandardBorelSpace AnnularCut := cut_standard
  have : StandardBorelSpace OuterObservation := outer_standard
  have hsel := hs
  obtain ⟨hsmono, hstop, hμ, -⟩ := hsel
  have hμp : ∀ n, IsProbabilityMeasure (μ n) := fun n => (hμ n).1
  have hμae : ∀ n, ∀ᵐ I ∂μ n, I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s n ∧
      0 < I.successProbability p ∧
      ∀ i < n, ∀ᵐ J ∂I.growthLaw p (s i), J.marked ∧ J.separated := fun n => (hμ n).2
  have hmatched : ∀ I : AnnularCut, I.outer = M → I.outer.matched p := fun I h => h ▸ hm
  obtain ⟨I₀, h₀⟩ := (hμae 0).exists
  have : Nonempty AnnularCut := ⟨I₀⟩
  have : Nonempty (markedHistory M) := ⟨(fun _ => I₀, 0)⟩
  have hx : ∀ k, Measurable (fun x : markedHistory M => x.1 k) := fun k =>
    (measurable_pi_apply k).comp measurable_fst
  have hspos : ∀ n, 0 < s n := by
    intro n
    obtain ⟨I, h⟩ := (hμae n).exists
    have := h.1.2.2.2.1
    rwa [h.2.2.2.1] at this
  -- growth measurability
  have hgm : AnnularCut.growthMeasurable p :=
    (h79 p I₀ hp h₀.1 h₀.2.1 (hmatched _ h₀.2.2.1)).2.2.2.2.2.2.1
  have meas : ∀ (lam' : Measure AnnularCut) [IsFiniteMeasure lam'] (c : ℝ), 0 < c →
      (∀ᵐ I ∂lam', I.marked ∧ I.separated ∧ I.outer = M ∧ c < I.modulus) →
      AEMeasurable (fun I => I.growthLaw p c) lam' ∧
        AEMeasurable (fun I => I.successProbability p) lam' := by
    intro lam' _ c hc hae
    have he : MeasurableEmbedding (fun I : AnnularCut => (I, c)) := measurableEmbedding_prod_mk_right c
    have h1 := hgm (lam'.map (fun I => (I, c))) inferInstance (by
      rw [he.ae_map_iff]
      filter_upwards [hae] with I hI
      exact ⟨hI.1, hI.2.1, hmatched _ hI.2.2.1, hc, hI.2.2.2⟩)
    exact ⟨he.aemeasurable_map_iff.1 h1.1, he.aemeasurable_map_iff.1 h1.2⟩
  have hμg : ∀ n, ∀ᵐ I ∂μ n, IsProbabilityMeasure (I.gaussian p) := fun n =>
    (hμae n).mono fun I h => IGBlueprint.QLines.gaussian_prob p I h.1
  have hHμ : ∀ n, AEMeasurable (fun I => I.successProbability p) (μ n) := by
    intro n
    have := hμp n
    refine (meas (μ n) (s n/2) (half_pos (hspos n)) ((hμae n).mono fun I h => ?_)).2
    exact ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.2.1]; exact half_lt_self (hspos n)⟩
  have hKμ : ∀ i n, i < n → AEMeasurable (fun I => I.growthLaw p (s i)) (μ n) := by
    intro i n hin
    have := hμp n
    refine (meas (μ n) (s i) (hspos i) ((hμae n).mono fun I h => ?_)).1
    exact ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.2.1]; exact hsmono hin⟩
  have hHle : ∀ n, ∀ᵐ I ∂μ n, I.successProbability p ≤ 1 := by
    intro n
    filter_upwards [hμg n] with I hI
    unfold AnnularCut.successProbability
    exact prob_le_one
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℕ → Measure AnnularCut, ν = fun n => removeSelection p (μ n) := ⟨_, rfl⟩
  have hνd : ∀ n, ν n = (μ n).withDensity (fun I => (I.successProbability p)⁻¹) := fun n => by
    rw [hνdef]; rfl
  have hνμ : ∀ n, ν n ≪ μ n := fun n => by
    rw [hνd]; exact withDensity_absolutelyContinuous _ _
  have hνσ : ∀ n, SigmaFinite (ν n) := by
    intro n
    have := hμp n
    rw [hνd]
    refine SigmaFinite.withDensity_of_ne_top ?_
    filter_upwards [hμae n] with I hI
    exact ENNReal.inv_ne_top.2 hI.2.2.2.2.1.ne'
  -- the cuts grown from a cut of level n
  have hG : ∀ n, ∀ᵐ I ∂μ n, ∀ i < n, IsProbabilityMeasure (I.growthLaw p (s i)) ∧
      ∀ᵐ J ∂I.growthLaw p (s i), (J.marked ∧ J.separated ∧ J.outer = M ∧ J.modulus = s i) ∧
        I.stub.StrictPrefix J.stub := by
    intro n
    filter_upwards [hμae n, hμg n] with I hI hIg i hin
    have hsi : s i ∈ Ioo 0 I.modulus := ⟨hspos i, by rw [hI.2.2.2.1]; exact hsmono hin⟩
    have hgr := ((h79 p I hp hI.1 hI.2.1 (hmatched _ hI.2.2.1)).2.2.2.2.2.2.2 (s i) hsi).1
    have hprob : IsProbabilityMeasure (I.growthLaw p (s i)) :=
      (Measure.isProbabilityMeasure_map_iff hgr.1).2 hIg
    refine ⟨hprob, ?_⟩
    have hS : MeasurableSet {J : AnnularCut | J.outer = M ∧ J.modulus = s i ∧ I.stub.StrictPrefix J.stub} := by
      refine (Free.cut_outer (measurableSet_singleton M)).inter
        ((Free.cut_modulus (measurableSet_singleton (s i))).inter ?_)
      exact (measurable_const.prodMk Free.cut_stub :
        Measurable (fun J : AnnularCut => (I.stub, J.stub))) Free.measurable_strictPrefix
    have h4 : ∀ᵐ J ∂I.growthLaw p (s i),
        J.outer = M ∧ J.modulus = s i ∧ I.stub.StrictPrefix J.stub := by
      unfold AnnularCut.growthLaw
      rw [ae_map_iff hgr.1 hS]
      filter_upwards [hgr.2.1] with h hh
      obtain ⟨A, -, hA⟩ := hh
      exact ⟨hA.1.trans hI.2.2.1, hA.2.2.1, hA.2.2.2.2.1⟩
    filter_upwards [h4, hI.2.2.2.2.2 i hin] with J hJ hJ'
    exact ⟨⟨hJ'.1, hJ'.2, hJ.1, hJ.2.1⟩, hJ.2.2⟩
  -- the pair laws of the given entrance law determine one level from a higher one
  have hbindν : ∀ i n, i < n → ν i = (ν n).bind (fun I => I.growthLaw p (s i)) := by
    intro i n hin
    obtain ⟨-, -, hK, -, hI⟩ := hR.2.1 i n hin
    have hn : R₀.map (fun x => x.1 n) = ν n := by rw [hνdef]; exact (hR.1 n).1
    have hi : R₀.map (fun x => x.1 i) = ν i := by rw [hνdef]; exact (hR.1 i).1
    rw [hn] at hK
    ext B hB
    rw [Measure.bind_apply hB hK, ← hi, Measure.map_apply (hx i) hB]
    have h := hI univ B MeasurableSet.univ hB
    simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ] at h
    refine h.trans ?_
    rw [← hn, lintegral_map']
    · rw [hn]; exact (Measure.measurable_coe hB).comp_aemeasurable hK
    · exact (hx n).aemeasurable
  -- the free Markov chain with these pair laws
  have hsemi : ∀ i n, i+1 < n → ∀ᵐ I ∂μ n, I.growthLaw p (s i) =
      (I.growthLaw p (s (i+1))).bind (fun J => J.growthLaw p (s i)) := by
    intro i n hin
    filter_upwards [hμae n, hμg n, hG n] with I hI hIg hIG
    have hmI := hmatched _ hI.2.2.1
    have hsi1 : s (i+1) ∈ Ioo 0 I.modulus := ⟨hspos _, by rw [hI.2.2.2.1]; exact hsmono hin⟩
    have hsi : s i ∈ Ioo 0 I.modulus :=
      ⟨hspos _, by rw [hI.2.2.2.1]; exact hsmono (by omega)⟩
    have hsii : s i < s (i+1) := hsmono (Nat.lt_succ_self i)
    have h791 := (h79 p I hp hI.1 hI.2.1 hmI).2.2.2.2.2.2.2
    obtain ⟨hprob, hJ⟩ := hIG (i+1) hin
    have hKi : AEMeasurable (fun J => J.growthLaw p (s i)) (I.growthLaw p (s (i+1))) := by
      refine (meas _ (s i) (hspos i) (hJ.mono fun J h => ?_)).1
      exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, by rw [h.1.2.2.2]; exact hsii⟩
    ext B hB
    rw [Measure.bind_apply hB hKi]
    refine Free.growth_semigroup p I (s (i+1)) (s i) (h791 _ hsi1).1 (h791 _ hsi).1 (h791 _ hsi1).2.1
      ⟨hspos i, hsii⟩ (hJ.mono fun J h => ⟨h.1.2.1, ?_⟩) B hB
    exact ((h79 p J hp h.1.1 h.1.2.1 (hmatched _ h.1.2.2.1)).2.2.2.2.2.2.2 (s i)
      ⟨hspos i, by rw [h.1.2.2.2]; exact hsii⟩).1
  have hGν : ∀ n, ∀ᵐ I ∂ν n, ∀ i < n, IsProbabilityMeasure (I.growthLaw p (s i)) ∧
      ∀ᵐ J ∂I.growthLaw p (s i), (J.marked ∧ J.separated ∧ J.outer = M ∧ J.modulus = s i) ∧
        I.stub.StrictPrefix J.stub := fun n => (hνμ n).ae_le (hG n)
  -- the chain
  have hne : Nonempty AnnularCut := ⟨I₀⟩
  have hκ : ∀ i, ∃ κ : Kernel AnnularCut AnnularCut, IsMarkovKernel κ ∧
      ∀ᵐ I ∂ν (i+1), κ I = I.growthLaw p (s i) := fun i =>
    Free.markov_version _ _ ((hKμ i (i+1) (Nat.lt_succ_self i)).mono_ac (hνμ _))
      ((hGν (i+1)).mono fun I h => (h i (Nat.lt_succ_self i)).1)
  choose κ hκm hκe using hκ
  have hνκ : ∀ n, ν n = (ν (n+1)).bind (κ n) := by
    intro n
    rw [hbindν n (n+1) (Nat.lt_succ_self n)]
    exact Measure.bind_congr_right (Filter.EventuallyEq.symm (hκe n))
  obtain ⟨Q, hQe, hQm⟩ := Free.chain ν κ hνκ
  have hQae : ∀ (n : ℕ) (P : AnnularCut → Prop), (∀ᵐ I ∂ν n, P I) → ∀ᵐ x ∂Q, P (x n) := by
    intro n P h
    rw [← hQe n] at h
    exact ae_of_ae_map (measurable_pi_apply n).aemeasurable h
  have hQmarkov : ∀ i (f : (ℕ → AnnularCut) × AnnularCut → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (fun k => x (i+1+k), x i) ∂Q =
        ∫⁻ x, ∫⁻ J, f (fun k => x (i+1+k), J) ∂(x (i+1)).growthLaw p (s i) ∂Q := by
    intro i f hf
    rw [hQm i f hf]
    refine lintegral_congr_ae ?_
    filter_upwards [hQae (i+1) _ (hκe i)] with x hx
    rw [hx]
  have hpair : ∀ d i (Φ : AnnularCut × AnnularCut → ℝ≥0∞), Measurable Φ →
      ∫⁻ x, Φ (x (i+1+d), x i) ∂Q = ∫⁻ I, ∫⁻ J, Φ (I, J) ∂I.growthLaw p (s i) ∂ν (i+1+d) :=
    chain_hpair p κ hκm hκe hQe hQm hbindν (fun i n h => (hKμ i n h).mono_ac (hνμ n))
      (fun i n h => (hνμ n).ae_le (hsemi i n h)) hGν hsmono meas hspos
  have hpair' : ∀ i n, i < n → ∀ (Φ : AnnularCut × AnnularCut → ℝ≥0∞), Measurable Φ →
      ∫⁻ x, Φ (x n, x i) ∂Q = ∫⁻ I, ∫⁻ J, Φ (I, J) ∂I.growthLaw p (s i) ∂ν n := by
    intro i n hin Φ hΦ
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hin)
    exact hpair d i Φ hΦ
  have hQσ : SigmaFinite Q := by
    have : SigmaFinite (Q.map fun x => x 0) := by rw [hQe 0]; exact hνσ 0
    exact SigmaFinite.of_map Q (measurable_pi_apply 0).aemeasurable this
  have hgiven : ∀ i n, i < n → Given Q (fun x => x n) (fun x => x i) (fun J => J.growthLaw p (s i)) :=
    chain_hgiven p hQe (fun i n h => (hKμ i n h).mono_ac (hνμ n)) hGν hpair'
  have hQn : ∀ n, Q.map (fun I => I n) = removeSelection p (μ n) := fun n => by rw [hQe n, hνdef]
  have hν : ∀ m, SigmaFinite (removeSelection p (μ m)) := fun m => by
    have := hνσ m
    rwa [hνdef] at this
  have hQσn : ∀ n, SigmaFinite (Q.map fun I => I n) := fun n => by rw [hQn n]; exact hν n
  have hac : ∀ m, removeSelection p (μ m) ≪ μ m := fun m => withDensity_absolutelyContinuous _ _
  have hcut : ∀ m, ∀ᵐ I ∂removeSelection p (μ m),
      I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s m := fun m =>
    (hac m).ae_le ((hμae m).mono fun I h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  -- the geometry of the deep cuts
  obtain ⟨c1, s1, -, hfill⟩ := (h801 p hp M hM hm).1
  obtain ⟨s2, -, h2⟩ := h802 p hp M hM hm (1/2) ⟨by norm_num, by norm_num⟩
  obtain ⟨n0, hn0⟩ := eventually_atTop.1
    (hstop.eventually_ge_atTop (max (max s1 (s2+1)) (Real.log 16 + 1)))
  have hn1 : ∀ n, n0 ≤ n → s1 ≤ s n := fun n hn =>
    (le_max_left _ _).trans ((le_max_left _ _).trans (hn0 n hn))
  have hn2 : ∀ n, n0 ≤ n → s2 + 1 ≤ s n := fun n hn =>
    (le_max_right _ _).trans ((le_max_left _ _).trans (hn0 n hn))
  have hn3 : ∀ n, n0 ≤ n → Real.log 16 + 1 ≤ s n := fun n hn => (le_max_right _ _).trans (hn0 n hn)
  have hzero : ∀ I : AnnularCut, I.marked → pt 0 ∈ I.fill := by
    intro I hI
    obtain ⟨-, -, -, -, -, -, -, ⟨e, he, hstub, -⟩, -⟩ := hI
    have h1 : pt 0 ∈ I.stub.trace := by
      rw [hstub]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, N27_1.PrefixState.start_prefixTo he I.time⟩
    intro h2
    exact (connectedComponentIn_subset _ _ h2) h1
  have hgeom : ∀ (n : ℕ) (I : AnnularCut), n0 ≤ n → I.marked → I.outer = M → I.modulus = s n →
      pt 0 ∈ I.fill ∧ I.fill ⊆ M.region ∧ ∀ z ∈ I.fill, ∃ v : ℂ, v ∈ D ∧
        ‖v‖ ≤ 8*Real.exp (-I.modulus) ∧ M.diskChart (pt v) = z := by
    intro n I hn h1 h2 h3
    exact Free.cut_geometry M hM I h1 h2 (hfill I h1 h2 (by rw [h3]; exact hn1 n hn)).2.1
  have hGood : ∀ n, ∀ᵐ I ∂ν n, I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s n := fun n =>
    (hνμ n).ae_le ((hμae n).mono fun I h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  have hpre : ∀ i n, i < n → ∀ᵐ x ∂Q, (x n).stub.StrictPrefix (x i).stub :=
    chain_hpre p hGν hpair'
  have hsupp : ∀ᵐ x ∂Q, (∀ n, (x n).marked ∧ (x n).separated ∧ (x n).outer = M ∧ (x n).modulus = s n) ∧
      (⋃ n, (x n).region) = M.region \ {pt 0} ∧ ∀ i n, i < n → (x n).stub.StrictPrefix (x i).stub :=
    chain_hsupp hM hstop n0 hQae hGood hpre hzero hgeom
  have hgiv := hgiven
  have hQm := hQmarkov
  obtain ⟨R, hRQ, hTf, hTC⟩ := hCE h79 M hM hm s hspos hsmono hstop Q hQσ hQσn hsupp hgiv hQm
  have hRn : ∀ n, R.map (fun x : markedHistory M => x.1 n) = removeSelection p (μ n) := by
    intro n
    rw [← hQn n, ← hRQ, Measure.map_map (measurable_pi_apply n) measurable_fst]
    rfl
  -- the conditional law of the field given one cut
  have hfield : ∀ n, Conditional R (fun x => x.1 n) id
      (fun J P => HasLawOn P (fun x => restrictField J.window x.2) (J.gaussian p)) :=
    chain_hfield p (ν := fun n => removeSelection p (μ n)) hx hν hRn hcut hTf
  -- the growth given the whole tail
  have hgrowtail : ∀ i n, i < n → Given R (fun x => fun k => x.1 (n + k)) (fun x => x.1 i)
      (fun T => (T 0).growthLaw p (s i)) :=
    chain_hgrowtail p (ν := fun n => removeSelection p (μ n)) hx hν hRQ hQn hgiv hQm
  -- the four parts of the entrance law
  obtain ⟨I₀, h₀⟩ := (hμ 0).2.exists
  have hmatched : ∀ I : AnnularCut, I.outer = M → I.outer.matched p := fun I h => h ▸ hm
  have hgm : AnnularCut.growthMeasurable p :=
    (h79 p I₀ hp h₀.1 h₀.2.1 (hmatched _ h₀.2.2.1)).2.2.2.2.2.2.1
  have hsp : ∀ n, AEMeasurable (fun I : AnnularCut => I.successProbability p) (μ n) := by
    intro n
    have := hμp n
    have he : MeasurableEmbedding (fun I : AnnularCut => (I, s n / 2)) :=
      measurableEmbedding_prod_mk_right _
    have h1 := hgm ((μ n).map (fun I => (I, s n / 2))) inferInstance (by
      rw [he.ae_map_iff]
      filter_upwards [(hμ n).2] with I hI
      refine ⟨hI.1, hI.2.1, hmatched _ hI.2.2.1, half_pos (hspos n), ?_⟩
      show s n / 2 < I.modulus
      rw [hI.2.2.2.1]; exact half_lt_self (hspos n))
    exact he.aemeasurable_map_iff.1 h1.2
  have hent : unselectedEntrance p M s μ R :=
    chain_hent p hx hR hRQ hQn hRn hgiv hac hsp hsupp hfield
  -- the slopes converge: from the level `n0` on the increments are Gaussian given the tail
  have hslν : ∀ n, AEMeasurable (fun I : AnnularCut => I.slope p) (removeSelection p (μ n)) := by
    intro n
    have := hμp n
    exact (xc_slope_aemeasurable hEdge p M (μ n)
      ((hμae n).mono fun I h => ⟨h.1, h.2.2.1⟩)).mono_ac (hac n)
  obtain ⟨g, hg⟩ : ∃ g : ℕ → AnnularCut → ℝ, ∀ n, Measurable (g n) ∧
      ∀ᵐ I ∂removeSelection p (μ n), I.slope p = g n I :=
    ⟨fun n => (hslν n).mk _, fun n => ⟨(hslν n).measurable_mk, (hslν n).ae_eq_mk⟩⟩
  have hgQ : ∀ᵐ x ∂Q, ∀ n, (x n).slope p = g n (x n) := by
    refine ae_all_iff.2 fun n => hQae n (fun I => I.slope p = g n I) ?_
    rw [hνdef]; exact (hg n).2
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, u = fun n => (s n)⁻¹ := ⟨_, rfl⟩
  have hupos : ∀ n, 0 < u n := fun n => by rw [hu]; exact inv_pos.2 (hspos n)
  have huanti : StrictAnti u := fun a b h => by
    rw [hu]; exact inv_strictAnti₀ (hspos a) (hsmono h)
  have hutend : Tendsto u atTop (𝓝 0) := by
    rw [hu]; exact tendsto_inv_atTop_zero.comp hstop
  have hstep : ∀ k, n0 ≤ k → ∀ᵐ x ∂Q, ((x (k+1)).growthLaw p (s k)).map (fun J => g k J - g (k+1) (x (k+1))) =
      gaussianReal 0 (u k - u (k+1)).toNNReal := by
    intro k hk0
    refine hQae (k+1) (fun I => (I.growthLaw p (s k)).map (fun J => g k J - g (k+1) I) =
      gaussianReal 0 (u k - u (k+1)).toNNReal) ?_
    have hk : k < k+1 := Nat.lt_succ_self k
    have h4 : ∀ᵐ I ∂ν (k+1), ∀ᵐ J ∂I.growthLaw p (s k), J.slope p = g k J := by
      have h5 : ∀ᵐ J ∂ν k, J.slope p = g k J := by rw [hνdef]; exact (hg k).2
      rw [hbindν k (k+1) hk] at h5
      exact Free.ae_of_bind _ _ ((hKμ k _ hk).mono_ac (hνμ _)) h5
    have h6 : ∀ᵐ I ∂ν (k+1), I.slope p = g (k+1) I := by rw [hνdef]; exact (hg (k+1)).2
    filter_upwards [h4, hGood (k+1), hGν (k+1), h6] with I hJs hI hIG hIs
    have htc : ∀ (n : ℕ) (J : AnnularCut), n0 ≤ n → J.marked → J.outer = M → J.modulus = s n → testCircle J (1/2) := by
      intro n J hn h1 h2' h3' z hz
      obtain ⟨v, -, hv, hfv⟩ := (hgeom n J hn h1 h2' h3').2.2 z hz
      refine ⟨pt v, ⟨v, ?_, rfl⟩, by rw [h2']; exact hfv⟩
      rw [mem_ball_zero_iff]
      refine hv.trans_lt ?_
      have h6 : Real.log 16 + 1 ≤ J.modulus := by rw [h3']; exact hn3 n hn
      have h7 : Real.exp (-J.modulus) ≤ Real.exp (-(Real.log 16 + 1)) :=
        Real.exp_le_exp.2 (neg_le_neg h6)
      have h8 : Real.exp (-(Real.log 16 + 1)) = (16:ℝ)⁻¹ * Real.exp (-1) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 16)]
      have h9 : Real.exp (-1) < 1 := by
        rw [Real.exp_lt_one_iff]; norm_num
      rw [h8] at h7
      linarith
    have hs2k : s2 < s k := by
      have := hn2 k hk0
      linarith
    have hskI : s k < I.modulus := by rw [hI.2.2.2]; exact hsmono hk
    have hmod : s2 ≤ I.modulus := hs2k.le.trans hskI.le
    obtain ⟨hprob, hJ⟩ := hIG k hk
    have hN := (h2 I hI.1 hI.2.1 hI.2.2.1 hmod (htc (k+1) I (by omega) hI.1 hI.2.2.1 hI.2.2.2)).2.1 (s k)
      ⟨hs2k, hskI⟩ (hJ.mono fun J h => ⟨htc k J hk0 h.1.1 h.1.2.2.1 h.1.2.2.2, h.1.2.1⟩)
    have e : (I.growthLaw p (s k)).map (fun J => g k J - g (k+1) I) =
        (I.growthLaw p (s k)).map (fun J => J.slope p - I.slope p) := by
      refine Measure.map_congr ?_
      filter_upwards [hJs] with J hJ'
      rw [hJ', hIs]
    rw [e, Free.normal_map _ _ hN]
    congr 2
    rw [hu, hI.2.2.2]
  have hinc : ∀ d i, n0 ≤ i → ∀ (f : ℝ × (Fin d → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (g (i+d) (x (i+d)), fun j : Fin d => g (i+j) (x (i+j)) - g (i+j+1) (x (i+j+1))) ∂Q =
        ∫⁻ x, ∫⁻ y, f (g (i+d) (x (i+d)), y)
          ∂(Measure.pi fun j : Fin d => gaussianReal 0 (u (i+j) - u (i+j+1)).toNNReal) ∂Q :=
    chain_hinc p n0 u g (fun n => (hg n).1) hstep hQmarkov
  have hbase : ∀ n (f : ℝ × (Fin n → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (g (n0+n) (x (n0+n)),
          fun i : Fin n => g (n0+i) (x (n0+i)) - g (n0+(i+1)) (x (n0+(i+1)))) ∂Q =
        ∫⁻ x, ∫⁻ y, f (g (n0+n) (x (n0+n)), y)
          ∂(Measure.pi fun i : Fin n => gaussianReal 0 (u (n0+i) - u (n0+(i+1))).toNNReal) ∂Q :=
    fun n f hf => hinc n n0 le_rfl f hf
  have hC0 : ∀ c : ℝ, Q {x : ℕ → AnnularCut | |g (n0+0) (x (n0+0))| ≤ c} < ⊤ := by
    intro c
    have h1 : Q {x : ℕ → AnnularCut | |g n0 (x n0)| ≤ c}
        = removeSelection p (μ n0) {J | |J.slope p| ≤ c} := by
      have hS : MeasurableSet {J : AnnularCut | |g n0 J| ≤ c} :=
        measurableSet_le (continuous_abs.measurable.comp (hg n0).1) measurable_const
      rw [show {x : ℕ → AnnularCut | |g n0 (x n0)| ≤ c}
          = (fun x : ℕ → AnnularCut => x n0) ⁻¹' {J | |g n0 J| ≤ c} from rfl,
        ← Measure.map_apply (measurable_pi_apply n0) hS, hQn n0]
      refine measure_congr ?_
      filter_upwards [(hg n0).2] with J hJ
      change (|g n0 J| ≤ c) = (|J.slope p| ≤ c)
      rw [hJ]
    rw [Nat.add_zero, h1]
    exact (hR.1 n0).2.1 c
  obtain ⟨c, -, hctend, -, -⟩ := hEnt (ℕ → AnnularCut) Q (fun n x => g (n0+n) (x (n0+n)))
    (fun n => u (n0+n)) (fun n => hupos _) (fun a b h => huanti (by omega))
    ((hutend.comp (tendsto_add_atTop_nat n0)).congr fun n => by simp [Nat.add_comm])
    (fun n => ((hg _).1.comp (measurable_pi_apply _)).aemeasurable) hC0 hbase
  have hconv : ∀ᵐ x ∂Q, Tendsto (fun n => (x n).slope p) atTop
      (𝓝 (limUnder atTop (fun n => (x n).slope p))) := by
    filter_upwards [hctend, hgQ] with x hcx hgx
    have h : Tendsto (fun n => (x (n + n0)).slope p) atTop (𝓝 (c x)) := by
      refine hcx.congr fun n => ?_
      rw [Nat.add_comm n n0, hgx]
    have h' := (tendsto_add_atTop_iff_nat (f := fun n => (x n).slope p) n0).1 h
    rwa [h'.limUnder_eq]
  refine ⟨R, hent, ⟨Q.map (fun I => limUnder atTop (fun n => (I n).slope p)), ?_⟩, hTf, hgrowtail,
    hTC⟩
  rw [SlopeLimit, hRQ]
  exact ⟨hconv, rfl⟩

end IGBlueprint.Root80_5

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Root80_5.CW

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint IGBlueprint.Lib

open scoped NNReal ENNReal Real

theorem sph_borel : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

theorem run_projIcc (c : Curve) (t : ℝ) (ht : t ∈ unitInterval) : c.run t = c.rep (projIcc 0 1 zero_le_one t) := by
  unfold Curve.run
  rw [dif_pos ht, projIcc_of_mem zero_le_one ht]

theorem measurable_rep_eval : Measurable fun p : Curve × ℝ => p.1.rep (projIcc 0 1 zero_le_one p.2) := by
  have hp : Continuous fun p : RawCurve × ℝ => projIcc (0:ℝ) 1 zero_le_one p.2 :=
    (continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))).comp continuous_snd
  have h : Continuous fun p : RawCurve × ℝ => p.1 (projIcc 0 1 zero_le_one p.2) :=
    continuous_eval.comp (continuous_fst.prodMk hp)
  exact h.measurable.comp ((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk measurable_snd)

theorem measurable_run : Measurable fun p : Curve × ℝ => p.1.run p.2 := by
  have h0 : Measurable fun p : Curve × ℝ => p.1.rep 0 := by
    have := measurable_rep_eval.comp (measurable_fst.prodMk (measurable_const (a := (0:ℝ)))
      : Measurable fun p : Curve × ℝ => (p.1, (0:ℝ)))
    have e : projIcc (0:ℝ) 1 zero_le_one 0 = (0 : unitInterval) := projIcc_left _
    simpa only [Function.comp_def, e] using this
  have h1 : Measurable fun p : Curve × ℝ => p.1.rep 1 := by
    have := measurable_rep_eval.comp (measurable_fst.prodMk (measurable_const (a := (1:ℝ)))
      : Measurable fun p : Curve × ℝ => (p.1, (1:ℝ)))
    have e : projIcc (0:ℝ) 1 zero_le_one 1 = (1 : unitInterval) := projIcc_right _
    simpa only [Function.comp_def, e] using this
  have e : (fun p : Curve × ℝ => p.1.run p.2) = fun p => if p.2 ∈ unitInterval then
      p.1.rep (projIcc 0 1 zero_le_one p.2) else if p.2 < 0 then p.1.rep 0 else p.1.rep 1 := by
    funext p
    by_cases h : p.2 ∈ unitInterval
    · rw [if_pos h, run_projIcc _ _ h]
    · rw [if_neg h]
      unfold Curve.run
      rw [dif_neg h]
  rw [e]
  refine Measurable.ite (measurable_snd measurableSet_Icc) measurable_rep_eval ?_
  exact Measurable.ite (measurable_snd measurableSet_Iio) h0 h1

theorem measurable_value : Measurable value := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  have e : value ⁻¹' U = OnePoint.some '' U ∪ ({OnePoint.infty} ∩ {_p | (0:ℂ) ∈ U}) := by
    ext p
    induction p using OnePoint.rec with
    | infty => simp [value]
    | coe z => simp [value]
  rw [e]
  refine ((OnePoint.isOpen_image_coe.2 hU).measurableSet).union (MeasurableSet.inter ?_ (MeasurableSet.const _))
  exact isClosed_singleton.measurableSet

theorem continuous_pt : Continuous pt := OnePoint.continuous_coe

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem pt_value {w : Sph} (h : w ≠ OnePoint.infty) : pt (value w) = w := by
  induction w using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

theorem pt_ne (z : ℂ) : pt z ≠ OnePoint.infty := OnePoint.coe_ne_infty z

theorem pt_injective : Function.Injective pt := OnePoint.coe_injective

/-- The sets `G y` are closed, membership is Borel and so is missing a fixed compact set. -/
structure Code {Y : Type*} [MeasurableSpace Y] (G : Y → Set ℂ) : Prop where
  closed : ∀ y, IsClosed (G y)
  mem : MeasurableSet {p : Y × ℂ | p.2 ∈ G p.1}
  miss : ∀ K : Set ℂ, IsCompact K → MeasurableSet {y | Disjoint K (G y)}

/-- The countably many closed discs. -/
abbrev Disc := (ℚ × ℚ) × ℚ

def centre (i : Disc) : ℂ := (i.1.1 : ℝ) + (i.1.2 : ℝ) * Complex.I

def disc (i : Disc) : Set ℂ := Metric.closedBall (centre i) (i.2 : ℝ)

def inner (i : Disc) : Set ℂ := Metric.ball (centre i) (i.2 : ℝ)

/-- A chain of discs from `z` to `w`. -/
def Chain (l : List Disc) (z w : ℂ) : Prop :=
  ∃ h : l ≠ [], l.IsChain (fun i j => (inner i ∩ inner j).Nonempty) ∧ z ∈ inner (l.head h) ∧ w ∈ inner (l.getLast h)

end IGBlueprint.Root80_5.CW

end

end

end

end

end

end

end

end
