import IGBlueprint.Lib.N80_5FinFasPre

/-!
# Node 80.5: `ExteriorExitFromF`

The text of `exteriorExit_of_coupled` (`N80_5FinJnExc5`, from the other group's `80.5/RootExitCoupled.lean`) up to the choice
of the path from the first cut; then the ray is turned (`LiftChoice`) and the field is shifted (`prescription_shift`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N80_5FinFas

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5
  IGBlueprint.Lib.N80_5FinFix
open scoped NNReal ENNReal Real Classical

/-- **`ExteriorExitFromF`**: the proof of `exteriorExit_of_coupled`, with the ray chosen from the first cut turned to the right
lift by `LiftChoice`, and the field and its mean moved by the remainder `twist`. -/
theorem exteriorExit_of_coupledF (p : PairParameters) : ExteriorExitFromF p := by
  intro hEdge hC hTw hLf hE
  intro M hM hm s μ hs R hR ζ hζ L hL hRL hfib
  obtain ⟨R', hR', ⟨ζ', hζ'⟩, hTfield, hTgrow, hTC⟩ := hC M hM hm s μ hs R hR ζ hζ
  have hμ : ∀ n, IsProbabilityMeasure (μ n) := fun n => (hs.2.2.1 n).1
  have : Nonempty AnnularCut := by
    have := hμ 0
    exact nonempty_of_isProbabilityMeasure (μ 0)
  have : Nonempty (markedHistory M) := ⟨(fun _ => Classical.arbitrary _, 0)⟩
  have hx : ∀ k, Measurable (fun x : markedHistory M => x.1 k) := fun k =>
    (measurable_pi_apply k).comp measurable_fst
  -- the laws of the cuts are sigma-finite, and the slope is measurable for them
  have hν : ∀ m, SigmaFinite (removeSelection p (μ m)) := by
    intro m
    refine Measure.sigmaFinite_of_countable
      (S := range fun k : ℕ => {J : AnnularCut | |J.slope p| ≤ (k : ℝ)}) (countable_range _) ?_ ?_
    · rintro _ ⟨k, rfl⟩
      exact (hR.1 m).2.1 k
    · rw [sUnion_range]
      refine iUnion_eq_univ_iff.2 fun J => ?_
      obtain ⟨k, hk⟩ := exists_nat_ge (|J.slope p|)
      exact ⟨k, hk⟩
  have hcutμ : ∀ m, ∀ᵐ I ∂μ m, I.marked ∧ I.outer = M := fun m =>
    (hs.2.2.1 m).2.mono fun I h => ⟨h.1, h.2.2.1⟩
  have hac : ∀ m, removeSelection p (μ m) ≪ μ m := fun m => withDensity_absolutelyContinuous _ _
  have hcut : ∀ m, ∀ᵐ I ∂removeSelection p (μ m), I.marked ∧ I.outer = M := fun m =>
    (hac m).ae_le (hcutμ m)
  have hsm : ∀ m, AEMeasurable (fun I : AnnularCut => I.slope p) (removeSelection p (μ m)) := by
    intro m
    have := hμ m
    exact (xc_slope_aemeasurable hEdge p M (μ m) (hcutμ m)).mono_ac (hac m)
  set g : ℕ → AnnularCut → ℝ := fun m => (hsm m).mk _ with hgdef
  have hgm : ∀ m, Measurable (g m) := fun m => (hsm m).measurable_mk
  have hg : ∀ m, ∀ᵐ I ∂removeSelection p (μ m), I.slope p = g m I := fun m => (hsm m).ae_eq_mk
  set c0 : markedHistory M → ℝ := fun x => limUnder atTop (fun m => g m (x.1 m)) with hc0def
  have hc0 : Measurable c0 := xc_limit_measurable fun m => (hgm m).comp (hx m)
  obtain ⟨hRa, hRz⟩ := xc_entrance_facts p M s μ g hgm hg R hR ζ ⟨hζ.1, hζ.2.1⟩
  obtain ⟨hRa', hRz'⟩ := xc_entrance_facts p M s μ g hgm hg R' hR' ζ' hζ'
  have hjoint : ∀ n, R.map (fun x => (x.1 n, c0 x)) = R'.map (fun x => (x.1 n, c0 x)) := fun n =>
    xc_joint p M s μ hν g hgm R R' hR hR' (hRa.mono fun x h => h.2) (hRa'.mono fun x h => h.2) n
  have hzz : ζ' = ζ := by
    have h := congrArg (fun m => m.map Prod.snd) (hjoint 0)
    rw [Measure.map_map measurable_snd ((hx 0).prodMk hc0),
      Measure.map_map measurable_snd ((hx 0).prodMk hc0)] at h
    exact (hRz'.symm.trans h.symm).trans hRz
  subst hzz
  -- the law of the slope is sigma-finite
  have hLp : ∀ c, IsProbabilityMeasure (L c) := fun c => hL.isProbabilityMeasure c
  have hζσ : SigmaFinite ζ' := by
    set S : ℕ → Set (markedHistory M) := fun k => {x | |g 0 (x.1 0)| ≤ (k : ℝ)} with hS
    have hSm : ∀ k, MeasurableSet (S k) := fun k =>
      measurableSet_le ((hgm 0).comp (hx 0)).abs measurable_const
    have hSf : ∀ k, R (S k) ≠ ⊤ := by
      intro k
      have h1 : R (S k) = removeSelection p (μ 0) {J | |g 0 J| ≤ (k : ℝ)} := by
        have e1 : R.map (fun x => x.1 0) = removeSelection p (μ 0) := (hR.1 0).1
        rw [← e1, Measure.map_apply (hx 0)
          (measurableSet_le (hgm 0).abs measurable_const)]
        rfl
      have h2 : removeSelection p (μ 0) {J | |g 0 J| ≤ (k : ℝ)}
          = removeSelection p (μ 0) {J | |J.slope p| ≤ (k : ℝ)} := by
        refine measure_congr ?_
        filter_upwards [hg 0] with J hJ
        show (|g 0 J| ≤ (k : ℝ)) = (|J.slope p| ≤ (k : ℝ))
        rw [hJ]
      rw [h1, h2]
      exact ((hR.1 0).2.1 k).ne
    refine Measure.sigmaFinite_of_countable
      (S := range fun k => {c | (2⁻¹ : ℝ≥0∞) ≤ L c (S k)}) (countable_range _) ?_ ?_
    · rintro _ ⟨k, rfl⟩
      have h := mul_meas_ge_le_lintegral (μ := ζ') (L.measurable_coe (hSm k)) (2⁻¹ : ℝ≥0∞)
      rw [← Measure.bind_apply (hSm k) L.measurable.aemeasurable, ← hRL] at h
      refine lt_top_iff_ne_top.2 fun htop => ?_
      rw [htop, ENNReal.mul_top (by simp)] at h
      exact hSf k (top_le_iff.1 h)
    · rw [sUnion_range]
      refine iUnion_eq_univ_iff.2 fun c => ?_
      have hmono : Monotone S := fun i j hij x (h : |g 0 (x.1 0)| ≤ (i : ℝ)) =>
        show |g 0 (x.1 0)| ≤ (j : ℝ) from le_trans h (Nat.cast_le.2 hij)
      have hU : (⋃ k, S k) = univ := iUnion_eq_univ_iff.2 fun x => by
        obtain ⟨k, hk⟩ := exists_nat_ge (|g 0 (x.1 0)|)
        exact ⟨k, hk⟩
      have ht := tendsto_measure_iUnion_atTop (μ := L c) hmono
      have := hLp c
      rw [hU, measure_univ] at ht
      obtain ⟨k, hk⟩ := (ht.eventually_const_lt
        (show (2⁻¹ : ℝ≥0∞) < 1 from ENNReal.inv_lt_one.2 (by norm_num : (1 : ℝ≥0∞) < 2))).exists
      exact ⟨k, hk.le⟩
  -- the fibres of the given law sit on their slope
  have hfibL : ∀ᵐ c ∂ζ', ∀ᵐ x ∂L c, c0 x = c := by
    have h0 : ∀ᵐ x ∂ R, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 (c0 x)) := by
      filter_upwards [hRa] with x h
      have e : (fun m => (x.1 m).slope p) = fun m => g m (x.1 m) := funext h.1
      rw [e]; exact h.2
    rw [hRL] at h0
    filter_upwards [ae_bind_fibre ζ' L h0, hfib] with c h1 h2
    filter_upwards [h1, h2.2.1] with x a b
    exact tendsto_nhds_unique a b
  -- the fibres of the coupled law
  have : SigmaFinite (R'.map c0) := by rw [hRz']; exact hζσ
  obtain ⟨L', hL', hRL', hfibL'⟩ := xc_exists_fibres R' hc0
  rw [hRz'] at hRL' hfibL'
  have hLp' : ∀ c, IsProbabilityMeasure (L' c) := fun c => hL'.isProbabilityMeasure c
  have hlam : ∀ᵐ c ∂ζ', ∀ n, (L c).map (fun x => x.1 n) = (L' c).map (fun x => x.1 n) := by
    refine ae_all_iff.2 fun n => ?_
    refine xc_fibre_law ζ' L L' hc0 hfibL hfibL' (hx n) ?_
    rw [← hRL, ← hRL']; exact hjoint n
  have hcutL' : ∀ᵐ c ∂ζ', ∀ n, ∀ᵐ a ∂(L' c).map (fun x => x.1 n), a.marked ∧ a.outer = M := by
    refine ae_all_iff.2 fun n => ?_
    refine xc_ae_map_fibre ζ' L' (hx n) ?_
    rw [← hRL', (hR'.1 n).1]; exact hcut n
  -- the tail of the cuts from `n` on
  set T : ℕ → markedHistory M → (ℕ → AnnularCut) := fun n x k => x.1 (n + k) with hTdef
  have hTm : ∀ n, Measurable (T n) := fun n => Measurable.of_eval fun k => hx (n + k)
  set φ : ℕ → (ℕ → AnnularCut) → ℝ := fun n t => limUnder atTop (fun k => g (n + k) (t k)) with hφdef
  have hφm : ∀ n, Measurable (φ n) := fun n =>
    xc_limit_measurable fun k => (hgm (n + k)).comp (measurable_pi_apply k)
  have hφR : ∀ᵐ x ∂ R', ∀ n, φ n (T n x) = c0 x := by
    filter_upwards [hRa'] with x h
    intro n
    have h1 : Tendsto (fun k => g (n + k) (x.1 (n + k))) atTop (𝓝 (c0 x)) := by
      have h2 := h.2.comp (tendsto_add_atTop_nat n)
      refine h2.congr fun k => ?_
      show g (k + n) (x.1 (k + n)) = g (n + k) (x.1 (n + k))
      rw [Nat.add_comm]
    exact h1.limUnder_eq
  have hφL : ∀ᵐ c ∂ζ', ∀ n, ∀ᵐ x ∂L' c, φ n (T n x) = c := by
    refine ae_all_iff.2 fun n => ?_
    have h0 : ∀ᵐ x ∂ζ'.bind L', φ n (T n x) = c0 x := by
      rw [← hRL']; exact hφR.mono fun x h => h n
    filter_upwards [ae_bind_fibre ζ' L' h0, hfibL'] with c h1 h2
    filter_upwards [h1, h2] with x a b
    exact a.trans b
  have hfield : ∀ n, ∀ᵐ c ∂ζ', Conditional (L' c) (fun x => x.1 n) id
      (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p)) := by
    intro n
    obtain ⟨K, hK, hQ⟩ := hTfield n
    have hK' : Given (ζ'.bind L') (T n) id K := hRL' ▸ hK
    obtain ⟨K1, hK1m, hae, hgiv⟩ := xc_given_fibre ζ' L' (hTm n) measurable_id (hφm n)
      (hφL.mono fun c h => h n) hK'
    have hP : ∀ᵐ t ∂(ζ'.bind L').map (T n), HasLawOn (K1 t)
        (fun x => restrictField (t 0).window x.2) ((t 0).gaussian p) := by
      rw [← hRL'] at hae ⊢
      filter_upwards [hQ, hae] with t h1 h2
      rw [h2]; exact h1
    filter_upwards [hgiv, xc_ae_map_fibre ζ' L' (hTm n) hP, hcutL'] with c h1 h2 h3
    have := hLp' c
    obtain ⟨K2, hK2, hK2a⟩ := xc_given_tower (L' c) (hTm n) measurable_id
      (e := fun t => t 0) (measurable_pi_apply 0) K1 h1 h2
    refine ⟨K2, hK2, ?_⟩
    have h3' : ∀ᵐ a ∂(L' c).map (fun x => (T n x) 0), a.marked ∧ a.outer = M := h3 n
    have goal : ∀ᵐ a ∂(L' c).map (fun x => (T n x) 0),
        HasLawOn (K2 a) (fun x => restrictField a.window x.2) (a.gaussian p) := by
      filter_upwards [hK2a, h3'] with a ha haM
      obtain ⟨σ, hσ, e, hσa⟩ := ha
      have hf : Measurable (fun y : markedHistory M => restrictField a.window y.2) :=
        (IGBlueprint.Lib.N2_3R.measurable_restrictField
          (xc_cut_window M haM.1 haM.2).2).comp measurable_snd
      refine ⟨hf.aemeasurable, ?_⟩
      rw [e]
      refine xc_bind_map_const σ K1 hf ?_
      filter_upwards [hσa] with t ht
      rw [← ht.1]; exact ht.2.2
    exact goal
  have hgrow : ∀ i n, i < n → ∀ᵐ c ∂ζ', Given (L' c) (fun x => x.1 n) (fun x => x.1 i)
      (fun J => J.growthLaw p (s i)) := by
    intro i n hin
    have hK' : Given (ζ'.bind L') (T n) (fun x => x.1 i) (fun t => (t 0).growthLaw p (s i)) :=
      hRL' ▸ hTgrow i n hin
    obtain ⟨K1, hK1m, hae, hgiv⟩ := xc_given_fibre ζ' L' (hTm n) (hx i) (hφm n)
      (hφL.mono fun c h => h n) hK'
    filter_upwards [hgiv, xc_ae_map_fibre ζ' L' (hTm n) hae] with c h1 h2
    have := hLp' c
    obtain ⟨K2, hK2, hK2a⟩ := xc_given_tower (L' c) (hTm n) (hx i)
      (e := fun t => t 0) (measurable_pi_apply 0) K1 h1 h2
    have goal : ∀ᵐ a ∂(L' c).map (fun x => (T n x) 0), a.growthLaw p (s i) = K2 a := by
      filter_upwards [hK2a] with a ha
      obtain ⟨σ, hσ, e, hσa⟩ := ha
      have h := xc_bind_map_const σ K1 measurable_id (m := a.growthLaw p (s i))
        (by
          filter_upwards [hσa] with t ht
          rw [Measure.map_id, ht.2, ht.1])
      rw [Measure.map_id] at h
      rw [e, h]
    exact xc_given_congr hK2 goal
  have htail : ∀ n, ∀ᵐ c ∂ζ', Conditional (L' c) (fun x => fun k => x.1 (n + 1 + k))
      (fun x => (x.1 n, x.2))
      (fun T Q => HasLawOn Q (fun y => (y.1, restrictField (T 0).window y.2))
        (((T 0).gaussian p).map (fun h => ((T 0).unselectedGrowth p (s n) h, h)))) := by
    intro n
    exact xc_cond_fibre ζ' L' (hTm (n + 1)) ((hx n).prodMk measurable_snd) (hφm (n + 1))
      (hφL.mono fun c h => h (n + 1)) (hRL' ▸ hTC n)
  have hfib' : ∀ᵐ c ∂ζ', IsProbabilityMeasure (L' c) ∧
      (∀ᵐ x ∂L' c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L' c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L' c) (fun x => x.1 n) (fun x => x.1 i)
        (fun J => J.growthLaw p (s i))) ∧
      TailCoupled p M s (L' c) := by
    have h0 : ∀ᵐ x ∂ζ'.bind L', Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 (c0 x)) := by
      rw [← hRL']
      filter_upwards [hRa'] with x h
      have e : (fun m => (x.1 m).slope p) = fun m => g m (x.1 m) := funext h.1
      rw [e]; exact h.2
    have hgrow' : ∀ᵐ c ∂ζ', ∀ i n, i < n → Given (L' c) (fun x => x.1 n) (fun x => x.1 i)
        (fun J => J.growthLaw p (s i)) := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => ?_
      by_cases h : i < n
      · exact (hgrow i n h).mono fun c hc _ => hc
      · exact ae_of_all _ fun c hc => absurd hc h
    filter_upwards [ae_bind_fibre ζ' L' h0, hfibL', ae_all_iff.2 hfield, hgrow',
      ae_all_iff.2 htail] with c h1 h2 h3 h4 h5
    refine ⟨hLp' c, ?_, h3, h4, h5⟩
    filter_upwards [h1, h2] with x a b
    rw [← b]; exact a
  have hfib'' := hfib'.mono fun c h => (⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩ :
    IsProbabilityMeasure (L' c) ∧
      (∀ᵐ x ∂L' c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L' c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L' c) (fun x => x.1 n) (fun x => x.1 i)
        (fun J => J.growthLaw p (s i))))
  have h1 := fieldExtend_of p M hM hm s μ hs R' hR' ζ' hζ' L' hL' hRL' hfib''
  have h2 := hE M hM hm s μ hs R' hR' ζ' hζ' L' hL' hRL' hfib''
    (hfib'.mono fun c h => h.2.2.2.2)
  have h4 := hLf M hM hm s μ hs R' hR' ζ' hζ' L' hL' hRL' hfib''
    (hfib'.mono fun c h => h.2.2.2.2)
  have h3 := pathDescent_of p M hM hm s μ hs R' hR' ζ' hζ' L' hL' hRL' hfib''
  -- the regions increase and fill the punctured region
  have hreg : ∀ (R : Measure (markedHistory M)), unselectedEntrance p M s μ R →
      ∀ᵐ x ∂ R, Monotone (fun n => (x.1 n).region) ∧ (⋃ n, (x.1 n).region) = M.region \ {pt 0} := by
    intro R hR
    have ho : ∀ᵐ x ∂ R, ∀ n, (x.1 n).marked ∧ (x.1 n).outer = M := by
      refine ae_all_iff.2 fun n => ae_of_ae_map (f := fun x : markedHistory M => x.1 n)
        (p := fun I => I.marked ∧ I.outer = M) (hx n).aemeasurable ?_
      rw [(hR.1 n).1]; exact hcut n
    filter_upwards [ho, hR.2.2.1] with x h1 h2
    refine ⟨monotone_nat_of_le_succ fun n => ?_, h2.2.1⟩
    have hsub : (x.1 (n + 1)).stub.trace ⊆ (x.1 n).stub.trace := by
      exact IGBlueprint.Lib.N36_3.trace_prefix_subset (h2.2.2 n (n + 1) (Nat.lt_succ_self n)).1
    intro z hz
    refine ⟨?_, fun hf => hz.2 fun hc => hf ?_⟩
    · have h := hz.1
      rw [(h1 n).2] at h
      rw [(h1 (n + 1)).2]; exact h
    · exact connectedComponentIn_mono pole (compl_subset_compl.2 hsub) hc
  have hregL : ∀ᵐ c ∂ζ', ∀ᵐ x ∂L c, Monotone (fun n => (x.1 n).region) ∧
      (⋃ n, (x.1 n).region) = M.region \ {pt 0} := by
    refine ae_bind_fibre ζ' L ?_
    rw [← hRL]; exact hreg R hR
  have hregL' : ∀ᵐ c ∂ζ', ∀ᵐ x ∂L' c, Monotone (fun n => (x.1 n).region) ∧
      (⋃ n, (x.1 n).region) = M.region \ {pt 0} := by
    refine ae_bind_fibre ζ' L' ?_
    rw [← hRL']; exact hreg R' hR'
  filter_upwards [hfib, hfib', hlam, hregL, hregL', h1, h2, h3, h4, hcutL'] with c hc hc' hl hr hr'
    hc1 hc2 hc3 hc4 hcc
  intro hlaw V a hV ha haP
  have := hLp c
  have := hLp' c
  -- the field off the centre
  have hfl : (L c).map (fun x => x.2) = (L' c).map (fun x => x.2) := by
    refine xc_field_law p M (L c) (L' c) hl (fun n => ?_) hc.2.2.1 hc'.2.2.1 hr hr'
    rw [hl n]; exact hcc n
  have hlaw' : HasLawOn (L' c) (fun x => M.diskFieldAtZero p x.2)
      ((M.regularDisk p c).map (restrictField (win (D \ {0})))) := by
    obtain ⟨G, hG, hGa⟩ := xc_section (L c) (f := fun x : markedHistory M => x.2) measurable_snd
      (v := fun x => M.diskFieldAtZero p x.2) hlaw.1
      (Good := fun h w => w = M.diskFieldAtZero p h) (ae_of_all _ fun _ => rfl)
    have e : ∀ (m : Measure (markedHistory M)), m.map (fun x => x.2) = (L c).map (fun x => x.2) →
        (fun x => M.diskFieldAtZero p x.2) =ᵐ[m] fun x => G x.2 := by
      intro m hm
      rw [← hm] at hGa
      filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hGa] with x h
      exact h.symm
    refine ⟨(hG.comp measurable_snd).aemeasurable.congr (e (L' c) hfl.symm).symm, ?_⟩
    rw [Measure.map_congr (e (L' c) hfl.symm), ← hlaw.2, Measure.map_congr (e (L c) rfl)]
    have m1 : (L' c).map (fun x => G x.2) = ((L' c).map (fun x => x.2)).map G :=
      (Measure.map_map hG measurable_snd).symm
    have m2 : (L c).map (fun x => G x.2) = ((L c).map (fun x => x.2)).map G :=
      (Measure.map_map hG measurable_snd).symm
    rw [m1, m2, hfl]
  -- the path, chosen again from the first cut alone
  set Good : AnnularCut → IGBlueprint.Lib.N21_2.PlaneCode → Prop := fun I code =>
    (IGBlueprint.Lib.N21_2.decodePlane code).stoppedAt V ∧
    (IGBlueprint.Lib.N21_2.decodePlane code).canonicalTo
      ((IGBlueprint.Lib.N21_2.decodePlane code).exitTime V) ∧
    (∀ s ≤ (IGBlueprint.Lib.N21_2.decodePlane code).exitTime V,
      (IGBlueprint.Lib.N21_2.decodePlane code).η s = I.geometricRay.η s) ∧
    ∃ s ≤ I.time, I.geometricRay.η s ∉ points V with hGood
  have hdec : ∀ᵐ x ∂L c, IGBlueprint.Lib.N21_2.decodePlane
      (IGBlueprint.Lib.N21_2.encodePlane (a x)) = a x := by
    filter_upwards [haP] with x h
    exact IGBlueprint.Lib.N21_2.decodePlane_encode
      (stopped_mem_planeCont h.1 ⟨h.2.1.1, h.2.1.2.1⟩)
  have hv : AEMeasurable (fun x => IGBlueprint.Lib.N21_2.encodePlane (a x)) (L c) :=
    IGBlueprint.Lib.N21_2.measurable_encodePlane.comp_aemeasurable ha
  have : Nonempty IGBlueprint.Lib.N21_2.PlaneCode :=
    ⟨IGBlueprint.Lib.N21_2.encodePlane default⟩
  have hGoodL : ∀ᵐ x ∂L c, Good (x.1 0) (IGBlueprint.Lib.N21_2.encodePlane (a x)) := by
    filter_upwards [haP, hdec] with x h e
    simp only [hGood, e]
    exact h
  obtain ⟨G, hG, hGa⟩ := xc_section (L c) (hx 0) hv (Good := Good) hGoodL
  set a' : markedHistory M → PlaneRay := fun x => IGBlueprint.Lib.N21_2.decodePlane (G (x.1 0))
    with ha'def
  have ha'm : Measurable a' := IGBlueprint.Lib.N21_2.measurable_decodePlane.comp (hG.comp (hx 0))
  have haP' : ∀ᵐ x ∂L' c, (a' x).stoppedAt V ∧ (a' x).canonicalTo ((a' x).exitTime V) ∧
      (∀ s ≤ (a' x).exitTime V, (a' x).η s = ((x.1 0).geometricRay).η s) ∧
      ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V := by
    rw [hl 0] at hGa
    exact ae_of_ae_map (hx 0).aemeasurable hGa
  have hrayQ : Measurable rayQ :=
    Measurable.of_eval fun r => N22_1Fin.measurable_rayη (r : ℝ)
  have hpath : (L c).map (fun x => rayQ (a x)) = (L' c).map (fun x => rayQ (a' x)) := by
    set F : AnnularCut → ℚ → ℂ := fun I => rayQ (IGBlueprint.Lib.N21_2.decodePlane (G I)) with hF
    have hFm : Measurable F := hrayQ.comp (IGBlueprint.Lib.N21_2.measurable_decodePlane.comp hG)
    have h1 : (fun x => rayQ (a x)) =ᵐ[L c] fun x => F (x.1 0) := by
      filter_upwards [haP, ae_of_ae_map (hx 0).aemeasurable hGa] with x h h'
      have e := xc_stopped_η h.1 h'.1 h.2.2.1 h'.2.2.1
      show rayQ (a x) = rayQ _
      funext r
      exact congrFun e r
    have m1 : (L c).map (fun x => F (x.1 0)) = ((L c).map (fun x => x.1 0)).map F :=
      (Measure.map_map hFm (hx 0)).symm
    have m2 : (L' c).map (fun x => F (x.1 0)) = ((L' c).map (fun x => x.1 0)).map F :=
      (Measure.map_map hFm (hx 0)).symm
    have h2 : (fun x => rayQ (a' x)) = fun x => F (x.1 0) := rfl
    rw [Measure.map_congr h1, h2, m1, m2, hl 0]
  obtain ⟨m, H, hU, hH, hG', hres⟩ := hc1 hlaw'
  have haa : AEMeasurable a' (L' c) := ha'm.aemeasurable
  -- the ray is turned to the right lift
  obtain ⟨k, hk, hkL⟩ := hc4 hlaw' V a' hV haa haP'
  have hta : AEMeasurable (fun x => (a' x).addIndex (k x)) (L' c) :=
    (N26_1.measurable_addIndex.comp (ha'm.prodMk hk)).aemeasurable
  have htP : ∀ᵐ x ∂L' c, ((a' x).addIndex (k x)).stoppedAt V ∧
      ((a' x).addIndex (k x)).canonicalTo (((a' x).addIndex (k x)).exitTime V) ∧
      (∀ s ≤ ((a' x).addIndex (k x)).exitTime V, ((a' x).addIndex (k x)).η s = ((x.1 0).geometricRay).η s) ∧
      ∃ s ≤ (x.1 0).time, ((x.1 0).geometricRay).η s ∉ points V := by
    filter_upwards [haP'] with x h
    have h5 := turned (k x) ⟨h.1, h.2.1⟩
    exact ⟨h5.1, h5.2, h.2.2.1, h.2.2.2⟩
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := prescription_shift (p.seed c) (L' c) hta hH hU (hTw M hM) hG'
    (hc3 hlaw' V _ hV hta htP) fun τ hτ => hc2 hlaw' V _ hV hta htP hkL m H hU hH hG' hres τ hτ
  exact ⟨_, J, hJ1, hJ2, hJ3.trans hpath.symm⟩

end IGBlueprint.Lib.N80_5FinFas

end
