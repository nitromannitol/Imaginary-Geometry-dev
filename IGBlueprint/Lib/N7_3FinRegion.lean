import IGBlueprint.Lib.N4_5ConditionalAll

/-!
# Node 7.3: the field law in a region that survives to the end of the path

A region of a stage (`EndMean`) is a connected open piece `D` of the complement of the completed
trace that no hull swallows before the lifetime and on which the stage means converge, locally
uniformly, to a function `m` as the time increases to the lifetime. Conditionally on the completed
path the field in such a region is a zero-boundary field around `m` (`region_law`), for *every*
region of the stage at once. Two regions are used later: the complement of the hull at a finite
lifetime, and the last pocket of a path with infinite lifetime.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5L
open IGBlueprint.Lib.N4_5ZR IGBlueprint.Lib.N4_5ZQ IGBlueprint.Lib.N4_5K
open IGBlueprint.Lib.N4_5ClosingMean IGBlueprint.Lib.N4_5MeanObserve IGBlueprint.Lib.N4_5ZE
open IGBlueprint.Lib.N4_5MeanAtTime IGBlueprint.Lib.N4_5KernelMean
open LQGMetric (IsZBGFFProcess)

/-- The times strictly before `T`, increasing to `T`. -/
abbrev before (T : ℝ≥0∞) : Filter ℝ≥0 := Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] T)

/-- A connected open region of the complement of the completed trace that survives to the
lifetime, with the limit `m` of the stage means. -/
structure EndMean (k : ℝ) (w : Word) (a : Stage) (D : Window) (m : ℂ → ℝ) : Prop where
  conn : IsPreconnected (D : Set ℂ)
  sub : (D : Set ℂ) ⊆ offTr a.path
  split : IsOpen ((offTr a.path : Set ℂ) \ D)
  cont : ContinuousOn m D
  alive : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life →
    Disjoint (D : Set ℂ) (QuantumZipper.fwdHull (fun s : ℝ => a.W s.toNNReal) t)
  lim : ∀ K ⊆ (D : Set ℂ), IsCompact K →
    TendstoUniformlyOn (fun s : ℝ≥0 => N4_5W.stageMean k w a s) m (before a.life) K

theorem closing_of_alive {a : Stage} {z : ℂ} (hz : z ∈ QuantumZipper.H)
    (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life →
      z ∉ QuantumZipper.fwdHull (fun s : ℝ => a.W s.toNNReal) t) : closing a z = a.life := by
  refine min_eq_left ?_
  by_contra hlt
  have hlt := not_le.1 hlt
  obtain ⟨t, ht1, ht2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  refine h t ht2 ⟨hz, ?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  exact ht1.le

section Transfer

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
  {k : ℝ} [IsFiniteMeasure (paired k w)]

/-- The kernel mean of a test supported in a connected compact set that is alive until the end. -/
theorem ae_kernel_mean_end (hk : ordinary k) (hw : w.ready)
    (hC : SignedCoupling k w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X)
    {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    (hmono : ∀ n, S n ≤ S (n + 1)) (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life)
    (hSt : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life))
    {Z : Ω → Curve} (hZA : Measurable[⨆ n, (hS n).measurableSpace] Z)
    (hZe : ∀ᵐ ω ∂P, Z ω = (X ω).path)
    (hPair : P.map (fun ω => (Z ω, h ω)) = paired k w)
    {G : Curve → Stage} (hGm : Measurable G) (hGZ : X =ᵐ[P] G ∘ Z)
    (hGa : ∀ᵐ c ∂(paired k w).map Prod.fst, Continuous (G c).W)
    (Φ : HTest) {K : Set ℂ} (hK : IsCompact K) (hKp : IsPreconnected K) (hKH : K ⊆ H)
    {z₀ : ℂ} (hz₀ : z₀ ∈ K) (hΦ : tsupport Φ ⊆ K) :
    ∀ᵐ c ∂(paired k w).map Prod.fst, K ⊆ (offTr c : Set ℂ) → closing (G c) z₀ = (G c).life →
      ∃ s : ℕ → ℝ≥0, (∀ n, (s n : ℝ≥0∞) < (G c).life) ∧
        Tendsto (fun n => (s n : ℝ≥0∞)) atTop (𝓝 (G c).life) ∧
        Tendsto (fun n => pairAtTime k w Φ (G c, s n)) atTop (𝓝 (kernelMean k w Φ c)) := by
  have : IsProbabilityMeasure P := hC.1
  have hle : (⨆ n, (hS n).measurableSpace) ≤ mΩ := iSup_le fun n => (hS n).measurableSpace_le
  have hZm := hZA.mono hle le_rfl
  have hhm := hC.2.1.2.1
  have hZlaw : P.map Z = (paired k w).map Prod.fst := by
    rw [← hPair, Measure.map_map measurable_fst (hZm.prodMk hhm)]
    rfl
  have hFD := N4_5EndChord.driveInfo_le_chord_null hXm r hZm hGm hGZ
  obtain ⟨τ, hτ, hτlim, hlimit⟩ := N4_5CompactMeanLimit.exists_compact_mean_limit hk hw hC hXm hfg r
    hS hmono hSl hSt Φ hK hKp hKH hz₀ hΦ
  choose TS hTS hTSe using fun n => N4_5StopRead.exists_stop_read hFD (hS n)
  let L : Curve → ℝ≥0∞ := fun c => (G c).life
  have hLm : Measurable L :=
    (N2_3.measurable_drive_life.comp N2_3.measurable_toDrive).comp hGm
  let C : Curve → ℝ≥0∞ := fun c => closeObs (z₀, G c)
  have hCm : Measurable C := measurable_closeObs.comp (measurable_const.prodMk hGm)
  let A : ℕ → Curve → ℝ := fun n c => pairAtTime k w Φ (G c, (TS n c).toNNReal)
  have hAm (n : ℕ) : Measurable (A n) := (measurable_pairAtTime k w Φ).comp
    (hGm.prodMk (ENNReal.measurable_toNNReal.comp (hTS n)))
  have hULim : ∀ᵐ c ∂(paired k w).map Prod.fst,
      (∀ n, TS n c < L c) ∧ Tendsto (fun n => TS n c) atTop (𝓝 (L c)) := by
    rw [← hZlaw]
    have hm : MeasurableSet {c | (∀ n, TS n c < L c) ∧
        Tendsto (fun n => TS n c) atTop (𝓝 (L c))} := by
      rw [ofPred_and, ofPred_forall]
      exact (MeasurableSet.iInter fun n => measurableSet_lt (hTS n) hLm).inter
        (measurableSet_tendsto_fun (l := atTop) hTS hLm)
    refine (ae_map_iff hZm.aemeasurable hm).2 ?_
    filter_upwards [hGZ, ae_all_iff.2 hTSe, ae_all_iff.2 hSl, hSt] with ω he hs h1 h2
    change X ω = G (Z ω) at he
    have e : L (Z ω) = (X ω).life := by simp only [L, ← he]
    simp only [e, hs]
    exact ⟨h1, h2⟩
  have hi := N4_5T.integrable_eval hC Φ
  have hJ := (N4_5EndChord.condExp_end_eq_chord hk hw hC hXm hfg r hS hZA hZe hi).trans
    (condExp_kernelMean hZm hhm hPair Φ hi)
  have hALim : ∀ᵐ c ∂(paired k w).map Prod.fst, K ⊆ (offTr c : Set ℂ) → C c = L c →
      Tendsto (fun n => A n c) atTop (𝓝 (kernelMean k w Φ c)) := by
    rw [← hZlaw]
    have hm : MeasurableSet {c : Curve | K ⊆ (offTr c : Set ℂ) → C c = L c →
        Tendsto (fun n => A n c) atTop (𝓝 (kernelMean k w Φ c))} := by
      have e : {c : Curve | K ⊆ (offTr c : Set ℂ) → C c = L c →
          Tendsto (fun n => A n c) atTop (𝓝 (kernelMean k w Φ c))} =
          {c | K ⊆ (offTr c : Set ℂ)}ᶜ ∪ ({c | C c = L c}ᶜ ∪
          {c | Tendsto (fun n => A n c) atTop (𝓝 (kernelMean k w Φ c))}) := by
        ext c; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
      rw [e]
      exact (N4_5ZV.measurableSet_compact_subset_offTr hK).compl.union
        ((measurableSet_eq_fun hCm hLm).compl.union
        (measurableSet_tendsto_fun (l := atTop) hAm (measurable_kernelMean Φ)))
    refine (ae_map_iff hZm.aemeasurable hm).2 ?_
    filter_upwards [hlimit, hZe, hGZ, hJ, hfg, ae_all_iff.2 hTSe] with ω hl he hg hj hf hs hKT hCL
    have hKT' : K ⊆ H \ (X ω).path.finiteTrace := by rwa [← he]
    have h := hl hKT'
    rw [hj] at h
    change X ω = G (Z ω) at hg
    have hcl : closing (X ω) z₀ = (X ω).life := by
      have h1 : closeObs (z₀, G (Z ω)) = (G (Z ω)).life := hCL
      rw [← hg] at h1
      rwa [closeObs_eq hf.1.1 (hKH hz₀)] at h1
    refine h.congr fun n => ?_
    rw [ite_eq_right (by rw [hcl]; exact lt_irrefl _), ← hs n]
    simp only [A, ← hg]
  filter_upwards [hULim, hALim, hGa] with c h1 h2 hf hKT hcl
  have e (n : ℕ) : ((TS n c).toNNReal : ℝ≥0∞) = TS n c := ENNReal.coe_toNNReal (ne_top_of_lt (h1.1 n))
  refine ⟨fun n => (TS n c).toNNReal, fun n => by rw [e]; exact h1.1 n, ?_, ?_⟩
  · simp only [e]; exact h1.2
  · refine h2 hKT ?_
    change closeObs (z₀, G c) = (G c).life
    rw [closeObs_eq hf (hKH hz₀), hcl]

end Transfer

/-- The mean at the end of a test supported in a surviving region. -/
theorem kernelMean_region {k : ℝ} {w : Word} [IsFiniteMeasure (paired k w)] {a : Stage}
    (hf : a.toDrive.frozen w) (htr : a.toDrive.transports w) (hW0 : a.W 0 = 0) {D : Window}
    {m : ℂ → ℝ} (hD : EndMean k w a D m) (Φ : HTest) (hΦ : tsupport Φ ⊆ D) {s : ℕ → ℝ≥0}
    (hs : ∀ n, (s n : ℝ≥0∞) < a.life) (hlim : Tendsto (fun n => (s n : ℝ≥0∞)) atTop (𝓝 a.life))
    {v : ℝ} (hv : Tendsto (fun n => pairAtTime k w Φ (a, s n)) atTop (𝓝 v)) :
    v = ∫ z, m z * Φ z := by
  have hsb : Tendsto s atTop (before a.life) := by
    rw [tendsto_comap_iff]
    exact tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hs⟩
  have hcW := hf.1.comp continuous_real_toNNReal
  have hDH : (D : Set ℂ) ⊆ QuantumZipper.H := hD.sub.trans (offTr_sub _)
  have h1 : Tendsto (fun n => ∫ z, N4_5W.stageMean k w a (s n) z * Φ z) atTop
      (𝓝 (∫ z, m z * Φ z)) := by
    refine N4_5ZM.tendsto_pair Φ (Eventually.of_forall fun n => ?_) (hD.cont.mono hΦ) ?_
    · exact N4_5ZM.continuousOn_stageMean k w hcW hW0 (s n) (hΦ.trans hDH) fun x hx h =>
        Set.disjoint_left.1 (hD.alive (s n) (hs n)) (hΦ hx) h
    · intro u hu
      exact hsb.eventually (hD.lim _ hΦ Φ.hasCompactSupport u hu)
  refine tendsto_nhds_unique hv (h1.congr fun n => ?_)
  exact (pairAtTime_eq hf htr (hs n) Φ ((hD.alive (s n) (hs n)).mono_left hΦ)).symm

end IGBlueprint.Lib.N7_3Fin
