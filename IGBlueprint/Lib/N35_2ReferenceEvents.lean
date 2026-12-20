import IGBlueprint.Lib.N35_2ReferenceCollar
import IGBlueprint.Lib.N35_2AntipodalBoost
import IGBlueprint.Lib.N21_1PairCodeIntegrals
import IGBlueprint.Lib.N20_1RadialConvergence
import IGBlueprint.Lib.GapPath
import IGBlueprint.Lib.N21_1DiskPoissonRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N20_2 IGBlueprint.Lib.N20_1Z
open IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.OneLaw IGBlueprint.Lib.OneRad

theorem large_increasing_event {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Set Ω} (hm : Monotone S)
    (hfull : ∀ᵐ x ∂P, ∃ n, x ∈ S n) {p : ℝ≥0∞} (hp : p<1) :
    ∃ n, p≤P (S n) := by
  have hU : P (⋃ n, S n)=1 := by
    rw [←measure_univ (μ := P)]
    apply le_antisymm (measure_mono (subset_univ _))
    apply measure_mono_ae
    filter_upwards [hfull] with x hx _
    exact mem_iUnion.2 hx
  have hl := tendsto_measure_iUnion_atTop (μ := P) hm
  rw [hU] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (Ioi_mem_nhds hp)).exists
  exact ⟨n,hn.le⟩

/-- On continuous noncolliding paths the radial clock is continuous on
every compact time interval. -/
theorem continuous_collar_clock {S : Angle} (hc : Continuous S)
    (hS : ∀ t,S t∈Ioo 0 (2*π)) :
    Continuous (fun t : ℝ≥0 => Real.sin (S t/2)*Real.exp (atr S t/16)) := by
  have hsin : Continuous (fun t : ℝ=>Real.sin (S t.toNNReal/2)) :=
    Real.continuous_sin.comp ((hc.comp continuous_real_toNNReal).div_const 2)
  have hpos (u : ℝ) : 0<Real.sin (S u.toNNReal/2) :=
    sin_half_pos (hS _)
  have hd : Continuous (fun u : ℝ=>1/(2*Real.sin (S u.toNNReal/2)^2)) :=
    continuous_const.div (continuous_const.mul (hsin.pow 2)) (fun u=> (mul_pos (by norm_num : (0:ℝ)<2) (pow_pos (hpos u) 2)).ne')
  have hA : Continuous (atr S) := intervalIntegral.continuous_primitive (μ := volume) (fun a b => hd.intervalIntegrable a b) 0
  exact (Real.continuous_sin.comp (hc.div_const 2)).mul (Real.continuous_exp.comp ((hA.comp NNReal.continuous_coe).div_const 16))

theorem grid_zero_closed {S : Set ℝ≥0} (hS : IsClosed S)
    (h : ∀ a c : ℕ, grid 0 a c ∈ S) : ∀ t, t ∈ S := by
  intro t
  have ht := tendsto_grid 0 t
  simp only [Nat.cast_zero,zero_add] at ht
  exact hS.mem_of_tendsto ht (Filter.Eventually.of_forall fun c=>h _ c)

/-- Select a deterministic collar threshold of large probability in an
actual continuous reference experiment. -/
theorem large_reference_collar {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → Angle} (hm : ∀ t, Measurable (fun x=>S x t))
    (hc : ∀ x, Continuous (S x))
    (hae : ∀ᵐ x ∂P, (∀ t, S x t∈Ioo 0 (2*π)) ∧
      ∃ c>0,∀ t : ℝ≥0,c≤Real.sin (S x t/2)*Real.exp (atr (S x) t/16)) :
    ∃ c>0, ∃ E : Set Ω, MeasurableSet E ∧ (7/8:ℝ≥0∞)≤P E ∧
      ∀ x∈E, (∀ t, S x t∈Ioo 0 (2*π)) ∧
        ∀ t : ℝ≥0,c≤Real.sin (S x t/2)*Real.exp (atr (S x) t/16) := by
  obtain ⟨N,hNsub,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  let G := Nᶜ
  have hg (x) (hx : x∈G) : (∀ t,S x t∈Ioo 0 (2*π)) ∧ ∃ c>0,∀ t : ℝ≥0,c≤Real.sin (S x t/2)*Real.exp (atr (S x) t/16) :=
    not_not.mp (fun hn => hx (hNsub hn))
  let f (x : Ω) (t : ℝ≥0) := Real.sin (S x t/2)*Real.exp (atr (S x) t/16)
  have hfm (t : ℝ≥0) : Measurable (f · t) := by
    have hSm := measurable_uncurry_of_continuous_of_measurable hc hm
    have hS' : Measurable (fun p : Ω×ℝ => S p.1 p.2.toNNReal) :=
      hSm.comp ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)
    have hA : Measurable (fun x => atr (S x) t) :=
      measurable_intervalIntegral_at (measurable_const.div (measurable_const.mul
        (((hS'.div_const 2).sin).pow_const 2))) measurable_const
    exact ((hm t).div_const 2).sin.mul ((hA.div_const 16).exp)
  let E (n : ℕ) := G ∩ {x | ∀ a c : ℕ, 1/((n:ℝ)+1)≤f x (grid 0 a c)}
  have hmE (n) : MeasurableSet (E n) := by
    apply hNm.compl.inter
    change MeasurableSet {x | ∀ a c : ℕ, 1/((n:ℝ)+1)≤f x (grid 0 a c)}
    rw [show {x | ∀ a c : ℕ, 1/((n:ℝ)+1)≤f x (grid 0 a c)} =
      ⋂ a : ℕ, ⋂ c : ℕ, {x | 1/((n:ℝ)+1)≤f x (grid 0 a c)} by ext x; simp]
    exact MeasurableSet.iInter fun a=>MeasurableSet.iInter fun c=>measurableSet_le measurable_const (hfm _)
  have hmono : Monotone E := by
    intro n m hnm x hx
    refine ⟨hx.1,fun a c=>?_⟩
    exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)).trans (hx.2 a c)
  have hG : ∀ᵐ x ∂P,x∈G := ae_iff.2 (by simpa [G] using hN0)
  have hfull : ∀ᵐ x ∂P,∃ n,x∈E n := by
    filter_upwards [hG] with x hx
    obtain ⟨c,hc0,hc'⟩ := (hg x hx).2
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hc0
    exact ⟨n,hx,fun a c=>hn.le.trans (hc' _)⟩
  obtain ⟨n,hn⟩ := large_increasing_event hmono hfull (by rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]; norm_num : (7/8:ℝ≥0∞)<1)
  refine ⟨1/((n:ℝ)+1),by positivity,E n,hmE n,hn,fun x hx=>⟨(hg x hx.1).1,?_⟩⟩
  have hf := continuous_collar_clock (hc x) (hg x hx.1).1
  exact grid_zero_closed (isClosed_le continuous_const hf) hx.2

/-- Small tip tests on a fixed finite prefix of the countable tail. -/
def prefixTail (N : ℕ) (η : ℝ) (T : ℝ≥0) : Set Radial :=
  {r | ∀ j a c : ℕ, N≤j → grid j a c≤T → ‖N20_1T.tipM (grid j a c) r.W‖≤η}

theorem measurableSet_prefixTail (N : ℕ) (η : ℝ) (T : ℝ≥0) : MeasurableSet (prefixTail N η T) := by
  unfold prefixTail
  rw [show {r : Radial | ∀ j a c : ℕ, N≤j → grid j a c≤T → ‖N20_1T.tipM (grid j a c) r.W‖≤η} =
    ⋂ j : ℕ, ⋂ a : ℕ, ⋂ c : ℕ, {r : Radial | N≤j → grid j a c≤T → ‖N20_1T.tipM (grid j a c) r.W‖≤η} by ext r; simp]
  refine MeasurableSet.iInter fun j=>MeasurableSet.iInter fun a=>MeasurableSet.iInter fun c=>?_
  by_cases hj : N≤j <;> by_cases ht : grid j a c≤T
  · simp only [hj,ht,true_implies]
    exact measurableSet_le ((N20_1T.measurable_tipM (grid j a c)).comp N20_1T.measurable_W).norm measurable_const
  all_goals simp [hj,ht]

theorem tipM_prefix {r s : Radial} {t : ℝ≥0} (hr : Continuous r.W) (hs : Continuous s.W)
    (h : EqOn r.W s.W (Iic t)) : N20_1T.tipM t r.W=N20_1T.tipM t s.W := by
  have hd (z : ℂ) : DiskSol r.W t z=DiskSol s.W t z :=
    funext fun y=>propext (diskSol_congr_driver h)
  have hdom : radialDomain r.W t=radialDomain s.W t := by ext z; simp only [radialDomain,mem_setOf_eq,hd]
  have hmap : radialMap r.W t=radialMap s.W t := by funext z; simp only [radialMap,hd]
  unfold N20_1T.tipM
  congr 1
  funext m
  simp only [N20_1T.toC_of_continuous hr,N20_1T.toC_of_continuous hs,N20_1T.psi,ContinuousMap.coe_mk]
  unfold radialInv
  rw [hdom,hmap,h (mem_Iic.2 le_rfl)]

theorem prefixTail_transfer {N : ℕ} {η : ℝ} {T : ℝ≥0} {r s : Radial}
    (hr : Continuous r.W) (hs : Continuous s.W)
    (h : ∀ t≤T,r.W t=s.W t) (hm : r∈prefixTail N η T) : s∈prefixTail N η T := by
  intro j a c hj ht
  rw [←tipM_prefix hr hs (fun t ht' => h t (ht'.trans ht))]
  exact hm j a c hj ht

theorem prefixTail_anti (N : ℕ) (η : ℝ) : Antitone (prefixTail N η) :=
  fun _ _ h _ hs j a c hj ht => hs j a c hj (ht.trans h)

theorem tail_all_horizons (N : ℕ) (η : ℝ) : (⋂ n : ℕ,prefixTail N η (n:ℝ≥0)) ⊆ Ev η := by
  intro r hr
  refine ⟨N,fun j hj a c=>?_⟩
  obtain ⟨n,hn⟩ := exists_nat_ge (grid j a c)
  exact (mem_iInter.1 hr n) j a c hj hn

/-- Compact clearance at a fixed horizon can be imposed on an event
whose probability is arbitrarily close to one. -/
theorem large_reference_band {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → Angle} (hm : ∀ t,Measurable (fun x=>S x t))
    (hc : ∀ x,Continuous (S x)) (hae : ∀ᵐ x ∂P,∀ t,S x t∈Ioo 0 (2*π))
    (T : ℝ≥0) :
    ∃ ε, 0<ε ∧ ε<π ∧ ∃ E : Set Ω,MeasurableSet E ∧ (7/8:ℝ≥0∞)≤P E ∧
      ∀ x∈E,∀ t≤T,S x t∈Icc (4*ε) (2*π-4*ε) := by
  let ε (n : ℕ) := 1/((n:ℝ)+4)
  have hε (n) : 0<ε n := by dsimp [ε]; positivity
  have hεπ (n) : ε n<π := by
    have hh : ε n≤1 := by dsimp [ε]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [Real.pi_gt_three]
  have hεmono : Antitone ε := by intro n m hnm; dsimp [ε]; exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  let E (n : ℕ) := {x : Ω | ∀ a c : ℕ, S x (min T (grid 0 a c)) ∈ Icc (4*ε n) (2*π-4*ε n)}
  have hEm (n) : MeasurableSet (E n) := by
    unfold E
    rw [show {x : Ω | ∀ a c : ℕ, S x (min T (grid 0 a c)) ∈ Icc (4*ε n) (2*π-4*ε n)} =
      ⋂ a : ℕ, ⋂ c : ℕ, (fun x=>S x (min T (grid 0 a c))) ⁻¹' Icc (4*ε n) (2*π-4*ε n) by ext x; simp]
    exact MeasurableSet.iInter fun a=>MeasurableSet.iInter fun c=>(hm _) measurableSet_Icc
  have hmono : Monotone E := by
    intro n m hnm x hx a c
    have hh := hx a c
    have he := hεmono hnm
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hfull : ∀ᵐ x ∂P, ∃ n,x∈E n := by
    filter_upwards [hae] with x hx
    have hfc : Continuous (fun t=> min (S x t) (2*π-S x t)) := (hc x).min (continuous_const.sub (hc x))
    obtain ⟨u,hu,hmin⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := T)).exists_isMinOn ⟨0,by simp⟩ hfc.continuousOn
    have hminpos : 0 < min (S x u) (2*π-S x u) := lt_min (hx u).1 (by linarith [(hx u).2])
    obtain ⟨n,hn⟩ := exists_nat_gt (4 / min (S x u) (2*π-S x u))
    refine ⟨n, fun a c=>?_⟩
    have h := hmin (show min T (grid 0 a c)∈Icc 0 T from ⟨zero_le,min_le_left _ _⟩)
    have hb : 4*ε n ≤ min (S x u) (2*π-S x u) := by
      dsimp [ε]
      rw [mul_one_div,div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hminpos] at hn
      nlinarith
    have hd := hb.trans h
    exact ⟨hd.trans (min_le_left _ _),by linarith [hd.trans (min_le_right _ _)]⟩
  obtain ⟨n,hn⟩ := large_increasing_event hmono hfull (by rw [ENNReal.div_lt_iff (by simp) (by simp)]; norm_num : (7/8:ℝ≥0∞)<1)
  refine ⟨ε n,hε n,hεπ n,E n,hEm n,hn,fun x hx t ht=>?_⟩
  have h := grid_zero_closed (S := (fun v=>S x (min T v)) ⁻¹' Icc (4*ε n) (2*π-4*ε n))
    (isClosed_Icc.preimage ((hc x).comp (continuous_const.min continuous_id))) hx t
  simpa only [mem_preimage,min_eq_right ht] using h

end IGBlueprint.Lib.N35_2
