import IGBlueprint.Lib.N21_1DiskMedianAt
import IGBlueprint.Lib.N21_1DiskSimultMean
import IGBlueprint.Lib.N21_1DiskRangeBound
import IGBlueprint.Lib.N21_1DiskSimultMean
import IGBlueprint.Lib.N21_1DiskPoissonHarm
import InteractingSLE.GFF.Markov
import IGBlueprint.Lib.N21_1DiskJointStop

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped Distributions
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Once two mesh intervals have passed after an integrand becomes zero,
all further predictable sums coincide up to the end of that zero interval. -/
theorem predictableSum_eq_of_zero_after {Ω : Type} {p : Ω → ℝ≥0 → ℝ} {B : ℝ≥0 → Ω → ℝ}
    (ω : Ω) {s u t : ℝ≥0} (n : ℕ) (hsu : (s:ℝ)+2*((n:ℝ)+1)⁻¹≤u) (hut : u≤t)
    (hp : ∀ v,s≤v → v≤t → p ω v=0) :
    predictableSum p B (fun _ => (t:ℝ≥0∞)) n ω = predictableSum p B (fun _ => (u:ℝ≥0∞)) n ω := by
  unfold predictableSum
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  let δ := ((n:ℝ)+1)⁻¹
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hgrid : (i:ℝ)*δ≤((i+1:ℕ):ℝ)*δ := by gcongr; exact Nat.le_succ i
  by_cases hbefore : ((i+1:ℕ):ℝ)*δ≤u
  · have h1 : (((i+1:ℕ):ℝ)*δ).toNNReal≤u := (Real.toNNReal_le_iff_le_coe).2 hbefore
    have h0 : ((i:ℝ)*δ).toNNReal≤u := (Real.toNNReal_le_iff_le_coe).2 (hgrid.trans hbefore)
    rw [min_eq_right (ENNReal.coe_le_coe.2 (h1.trans hut)),min_eq_right (ENNReal.coe_le_coe.2 (h0.trans hut)),
      min_eq_right (ENNReal.coe_le_coe.2 h1),min_eq_right (ENNReal.coe_le_coe.2 h0)]
  · by_cases hafter : (t:ℝ)≤(i:ℝ)*δ
    · have h0 : t≤((i:ℝ)*δ).toNNReal := by exact_mod_cast hafter.trans (Real.le_coe_toNNReal _)
      have h1 : t≤(((i+1:ℕ):ℝ)*δ).toNNReal := by exact_mod_cast (hafter.trans hgrid).trans (Real.le_coe_toNNReal _)
      rw [min_eq_left (ENNReal.coe_le_coe.2 h1),min_eq_left (ENNReal.coe_le_coe.2 h0),
        min_eq_left (ENNReal.coe_le_coe.2 (hut.trans h1)),min_eq_left (ENNReal.coe_le_coe.2 (hut.trans h0)),sub_self,sub_self]
    · have hi' : 1 ≤ i := by
        by_contra hh
        have he : i=0 := Nat.eq_zero_of_not_pos hh
        subst i
        simp only [Nat.zero_add,Nat.cast_one,one_mul] at hbefore
        have hs : 0≤(s:ℝ) := s.2
        exact hbefore (by linarith)
      have hstart : (s:ℝ)≤((i-1:ℕ):ℝ)*δ := by
        rw [Nat.cast_sub hi',Nat.cast_one]
        push_cast at hbefore
        linarith
      have hend : (i:ℝ)*δ≤t := le_of_not_ge hafter
      have hle : ((i-1:ℕ):ℝ)*δ≤(i:ℝ)*δ := by gcongr; exact Nat.sub_le i 1
      have he : (∫ v in ((i-1:ℕ):ℝ)*δ..(i:ℝ)*δ,p ω v.toNNReal)=0 := by
        rw [← intervalIntegral.integral_zero]
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le hle] at hv
        have h1 : s≤v.toNNReal := by exact_mod_cast (hstart.trans hv.1).trans (Real.le_coe_toNNReal _)
        exact hp _ h1 ((Real.toNNReal_le_iff_le_coe).2 (hv.2.trans hend))
      rw [he,zero_div,zero_mul,zero_mul]


/-- A continuous uniform limit of the predictable grid sums is constant
where the test integrand vanishes. Two mesh intervals allow the backward
averages to clear the left endpoint of the flat interval. -/
theorem predictableSum_flat_uniform {Ω : Type} {p : Ω → ℝ≥0 → ℝ} {B : ℝ≥0 → Ω → ℝ}
    (ω : Ω) {L : ℝ≥0∞} {J : ℝ≥0 → ℝ} {f : ℕ → ℕ} (hf : StrictMono f)
    (hJ : Continuous J) (hlim : TendstoUniformly
      (fun n (t : ℝ≥0) => predictableSum p B (fun _ => min (t:ℝ≥0∞) L) (f n) ω) J atTop)
    {s t : ℝ≥0} (hst : s<t) (ht : (t:ℝ≥0∞)≤L)
    (hp : ∀ v,s≤v → v≤t → p ω v=0) : J s=J t := by
  let u (n : ℕ) := s+2*((f n:ℝ≥0)+1)⁻¹
  have hu : Tendsto u atTop (𝓝 s) := by
    have hδ : Tendsto (fun n => ((f n:ℝ≥0)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n => le_add_of_nonneg_right (show 0 ≤ (1:ℝ≥0) from zero_le)) ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ≥0)) atTop atTop).comp hf.tendsto_atTop))
    simpa only [u,mul_zero,add_zero] using tendsto_const_nhds.add (hδ.const_mul (2:ℝ≥0))
  have huEvent : ∀ᶠ n in atTop,u n≤t := ((tendsto_order.1 hu).2 t hst).mono fun _ h => h.le
  let A (n : ℕ) (v : ℝ≥0) := predictableSum p B (fun _ => min (v:ℝ≥0∞) L) (f n) ω
  have hAt : Tendsto (fun n => A n t) atTop (𝓝 (J t)) := hlim.tendsto_at t
  have hDiff : Tendsto (fun n => dist (J (u n)) (A n (u n))) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun _ => hε.trans_le dist_nonneg,fun ε hε => ?_⟩
    exact ((Metric.tendstoUniformly_iff.1 hlim) ε hε).mono fun n hn => hn (u n)
  have hAu : Tendsto (fun n => A n (u n)) atTop (𝓝 (J s)) := by
    exact ((hJ.tendsto s).comp hu).congr_dist hDiff
  have hEq : (fun n => A n t)=ᶠ[atTop] fun n => A n (u n) := by
    filter_upwards [huEvent] with n hn
    have hmin : min (t:ℝ≥0∞) L=(t:ℝ≥0∞) := min_eq_left ht
    have hmin' : min (u n:ℝ≥0∞) L=(u n:ℝ≥0∞) := min_eq_left ((ENNReal.coe_le_coe.2 hn).trans ht)
    dsimp only [A]
    rw [hmin,hmin']
    apply predictableSum_eq_of_zero_after ω (f n) _ hn hp
    dsimp [u]
    push_cast
    exact le_rfl
  exact tendsto_nhds_unique hAu (hAt.congr' hEq)

open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q b : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- The scalar stochastic mean admits one jointly Borel reading from
the radial path and time. It has continuous paths on a single full
measure event, and agrees with the integral limit at every augmented finite
stopping time, clipped to the lifetime. -/
theorem exists_diskUniformRead_flat (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω)) (φ : DiskTest) :
    ∃ J : Radial × ℝ≥0 → ℝ,Measurable J ∧
      (∀ᵐ ω ∂P,Continuous fun t => J (X ω,t)) ∧
      (∀ᵐ ω ∂P,∀ s t : ℝ≥0,s<t → (t:ℝ≥0∞)<(X ω).life →
        tsupport φ⊆(X ω).residual s\(X ω).dom s → J (X ω,s)=J (X ω,t)) ∧
      (∀ t : ℝ≥0,∃ j : Ω → ℝ,Measurable[filt F P t] j ∧ (fun ω => J (X ω,t))=ᵐ[P] j) ∧
      ∀ (T : Ω → ℝ≥0),IsStoppingTime (filt F P) (fun ω => (T ω:WithTop ℝ≥0)) →
        TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T ω:ℝ≥0∞) (X ω).life))
          (diskIntegrand a.data.length X φ)) atTop (fun ω => J (X ω,T ω)) := by
  letI : IsProbabilityMeasure P := hs.1
  let τ : Ω → ℝ≥0∞ := fun ω => (X ω).life
  let g := diskIntegrand a.data.length X φ
  have hτ : IsStoppingTime (filt F P) τ := fun t => Ito.le_usualAugmentation F P t _ (isStoppingTime_radial_life hs.2.2.2.1 t)
  have hg := isIntegrand_radial hq ha hs hLaw hc φ
  have hX := isSqMart_radial_stopped hs hBc hτ
  let S := diskPredProcess B τ g
  let Y (n : ℕ) := predSum (stoppedProcess B τ) g n
  let T (n : ℕ) := gridT n ((n+1)^2)
  obtain ⟨f,hf,hlim⟩ := exists_uniform_martingale_subseq S Y T
    (fun n => martingale_diskPredProcess hX.mart hBc hg n)
    (fun n t ht => diskPredProcess_terminal B τ g n ht)
    (fun n => hX.memLp_elemSum (hg.adapted n) (hg.abs_coef_le n))
    (hX.tendsto_integral_sq_predSum_sub hτ.measurable' hg)
  let A (n : ℕ) (p : Radial × ℝ≥0) := diskPredReadAt a q b φ (f n) (encodeRadial p.1,min (p.2:ℝ≥0∞) p.1.life)
  let J (p : Radial × ℝ≥0) := limUnder atTop fun n => A n p
  have hA (n : ℕ) : Measurable (A n) := (measurable_diskPredReadAt a q b φ (f n)).comp
    ((measurable_encodeRadial.comp measurable_fst).prodMk ((measurable_coe_nnreal_ennreal.comp measurable_snd).min
      (IGBlueprint.Lib.OneUnique.measurable_life.comp measurable_fst)))
  have hJ : Measurable J := (StronglyMeasurable.limUnder (l := atTop) fun n => (hA n).stronglyMeasurable).measurable
  have hgood := ae_of_ae_map hs.2.1.aemeasurable (hLaw.symm ▸ ae_radialValidityEvent hq ha)
  have hEq : ∀ᵐ ω ∂P,∀ n t,A n (X ω,t)=S (f n) t ω := by
    filter_upwards [hs.2.2.2.2,hgood] with ω hsol hg n t
    let U (r : Radial) := min (t:ℝ≥0∞) r.life
    have h := radial_predictableSum_eq (G := univ) (mem_univ ω) (hc ω).1 hg hq hsol (U ∘ X) (min_le_right _ _) φ (f n)
    have he : WholeField.noiseOn B univ=B := by funext t ω; simp [WholeField.noiseOn]
    rw [he] at h
    have hr := diskPredRead_encode a q b U φ (f n) (hc ω)
    change A n (X ω,t)=_ at ⊢
    have hA' : A n (X ω,t)=diskPredRead a q b U φ (f n) (encodeRadial (X ω)) := by
      unfold A diskPredRead
      rw [decodeRadial_encode (hc ω)]
    rw [hA',hr]
    exact h
  have hAll : ∀ᵐ ω ∂P, (Continuous fun t => J (X ω,t)) ∧
      ∀ t,Tendsto (fun n => S (f n) t ω) atTop (𝓝 (J (X ω,t))) := by
    filter_upwards [hlim,hEq] with ω hw he
    have ht : (fun t => J (X ω,t))=fun t => limUnder atTop fun n => S (f n) t ω := by
      funext t
      simp only [J,he]
    refine ⟨ht.symm ▸ hw.1,fun t => ?_⟩
    rw [congrFun ht t]
    exact hw.2.tendsto_at t
  have hFlat : ∀ᵐ ω ∂P,∀ s t : ℝ≥0,s<t → (t:ℝ≥0∞)<(X ω).life →
      tsupport φ⊆(X ω).residual s\(X ω).dom s → J (X ω,s)=J (X ω,t) := by
    filter_upwards [hlim,hEq] with ω hw he s t hst ht hφ
    have hEq' : (fun n t => S (f n) t ω)=fun n (t : ℝ≥0) =>
        predictableSum (fun r t => against (r.poisson t) φ) (fun t r => r.innovation a q b t)
          (fun r => min (t:ℝ≥0∞) r.life) (f n) (X ω) := by
      funext n t
      rw [← he n t]
      exact diskPredRead_encode a q b (fun r => min (t:ℝ≥0∞) r.life) φ (f n) (hc ω)
    have hJ' : (fun t => J (X ω,t))=fun t => limUnder atTop fun n => S (f n) t ω := by
      funext t
      simp only [J,he]
    have hUniform := hw.2
    rw [hEq',← hJ'] at hUniform
    have hC : Continuous (fun t => J (X ω,t)) := hJ'.symm ▸ hw.1
    exact predictableSum_flat_uniform
      (p := fun (r : Radial) t => against (r.poisson t) φ)
      (B := fun t r => r.innovation a q b t) (L := (X ω).life) (J := fun t => J (X ω,t))
      (X ω) hf hC hUniform hst ht.le
      (fun v hv _ => radial_poisson_sealed_zero hv φ hφ)
  refine ⟨J,hJ,hAll.mono fun ω hω => hω.1,hFlat,?_,fun U hU => ?_⟩
  · intro t
    let j (ω : Ω) := limUnder atTop fun n => S (f n) t ω
    have hSm (n : ℕ) : StronglyMeasurable[filt F P t] (S (f n) t) := (martingale_diskPredProcess hX.mart hBc hg (f n)).1.stronglyAdapted t
    have hj : Measurable[filt F P t] j := by
      letI : MeasurableSpace Ω := filt F P t
      exact (StronglyMeasurable.limUnder (l := atTop) hSm).measurable
    refine ⟨j,hj,?_⟩
    filter_upwards [hAll] with ω hw
    exact (hw.2 t).limUnder_eq.symm
  have hU' := hU.min hτ
  obtain ⟨I,hI,_,hconv⟩ := exists_radial_predSum_limit hq ha hs hLaw hc hBc hU' φ
  have hUm : Measurable U := by
    have hh := hU.measurable'
    exact measurable_coe_nnreal_ennreal_iff.1 hh
  have hJm : Measurable (fun ω => J (X ω,U ω)) := hJ.comp (hs.2.1.prodMk hUm)
  have hsub : TendstoInMeasure P (fun n ω => S (f n) (U ω) ω) atTop (fun ω => J (X ω,U ω)) := by
    apply tendstoInMeasure_of_tendsto_ae
    · intro n
      exact ((isSqMart_radial_stopped hs hBc hU').memLp_elemSum (hg.adapted (f n)) (hg.abs_coef_le (f n))).1
    · exact hAll.mono fun ω hw => hw.2 (U ω)
  have hsub' := hconv.comp hf.tendsto_atTop
  have hE := tendstoInMeasure_ae_unique hsub' hsub
  exact hconv.congr_right hE


/-- A predictable sum is zero if the path's test integrand has vanished
through the observation time. The moving averages look backward. -/
theorem predictableSum_zero_before {Ω : Type} {p : Ω → ℝ≥0 → ℝ} {B : ℝ≥0 → Ω → ℝ}
    (τ : Ω → ℝ≥0∞) (ω : Ω) (t : ℝ≥0) (hτ : τ ω=(t:ℝ≥0∞))
    (hp : ∀ s≤t,p ω s=0) (n : ℕ) : predictableSum p B τ n ω=0 := by
  unfold predictableSum
  apply Finset.sum_eq_zero
  intro i hi
  dsimp only
  by_cases hti : (t:ℝ)≤(i:ℝ)*((n:ℝ)+1)⁻¹
  · have hti' : (t:ℝ)≤((i+1:ℕ):ℝ)*((n:ℝ)+1)⁻¹ := by
      apply hti.trans
      gcongr
      exact Nat.le_succ i
    have hlo : t≤((i:ℝ)*((n:ℝ)+1)⁻¹).toNNReal := by
      exact_mod_cast hti.trans (Real.le_coe_toNNReal _)
    have hhi : t≤(((i+1:ℕ):ℝ)*((n:ℝ)+1)⁻¹).toNNReal := by
      exact_mod_cast hti'.trans (Real.le_coe_toNNReal _)
    rw [hτ,min_eq_left (ENNReal.coe_le_coe.2 hhi),min_eq_left (ENNReal.coe_le_coe.2 hlo),sub_self,mul_zero]
  · have hb : (i:ℝ)*((n:ℝ)+1)⁻¹≤(t:ℝ) := le_of_not_ge hti
    have hle : ((i-1:ℕ):ℝ)*((n:ℝ)+1)⁻¹≤(i:ℝ)*((n:ℝ)+1)⁻¹ := by
      gcongr
      exact Nat.sub_le i 1
    have he : (∫ u in ((i-1:ℕ):ℝ)*((n:ℝ)+1)⁻¹..(i:ℝ)*((n:ℝ)+1)⁻¹,p ω u.toNNReal)=0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hle] at hu
      exact hp _ (by exact_mod_cast (Real.toNNReal_le_iff_le_coe).2 (hu.2.trans hb))
    rw [he,zero_div,zero_mul]

/-- On every live path where a fixed test is supported in the residual,
all predictable sums of its negative Laplacian vanish. -/
theorem radial_predictableSum_dirTest_zero {r : Radial} (hc : Continuous r.W) (hv : r.valid)
    {t : ℝ≥0} (ht : (t:ℝ≥0∞)<r.life) (φ : DiskTest) (hφ : tsupport φ⊆r.residual t) (q b : ℝ) (a : CircleWord) (n : ℕ) :
    predictableSum (fun r t => against (r.poisson t) (dirTest φ)) (fun t r => r.innovation a q b t)
      (fun _ : Radial => (t:ℝ≥0∞)) n r=0 := by
  exact predictableSum_zero_before (p := fun r t => against (r.poisson t) (dirTest φ))
    (B := fun t r => r.innovation a q b t) (fun _ : Radial => (t:ℝ≥0∞)) r t rfl
    (fun s hs => radial_poisson_dirTest_zero_before hc hv hs ht φ hφ) n


open Laplacian TopologicalSpace LQGMetric QuantumZipper MarkovZB MarkovHarm MarkovAsm

abbrev DiskBasisIndex := Finset {s : Set ℂ // s∈countableBasis ℂ}

instance : Countable {s : Set ℂ // s∈countableBasis ℂ} := (countable_countableBasis ℂ).to_subtype

/-- Finite unions of basic open sets, intersected with the original disk. -/
def diskLocalWindow (i : DiskBasisIndex) : Window :=
  ⟨D ∩ ⋃ s ∈ i,(s.1 : Set ℂ),IGBlueprint.Lib.RadGen.isOpen_D.inter
    (isOpen_biUnion fun s _ => (isBasis_countableBasis ℂ).isOpen s.2)⟩

theorem diskLocalWindow_le (i : DiskBasisIndex) : diskLocalWindow i≤dWin := by
  change _⊆points dWin
  rw [points_diskWin]
  exact inter_subset_left

theorem exists_diskLocalWindow {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (hKO : K⊆O) (hOD : O⊆D) :
    ∃ i : DiskBasisIndex,K⊆(diskLocalWindow i : Set ℂ) ∧ (diskLocalWindow i : Set ℂ)⊆O := by
  let V := {s : {s : Set ℂ // s∈countableBasis ℂ} | s.1⊆O}
  have hcover : K⊆⋃ s : V,s.1.1 := by
    intro z hz
    obtain ⟨s,hs,hzs,hsO⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open (hKO hz) hO
    exact mem_iUnion.2 ⟨⟨⟨s,hs⟩,hsO⟩,hzs⟩
  obtain ⟨g,hg⟩ := hK.elim_finite_subcover (fun s : V => s.1.1) (fun s => (isBasis_countableBasis ℂ).isOpen s.1.2) hcover
  let i : DiskBasisIndex := g.image Subtype.val
  refine ⟨i,?_,?_⟩
  · intro z hz
    refine ⟨hOD (hKO hz),?_⟩
    obtain ⟨s,hs,hzs⟩ := mem_iUnion₂.1 (hg hz)
    exact mem_iUnion₂.2 ⟨s.1,Finset.mem_image.2 ⟨s,hs,rfl⟩,hzs⟩
  · intro z hz
    obtain ⟨s,hs,hzs⟩ := mem_iUnion₂.1 hz.2
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.1 hs
    exact v.2 hzs

/-- The countable generating tests for all local windows, embedded in the
ambient disk. -/
def diskLocalTest (i : DiskBasisIndex) (j : ℕ × ℕ) : DiskTest :=
  TestFunction.monoCLM ℝ (distGen (diskLocalWindow i) j)

theorem diskLocalTest_support (i : DiskBasisIndex) (j : ℕ × ℕ) :
    tsupport (diskLocalTest i j) ⊆ (diskLocalWindow i : Set ℂ) := by
  have h : (diskLocalTest i j : ℂ → ℝ)=distGen (diskLocalWindow i) j := by
    unfold diskLocalTest
    rw [TestFunction.monoCLM_apply,if_pos ⟨le_rfl,diskLocalWindow_le i⟩]
  rw [h]
  exact (distGen (diskLocalWindow i) j).tsupport_subset

/-- The initial deterministic harmonic profile annihilates every
negative-Laplacian disk test. -/
theorem disk_regular_dirTest_zero (a : CircleWord) (q C : ℝ) (φ : DiskTest) :
    regular dWin (a.harmonic q C) (dirTest φ)=0 := by
  rw [IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrable_diskHarmonic a q C)]
  have hφ : (φ : ℂ → ℝ)∈zeroSpace D := ⟨φ.contDiff,φ.hasCompactSupport,by
    have hh : tsupport φ ⊆ points dWin := φ.tsupport_subset
    rwa [points_diskWin] at hh⟩
  have h := HarmLoc.integral_mul_cmTest_of_harmonic IGBlueprint.Lib.RadGen.isOpen_D
    (IGBlueprint.Lib.N21_1.boundary a q C).1 (zsTest hφ) hφ.2.2
  simp_rw [(disk_dirTest_spec φ).1,IGBlueprint.Lib.N2_2Integrand.negLap_eq (φ.contDiff.of_le (by simp))]
  exact h

/-- Vanishing against the local generating Laplacians determines weak
harmonicity on an arbitrary open subdomain of the disk. -/
theorem disk_harmonicDist_of_localTests {T : DiskField} {O : Set ℂ} (hO : IsOpen O) (hOD : O⊆D)
    (hT : ∀ i : DiskBasisIndex, (diskLocalWindow i : Set ℂ)⊆O → ∀ j,T (dirTest (diskLocalTest i j))=0) :
    HarmonicDist T O := by
  apply disk_harmonicDist_of_weak hO hOD
  intro φ hφ
  obtain ⟨i,hi,hio⟩ := exists_diskLocalWindow φ.hasCompactSupport.isCompact hO hφ hOD
  let U := diskLocalWindow i
  let inc : Test U →L[ℝ] DiskTest := TestFunction.monoCLM ℝ
  have hinc (ψ : Test U) : (inc ψ : ℂ → ℝ)=ψ := by
    unfold inc
    rw [TestFunction.monoCLM_apply,if_pos ⟨le_rfl,diskLocalWindow_le i⟩]
  let H : Fld U := T.comp inc
  have hLap (ψ : Test U) : inc (cmTestOn (toZs ψ))=dirTest (inc ψ) := by
    apply TestFunction.ext
    intro z
    rw [show inc (cmTestOn (toZs ψ)) z=cmTestOn (toZs ψ) z from congrFun (hinc _) z,
      (disk_dirTest_spec (inc ψ)).1,IGBlueprint.Lib.N2_2Integrand.negLap_eq ((inc ψ).contDiff.of_le (by simp))]
    change -(2*Real.pi)⁻¹*Δ (⇑ψ) z=-(2*Real.pi)⁻¹*Δ (⇑(inc ψ)) z
    rw [hinc]
  have hGen (j : ℕ × ℕ) : H (cmTestOn (toZs (distGen U j)))=0 := by
    change T (inc (cmTestOn (toZs (distGen U j))))=0
    rw [hLap]
    exact hT i hio j
  have hZero : H.comp (lapV U)=0 := by
    apply injective_distOn_pairings U
    funext j
    change H (lapV U (distGen U j))=0
    rw [← cmTestOn_toZs]
    exact hGen j
  let ψ : Test U := ⟨φ,φ.contDiff,φ.hasCompactSupport,hi⟩
  have he : inc ψ=φ := TestFunction.ext fun z => congrFun (hinc ψ) z
  rw [← he,← hLap,cmTestOn_toZs]
  exact congrArg (fun H : Fld U => H ψ) hZero


open InteractingSLE.Sec2.Assembly (dyad flr dyad_flr_le tendsto_dyad_flr)

/-- A stopped tested limit respects pathwise vanishing of every grid
sum on the observation event, including nonmeasurable support conditions. -/
theorem disk_ae_dirTest_zero {q μ b : ℝ} {a : CircleWord} {M : Radial × ℝ≥0 → DiskField}
    {t : ℝ≥0} (φ : DiskTest)
    (hvalid : ∀ᵐ r ∂radial q μ a,r.valid)
    (hcont : ∀ᵐ r ∂radial q μ a,Continuous r.W)
    (hLim : TendstoInMeasure ((radial q μ a).restrict {r | (t:ℝ≥0∞)<r.life})
      (predictableSum (fun r t => against (r.poisson t) (dirTest φ)) (fun t r => r.innovation a q b t)
        (fun _ : Radial => (t:ℝ≥0∞))) atTop (fun r => -M (r,t) (dirTest φ))) :
    ∀ᵐ r ∂radial q μ a,(t:ℝ≥0∞)<r.life → tsupport φ⊆r.residual t → M (r,t) (dirTest φ)=0 := by
  let S : Set Radial := {r | (t:ℝ≥0∞)<r.life}
  have hS : MeasurableSet S := measurableSet_lt measurable_const IGBlueprint.Lib.OneUnique.measurable_life
  obtain ⟨v,hv,hAe⟩ := hLim.exists_seq_tendsto_ae
  apply (ae_restrict_iff' hS).1
  filter_upwards [hAe,ae_restrict_of_ae (s := S) hvalid,ae_restrict_of_ae (s := S) hcont,ae_restrict_mem hS] with r hr hv' hc ht hφ
  have hzero (n : ℕ) : predictableSum (fun r t => against (r.poisson t) (dirTest φ))
      (fun t r => r.innovation a q b t) (fun _ : Radial => (t:ℝ≥0∞)) (v n) r=0 :=
    radial_predictableSum_dirTest_zero hc hv' ht φ hφ q b a (v n)
  have hl := hr.congr (fun n => (hzero n))
  have h := tendsto_nhds_unique tendsto_const_nhds hl
  linarith

/-- From a simultaneous weakly continuous mean and its stopped limits,
the ambient absolute mean is harmonic on every live residual, on one
full-probability event. -/
theorem disk_ae_harmonic_of_common {q μ b C : ℝ} {a : CircleWord} {M : Radial × ℝ≥0 → DiskField}
    (hvalid : ∀ᵐ r ∂radial q μ a,r.valid)
    (hcont : ∀ᵐ r ∂radial q μ a,Continuous r.W)
    (hWeak : ∀ᵐ r ∂radial q μ a,∀ φ : DiskTest,ContinuousOn (fun t => M (r,t) φ) {t : ℝ≥0 | (t:ℝ≥0∞)<r.life})
    (hLim : ∀ (φ : DiskTest) (t : ℝ≥0),TendstoInMeasure ((radial q μ a).restrict {r | (t:ℝ≥0∞)<r.life})
      (predictableSum (fun r t => against (r.poisson t) φ) (fun t r => r.innovation a q b t)
        (fun _ : Radial => (t:ℝ≥0∞))) atTop (fun r => -M (r,t) φ)) :
    ∀ᵐ r ∂radial q μ a,∀ t : ℝ≥0,(t:ℝ≥0∞)<r.life →
      HarmonicDist (M (r,t)+regular dWin (a.harmonic q C)) (r.residual t) := by
  have hDy : ∀ᵐ r ∂radial q μ a,∀ (i : DiskBasisIndex) (j : ℕ×ℕ) (m k : ℕ),
      (dyad m k:ℝ≥0∞)<r.life → tsupport (diskLocalTest i j)⊆r.residual (dyad m k) →
      M (r,dyad m k) (dirTest (diskLocalTest i j))=0 :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun m => ae_all_iff.2 fun k =>
      disk_ae_dirTest_zero (diskLocalTest i j) hvalid hcont (hLim _ _)
  filter_upwards [hDy,hvalid,hWeak] with r hD hv hW t ht
  refine disk_harmonicDist_of_localTests (radial_residual_open hv ht).1 sdiff_subset fun i hi j => ?_
  rw [ContinuousLinearMap.add_apply,disk_regular_dirTest_zero,add_zero]
  have hzero (m : ℕ) : M (r,dyad m (flr m t)) (dirTest (diskLocalTest i j))=0 := by
    have hle := dyad_flr_le m t
    have hlive := (ENNReal.coe_le_coe.2 hle).trans_lt ht
    have hsub : r.residual t⊆r.residual (dyad m (flr m t)) := fun _ hz =>
      ⟨hz.1,fun h => hz.2 (image_mono (Icc_subset_Icc_right hle) h)⟩
    exact hD i j m (flr m t) hlive ((diskLocalTest_support i j).trans (hi.trans hsub))
  have hlim : Tendsto (fun m => dyad m (flr m t)) atTop (𝓝[{u : ℝ≥0 | (u:ℝ≥0∞)<r.life}] t) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_dyad_flr t,Eventually.of_forall fun m => (ENNReal.coe_le_coe.2 (dyad_flr_le m t)).trans_lt ht⟩
  have hh0 : Tendsto (fun u => M (r,u) (dirTest (diskLocalTest i j)))
      (𝓝[{u : ℝ≥0 | (u:ℝ≥0∞)<r.life}] t) (𝓝 (M (r,t) (dirTest (diskLocalTest i j)))) :=
    hW (dirTest (diskLocalTest i j)) t ht
  have hh := hh0.comp hlim
  have hzero' := hh.congr hzero
  exact (tendsto_nhds_unique tendsto_const_nhds hzero').symm



open InteractingSLE.Sec2.Assembly (dyad flr dyad_flr_le tendsto_dyad_flr)
open LQGMetric

/-- Weakly continuous distribution versions agreeing with the stopped
stochastic limits do not change on an already sealed component. -/
theorem ae_diskMean_sealed (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) (hBc : ∀ ω,Continuous (B · ω))
    {M : Radial × ℝ≥0 → DiskField} {J : DiskTest → Radial × ℝ≥0 → ℝ}
    (hWeak : ∀ᵐ ω ∂P,∀ φ : DiskTest,ContinuousOn (fun t => M (X ω,t) φ) {t : ℝ≥0 | (t:ℝ≥0∞)<(X ω).life})
    (hStop : ∀ (T : Ω → ℝ≥0),IsStoppingTime (filt F P) (fun ω => (T ω:WithTop ℝ≥0)) →
      ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T ω:ℝ≥0∞) (X ω).life))
        (diskIntegrand a.data.length X φ)) atTop (fun ω => J φ (X ω,T ω)) ∧
        (∀ᵐ ω ∂P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life},M (X ω,T ω) φ=-J φ (X ω,T ω))) :
    ∀ᵐ ω ∂P,∀ s t : ℝ≥0,s<t → (t:ℝ≥0∞)<(X ω).life →
      ∀ φ : DiskTest,tsupport φ⊆(X ω).residual s\(X ω).dom s → M (X ω,s) φ=M (X ω,t) φ := by
  have hvalid := ae_of_ae_map hs.2.1.aemeasurable (hLaw.symm ▸ (ae_radial_valid_all hq ha))
  have hLocal (i : DiskBasisIndex) (j : ℕ × ℕ) : ∀ᵐ ω ∂P,∀ s t : ℝ≥0,s<t → (t:ℝ≥0∞)<(X ω).life →
      tsupport (diskLocalTest i j)⊆(X ω).residual s\(X ω).dom s → M (X ω,s) (diskLocalTest i j)=M (X ω,t) (diskLocalTest i j) := by
    let φ := diskLocalTest i j
    obtain ⟨L,hLm,hLc,hFlat,_,hLim⟩ := exists_diskUniformRead_flat hq ha hs hLaw hc hBc φ
    have hEq (t : ℝ≥0) : ∀ᵐ ω ∂P,(t:ℝ≥0∞)<(X ω).life → M (X ω,t) φ=-L (X ω,t) := by
      let T : Ω → ℝ≥0 := fun _ => t
      have hT : IsStoppingTime (filt F P) (fun ω => (T ω:WithTop ℝ≥0)) := isStoppingTime_const _ t
      have hE := tendstoInMeasure_ae_unique (hStop T hT φ).1 (hLim T hT)
      let S : Set Ω := {ω | (t:ℝ≥0∞)<(X ω).life}
      have hS : MeasurableSet S := measurableSet_lt measurable_const (IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1)
      apply (ae_restrict_iff' hS).1
      filter_upwards [(hStop T hT φ).2,ae_restrict_of_ae (s := S) hE] with ω hm he
      rw [hm]
      exact congrArg Neg.neg he
    have hDy := ae_all_iff.2 fun m => ae_all_iff.2 fun k => hEq (dyad m k)
    filter_upwards [hDy,hWeak,hLc,hFlat] with ω hd hW hC hF s t hst ht hφ
    have hM (u : ℝ≥0) (hu : (u:ℝ≥0∞)<(X ω).life) : M (X ω,u) φ=-L (X ω,u) := by
      have hlim : Tendsto (fun m => dyad m (flr m u)) atTop (𝓝[{w : ℝ≥0 | (w:ℝ≥0∞)<(X ω).life}] u) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_dyad_flr u,Eventually.of_forall fun m => (ENNReal.coe_le_coe.2 (dyad_flr_le m u)).trans_lt hu⟩
      have hh0 : Tendsto (fun t => M (X ω,t) φ) (𝓝[{w : ℝ≥0 | (w:ℝ≥0∞)<(X ω).life}] u) (𝓝 (M (X ω,u) φ)) := hW φ u hu
      have hh := hh0.comp hlim
      have hL := ((hC.neg.tendsto u).comp (tendsto_dyad_flr u))
      exact tendsto_nhds_unique hh (hL.congr fun m => (hd m (flr m u) ((ENNReal.coe_le_coe.2 (dyad_flr_le m u)).trans_lt hu)).symm)
    rw [hM s ((ENNReal.coe_le_coe.2 hst.le).trans_lt ht),hM t ht,hF s t hst ht hφ]
  have hAll := ae_all_iff.2 fun i => ae_all_iff.2 fun j => hLocal i j
  filter_upwards [hvalid,hAll] with ω hv hall s t hst ht φ hφ
  have hs' : (s:ℝ≥0∞)<(X ω).life := (ENNReal.coe_le_coe.2 hst.le).trans_lt ht
  let O := (X ω).residual s\(X ω).dom s
  have hO : IsOpen O := (radial_residual_open hv.1 hs').2.1
  have hOD : O⊆D := fun _ h => h.1.1
  obtain ⟨i,hi,hio⟩ := exists_diskLocalWindow φ.hasCompactSupport.isCompact hO hφ hOD
  let U := diskLocalWindow i
  let inc : Test U →L[ℝ] DiskTest := TestFunction.monoCLM ℝ
  have he (ψ : Test U) : (inc ψ : ℂ → ℝ)=ψ := by
    unfold inc
    rw [TestFunction.monoCLM_apply,if_pos ⟨le_rfl,diskLocalWindow_le i⟩]
  have hdist : (M (X ω,s)).comp inc=(M (X ω,t)).comp inc := by
    apply injective_distOn_pairings U
    funext j
    change M (X ω,s) (diskLocalTest i j)=M (X ω,t) (diskLocalTest i j)
    exact hall i j s t hst ht ((diskLocalTest_support i j).trans hio)
  let ψ : Test U := ⟨φ,φ.contDiff,φ.hasCompactSupport,hi⟩
  have hψ : inc ψ=φ := TestFunction.ext fun z => congrFun (he ψ) z
  have hh := congrArg (fun T : Fld U => T ψ) hdist
  change M (X ω,s) (inc ψ)=M (X ω,t) (inc ψ) at hh
  rwa [hψ] at hh

end IGBlueprint.Lib.N21_1Pair

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE LQGMetric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- A field martingale limit determines the entire ambient distribution
almost surely, by the countable coordinate family. -/
theorem disk_fieldMart_mean_unique {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞}
    {p : Ω → ℝ≥0 → ℂ → ℝ} {m : ℂ → ℝ} {A : Ω → Set ℂ}
    {M N : Ω → DiskField} (hM : FieldMartAt P B τ p m A M)
    (hN : ∀ φ : DiskTest,TendstoInMeasure P
      (predictableSum (fun ω t => against (p ω t) φ) B τ) atTop (fun ω => against m φ-N ω φ)) :
    M =ᵐ[P] N := by
  have h (c : CoordJ) := tendstoInMeasure_ae_unique (hM.1 (comb dWin c)) (hN (comb dWin c))
  filter_upwards [ae_all_iff.2 h] with ω hw
  apply injective_pairJ dWin
  funext c
  change M ω (comb dWin c)=N ω (comb dWin c)
  have hc := hw c
  change against m (comb dWin c)-M ω (comb dWin c)=against m (comb dWin c)-N ω (comb dWin c) at hc
  linarith

/-- Conditional Gaussian character and the stopped martingale identity
survive equality almost everywhere of the chosen distribution version. -/
theorem disk_greenGiven_mean_congr {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {G : MeasurableSpace Ω} {h M N : Ω → DiskField} {A : Ω → Set ℂ}
    (hM : GreenGiven (mΩ := mΩ) P G h M A) (he : M =ᵐ[P] N) : GreenGiven (mΩ := mΩ) P G h N A := by
  refine ⟨hM.1.congr he,fun S hS => ?_,fun φ => (hM.2.2 φ).trans (he.mono fun ω hω => by
    change charGaussian (M ω φ) _ = charGaussian (N ω φ) _
    rw [hω])⟩
  obtain ⟨E,hE,hEq⟩ := hM.2.1 S hS
  exact ⟨E,hE,(he.and hEq).mono fun ω hw => by
    change N ω ∈ S ↔ ω ∈ E
    rw [← hw.1]
    exact hw.2⟩

open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q b C : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- The single simultaneous mean has the required stopped tested
martingale limit on a measurable live restriction of the radial law. -/
theorem disk_common_mean_limit (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    {σ : Radial → ℝ≥0} (hσ : Measurable σ)
    {J : DiskTest → Radial × ℝ≥0 → ℝ} {M : Radial × ℝ≥0 → DiskField}
    (hM : Measurable M)
    (hConv : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B
      (fun ω => min (σ (X ω):ℝ≥0∞) (X ω).life)) (diskIntegrand a.data.length X φ))
      atTop (fun ω => J φ (X ω,σ (X ω))))
    (hEval : ∀ φ,∀ᵐ ω ∂P.restrict {ω | (σ (X ω):ℝ≥0∞)<(X ω).life},
      M (X ω,σ (X ω)) φ=-J φ (X ω,σ (X ω))) (φ : DiskTest) :
    let ν := (radial q (b/Real.sqrt q) a).restrict {r | (σ r:ℝ≥0∞)<r.life}
    TendstoInMeasure ν (predictableSum (fun r t => against (r.poisson t) φ)
      (fun t r => r.innovation a q b t) (fun r => (σ r:ℝ≥0∞))) atTop
      (fun r => -M (r,σ r) φ) := by
  let S : Set Radial := {r | (σ r:ℝ≥0∞)<r.life}
  let E : Set Ω := X ⁻¹' S
  let ν := (radial q (b/Real.sqrt q) a).restrict S
  have hS : MeasurableSet S := measurableSet_lt (measurable_coe_nnreal_ennreal.comp hσ)
    IGBlueprint.Lib.OneUnique.measurable_life
  have hE := hs.2.1 hS
  have hMap : (P.restrict E).map X=ν := by
    change (P.restrict (X ⁻¹' S)).map X = (radial q (b/Real.sqrt q) a).restrict S
    rw [← hLaw,Measure.restrict_map hs.2.1 hS]
  have hg := ae_of_ae_map hs.2.1.aemeasurable (hLaw.symm ▸ ae_radialValidityEvent hq ha)
  have hJR : TendstoInMeasure (P.restrict E) (predSum (stoppedProcess B
      (fun ω => min (σ (X ω):ℝ≥0∞) (X ω).life)) (diskIntegrand a.data.length X φ))
        atTop (fun ω => J φ (X ω,σ (X ω))) := by
    intro ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((hConv φ) ε hε)
      (fun _ => bot_le) (fun _ => Measure.restrict_le_self _)
  let f (n : ℕ) (r : Radial) := diskPredRead a q b (fun r => (σ r:ℝ≥0∞)) φ n (encodeRadial r)
  let g (r : Radial) := -M (r,σ r) φ
  have hfm (n : ℕ) : Measurable (f n) := (measurable_diskPredRead a q b
    (measurable_coe_nnreal_ennreal.comp hσ) φ n).comp measurable_encodeRadial
  have hgm : Measurable g := ((measurable_distOn_apply φ).comp (hM.comp (measurable_id.prodMk hσ))).neg
  have hFC : TendstoInMeasure (P.restrict E) (fun n => f n ∘ X) atTop (g ∘ X) := by
    refine hJR.congr (fun n => ?_) ?_
    · filter_upwards [ae_restrict_of_ae (s := E) hs.2.2.2.2,ae_restrict_of_ae (s := E) hg,ae_restrict_mem hE] with ω hsol hgood hω
      have hlt : (σ (X ω):ℝ≥0∞)<(X ω).life := hω
      have h := radial_predictableSum_eq (G := univ) (mem_univ ω) (hc ω).1 hgood hq hsol
        (fun ω => min (σ (X ω):ℝ≥0∞) (X ω).life) (min_le_right _ _) φ n
      have he : WholeField.noiseOn B univ=B := by funext t ω; simp [WholeField.noiseOn]
      rw [he] at h
      refine h.symm.trans ?_
      change _=diskPredRead a q b (fun r => (σ r:ℝ≥0∞)) φ n (encodeRadial (X ω))
      rw [diskPredRead_encode a q b (fun r => (σ r:ℝ≥0∞)) φ n (hc ω)]
      unfold predictableSum
      simp only [min_eq_left hlt.le]
    · filter_upwards [hEval φ] with ω hw
      change J φ (X ω,σ (X ω))=-M (X ω,σ (X ω)) φ
      rw [hw,neg_neg]
  have hFR := (disk_tendstoInMeasure_map_iff hs.2.1 hfm hgm).2 hFC
  rw [hMap] at hFR
  have hcont : ∀ᵐ r ∂radial q (b/Real.sqrt q) a,r∈IGBlueprint.Lib.RadTransfer.Cont := by
    rw [← hLaw]
    exact (ae_map_iff hs.2.1.aemeasurable IGBlueprint.Lib.RadTransfer.measurableSet_cont).2 (ae_of_all _ hc)
  refine hFR.congr (fun n => ?_) (EventuallyEq.refl (ae ν) _)
  exact (ae_disk_raw_sum_eq_read (ae_restrict_of_ae (s := S) hcont) σ φ n).symm

/-- Transfer a tested stochastic mean limit from the radial law to any
joint law with that first marginal, including the live restriction. -/
theorem disk_common_joint_limit {Q : Measure DiskPair}
    (hQfst : Q.map Prod.fst=radial q (b/Real.sqrt q) a)
    (hcont : ∀ᵐ r ∂radial q (b/Real.sqrt q) a,r∈IGBlueprint.Lib.RadTransfer.Cont)
    {σ : Radial → ℝ≥0} (hσ : Measurable σ) {M : Radial × ℝ≥0 → DiskField} (hM : Measurable M)
    (φ : DiskTest)
    (hConv : TendstoInMeasure ((radial q (b/Real.sqrt q) a).restrict {r | (σ r:ℝ≥0∞)<r.life})
       (predictableSum (fun r t => against (r.poisson t) φ) (fun t r => r.innovation a q b t)
          (fun r => (σ r:ℝ≥0∞))) atTop (fun r => -M (r,σ r) φ)) :
    TendstoInMeasure (Q.restrict {p | (σ p.1:ℝ≥0∞)<p.1.life})
      (predictableSum (fun p t => against (p.1.poisson t) φ) (fun t p => p.1.innovation a q b t)
        (fun p => (σ p.1:ℝ≥0∞))) atTop
      (fun p => against (a.harmonic q C) φ-(M (p.1,σ p.1)+regular dWin (a.harmonic q C)) φ) := by
  let S : Set Radial := {r | (σ r:ℝ≥0∞)<r.life}
  let ν := (radial q (b/Real.sqrt q) a).restrict S
  let νQ := Q.restrict (Prod.fst ⁻¹' S)
  have hS : MeasurableSet S := measurableSet_lt (measurable_coe_nnreal_ennreal.comp hσ) IGBlueprint.Lib.OneUnique.measurable_life
  have hνmap : νQ.map Prod.fst=ν := by
    change (Q.restrict (Prod.fst ⁻¹' S)).map Prod.fst=(radial q (b/Real.sqrt q) a).restrict S
    rw [← hQfst,Measure.restrict_map measurable_fst hS]
  let f (n : ℕ) (r : Radial) := diskPredRead a q b (fun r => (σ r:ℝ≥0∞)) φ n (encodeRadial r)
  let g (r : Radial) := -M (r,σ r) φ
  have hfm (n : ℕ) : Measurable (f n) := (measurable_diskPredRead a q b (measurable_coe_nnreal_ennreal.comp hσ) φ n).comp measurable_encodeRadial
  have hgm : Measurable g := ((measurable_distOn_apply φ).comp (hM.comp (measurable_id.prodMk hσ))).neg
  have hC : ∀ᵐ r ∂ν,r∈IGBlueprint.Lib.RadTransfer.Cont := ae_restrict_of_ae hcont
  have hFR : TendstoInMeasure ν f atTop g := hConv.congr (fun n => ae_disk_raw_sum_eq_read hC σ φ n) (EventuallyEq.refl _ _)
  have hFQ := (disk_tendstoInMeasure_map_iff (P := νQ) (X := Prod.fst) measurable_fst hfm hgm).1 (hνmap.symm ▸ hFR)
  have hQC := ae_of_ae_map measurable_fst.aemeasurable (hνmap.symm ▸ hC)
  refine hFQ.congr (fun n => ?_) ?_
  · filter_upwards [hQC] with p hp
    exact diskPredRead_encode a q b (fun r => (σ r:ℝ≥0∞)) φ n hp
  · exact ae_of_all _ fun p => by
      change -M (p.1,σ p.1) φ = against (a.harmonic q C) φ-(M (p.1,σ p.1)+regular dWin (a.harmonic q C)) φ
      rw [ContinuousLinearMap.add_apply,IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrable_diskHarmonic a q C)]
      unfold against
      ring


/-- The common conditional mean constructed from the coordinate process
satisfies both stopped identities at every measurable finite stop. -/
theorem diskGaussJoint_common_at (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω)) {σ : Radial → ℝ≥0} (hσ : Measurable σ)
    (hT : IsStoppingTime (filt F P) (fun ω => (σ (X ω):WithTop ℝ≥0)))
    {J' : DiskTest → Ω → ℝ} (hJ'm : ∀ φ,Measurable (J' φ))
    (hJ' : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (X ω).life)) (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hG : (P.prod gam).map (diskGaussField a.data.length X (fun ω => (X ω).life) J')=gffLaw dWin (fun _ => 0))
    (hEval' : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (fun ω => (X ω).life) J' p (diskGen n)=
      diskGaussValues a.data.length X (fun ω => (X ω).life) J' p n)
    {J : DiskTest → Radial × ℝ≥0 → ℝ} {M : Radial × ℝ≥0 → DiskField} (hM : Measurable M)
    (hConv : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B
      (fun ω => min (σ (X ω):ℝ≥0∞) (X ω).life)) (diskIntegrand a.data.length X φ))
      atTop (fun ω => J φ (X ω,σ (X ω))))
    (hEval : ∀ φ,∀ᵐ ω ∂P.restrict {ω | (σ (X ω):ℝ≥0∞)<(X ω).life},M (X ω,σ (X ω)) φ=-J φ (X ω,σ (X ω))) :
    let Q := diskGaussJoint a q C P X (fun ω => (X ω).life) J'
    let ν := Q.restrict {p | (σ p.1:ℝ≥0∞)<p.1.life}
    let H := fun p : DiskPair => p.1.record a (σ p.1)
    let M' := fun p : DiskPair => M (p.1,σ p.1)+regular dWin (a.harmonic q C)
    GreenGiven ν (readSigma ν H) Prod.snd M' (fun p : DiskPair => p.1.residual (σ p.1)) ∧
      FieldMartAt ν (fun t p => p.1.innovation a q b t) (fun p => (σ p.1:ℝ≥0∞))
        (fun p => p.1.poisson) (a.harmonic q C) (fun p => p.1.residual (σ p.1)) M' := by
  letI : IsProbabilityMeasure P := hs.1
  obtain ⟨N,hNm,hGreen,hMart⟩ := diskGaussJoint_green_at (C := C) hq ha hs hLaw hc hBc hσ hT hJ'm hJ' hG hEval'
  let Q := diskGaussJoint a q C P X (fun ω => (X ω).life) J'
  have hQfst := (diskGaussJoint_coupling a q b C hs.2.1 (IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1) hJ'm hLaw hG).1
  have hcont : ∀ᵐ r ∂radial q (b/Real.sqrt q) a,r∈IGBlueprint.Lib.RadTransfer.Cont := by
    rw [← hLaw]
    exact (ae_map_iff hs.2.1.aemeasurable IGBlueprint.Lib.RadTransfer.measurableSet_cont).2 (ae_of_all _ hc)
  have hLim (φ : DiskTest) := disk_common_joint_limit (C := C) hQfst hcont hσ hM φ
    (disk_common_mean_limit hq ha hs hLaw hc hσ hM hConv hEval φ)
  have he := disk_fieldMart_mean_unique hMart hLim
  exact ⟨disk_greenGiven_mean_congr hGreen he,⟨hLim,hMart.2⟩⟩


open IGBlueprint.Lib.RMk (hullFilt le_hullFilt)

/-- A common stopped mean version gives the completed-record identities. -/
theorem diskGaussJoint_recordStop_of_common (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω))
    {J' : DiskTest → Ω → ℝ} (hJ'm : ∀ φ,Measurable (J' φ))
    (hJ' : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (X ω).life)) (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hG : (P.prod gam).map (diskGaussField a.data.length X (fun ω => (X ω).life) J')=gffLaw dWin (fun _ => 0))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (fun ω => (X ω).life) J' p (diskGen n)=
      diskGaussValues a.data.length X (fun ω => (X ω).life) J' p n)
    {J : DiskTest → Radial × ℝ≥0 → ℝ} {M : Radial × ℝ≥0 → DiskField} (hMm : Measurable M)
    (hStop : ∀ (T : Ω → ℝ≥0),IsStoppingTime (filt (hullFilt F P) P) (fun ω => (T ω:WithTop ℝ≥0)) →
      ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T ω:ℝ≥0∞) (X ω).life))
        (diskIntegrand a.data.length X φ)) atTop (fun ω => J φ (X ω,T ω)) ∧
        (∀ᵐ ω ∂P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life},M (X ω,T ω) φ=-J φ (X ω,T ω))) :
    let Q := diskGaussJoint a q C P X (fun ω => (X ω).life) J'
    ∀ τ : Radial → ℝ≥0,RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ →
        let ν := Q.restrict {p | (τ p.1:ℝ≥0∞)<p.1.life}
        let H := fun p : DiskPair => p.1.record a (τ p.1)
        let M' := fun p : DiskPair => M (p.1,τ p.1)+regular dWin (a.harmonic q C)
        GreenGiven ν (readSigma ν H) Prod.snd M' (fun p : DiskPair => p.1.residual (τ p.1)) ∧
          FieldMartAt ν (fun t p => p.1.innovation a q b t) (fun p => (τ p.1:ℝ≥0∞))
            (fun p => p.1.poisson) (a.harmonic q C) (fun p => p.1.residual (τ p.1)) M' := by
  letI : IsProbabilityMeasure P := hs.1
  let G := hullFilt F P
  have hsG : RadialSDE q (b/Real.sqrt q) a P G X B := by
    refine ⟨hs.1,hs.2.1,filteredBrownian_hull hs.2.2.1,?_,hs.2.2.2.2⟩
    exact fun t => (hs.2.2.2.1 t).mono (le_hullFilt F P t) le_rfl
  let M' (p : Radial × ℝ≥0) := M p+regular dWin (a.harmonic q C)
  intro Q₀ τ hτ
  let σ := hτ.1.mk τ
  have hσ : Measurable σ := hτ.1.measurable_mk
  have hτσ : τ=ᵐ[radial q (b/Real.sqrt q) a] σ := hτ.1.ae_eq_mk
  have hT : IsStoppingTime G (fun ω => (σ (X ω):WithTop ℝ≥0)) :=
    isStoppingTime_radial_record hs.2.1 hs.2.2.2.1 (hLaw.symm ▸ hτ) hσ (hLaw.symm ▸ hτσ)
  have hTG : IsStoppingTime (filt G P) (fun ω => (σ (X ω):WithTop ℝ≥0)) :=
    fun t => Ito.le_usualAugmentation G P t _ (hT t)
  have hS := hStop (σ ∘ X) hTG
  obtain ⟨hGreen,hMart⟩ := diskGaussJoint_common_at (C := C) hq ha hsG hLaw hc hBc hσ hTG hJ'm hJ' hG hEval hMm
    (fun φ => (hS φ).1) (fun φ => (hS φ).2)
  let Q := diskGaussJoint a q C P X (fun ω => (X ω).life) J'
  let S : Set DiskPair := {p | (σ p.1:ℝ≥0∞)<p.1.life}
  let S' : Set DiskPair := {p | (τ p.1:ℝ≥0∞)<p.1.life}
  let ν := Q.restrict S
  have hQfst := (diskGaussJoint_coupling a q b C hs.2.1 (IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1) hJ'm hLaw hG).1
  have htQ : ∀ᵐ p ∂Q,τ p.1=σ p.1 := ae_of_ae_map measurable_fst.aemeasurable (hQfst.symm ▸ hτσ)
  have hSS : S=ᵐ[Q] S' := by
    filter_upwards [htQ] with p h
    change ((σ p.1:ℝ≥0∞)<p.1.life)=((τ p.1:ℝ≥0∞)<p.1.life)
    rw [h]
  have hν : Q.restrict S=Q.restrict S' := Measure.restrict_congr_set hSS
  have htν := ae_restrict_of_ae (s := S) htQ
  have hrec : (fun p : DiskPair => p.1.record a (τ p.1))=ᵐ[ν] fun p => p.1.record a (σ p.1) :=
    htν.mono fun p hp => by simp only [hp]
  have hMean : (fun p : DiskPair => M' (p.1,σ p.1))=ᵐ[ν] fun p => M' (p.1,τ p.1) :=
    htν.mono fun p hp => by simp only [hp]
  change GreenGiven (Q.restrict S') _ _ _ _ ∧ FieldMartAt (Q.restrict S') _ _ _ _ _ _
  rw [← hν]
  constructor
  · rw [disk_readSigma_congr hrec]
    have hM := disk_greenGiven_mean_congr hGreen hMean
    refine ⟨hM.1,hM.2.1,fun φ => (hM.2.2 φ).trans ?_⟩
    filter_upwards [htν] with p hp
    simp only [hp]
    rfl
  · refine ⟨fun φ => (hMart.1 φ).congr (fun n => ?_) ?_,fun φ ψ => ?_⟩
    · filter_upwards [htν] with p hp
      unfold predictableSum
      simp only [hp]
    · filter_upwards [htν] with p hp
      simp only [hp]
    · filter_upwards [htν,hMart.2 φ ψ] with p hp hh
      rw [hp]
      exact hh


/-- A single Borel ambient distribution version gives the conditional
Gaussian and martingale identities at every completed record stop. -/
theorem exists_diskGaussJoint_common_recordStop (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω))
    {J' : DiskTest → Ω → ℝ} (hJ'm : ∀ φ,Measurable (J' φ))
    (hJ' : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (X ω).life)) (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hG : (P.prod gam).map (diskGaussField a.data.length X (fun ω => (X ω).life) J')=gffLaw dWin (fun _ => 0))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (fun ω => (X ω).life) J' p (diskGen n)=
      diskGaussValues a.data.length X (fun ω => (X ω).life) J' p n) :
    let Q := diskGaussJoint a q C P X (fun ω => (X ω).life) J'
    ∃ M : Radial × ℝ≥0 → DiskField,Measurable M ∧
      ∀ τ : Radial → ℝ≥0,RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ →
        let ν := Q.restrict {p | (τ p.1:ℝ≥0∞)<p.1.life}
        let H := fun p : DiskPair => p.1.record a (τ p.1)
        let M' := fun p : DiskPair => M (p.1,τ p.1)
        GreenGiven ν (readSigma ν H) Prod.snd M' (fun p : DiskPair => p.1.residual (τ p.1)) ∧
          FieldMartAt ν (fun t p => p.1.innovation a q b t) (fun p => (τ p.1:ℝ≥0∞))
            (fun p => p.1.poisson) (a.harmonic q C) (fun p => p.1.residual (τ p.1)) M' := by
  letI : IsProbabilityMeasure P := hs.1
  let G := hullFilt F P
  have hsG : RadialSDE q (b/Real.sqrt q) a P G X B := by
    refine ⟨hs.1,hs.2.1,filteredBrownian_hull hs.2.2.1,?_,hs.2.2.2.2⟩
    exact fun t => (hs.2.2.2.1 t).mono (le_hullFilt F P t) le_rfl
  obtain ⟨J,M,hJm,hMm,hAll,hStop⟩ := exists_diskSimultMean hq ha hsG hLaw hc hBc hJ'm hJ' hEval
  let M' (p : Radial × ℝ≥0) := M p+regular dWin (a.harmonic q C)
  exact ⟨M',(IGBlueprint.Lib.N25_2.measurable_add_fld _).comp hMm,
    diskGaussJoint_recordStop_of_common hq ha hs hLaw hc hBc hJ'm hJ' hG hEval hMm hStop⟩

end IGBlueprint.Lib.N21_1Pair


set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Complex LQGMetric
open scoped NNReal ENNReal Real Classical Distributions

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)
open InteractingSLE.Sec2.Assembly (dyad flr dyad_flr_le tendsto_dyad_flr)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q b : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- One event of full probability supports the admissible distribution
coordinates of the continuous stochastic mean at every live time. The
uniform compact bounds come from the single terminal distribution, using
the ordered median inequality at dyadic times, and then continuity. -/
theorem ae_diskUniform_rangeSet_bound (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) (hBc : ∀ ω,Continuous (B · ω))
    {J : DiskTest → Radial × ℝ≥0 → ℝ} (hJm : ∀ φ,Measurable (J φ))
    (hJc : ∀ φ,∀ᵐ ω ∂P,Continuous fun t => J φ (X ω,t))
    (hJa : ∀ φ (t : ℝ≥0),∃ j : Ω → ℝ,Measurable[filt F P t] j ∧ (fun ω => J φ (X ω,t))=ᵐ[P] j)
    (hJ : ∀ φ (t : ℝ≥0),TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (t:ℝ≥0∞) (X ω).life))
      (diskIntegrand a.data.length X φ)) atTop (fun ω => J φ (X ω,t)))
    {J' : DiskTest → Ω → ℝ} (hJ'm : ∀ φ,Measurable (J' φ))
    (hJ' : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (X ω).life)) (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (fun ω => (X ω).life) J' p (diskGen n)=
      diskGaussValues a.data.length X (fun ω => (X ω).life) J' p n) :
    ∀ᵐ ω ∂P,(∀ t : ℝ≥0,(t:ℝ≥0∞)<(X ω).life → (fun c => -J (comb dWin c) (X ω,t))∈rangeSet dWin) ∧
      ∀ n : ℕ,∃ k : ℕ,∀ t : ℝ≥0,(t:ℝ≥0∞)<(X ω).life → ∀ c : CoordJ,
        tsupport (comb dWin c : ℂ → ℝ) ⊆ exhaustK dWin n →
        |J (comb dWin c) (X ω,t)| ≤ (k:ℝ)*diskCoordNorm n k c := by
  letI : IsProbabilityMeasure P := hs.1
  let H := diskGaussField a.data.length X (fun ω => (X ω).life) J'
  have hHm : Measurable H := measurable_diskGaussField hs.2.1 (IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1) _ hJ'm
  obtain ⟨e,he⟩ := exists_surjective_nat CoordJ
  let I := DiskDyadic ×ₗ ℕ
  letI : Countable I := inferInstanceAs (Countable (DiskDyadic × ℕ))
  let t (i : I) : ℝ≥0 := (ofLex i).1.val
  let c (i : I) : CoordJ := e (ofLex i).2
  have ht : Monotone t := fun i j hij => Prod.Lex.monotone_fst_ofLex hij
  have hrep (i : I) := hJa (comb dWin (c i)) (t i)
  choose m hm using hrep
  let M (i : I) (p : Ω × (ℕ → ℝ)) := -m i p.1
  let G (i : I) := MeasurableSpace.comap (Prod.fst : Ω × (ℕ → ℝ) → Ω) (filt F P (t i))
  let L (i : I) : Set (Ω × (ℕ → ℝ)) := {p | (t i:ℝ≥0∞)<(X p.1).life}
  have hG : Monotone G := fun i j hij => MeasurableSpace.comap_mono ((filt F P).mono (ht hij))
  have hGb (i : I) : G i ≤ (inferInstance : MeasurableSpace (Ω × (ℕ → ℝ))) :=
    (MeasurableSpace.comap_mono ((filt F P).le (t i))).trans (show Measurable (Prod.fst : Ω × (ℕ → ℝ) → Ω) from measurable_fst).comap_le
  have hM (i : I) : Measurable[G i] (M i) := (hm i).1.neg.comp (Measurable.of_comap_le le_rfl)
  have hLife : IsStoppingTime (filt F P) (fun ω => (X ω).life) :=
    fun t => Ito.le_usualAugmentation F P t _ (isStoppingTime_radial_life hs.2.2.2.1 t)
  have hL (i : I) : MeasurableSet[G i] (L i) := ⟨{ω | (t i:ℝ≥0∞)<(X ω).life},hLife.measurableSet_gt (t i),rfl⟩
  have hmed (i : I) (A : Set (Ω × (ℕ → ℝ))) (hA : MeasurableSet[G i] A) (hAL : A ⊆ L i) :
      (P.prod gam) A ≤ 2*(P.prod gam) (A∩{p | |M i p|≤|H p (comb dWin (c i))|}) := by
    let K (φ : DiskTest) (ω : Ω) := J φ (X ω,t i)
    have hKm (φ : DiskTest) : Measurable (K φ) := (hJm φ).comp (hs.2.1.prodMk measurable_const)
    have hMe : (-m i)=ᵐ[P] -K (comb dWin (c i)) := (hm i).2.symm.neg
    exact diskGauss_median_at hq ha hs hLaw hc hBc (t i) hKm hJ'm
      (fun φ => hJ φ (t i)) hJ' hEval (comb dWin (c i)) (hm i).1.neg hMe A hA hAL
  have hbound := ae_uniform_diskCoordNorm_bound G hG hGb H hHm c M hM L hL hmed
  have hEq : ∀ᵐ p ∂(P.prod gam),∀ i,M i p=-J (comb dWin (c i)) (X p.1,t i) := by
    apply ae_all_iff.2
    intro i
    have h := (hm i).2.symm.neg
    have hmap : (P.prod gam).map Prod.fst = P := by rw [Measure.map_fst_prod,measure_univ,one_smul]
    exact ae_of_ae_map (μ := P.prod gam) measurable_fst.aemeasurable (hmap.symm ▸ h)
  have hbprod : ∀ᵐ p ∂(P.prod gam),∀ n : ℕ,∃ k : ℕ,∀ i,(t i:ℝ≥0∞)<(X p.1).life →
      tsupport (comb dWin (c i) : ℂ → ℝ) ⊆ exhaustK dWin n →
      |J (comb dWin (c i)) (X p.1,t i)| ≤ (k:ℝ)*diskCoordNorm n k (c i) := by
    filter_upwards [ae_all_iff.2 hbound,hEq] with p hb he n
    obtain ⟨k,hk⟩ := hb n
    refine ⟨k,fun i hl hc => ?_⟩
    have hh := hk i hl hc
    rwa [he i,abs_neg] at hh
  let good (ω : Ω) : Prop := ∀ n : ℕ,∃ k : ℕ,∀ i,(t i:ℝ≥0∞)<(X ω).life →
      tsupport (comb dWin (c i) : ℂ → ℝ) ⊆ exhaustK dWin n →
      |J (comb dWin (c i)) (X ω,t i)| ≤ (k:ℝ)*diskCoordNorm n k (c i)
  have hgood : ∀ᵐ ω ∂P,good ω := by
    have hz := ae_iff.1 (show ∀ᵐ p ∂(P.prod gam),good p.1 from hbprod)
    have heq : {p : Ω × (ℕ → ℝ) | ¬good p.1}={ω | ¬good ω} ×ˢ univ := by ext p; simp
    rw [heq,Measure.prod_prod,measure_univ,mul_one] at hz
    exact ae_iff.2 hz
  have hcAll : ∀ᵐ ω ∂P,∀ c : CoordJ,Continuous fun t => J (comb dWin c) (X ω,t) := ae_all_iff.2 fun c => hJc _
  have hInt (ω : Ω) (φ : DiskTest) := (isIntegrand_radial hq ha hs hLaw hc φ).memLp ω
  have hadd : ∀ᵐ ω ∂P,∀ (j k : ℕ) (x y : CoordJ),
    J (comb dWin (x+y)) (X ω,dyad j k)=J (comb dWin x) (X ω,dyad j k)+J (comb dWin y) (X ω,dyad j k) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun k => ae_all_iff.2 fun x => ae_all_iff.2 fun y => ?_
    have h := ae_diskIlim_add hc hInt (fun φ => hJ φ (dyad j k)) (comb dWin x) (comb dWin y)
    filter_upwards [h] with ω hw
    simpa only [map_add,Pi.add_apply] using hw
  filter_upwards [hgood,hcAll,hadd] with ω hb hco ha
  have hUniform (n : ℕ) : ∃ k : ℕ,∀ t₀ : ℝ≥0,(t₀:ℝ≥0∞)<(X ω).life → ∀ x : CoordJ,
      tsupport (comb dWin x : ℂ → ℝ) ⊆ exhaustK dWin n →
      |J (comb dWin x) (X ω,t₀)| ≤ (k:ℝ)*diskCoordNorm n k x := by
    obtain ⟨k,hk⟩ := hb n
    refine ⟨k,fun t₀ ht₀ x hx => ?_⟩
    obtain ⟨l,hl⟩ := he x
    have hlim := ((hco x).tendsto t₀).comp (tendsto_dyad_flr t₀)
    have hBd (j : ℕ) : |J (comb dWin x) (X ω,dyad j (flr j t₀))| ≤ (k:ℝ)*diskCoordNorm n k x := by
      let i : I := toLex (diskDyadic j (flr j t₀),l)
      have h := hk i ((ENNReal.coe_le_coe.2 (dyad_flr_le j t₀)).trans_lt ht₀) (by simpa [c,i,hl] using hx)
      simpa [c,t,i,diskDyadic,hl] using h
    exact le_of_tendsto hlim.abs (Eventually.of_forall hBd)
  refine ⟨fun t₀ ht₀ => ?_,hUniform⟩
  refine ⟨⟨?_,fun x y h => congrArg (fun φ : DiskTest => -J φ (X ω,t₀)) h⟩,?_⟩
  · intro x y
    have hlim := tendsto_dyad_flr t₀
    have h1 := ((hco (x+y)).tendsto t₀).comp hlim
    have h2 := (((hco x).tendsto t₀).comp hlim).add (((hco y).tendsto t₀).comp hlim)
    have hEq := tendsto_nhds_unique h1 (h2.congr fun j => (ha j (flr j t₀) x y).symm)
    change -J (comb dWin (x+y)) (X ω,t₀) = -J (comb dWin x) (X ω,t₀) + -J (comb dWin y) (X ω,t₀)
    rw [hEq]
    ring
  · apply mem_iInter.2
    intro n
    obtain ⟨k,hk⟩ := hUniform n
    refine mem_iUnion.2 ⟨k,mem_iUnion.2 ⟨k,fun x hx => ?_⟩⟩
    simpa [diskCoordNorm,hx,abs_neg] using hk t₀ ht₀ x hx

/-- The uniform coordinate bound extends to all tests supported in the
same exhaustion compact by continuity and density. -/
theorem disk_coord_bound_all (T : DiskField) (n k : ℕ)
    (hB : ∀ c : CoordJ,tsupport (comb dWin c : ℂ → ℝ) ⊆ exhaustK dWin n →
      |T (comb dWin c)| ≤ (k:ℝ)*diskCoordNorm n k c)
    (ψ : 𝓓^{⊤}_{exhaustK dWin n}(ℂ, ℝ)) :
    |T (iotaK dWin n ψ)| ≤ (k:ℝ)*ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK dWin n) k ψ := by
  let S : Set 𝓓^{⊤}_{exhaustK dWin n}(ℂ, ℝ) := {ψ |
    |T (iotaK dWin n ψ)| ≤ (k:ℝ)*ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK dWin n) k ψ}
  have hS : IsClosed S := isClosed_le ((T.continuous.comp (iotaK dWin n).continuous).abs)
    (continuous_const.mul ((ContDiffMapSupportedIn.withSeminorms' ℝ ℂ ℝ ⊤ (exhaustK dWin n)).continuous_seminorm k))
  have hsub : (combSub dWin n : Set _) ⊆ S := by
    rintro ψ ⟨c,hc⟩
    have hs : tsupport (comb dWin c : ℂ → ℝ) ⊆ exhaustK dWin n := by rw [hc]; exact ψ.tsupport_subset
    have he : mkT dWin _ hs=ψ := by ext x; exact DFunLike.congr_fun hc x
    have hh := hB c hs
    rw [hc,diskCoordNorm,dif_pos hs,he] at hh
    exact hh
  apply hS.closure_subset_iff.2 hsub
  rw [(dense_combSub dWin n).closure_eq]
  exact mem_univ _

/-- Coordinate continuity and uniform local seminorm bounds give weak
continuity of the entire distribution process on its live times. -/
theorem disk_mean_weakContinuous {S : Set ℝ≥0} (M : ℝ≥0 → DiskField)
    (hC : ∀ c : CoordJ,ContinuousOn (fun t => M t (comb dWin c)) S)
    (hB : ∀ n : ℕ,∃ k : ℕ,∀ t∈S,∀ c : CoordJ,tsupport (comb dWin c : ℂ → ℝ) ⊆ exhaustK dWin n →
      |M t (comb dWin c)| ≤ (k:ℝ)*diskCoordNorm n k c) (φ : DiskTest) :
    ContinuousOn (fun t => M t φ) S := by
  obtain ⟨n,hn⟩ := exists_exhaustK_superset dWin φ.hasCompactSupport.isCompact φ.tsupport_subset
  let ψ := mkT dWin φ hn
  have hψ : iotaK dWin n ψ=φ := by ext; rfl
  obtain ⟨k,hk⟩ := hB n
  obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.1 ((denseRange_denseSeqK dWin n) ψ)
  choose l hl using hv
  have hcont (i : ℕ) : ContinuousOn (fun t => M t (iotaK dWin n (v i))) S := by
    have hEq : iotaK dWin n (v i)=comb dWin (Finsupp.single (n,l i) 1) := by
      rw [← hl i,comb_single]
      rfl
    rw [hEq]
    exact hC _
  have hlim' : Tendsto (fun i => (k:ℝ)*ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK dWin n) k (ψ-v i)) atTop (𝓝 0) := by
    have hh : Tendsto (fun i => ψ-v i) atTop (𝓝 (ψ-ψ)) := tendsto_const_nhds.sub hlim
    rw [sub_self] at hh
    have hc := (ContDiffMapSupportedIn.withSeminorms' ℝ ℂ ℝ ⊤ (exhaustK dWin n)).continuous_seminorm k
    simpa only [Function.comp_apply,map_zero,mul_zero] using ((hc.tendsto 0).comp hh).const_mul (k:ℝ)
  have hu : TendstoUniformlyOn (fun i t => M t (iotaK dWin n (v i))) (fun t => M t φ) atTop S := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [(tendsto_order.1 hlim').2 ε hε] with i hi t ht
    rw [Real.dist_eq,← hψ,← map_sub,← map_sub]
    exact (disk_coord_bound_all (M t) n k (hk t ht) (ψ-v i)).trans_lt hi
  exact hu.continuousOn (Eventually.of_forall hcont).frequently


/-- The centered stochastic mean is an actual distribution at every
live time on one event of full measure. The same measurable function of
the radial path and time gives the stochastic integral at every augmented
finite stop, on its live restriction, for every disk test. -/
theorem exists_diskSimultMean_weak (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) (hBc : ∀ ω,Continuous (B · ω))
    {J' : DiskTest → Ω → ℝ} (hJ'm : ∀ φ,Measurable (J' φ))
    (hJ' : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (X ω).life)) (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (fun ω => (X ω).life) J' p (diskGen n)=
      diskGaussValues a.data.length X (fun ω => (X ω).life) J' p n) :
    ∃ (J : DiskTest → Radial × ℝ≥0 → ℝ) (M : Radial × ℝ≥0 → DiskField),
      (∀ φ,Measurable (J φ)) ∧ Measurable M ∧
      (∀ᵐ ω ∂P,∀ c : CoordJ,(Continuous fun t => J (comb dWin c) (X ω,t)) ∧
        ∀ t : ℝ≥0,(t:ℝ≥0∞)<(X ω).life → M (X ω,t) (comb dWin c)=-J (comb dWin c) (X ω,t)) ∧
      (∀ᵐ ω ∂P,∀ φ : DiskTest,ContinuousOn (fun t => M (X ω,t) φ) {t : ℝ≥0 | (t:ℝ≥0∞)<(X ω).life}) ∧
      ∀ (T : Ω → ℝ≥0),IsStoppingTime (filt F P) (fun ω => (T ω:WithTop ℝ≥0)) →
        ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T ω:ℝ≥0∞) (X ω).life))
          (diskIntegrand a.data.length X φ)) atTop (fun ω => J φ (X ω,T ω)) ∧
        (∀ᵐ ω ∂P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life},M (X ω,T ω) φ=-J φ (X ω,T ω)) := by
  have h := fun φ => exists_diskUniformRead hq ha hs hLaw hc hBc φ
  choose J hj using h
  let M := diskUniformMean J
  have hRangeBound := ae_diskUniform_rangeSet_bound hq ha hs hLaw hc hBc (fun φ => (hj φ).1)
    (fun φ => (hj φ).2.1) (fun φ => (hj φ).2.2.1)
    (fun φ t => (hj φ).2.2.2 (fun _ => t) (isStoppingTime_const _ t)) hJ'm hJ' hEval
  have hC := ae_all_iff.2 (fun c : CoordJ => (hj (comb dWin c)).2.1)
  have hAll : ∀ᵐ ω ∂P,∀ c : CoordJ,(Continuous fun t => J (comb dWin c) (X ω,t)) ∧
      ∀ t : ℝ≥0,(t:ℝ≥0∞)<(X ω).life → M (X ω,t) (comb dWin c)=-J (comb dWin c) (X ω,t) := by
    filter_upwards [hRangeBound,hC] with ω hRB hC c
    exact ⟨hC c,fun t ht => diskUniformMean_eval (hRB.1 t ht) c⟩
  have hWeak : ∀ᵐ ω ∂P,∀ φ : DiskTest,ContinuousOn (fun t => M (X ω,t) φ) {t : ℝ≥0 | (t:ℝ≥0∞)<(X ω).life} := by
    filter_upwards [hRangeBound,hAll] with ω hRB hA φ
    apply disk_mean_weakContinuous (fun t => M (X ω,t)) _ _ φ
    · intro c
      exact ((hA c).1.neg.continuousOn).congr fun t ht => (hA c).2 t ht
    · intro n
      obtain ⟨k,hk⟩ := hRB.2 n
      refine ⟨k,fun t ht c hc => ?_⟩
      rw [(hA c).2 t ht,abs_neg]
      exact hk t ht c hc
  refine ⟨J,M,fun φ => (hj φ).1,measurable_diskUniformMean (fun φ => (hj φ).1),hAll,hWeak,fun T hT φ => ?_⟩
  have hConv (ψ : DiskTest) := (hj ψ).2.2.2 T hT
  refine ⟨hConv φ,?_⟩
  have hLife : IsStoppingTime (filt F P) (fun ω => (X ω).life) :=
    fun t => Ito.le_usualAugmentation F P t _ (isStoppingTime_radial_life hs.2.2.2.1 t)
  have hτ := hT.min hLife
  obtain ⟨I,hI,_,hEvalI⟩ := exists_diskGaussField hq ha hs hLaw hc hBc hτ
  have heq (ψ : DiskTest) : (fun ω => J ψ (X ω,T ω))=ᵐ[P] I ψ :=
    tendstoInMeasure_ae_unique (hConv ψ) (hI ψ).2.2
  have hM (ψ : DiskTest) := ae_diskMeanFromTests hq ha hs hLaw hc hBc hτ (fun φ => (hI φ).1) (fun φ => (hI φ).2.2) hEvalI ψ
  let S : Set Ω := {ω | (T ω:ℝ≥0∞)<(X ω).life}
  have hSm : MeasurableSet S := measurableSet_lt (measurable_coe_nnreal_ennreal.comp (QuantumZipper.StrongMarkov.measurable_of_isStoppingTime hT)) (IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1)
  filter_upwards [ae_restrict_of_ae (s := S) hAll,ae_restrict_of_ae (s := S) (ae_all_iff.2 fun c : CoordJ => heq (comb dWin c)),
    ae_restrict_of_ae (s := S) (ae_all_iff.2 fun c : CoordJ => hM (comb dWin c)),
    ae_restrict_of_ae (s := S) (hM φ),ae_restrict_of_ae (s := S) (heq φ),ae_restrict_mem hSm] with ω h0 h1 h2 h3 h4 hS
  have hh : M (X ω,T ω)=diskMeanFromTests I ω := by
    apply injective_pairJ dWin
    funext c
    change M (X ω,T ω) (comb dWin c)=diskMeanFromTests I ω (comb dWin c)
    rw [(h0 c).2 _ hS,h1 c,h2 c]
    rfl
  rw [hh,h3,h4]
  rfl


end IGBlueprint.Lib.N21_1Pair
namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RMk (hullFilt le_hullFilt)
open InteractingSLE.Sec2.Assembly (PCode)
open LQGMetric
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)

/-- One common distribution mean has residual harmonicity, sealed freezing,
weak continuity and the stopped Green and field martingale laws. -/
theorem exists_diskCommonGeometry {q b C : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered)
    {P : Measure PCode} {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace PCode)}
    {X : PCode → Radial} {B : ℝ≥0 → PCode → ℝ}
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) (hBc : ∀ ω,Continuous (B · ω))
    {J' : DiskTest → PCode → ℝ} (hJ'm : ∀ φ,Measurable (J' φ))
    (hJ' : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (Radial.life ∘ X)) (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hG : (P.prod gam).map (diskGaussField a.data.length X (Radial.life ∘ X) J')=gffLaw dWin (fun _ => 0))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (Radial.life ∘ X) J' p (diskGen n)=
      diskGaussValues a.data.length X (Radial.life ∘ X) J' p n) :
    let Q := diskGaussJoint a q C P X (Radial.life ∘ X) J'
    ∃ M : Radial × ℝ≥0 → DiskField,Measurable M ∧
      (∀ᵐ r ∂radial q (b/Real.sqrt q) a,
        (∀ φ : DiskTest,ContinuousOn (fun t => M (r,t) φ) {t : ℝ≥0 | (t:ℝ≥0∞)<r.life}) ∧
        ∀ t : ℝ≥0,(t:ℝ≥0∞)<r.life → HarmonicDist (M (r,t)) (r.residual t) ∧
          ∀ s<t,∀ φ : DiskTest,tsupport φ⊆r.residual s\r.dom s → M (r,s) φ=M (r,t) φ) ∧
      ∀ τ : Radial → ℝ≥0,RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ →
        let ν := Q.restrict {p | (τ p.1:ℝ≥0∞)<p.1.life}
        let H := fun p : DiskPair => p.1.record a (τ p.1)
        let M' := fun p : DiskPair => M (p.1,τ p.1)
        GreenGiven ν (readSigma ν H) Prod.snd M' (fun p : DiskPair => p.1.residual (τ p.1)) ∧
          FieldMartAt ν (fun t p => p.1.innovation a q b t) (fun p => (τ p.1:ℝ≥0∞))
            (fun p => p.1.poisson) (a.harmonic q C) (fun p => p.1.residual (τ p.1)) M' := by
  letI : IsProbabilityMeasure P := hs.1
  let G := hullFilt F P
  have hsG : RadialSDE q (b/Real.sqrt q) a P G X B := by
    refine ⟨hs.1,hs.2.1,filteredBrownian_hull hs.2.2.1,?_,hs.2.2.2.2⟩
    exact fun t => (hs.2.2.2.1 t).mono (le_hullFilt F P t) le_rfl
  obtain ⟨J,M,hJm,hMm,hAll,hWeak,hStop⟩ := exists_diskSimultMean_weak hq ha hsG hLaw hc hBc hJ'm hJ' hEval
  let A (p : Radial × ℝ≥0) := M p+regular dWin (a.harmonic q C)
  have hW := ae_radial_of_experiment (P := P) hs.2.1 hc (p := fun r => ∀ φ : DiskTest,
    ContinuousOn (fun t => M (r,t) φ) {t : ℝ≥0 | (t:ℝ≥0∞)<r.life}) hWeak
  rw [hLaw] at hW
  have hValid := ae_radial_valid_all (μ := b/Real.sqrt q) hq ha
  have hCont := ae_radial_of_experiment (P := P) hs.2.1 hc (p := fun r => Continuous r.W) (ae_of_all _ fun ω => (hc ω).1)
  rw [hLaw] at hCont
  have hLim (φ : DiskTest) (t : ℝ≥0) := disk_common_mean_limit hq ha hsG hLaw hc
    (σ := fun _ => t) measurable_const hMm
    (fun ψ => (hStop (fun _ => t) (isStoppingTime_const _ t) ψ).1)
    (fun ψ => (hStop (fun _ => t) (isStoppingTime_const _ t) ψ).2) φ
  have hH := disk_ae_harmonic_of_common (C := C) (hValid.mono fun _ hr => hr.1) hCont hW hLim
  have hS := ae_diskMean_sealed hq ha hsG hLaw hc hBc hWeak hStop
  have hS' := ae_radial_of_experiment (P := P) hs.2.1 hc (p := fun r => ∀ s t : ℝ≥0,s<t → (t:ℝ≥0∞)<r.life →
      ∀ φ : DiskTest,tsupport φ⊆r.residual s\r.dom s → M (r,s) φ=M (r,t) φ) hS
  rw [hLaw] at hS'
  refine ⟨A,(IGBlueprint.Lib.N25_2.measurable_add_fld _).comp hMm,?_,?_⟩
  · filter_upwards [hW,hH,hS'] with r hw hh hseal
    refine ⟨fun φ => (hw φ).add continuousOn_const,fun t ht => ⟨hh t ht,?_⟩⟩
    intro s hst φ hφ
    change M (r,s) φ+_ = M (r,t) φ+_
    rw [hseal s t hst ht φ hφ]
  · exact diskGaussJoint_recordStop_of_common hq ha hs hLaw hc hBc hJ'm hJ' hG hEval hMm hStop

end IGBlueprint.Lib.N21_1Pair

#print axioms IGBlueprint.Lib.N21_1Pair.diskGaussJoint_recordStop_of_common
#print axioms IGBlueprint.Lib.N21_1Pair.exists_diskCommonGeometry
