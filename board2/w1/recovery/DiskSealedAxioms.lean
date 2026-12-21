import IGBlueprint.Lib.N21_1DiskSimultMean
import IGBlueprint.Lib.N21_1DiskPoissonHarm
import InteractingSLE.GFF.Markov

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
#print axioms IGBlueprint.Lib.N21_1Pair.predictableSum_eq_of_zero_after
#print axioms IGBlueprint.Lib.N21_1Pair.predictableSum_flat_uniform
#print axioms IGBlueprint.Lib.N21_1Pair.exists_diskUniformRead_flat
#print axioms IGBlueprint.Lib.N21_1Pair.ae_diskMean_sealed
