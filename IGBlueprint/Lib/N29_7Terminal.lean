import IGBlueprint.Lib.N29_7Survives
import IGBlueprint.Lib.N29_7TerminalGrowth
import IGBlueprint.Lib.N29_7Canonical
import IGBlueprint.Lib.N29_2Seq
import IGBlueprint.Lib.N2_3Patch
import IGBlueprint.Lib.N2_3Restrict

/-! Node 29.7, terminal field: given the whole ground ray, the field is a free field on the
slit domain whose harmonic mean survives on both banks and grows logarithmically. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical NNReal

namespace IGBlueprint.Lib.N29_7

open IGBlueprint IGBlueprint.Lib LQGMetric InteractingSLE.GFF
open N29_7.Setup

namespace TerminalAssembly

variable {p : Seed}

/-! ### Continuous rays and their stopped sequences -/

theorem ray_ext {a b : PlaneRay} (ha : a ∈ N20_0.planeCont) (hb : b ∈ N20_0.planeCont)
    (h : ∀ t : ℚ, (a.U t = b.U t ∧ a.X t = b.X t) ∧ a.η t = b.η t) : a = b := by
  have d : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  have hU : a.U = b.U := d.equalizer ha.1.1 hb.1.1 (funext fun t => (h t).1.1)
  have hX : a.X = b.X := d.equalizer ha.2 hb.2 (funext fun t => (h t).1.2)
  have hη : a.η = b.η := d.equalizer ha.1.2 hb.1.2 (funext fun t => (h t).2)
  obtain ⟨aU, aX, aη⟩ := a
  obtain ⟨bU, bX, bη⟩ := b
  dsimp only at hU hX hη
  subst hU hX hη
  rfl

instance measurableEq_cont : MeasurableEq Cont := ⟨by
  have e : (Set.diagonal Cont) = ⋂ t : ℚ, (({z : Cont × Cont | z.1.1.U t = z.2.1.U t} ∩
      {z | z.1.1.X t = z.2.1.X t}) ∩ {z | z.1.1.η t = z.2.1.η t}) := by
    ext ⟨a, b⟩
    simp only [mem_diagonal_iff, mem_iInter, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro rfl t; exact ⟨⟨rfl, rfl⟩, rfl⟩
    · intro h
      exact Subtype.ext (ray_ext a.2 b.2 h)
  rw [e]
  have h1 : Measurable fun z : Cont × Cont => z.1.1 := measurable_subtype_coe.comp measurable_fst
  have h2 : Measurable fun z : Cont × Cont => z.2.1 := measurable_subtype_coe.comp measurable_snd
  exact MeasurableSet.iInter fun t =>
    ((measurableSet_eq_fun ((N24_5.measurable_rayU t).comp h1)
      ((N24_5.measurable_rayU t).comp h2)).inter
    (measurableSet_eq_fun ((N24_5.measurable_rayX t).comp h1)
      ((N24_5.measurable_rayX t).comp h2))).inter
    (measurableSet_eq_fun ((N24_5.measurable_rayη t).comp h1)
      ((N24_5.measurable_rayη t).comp h2))⟩

/-- The continuous ray read from a sequence of exit prefixes. -/
def read (a : Ray) : Cont := ⟨recover a, recover_mem a⟩

theorem measurable_read : Measurable read := measurable_recover.subtype_mk

/-- The sequence of exit prefixes of a continuous ray. -/
def seq (q : Cont) : Ray := q.1.sequence

theorem measurable_seq : Measurable seq :=
  N29_2Seq.measurable_sequence.comp
    (measurable_subtype_coe.subtype_mk
      (h := fun q : Cont => (⟨q.2.1.1, q.2.1.2, q.2.2⟩ : q.1 ∈ N24_5.Good)))

theorem seq_cont (q : Cont) (n : ℕ) : seq q n ∈ N20_0.planeCont :=
  N27_5.exitRay_mem_planeCont q.2 _

/-- Almost everywhere statements pass from continuous rays to their stopped sequences. -/
theorem ae_map_seq {μ : Measure Cont} (hrec : ∀ᵐ q ∂μ, read (seq q) = q) {Q : Ray → Prop}
    (hQ : ∀ᵐ q ∂μ, Q (seq q)) : ∀ᵐ a ∂μ.map seq, Q a := by
  set E : Set Ray := {a | (∀ n, a n ∈ N20_0.planeCont) ∧ seq (read a) = a} with hEdef
  have hE : MeasurableSet E := by
    have e : E = (⋂ n, (fun a : Ray => a n) ⁻¹' N20_0.planeCont) ∩
        ⋂ n : ℕ, ⋂ t : ℚ,
          (({a : Ray | (a n).U t = (seq (read a) n).U t} ∩
            {a | (a n).X t = (seq (read a) n).X t}) ∩
            {a | (a n).η t = (seq (read a) n).η t}) := by
      ext a
      simp only [hEdef, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun n t => by rw [h2]; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, funext fun n => (ray_ext (h1 n) (seq_cont _ n) fun t => h2 n t).symm⟩
    rw [e]
    have h1 (n : ℕ) : Measurable fun a : Ray => a n := measurable_pi_apply n
    have h2 (n : ℕ) : Measurable fun a : Ray => seq (read a) n :=
      (h1 n).comp (measurable_seq.comp measurable_read)
    refine (MeasurableSet.iInter fun n => N20_0.measurableSet_planeCont.preimage (h1 n)).inter
      (MeasurableSet.iInter fun n => MeasurableSet.iInter fun t => ?_)
    exact ((measurableSet_eq_fun ((N24_5.measurable_rayU t).comp (h1 n))
        ((N24_5.measurable_rayU t).comp (h2 n))).inter
      (measurableSet_eq_fun ((N24_5.measurable_rayX t).comp (h1 n))
        ((N24_5.measurable_rayX t).comp (h2 n)))).inter
      (measurableSet_eq_fun ((N24_5.measurable_rayη t).comp (h1 n))
        ((N24_5.measurable_rayη t).comp (h2 n)))
  have hmemE : ∀ᵐ a ∂μ.map seq, a ∈ E := by
    refine (ae_map_iff measurable_seq.aemeasurable hE).2 ?_
    filter_upwards [hrec] with q hq
    exact ⟨seq_cont q, by rw [hq]⟩
  set M := toMeasurable μ {q | ¬ Q (seq q)} with hM
  have hM0 : μ M = 0 := by rw [hM, measure_toMeasurable]; exact ae_iff.1 hQ
  have hnot : ∀ᵐ a ∂μ.map seq, read a ∉ M := by
    refine (ae_map_iff measurable_seq.aemeasurable
      (((measurableSet_toMeasurable _ _).preimage measurable_read).compl)).2 ?_
    filter_upwards [hrec, compl_mem_ae_iff.2 hM0] with q h1 h2
    change read (seq q) ∉ M
    rw [h1]
    exact h2
  filter_upwards [hmemE, hnot] with a ha hn
  by_contra hQa
  refine hn (subset_toMeasurable μ _ ?_)
  change ¬ Q (seq (read a))
  rw [ha.2]
  exact hQa

/-! ### Removing the seed height -/

def gaugeBack (c : ℝ) (y : PlaneField) : PlaneField := shift y (-c)

theorem measurable_gaugeBack (c : ℝ) : Measurable (gaugeBack c) :=
  (N25_2.measurable_shiftMap (V := ⊤)).comp (measurable_id.prodMk measurable_const)

theorem zbgff_map {U : Window} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {X : Test U → Ω' → ℝ} {T : Ω → Ω'} (hT : Measurable T)
    (hX : ∀ φ, Measurable (X φ)) (h : IsZBGFFProcess U (fun φ ω => X φ (T ω)) μ) :
    IsZBGFFProcess U X (μ.map T) := by
  have hI (I : Finset (Test U)) : Measurable fun y => I.restrict (X · y) :=
    measurable_pi_iff.2 fun i => hX i.1
  refine ⟨hX, ⟨fun I => { aemeasurable := (hI I).aemeasurable, isGaussian_map := ?_ }⟩,
    fun φ => ?_, fun φ ψ => ?_⟩
  · rw [Measure.map_map (hI I) hT]
    exact (h.gaussian.hasGaussianLaw I).isGaussian_map
  · rw [integral_map hT.aemeasurable (hX φ).aestronglyMeasurable]
    exact h.centered φ
  · rw [covariance_map (hX φ).aestronglyMeasurable (hX ψ).aestronglyMeasurable hT.aemeasurable]
    exact h.covariance_eq φ ψ

theorem gff_back {S : Set ℂ} (hS : IsOpen S) {μ : Measure PlaneField} {m : ℂ → ℝ}
    (hm : Harmonic S m) (c : ℝ)
    (hg : GFF μ (restrictField (win S)) (fun z => m z + c)) :
    GFF (μ.map (gaugeBack c)) (restrictField (win S)) m := by
  obtain ⟨hprob, hmeas, hZ⟩ := hg
  haveI := hprob
  refine ⟨(Measure.isProbabilityMeasure_map_iff (measurable_gaugeBack c).aemeasurable).2 inferInstance, hmeas, ?_⟩
  have hX (φ : Test (win S)) :
      Measurable fun y => restrictField (win S) y φ - ∫ z, m z * φ z :=
    ((measurable_distOn_apply φ).comp hmeas).sub measurable_const
  refine zbgff_map (measurable_gaugeBack c) hX ?_
  have hpts : points (win S) = S := hS.interior_eq
  have hmc : ContinuousOn m (points (win S)) := by
    rw [hpts]
    exact fun z hz => (hm z hz).1.continuousAt.continuousWithinAt
  have hl : LocallyIntegrableOn m (points (win S)) :=
    hmc.locallyIntegrableOn (win S).isOpen.measurableSet
  have hlc : LocallyIntegrableOn (fun _ : ℂ => c) (points (win S)) :=
    continuousOn_const.locallyIntegrableOn (win S).isOpen.measurableSet
  have e : (fun (φ : Test (win S)) y => restrictField (win S) (gaugeBack c y) φ
        - ∫ z, m z * φ z)
      = fun (φ : Test (win S)) y => restrictField (win S) y φ - ∫ z, (m z + c) * φ z := by
    funext φ y
    have hle : win S ≤ (⊤ : Window) := le_top
    have hsupp : tsupport (φ : ℂ → ℝ) ⊆ points (⊤ : Window) := fun z _ => trivial
    have hmass : mass (asTest (⊤ : Window) φ) = ∫ z, φ z := by
      unfold mass
      rw [N2_3.coe_asTest φ hsupp]
    have hsum : ∫ z, (m z + c) * φ z = (∫ z, m z * φ z) + c * ∫ z, φ z := by
      rw [← integral_const_mul, ← integral_add (N37_3.integrable_mul_test_of_loc hl φ)
        (N37_3.integrable_mul_test_of_loc hlc φ)]
      exact integral_congr_ae (ae_of_all _ fun z => add_mul _ _ _)
    rw [N2_3R.restrictField_apply hle, N2_3R.restrictField_apply hle]
    unfold gaugeBack
    rw [N25_2Pin.shift_apply, hmass, hsum]
    ring
  rw [e]
  exact hZ

/-! ### Change of probability space -/

theorem setLIntegral_comp {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
    {f : Ω → X} (hf : AEMeasurable f P) {A : Set X} (hA : MeasurableSet A) {φ : X → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ ω in f ⁻¹' A, φ (f ω) ∂P = ∫⁻ a in A, φ a ∂P.map f := by
  rw [Measure.restrict_map_of_aemeasurable hf hA, lintegral_map' hφ.aemeasurable]
  exact hf.restrict

theorem given_transfer {Ω Ω' X Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {Q : Measure Ω'}
    {F : Ω → X} {G : Ω → Y} {F' : Ω' → X} {G' : Ω' → Y} {K : X → Measure Y}
    (hFG : AEMeasurable (fun x => (F x, G x)) P)
    (hFG' : AEMeasurable (fun x => (F' x, G' x)) Q)
    (e : P.map (fun x => (F x, G x)) = Q.map (fun x => (F' x, G' x))) (hK : Measurable K)
    (h : Given Q F' G' K) : Given P F G K := by
  have hF : AEMeasurable F P := measurable_fst.comp_aemeasurable hFG
  have hG : AEMeasurable G P := measurable_snd.comp_aemeasurable hFG
  have hF' : AEMeasurable F' Q := measurable_fst.comp_aemeasurable hFG'
  have eF : P.map F = Q.map F' := by
    have h1 := congrArg (Measure.map Prod.fst) e
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hFG,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hFG'] at h1
  refine ⟨hF, hG, hK.aemeasurable, ?_, fun A B hA hB => ?_⟩
  · rw [eF]; exact h.2.2.2.1
  have hKB : Measurable fun a => K a B := (Measure.measurable_coe hB).comp hK
  have h1 := congrArg (fun μ : Measure (X × Y) => μ (A ×ˢ B)) e
  simp only [Measure.map_apply_of_aemeasurable hFG (hA.prod hB),
    Measure.map_apply_of_aemeasurable hFG' (hA.prod hB)] at h1
  calc P {ω | F ω ∈ A ∧ G ω ∈ B} = Q {ω | F' ω ∈ A ∧ G' ω ∈ B} := h1
    _ = ∫⁻ ω in F' ⁻¹' A, K (F' ω) B ∂Q := h.2.2.2.2 A B hA hB
    _ = ∫⁻ a in A, K a B ∂Q.map F' := setLIntegral_comp hF' hA hKB
    _ = ∫⁻ a in A, K a B ∂P.map F := by rw [eF]
    _ = ∫⁻ ω in F ⁻¹' A, K (F ω) B ∂P := (setLIntegral_comp hF hA hKB).symm

/-! ### The kernel on a standard space -/

/-- The properties of the terminal mean attached to a ground ray. -/
def Concl (p : Seed) (t₀ : ℝ) (K : Ray → Measure PlaneField) (a : Ray) : Prop :=
  ∃ m : ℂ → ℝ, Harmonic (Slit p t₀ a) m ∧ GFF (K a) (restrictField (win (Slit p t₀ a))) m ∧
    Survives p t₀ a m ∧ Growth (Slit p t₀ a) m

theorem build {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
    {h : Ω → PlaneField} {g : Ω → Ray} {t₀ : ℝ} (hp : p.good) (hk : p.q < 4)
    (hg : OneRay p P t₀ h g) :
    ∃ K : Ray → Measure PlaneField, Measurable K ∧
      Given P (fun x => (g x).ground) (fun x => (g x).groundField p (h x)) K ∧
      ∀ᵐ a ∂P.map (fun x => (g x).ground), Concl p t₀ K a := by
  have : IsProbabilityMeasure P := hg.prob
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  obtain ⟨G, hG, H, hH, K, hK, hgiven, hae⟩ := Survival.slit_law hp hk hg
  set c : ℝ := t₀ * p.σ with hc
  set K' : Ray → Measure PlaneField := fun a => (K (read a)).map (gaugeBack c) with hK'
  have hK'm : Measurable K' :=
    (Measure.measurable_map _ (measurable_gaugeBack c)).comp (K.measurable.comp measurable_read)
  have hzero : ∀ᵐ x ∂P, ∀ ρ : PlaneTest, ∫ z, ρ z = 0 → H x ρ = h x ρ := by
    filter_upwards [hae] with x hx ρ h0
    rw [hx.2.2.1, N21_2.shift_apply, show mass ρ = 0 from h0, mul_zero, add_zero]
  have hgrow := Growth.growth hr hg.law hG hH hzero K hgiven
  have hfacts : ∀ᵐ x ∂P, (g x).ground = seq (G x) ∧ read (seq (G x)) = G x ∧
      (g x).groundField p (h x) = gaugeBack c (H x) ∧ Concl p t₀ K' (seq (G x)) := by
    filter_upwards [hae, hgrow] with x hx hgr
    obtain ⟨hground, hrec, hHx, hslit, htip, -, m, hm, hgff, hlaws, hsurv⟩ := hx
    have hF : (g x).ground = seq (G x) := hground
    have hread : read (seq (G x)) = G x := by
      rw [← hF]
      exact Subtype.ext hrec
    have hT : (g x).groundField p (h x) = gaugeBack c (H x) := by
      unfold Ray.groundField gaugeBack
      rw [hHx]
      refine DFunLike.ext _ _ fun φ => ?_
      rw [N21_2.shift_apply, N21_2.shift_apply, N21_2.shift_apply]
      ring
    have hopen : IsOpen (slitSet (G x).1) := isOpen_slitSet htip
    have hmean : ∀ ψ : PlaneTest, tsupport ψ ⊆ slitSet (G x).1 →
        ∫ u, u ψ ∂K (G x) = ∫ z, (m z + c) * ψ z := by
      intro ψ hψ
      have hev : Measurable fun u : PlaneField => u ψ := measurable_distOn_apply ψ
      have h1 := integral_map (μ := K (G x)) (φ := fun u : PlaneField => u ψ) hev.aemeasurable
        (f := fun t : ℝ => t) aestronglyMeasurable_id
      rw [← h1, hlaws ψ hψ]
      exact integral_id_gaussianReal
    have hgrowth : Growth (slitSet (G x).1) m := by
      obtain ⟨C, hC, hb⟩ := hgr (slitSet (G x).1) hopen (fun z => m z + c)
        (hm.add (InnerProductSpace.harmonicOnNhd_const c)) hmean
      refine ⟨C + |c|, by positivity, fun n z hz hz1 hz2 => ?_⟩
      have h1 := hb n z hz hz1 hz2
      have h2 : |m z| ≤ |m z + c| + |c| := by
        have := abs_sub (m z + c) c
        simpa using this
      have h3 : |c| ≤ |c| * (1 + n) :=
        le_mul_of_one_le_right (abs_nonneg _) (by
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith)
      calc |m z| ≤ C * (1 + n) + |c| * (1 + n) := by linarith
        _ = (C + |c|) * (1 + n) := by ring
    refine ⟨hF, hread, hT, ?_⟩
    have hS : Slit p t₀ (seq (G x)) = slitSet (G x).1 := hslit
    have hKa : K' (seq (G x)) = (K (G x)).map (gaugeBack c) := by
      simp only [hK', hread]
    unfold Concl
    rw [hKa]
    refine ⟨m, ?_⟩
    have hsurv' : Survives p t₀ (seq (G x)) m := hsurv
    rw [hS]
    exact ⟨hm, gff_back hopen hm c hgff, hsurv', hgrowth⟩
  have hFae : (fun x => (g x).ground) =ᵐ[P] fun x => seq (G x) := hfacts.mono fun x hx => hx.1
  have hFmap : P.map (fun x => (g x).ground) = (P.map G).map seq := by
    rw [Measure.map_congr hFae, Measure.map_map measurable_seq hG]
    rfl
  have hreadm : ∀ᵐ q ∂P.map G, read (seq q) = q :=
    N21_2.ae_map_pred_standard hG (hfacts.mono fun x hx => hx.2.1)
  have hQ : ∀ᵐ q ∂P.map G, Concl p t₀ K' (seq q) :=
    N21_2.ae_map_pred_standard hG (hfacts.mono fun x hx => hx.2.2.2)
  refine ⟨K', hK'm, ?_, by rw [hFmap]; exact ae_map_seq hreadm hQ⟩
  have hFm : AEMeasurable (fun x => (g x).ground) P :=
    (measurable_seq.comp hG).aemeasurable.congr hFae.symm
  have hGae : (fun x => (g x).groundField p (h x)) =ᵐ[P] fun x => gaugeBack c (H x) :=
    hfacts.mono fun x hx => hx.2.2.1
  refine ⟨hFm, ((measurable_gaugeBack c).comp hH).aemeasurable.congr hGae.symm,
    hK'm.aemeasurable, ae_of_all _ fun a => ?_, fun A B hA hB => ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff (measurable_gaugeBack c).aemeasurable).2 inferInstance
  have hA' : MeasurableSet (seq ⁻¹' A) := hA.preimage measurable_seq
  have hB' : MeasurableSet (gaugeBack c ⁻¹' B) := hB.preimage (measurable_gaugeBack c)
  have e1 : P {x | (g x).ground ∈ A ∧ (g x).groundField p (h x) ∈ B}
      = P {x | G x ∈ seq ⁻¹' A ∧ H x ∈ gaugeBack c ⁻¹' B} := by
    refine measure_congr (hfacts.mono fun x hx => ?_)
    change ((g x).ground ∈ A ∧ (g x).groundField p (h x) ∈ B)
      = (seq (G x) ∈ A ∧ gaugeBack c (H x) ∈ B)
    rw [hx.1, hx.2.2.1]
  have e2 : (fun x => (g x).ground) ⁻¹' A =ᵐ[P] G ⁻¹' (seq ⁻¹' A) := by
    refine hfacts.mono fun x hx => ?_
    change ((g x).ground ∈ A) = (seq (G x) ∈ A)
    rw [hx.1]
  rw [e1, hgiven.2.2.2.2 _ _ hA' hB']
  refine Eq.trans ?_ (setLIntegral_congr e2).symm
  refine lintegral_congr_ae (ae_restrict_of_ae (hfacts.mono fun x hx => ?_))
  change K (G x) (gaugeBack c ⁻¹' B) = K' ((g x).ground) B
  rw [hx.1]
  simp only [hK', hx.2.1]
  rw [Measure.map_apply (measurable_gaugeBack c) hB]

end TerminalAssembly

open TerminalAssembly

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}

/-- **Node 29.7, the terminal field given the whole ground ray.** -/
theorem terminal {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (_hf : Anchored p P (θ 0) (fun x => γ x 0) h) :
    ∃ K : Ray → Measure PlaneField,
      Given P (fun x => (γ x 0).ground) (fun x => (γ x 0).groundField p (h x)) K ∧
      ∀ᵐ a ∂P.map (fun x => (γ x 0).ground), ∃ m : ℂ → ℝ,
        Harmonic (Slit p (θ 0) a) m ∧ GFF (K a) (restrictField (win (Slit p (θ 0) a))) m ∧
        Survives p (θ 0) a m ∧ Growth (Slit p (θ 0) a) m := by
  have hone : OneRay p P (θ 0) h (fun x => γ x 0) := OneRay.of_conicPair hg
  obtain ⟨Q, h', -, g', hQ⟩ := Canonical.exists_standard hp hone
  letI : StandardBorelSpace N21_2.EntranceSample := StandardBorelSpace.prod
  obtain ⟨K, hKm, hgiven, hae⟩ := build hp hk hQ
  obtain ⟨μ₀, hμ⟩ := Canonical.exists_pair_law hp hk (θ 0)
  have h1 := hμ hone
  have h2 := hμ hQ
  have eF : P.map (fun x => (γ x 0).ground) = Q.map (fun x => (g' x).ground) := by
    have e := congrArg (Measure.map Prod.fst) (h1.2.trans h2.2.symm)
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h1.1,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h2.1] at e
  refine ⟨K, given_transfer h1.1 h2.1 (h1.2.trans h2.2.symm) hKm hgiven, ?_⟩
  rw [eF]
  exact hae

end IGBlueprint.Lib.N29_7
