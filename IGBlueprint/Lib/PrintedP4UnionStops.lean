import IGBlueprint.Lib.PrintedP4UnionRay
import IGBlueprint.Lib.N28_2Copies

/-!
# Tools for the law of several stopped flow lines

A stopping time can be read from the variables through which its past factors; a closed set misses a
compact set if it keeps a positive distance from it; both kinds of flow line are recovered from
their values at the rational times.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.PrintedIV.LineLocal IGBlueprint.Lib
open IGBlueprint.Lib.N25_6Fin (posAt)

/-- **Reading a stopping time.** The events `σ ≤ d n` are read from `R` and the past at time `d n`.
On `E`, `R` is a function of `V`, and the past at time `t` is a function of `V` when `t` is below
the reading time `T V`, or at all times when `V ∈ A`. Then on `E` the event that `σ` is below the
reading time (or `V ∈ A`) is an event of `V`, and on it `σ` is a function of `V`. -/
theorem stop_read {Ω β 𝒱 ℛ Λ : Type} [MeasurableSpace Ω] [MeasurableSpace β] [Nonempty β]
    [LinearOrder β] [MeasurableSpace 𝒱] [MeasurableSpace ℛ] [MeasurableSpace Λ] (P : Measure Ω)
    (e : β → EReal) (he : MeasurableEmbedding e) (hmono : ∀ s t, e s ≤ e t ↔ s ≤ t)
    (d : ℕ → β) (hd : ∀ (s : β) (x : EReal), e s < x → ∃ n, s ≤ d n ∧ e (d n) < x)
    (σ : Ω → β) (π : β → Ω → Λ) (πv : 𝒱 → β → Λ) (hπv : ∀ n, Measurable fun v => πv v (d n))
    (V : Ω → 𝒱) (R : Ω → ℛ) (Φ : 𝒱 → ℛ) (hΦ : Measurable Φ)
    (T : 𝒱 → EReal) (hT : Measurable T) (A : Set 𝒱) (hA : MeasurableSet A) (E : Set Ω)
    (hR : ∀ᵐ ω ∂P, ω ∈ E → R ω = Φ (V ω))
    (hK : ∀ n, Known P (observed fun ω => (R ω, π (d n) ω)) {ω | σ ω ≤ d n})
    (hread : ∀ᵐ ω ∂P, ω ∈ E → ∀ t, (e t < T (V ω) ∨ V ω ∈ A) → πv (V ω) t = π t ω) :
    ∃ (S : 𝒱 → β) (C : Set 𝒱), Measurable S ∧ MeasurableSet C ∧ ∀ᵐ ω ∂P, ω ∈ E →
      ((e (σ ω) < T (V ω) ∨ V ω ∈ A) ↔ V ω ∈ C) ∧ (V ω ∈ C → S (V ω) = σ ω) := by
  have hC : ∀ n, ∃ C : Set (ℛ × Λ), MeasurableSet C ∧
      ∀ᵐ ω ∂P, σ ω ≤ d n ↔ (R ω, π (d n) ω) ∈ C := by
    intro n
    obtain ⟨B, ⟨C, hC, rfl⟩, h⟩ := hK n
    exact ⟨C, hC, h⟩
  choose C hCm hCae using hC
  set M : ℕ → Set 𝒱 := fun n =>
    {v | (e (d n) < T v ∨ v ∈ A) ∧ (Φ v, πv v (d n)) ∈ C n} with hM
  have hMm : ∀ n, MeasurableSet (M n) := fun n =>
    ((measurableSet_lt measurable_const hT).union hA).inter ((hΦ.prodMk (hπv n)) (hCm n))
  set s : 𝒱 → EReal := fun v => ⨅ n, if v ∈ M n then e (d n) else ⊤ with hs
  have hsm : Measurable s :=
    Measurable.iInf fun n => Measurable.ite (hMm n) measurable_const measurable_const
  obtain ⟨g, hgm, hg⟩ := he.exists_measurable_extend (g := id) measurable_id (fun _ => inferInstance)
  refine ⟨g ∘ s, {v | s v < T v ∨ v ∈ A}, hgm.comp hsm, (measurableSet_lt hsm hT).union hA, ?_⟩
  filter_upwards [hR, hread, ae_all_iff.2 hCae] with ω hRω hrω hCω hE
  have mem : ∀ n, (e (d n) < T (V ω) ∨ V ω ∈ A) → (V ω ∈ M n ↔ σ ω ≤ d n) := by
    intro n hn
    show (_ ∧ _) ↔ _
    rw [hCω n, hRω hE, ← hrω hE (d n) hn]
    exact and_iff_right hn
  have low : e (σ ω) ≤ s (V ω) := le_iInf fun n => by
    split_ifs with h
    · exact (hmono _ _).2 ((mem n h.1).1 h)
    · exact le_top
  have up : (e (σ ω) < T (V ω) ∨ V ω ∈ A) → s (V ω) ≤ e (σ ω) := by
    intro h
    refine le_of_forall_gt_imp_ge_of_dense fun x hx => ?_
    obtain ⟨y, hxy, hyx, hyT⟩ : ∃ y : EReal, e (σ ω) < y ∧ y ≤ x ∧ (y ≤ T (V ω) ∨ V ω ∈ A) := by
      by_cases hAv : V ω ∈ A
      · exact ⟨x, hx, le_rfl, Or.inr hAv⟩
      · exact ⟨min x (T (V ω)), lt_min hx (h.resolve_right hAv), min_le_left _ _,
          Or.inl (min_le_right _ _)⟩
    obtain ⟨n, hn, hny⟩ := hd (σ ω) y hxy
    have hcond : e (d n) < T (V ω) ∨ V ω ∈ A :=
      hyT.imp (fun h => hny.trans_le h) id
    refine iInf_le_of_le n ?_
    rw [if_pos ((mem n hcond).2 hn)]
    exact (hny.trans_le hyx).le
  have iff : (e (σ ω) < T (V ω) ∨ V ω ∈ A) ↔ (s (V ω) < T (V ω) ∨ V ω ∈ A) := by
    constructor
    · intro h
      exact h.imp_left fun h' => (up h).trans_lt h'
    · exact fun h => h.imp_left fun h' => low.trans_lt h'
  refine ⟨iff, fun hv => ?_⟩
  have e1 : s (V ω) = e (σ ω) := le_antisymm (up (iff.2 hv)) low
  show g (s (V ω)) = σ ω
  rw [e1]
  exact congrFun hg (σ ω)

/-! ### Missing a compact set -/

/-- The set keeps a positive distance from `K`. -/
def Clear (K S : Set ℂ) : Prop := ∃ m : ℕ, ∀ x ∈ S, (m : ℝ≥0∞)⁻¹ ≤ Metric.infEDist x K

theorem clear_iff {K : Set ℂ} (hK : IsCompact K) (S : Set ℂ) :
    Clear K S ↔ Disjoint (closure S) K := by
  constructor
  · rintro ⟨m, hm⟩
    refine Set.disjoint_left.2 fun y hy hyK => ?_
    have h1 : closure S ⊆ {x | (m : ℝ≥0∞)⁻¹ ≤ Metric.infEDist x K} :=
      closure_minimal hm (isClosed_le continuous_const Metric.continuous_infEDist)
    have h2 : (m : ℝ≥0∞)⁻¹ ≤ Metric.infEDist y K := h1 hy
    rw [Metric.infEDist_zero_of_mem hyK] at h2
    exact (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top m)).not_ge h2
  · intro h
    obtain ⟨r, hr, hrb⟩ := Metric.exists_pos_forall_lt_edist hK isClosed_closure h.symm
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.2 hr.ne')
    refine ⟨m, fun x hx => Metric.le_infEDist.2 fun y hy => ?_⟩
    rw [edist_comm]
    exact (hm.trans (hrb y hy x (subset_closure hx))).le

theorem measurableSet_clear {X ι : Type} [MeasurableSpace X] [Countable ι] (K : Set ℂ)
    (guard : ι → X → Prop) (pt : ι → X → ℂ) (hg : ∀ i, MeasurableSet {x | guard i x})
    (hp : ∀ i, Measurable (pt i)) :
    MeasurableSet {x | Clear K {y | ∃ i, guard i x ∧ y = pt i x}} := by
  have e : {x | Clear K {y | ∃ i, guard i x ∧ y = pt i x}} =
      ⋃ m : ℕ, ⋂ i, {x | guard i x → (m : ℝ≥0∞)⁻¹ ≤ Metric.infEDist (pt i x) K} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, Clear]
    refine exists_congr fun m => ⟨fun h i hi => h _ ⟨i, hi, rfl⟩, ?_⟩
    rintro h y ⟨i, hi, rfl⟩
    exact h i hi
  rw [e]
  refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun i => ?_
  have h2 : MeasurableSet {x | (m : ℝ≥0∞)⁻¹ ≤ Metric.infEDist (pt i x) K} :=
    measurableSet_le measurable_const (Metric.continuous_infEDist.measurable.comp (hp i))
  have e2 : {x | guard i x → (m : ℝ≥0∞)⁻¹ ≤ Metric.infEDist (pt i x) K} =
      {x | guard i x}ᶜ ∪ {x | (m : ℝ≥0∞)⁻¹ ≤ Metric.infEDist (pt i x) K} := by
    ext x
    exact imp_iff_not_or
  rw [e2]
  exact (hg i).compl.union h2

/-! ### The boundary line -/

/-- The trace of a boundary line up to `σ` is the closure of its recorded rational values. -/
theorem closure_linePast {Ω : Type} [MeasurableSpace Ω] (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (ω : Ω) (s : ℝ≥0∞) (hs : s ≤ ζ ω) (hc : ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω}) :
    closure (range (linePast η ζ s ω).2) = closure (η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s}) := by
  have hle : ∀ q : ℚ≥0, min (min ((q : ℝ≥0) : ℝ≥0∞) s) (ζ ω) = min ((q : ℝ≥0) : ℝ≥0∞) s :=
    fun q => min_eq_left ((min_le_right _ _).trans hs)
  have hne : ∀ q : ℚ≥0, min ((q : ℝ≥0) : ℝ≥0∞) s ≠ ⊤ := fun q =>
    ((min_le_left _ _).trans_lt ENNReal.coe_lt_top).ne
  refine Subset.antisymm (closure_mono ?_) (closure_minimal ?_ isClosed_closure)
  · rintro _ ⟨q, rfl⟩
    refine ⟨_, ?_, rfl⟩
    show (((min (min ((q : ℝ≥0) : ℝ≥0∞) s) (ζ ω)).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ s
    rw [hle q, ENNReal.coe_toNNReal (hne q)]
    exact min_le_right _ _
  · rintro _ ⟨t, ht, rfl⟩
    have htz : (t : ℝ≥0∞) ≤ ζ ω := ht.trans hs
    have hm : ∀ n, ((dyad n t : ℚ≥0) : ℝ≥0∞) ≤ (t : ℝ≥0∞) := fun n =>
      ENNReal.coe_le_coe.2 (dyad_le _ _)
    have hv : ∀ n, (linePast η ζ s ω).2 (dyad n t) = η ω ((dyad n t : ℚ≥0) : ℝ≥0) := by
      intro n
      show η ω (min (min (((dyad n t : ℚ≥0) : ℝ≥0) : ℝ≥0∞) s) (ζ ω)).toNNReal = _
      have h1 : (((dyad n t : ℚ≥0) : ℝ≥0) : ℝ≥0∞) ≤ s := (ENNReal.coe_le_coe.2 (dyad_le _ _)).trans ht
      rw [hle, min_eq_left h1, ENNReal.toNNReal_coe]
    have hlim : Tendsto (fun n => η ω ((dyad n t : ℚ≥0) : ℝ≥0)) atTop (𝓝 (η ω t)) := by
      refine (hc t htz).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_dyad t, ?_⟩)
      exact Eventually.of_forall fun n =>
        (ENNReal.coe_le_coe.2 (dyad_le n t)).trans htz
    exact mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ⟨_, hv n⟩)

/-- A boundary line stopped at `σ`, whose trace misses a closed set containing `W`, enters `W`
only strictly after `σ`, or never. -/
theorem line_before {η : ℝ≥0 → ℂ} {ζ σ : ℝ≥0∞} (hs : σ ≤ ζ)
    (hc : ContinuousOn η {t | (t : ℝ≥0∞) ≤ ζ}) {K W : Set ℂ} (hK : IsClosed K) (hW : W ⊆ K)
    (hd : Disjoint (closure (η '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ})) K) :
    σ < InteractingSLE.Sec6.firstEntrance W
        (fun q : ℚ≥0 => η (min ((q : ℝ≥0) : ℝ≥0∞) ζ).toNNReal) ∨
      InteractingSLE.Sec6.firstEntrance W
        (fun q : ℚ≥0 => η (min ((q : ℝ≥0) : ℝ≥0∞) ζ).toNNReal) = ⊤ := by
  have hval : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ σ → η t ∉ K := fun t ht h =>
    Set.disjoint_left.1 hd (subset_closure (mem_image_of_mem η ht)) h
  have hmin : ∀ q : ℚ≥0, min ((q : ℝ≥0) : ℝ≥0∞) ζ ≠ ⊤ := fun q =>
    ((min_le_left _ _).trans_lt ENNReal.coe_lt_top).ne
  have hbefore : ∀ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) ≤ σ →
      η (min ((q : ℝ≥0) : ℝ≥0∞) ζ).toNNReal ∉ W := by
    intro q hq h
    rw [min_eq_left (hq.trans hs), ENNReal.toNNReal_coe] at h
    exact hval _ hq (hW h)
  by_cases htop : σ = ⊤
  · right
    refine iInf_eq_top.2 fun q => iInf_eq_top.2 fun h => ?_
    exact absurd h (hbefore q (htop ▸ le_top))
  left
  lift σ to ℝ≥0 using htop with a
  have hav : (a : ℝ≥0∞) ≤ ζ := hs
  have hnear : ∀ᶠ t in 𝓝[{t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ}] a, η t ∈ Kᶜ :=
    (hc a hav).eventually (hK.isOpen_compl.mem_nhds (hval a le_rfl))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  have hlt : (a : ℝ≥0∞) < ((a + (δ / 2).toNNReal : ℝ≥0) : ℝ≥0∞) := by
    refine ENNReal.coe_lt_coe.2 (lt_add_of_pos_right _ ?_)
    exact Real.toNNReal_pos.2 (half_pos hδ)
  refine hlt.trans_le (le_iInf₂ fun q hq => ?_)
  by_contra hc'
  rw [not_le, ENNReal.coe_lt_coe] at hc'
  rcases le_or_gt ((q : ℝ≥0)) a with h1 | h1
  · exact hbefore q (ENNReal.coe_le_coe.2 h1) hq
  set m : ℝ≥0 := (min ((q : ℝ≥0) : ℝ≥0∞) ζ).toNNReal with hm
  have hme : (m : ℝ≥0∞) = min ((q : ℝ≥0) : ℝ≥0∞) ζ := ENNReal.coe_toNNReal (hmin q)
  have ham : a ≤ m := by
    rw [← ENNReal.coe_le_coe, hme]
    exact le_min (ENNReal.coe_le_coe.2 h1.le) hav
  have hmq : m ≤ (q : ℝ≥0) := by
    rw [← ENNReal.coe_le_coe, hme]
    exact min_le_left _ _
  have hdist : dist m a < δ := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 ham))]
    have h2 : (m : ℝ) ≤ (a : ℝ) + δ / 2 := by
      have := NNReal.coe_le_coe.2 (hmq.trans hc'.le)
      rwa [NNReal.coe_add, Real.coe_toNNReal _ (half_pos hδ).le] at this
    linarith
  have : η m ∈ Kᶜ := hball ⟨hdist, show (m : ℝ≥0∞) ≤ ζ by rw [hme]; exact min_le_right _ _⟩
  exact this (hW hq)

/-! ### The interior line -/

/-- The properties of a sampled ray at one outcome which the trace needs. -/
structure RayFacts (V : Window) (z : ℂ) (γ : Ray) : Prop where
  cont : ContinuousOn (Ray.logPath V γ) {t | Ray.live V γ t}
  stage : ∀ n, Continuous (γ n).η ∧ Tendsto (γ n).η atBot (𝓝 0) ∧
    ∀ t ≤ Ray.endTime V γ n, Complex.exp (Ray.logPath V γ t) = (γ n).η t
  noCross : ∀ n s t, s < t → t ≤ Ray.endTime V γ n →
    ¬ ∀ u ∈ Icc s t, (γ n).η u ∈ insert (0 : ℂ) ((γ n).η '' Iic s)

theorem ae_rayFacts {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k θ : ℝ) (hk : flowing k)
    (b : Steps) (hb : b.valid) (h : Ω → HField) (z : ℂ) (γ : Ω → Ray)
    (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ) :
    ∀ᵐ ω ∂P, RayFacts (around hWin z) z (γ ω) := by
  have hp : (Seed.flow k 0 0).good := by
    refine ⟨hk.1, ?_⟩
    simp [Seed.flow]
    linarith [hk.2]
  have hq : (Seed.flow k 0 0).q < 4 := by simpa [Seed.flow] using hk.2
  have hfits : (Background.proper hWin b.mean).fits (Seed.flow k 0 0) := N43_1Fin.half_fits hb
  filter_upwards [N28_2.ae_line_facts hp hq hfits hγ,
    N28_2.ae_noCross hp hq hfits hγ] with ω h1 h2
  exact ⟨h1.1, h1.2.2, h2⟩

theorem rayLive_mono {V : Window} {γ : Ray} {s t : ℝ} (hst : s ≤ t) (ht : Ray.live V γ t) :
    Ray.live V γ s := by
  obtain ⟨n, hn⟩ := ht
  exact ⟨n, hst.trans hn⟩

theorem ray_passage (z : ℂ) (γ : Ray) (k θ : ℝ) :
    (Passage.ray hWin z γ k θ).I = {t | Ray.live (around hWin z) γ t} ∧
      (Passage.ray hWin z γ k θ).pos =
        fun t => Complex.exp (Ray.logPath (around hWin z) γ t) + z := by
  refine ⟨rfl, funext fun t => ?_⟩
  show Complex.exp (deck 0 (Ray.logPath (around hWin z) γ t)) + z = _
  simp [deck]

/-- The values of the record of an interior line which are not the filling zero. -/
def rayPoints (z : ℂ) (c : ℚ → ℂ) : Set ℂ := {x | ∃ q, c q ≠ 0 ∧ x = Complex.exp (c q) + z}

/-- The trace of an interior line up to `t` is the closure of its recorded points. -/
theorem closure_rayPast {Ω : Type} [MeasurableSpace Ω] (z : ℂ) (γ : Ω → Ray) (k θ t : ℝ) (ω : Ω)
    (F : RayFacts (around hWin z) z (γ ω)) :
    closure (rayPoints z (rayPast z γ k θ t ω)) =
      closure ((Passage.ray hWin z (γ ω) k θ).pos ''
        ((Passage.ray hWin z (γ ω) k θ).I ∩ Iic t)) := by
  obtain ⟨hI, hpos⟩ := ray_passage z (γ ω) k θ
  rw [hI, hpos]
  set V := around hWin z with hV
  set f : ℝ → ℂ := fun s => Complex.exp (Ray.logPath V (γ ω) s) + z with hf
  have hrec : ∀ q : ℚ, rayPast z γ k θ t ω q =
      if Ray.live V (γ ω) (min (q : ℝ) t) then Ray.logPath V (γ ω) (min (q : ℝ) t) else 0 := by
    intro q
    show (if min (q : ℝ) t ∈ (Passage.ray hWin z (γ ω) k θ).I then _ else _) = _
    rw [hI]
    rfl
  refine Subset.antisymm (closure_mono ?_) (closure_minimal ?_ isClosed_closure)
  · rintro x ⟨q, hq0, rfl⟩
    rw [hrec q] at hq0 ⊢
    split_ifs at hq0 ⊢ with hl
    · exact ⟨_, ⟨hl, mem_Iic.2 (min_le_right _ _)⟩, rfl⟩
    · exact absurd rfl hq0
  · rintro _ ⟨s, ⟨hsl, hst⟩, rfl⟩
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have hfc : ContinuousOn f {u | Ray.live V (γ ω) u} :=
      (Complex.continuous_exp.comp_continuousOn F.cont).add continuousOn_const
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hfc s hsl) ε hε
    obtain ⟨q, hq1, hq2, hq0⟩ : ∃ q : ℚ, s - δ < q ∧ (q : ℝ) < s ∧
        Ray.logPath V (γ ω) q ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨n, hn⟩ := id hsl
      have hsub : Ioo (s - δ) s ⊆ {u | Ray.live V (γ ω) u} := fun u hu => rayLive_mono hu.2.le hsl
      have hz0 : EqOn (Ray.logPath V (γ ω)) 0 (Ioo (s - δ) s) := by
        have hD : EqOn (Ray.logPath V (γ ω)) 0 (Ioo (s - δ) s ∩ range ((↑) : ℚ → ℝ)) := by
          rintro u ⟨hu, q, rfl⟩
          exact hcon q hu.1 hu.2
        refine hD.of_subset_closure (F.cont.mono hsub) continuousOn_const inter_subset_left ?_
        exact Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
      have h1 : s - δ < s - δ / 2 := by linarith
      have h2 : s - δ / 2 < s - δ / 4 := by linarith
      have h3 : s - δ / 4 < s := by linarith
      have heta : ∀ u ∈ Ioo (s - δ) s, (γ ω n).η u = 1 := by
        intro u hu
        rw [← (F.stage n).2.2 u (hu.2.le.trans hn), hz0 hu]
        exact Complex.exp_zero
      refine F.noCross n (s - δ / 2) (s - δ / 4) h2 (h3.le.trans hn) fun u hu => ?_
      refine mem_insert_of_mem _ ⟨s - δ / 2, self_mem_Iic, ?_⟩
      rw [heta _ ⟨h1, h2.trans h3⟩, heta u ⟨h1.trans_le hu.1, hu.2.trans_lt h3⟩]
    have hql : Ray.live V (γ ω) q := rayLive_mono hq2.le hsl
    have hmin : min (q : ℝ) t = q := min_eq_left (hq2.le.trans hst)
    refine ⟨f q, ⟨q, ?_, ?_⟩, ?_⟩
    · rw [hrec q, hmin, if_pos hql]; exact hq0
    · rw [hrec q, hmin, if_pos hql]
    · rw [dist_comm]
      refine hball hql ?_
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
      linarith

/-- The seed is on the trace of the interior line at every time. -/
theorem seed_mem_closure {V : Window} {z : ℂ} {γ : Ray} (F : RayFacts V z γ) (t : ℝ) :
    z ∈ closure ((fun s => Complex.exp (Ray.logPath V γ s) + z) ''
      ({s | Ray.live V γ s} ∩ Iic t)) := by
  have hlim : Tendsto (fun s => (γ 0).η s + z) atBot (𝓝 z) := by
    simpa using (F.stage 0).2.1.add_const z
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [eventually_le_atBot (Ray.endTime V γ 0), eventually_le_atBot t] with s h1 h2
  refine ⟨s, ⟨⟨0, h1⟩, h2⟩, ?_⟩
  show Complex.exp (Ray.logPath V γ s) + z = (γ 0).η s + z
  rw [(F.stage 0).2.2 s h1]

end IGBlueprint.PrintedIV
