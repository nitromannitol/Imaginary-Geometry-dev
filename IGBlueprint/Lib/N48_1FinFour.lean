import IGBlueprint.Lib.N48_1FinStage
import IGBlueprint.Lib.N48_1FinSpot
import IGBlueprint.Lib.N29_12FinGrid

/-!
# Node 48.1: four rays give a limit of contacts

`spot_of`: the deterministic part. `spot_pos`: for the canonical rays of two angles there is, with positive probability, a
point of both lines at which contacts accumulate and which is on none of the two next walls.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_9Fin (Smp3 nu3)
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath measurable_rayCode)

section Det
variable {p : Seed} {α β φ ψ : ℝ} {a b f c : PlaneRay}

theorem eta_deck {θ θ' : ℝ} (hP : Pair p θ θ' a c) {s : ℝ} {m : ℤ} (h : a.tipLog s ∈ range (deck m ∘ c.tipLog)) :
    ∃ u, c.η u = a.η s := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u, ?_⟩
  rw [← hP.new.exp, ← hP.old.exp, ← hu]
  exact (exp_deck m _).symm

theorem spot_of (hb : Pair p α β a b) (hf : Pair p α φ a f) (hc : Pair p α ψ a c) (h1 : Below b.tipLog f.tipLog)
    (h2 : Below f.tipLog c.tipLog) {t₁ t₂ : ℚ} (hfree : ∀ s ∈ Icc (t₁ : ℝ) t₂, ∀ u, c.η u ≠ a.η s) {s u : ℝ}
    (hs : s ∈ Icc (t₁ : ℝ) t₂) (hu : f.η u = a.η s)
    (htwo : ∀ t₁ t₂ : ℚ, (∃ t : ℝ, t₁ ≤ t ∧ t < t₂ ∧ a.tipLog t ∈ range f.tipLog) → a.tipLog t₂ ∉ range f.tipLog →
      ∃ s₁ s₂ : ℝ, t₁ ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ t₂ ∧ (∃ u, b.η u = a.η s₁) ∧ ∃ u, b.η u = a.η s₂) :
    Spot a.tipLog b.tipLog s := by
  have la := hb.old.line
  have lb := hb.new.line
  have lf := hf.new.line
  have lc := hc.new.line
  have ld := fun {g : ℝ → ℂ} (hg : ProperLine g) (n : ℤ) => N29_2.properLine_deck hg n
  have hca : Below (deck (-1) ∘ c.tipLog) a.tipLog := by
    have := N29_9Fin.below_shift lc (ld la 1) hc.below.2 (-1)
    rwa [N29_9Fin.deck_comp, show (1 : ℤ) + -1 = 0 by norm_num, N29_7Fin.deck_zero_fun] at this
  -- the points of the first ray on a lower sheet
  have low : ∀ {g : ℝ → ℂ}, ProperLine g → Below g c.tipLog → ∀ t, a.tipLog t ∈ range (deck (-1) ∘ g) →
      a.tipLog t ∈ range (deck (-1) ∘ c.tipLog) := fun hg hB t ht =>
    squeeze_mem' (ld hg _) (ld lc _) la (N29_9Fin.below_shift hg lc hB (-1)) hca ht
  have o1 := ((N29_9Fin.line_embedding (ld lc (-1))).isClosed_range.preimage la.cont).isOpen_compl
  have s1 : a.tipLog s ∉ range (deck (-1) ∘ c.tipLog) := fun h => by
    obtain ⟨u, hu⟩ := eta_deck hc h
    exact hfree s hs u hu
  have hsf : a.tipLog s ∈ range f.tipLog := (eta_cases hf hu).elim id fun h => absurd (low lf h2 s h) s1
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 o1 s s1
  refine ⟨fun ε hε => ?_, fun h => ?_, fun h => s1 (low lb (h1.trans h2) s h)⟩
  · have hm : 0 < min ε ε₀ := lt_min hε hε₀
    obtain ⟨r₂, hr₂, hr, -⟩ := off_time hf (show s < s + min ε ε₀ by linarith)
    obtain ⟨r₁, hr₁, hr₁'⟩ := exists_rat_btwn (show s - min ε ε₀ < s by linarith)
    obtain ⟨s₁, s₂, a1, a2, a3, ⟨u₁, a4⟩, ⟨u₂, a5⟩⟩ := htwo r₁ r₂ ⟨s, hr₁'.le, hr₂.1, hsf⟩ hr
    have near : ∀ t : ℝ, r₁ ≤ t → t ≤ r₂ → ∀ u, b.η u = a.η t → a.tipLog t ∈ range b.tipLog := fun t b1 b2 u hu => by
      refine (eta_cases hb hu).elim id fun h => absurd (low lb (h1.trans h2) t h) (hball ?_)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr₂.2, min_le_right ε ε₀]
    exact ⟨s₁, s₂, by linarith [min_le_left ε ε₀], a2, by linarith [min_le_left ε ε₀, hr₂.2],
      near s₁ a1 (by linarith) u₁ a4, near s₂ (by linarith) a3 u₂ a5⟩
  · obtain ⟨u, hu⟩ := eta_of hc (squeeze_mem la lc (ld la 1) hc.below.1 hc.below.2 h)
    exact hfree s hs u hu

end Det

/-- A limit of contacts between the wall of the first ray and the wall of index `n` of the second ray. -/
structure Lim (A B : PlaneRay) (n : ℤ) (s : ℝ) : Prop where
  fg : Below (lowA A) (upB B n)
  gf : Below (upB B n) (deck 1 ∘ lowA A)
  na : ∀ s₁ s₂, s₁ < s₂ → ∃ r ∈ Ioo s₁ s₂, lowA A r ∉ range (upB B n)
  spot : Spot (lowA A) (upB B n) s

theorem line_index (B : PlaneRay) (m : ℤ) : (B.addIndex m).tipLog = N29_11Fin.line B m :=
  funext fun t => N29_1.tipLog_addIndex m t

theorem lowA_eq (A : PlaneRay) : lowA A = A.tipLog := N29_7Fin.deck_zero_fun A.tipLog

section Canon
open IGBlueprint.Lib.N28_4Fin (plaw isProb_plaw Nice)
open IGBlueprint.Lib.N29_12Fin (con Smp exists_smp ae_con fits_conic)

variable {p : Seed} {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray}

theorem fam3 (hp : p.good) (hS : ∀ α, Smp p Φ α (S α)) (θ : Fin 3 → ℝ) :
    RayFamily (.plane p.r) p (plaw p) (fun _ => 0) θ id (fun h k => S (θ k) h) := by
  have := isProb_plaw hp
  have hγ : Measurable fun (h : PlaneField) (k : Fin 3) => S (θ k) h := measurable_pi_iff.2 fun k => (hS (θ k)).meas
  exact ⟨fits_conic hp, inferInstance, ⟨aemeasurable_id, Measure.map_id⟩, fun k => (hS (θ k)).sample,
    N28_4Fin.indep_graph measurable_id hγ⟩

/-- The sample of three rays consists of the canonical rays. -/
theorem canon3 (hp : p.good) (hk : p.q < 4) (hΦ : PlaneVersion p Φ) (hS : ∀ α, Smp p Φ α (S α)) {θ : Fin 3 → ℝ} {e : PlaneField → Fin 3 → PlaneRay}
    {j : PlaneField → Fin 3 → ℤ} (T : Smp3 (plaw p) p θ id (fun h k => S (θ k) h) e j) :
    ∀ᵐ h ∂plaw p, ∀ k, e h k = con Φ (θ k) h ∧ ∀ i, S (θ k) h = ((con Φ (θ k) h).addIndex i).sequence → j h k = i := by
  refine ae_all_iff.2 fun k => ?_
  filter_upwards [T.seq, T.nice, ae_con hp hk hΦ (θ k), (hS (θ k)).seq] with h a1 a2 a3 ⟨i, hi⟩
  have key : ∀ i, S (θ k) h = ((con Φ (θ k) h).addIndex i).sequence → e h k = con Φ (θ k) h ∧ j h k = i := fun i hi =>
    N29_9Fin.sequence_inj (a2 k).1 a3 ((a1 k).symm.trans hi)
  exact ⟨(key i hi).1, fun i hi => (key i hi).2⟩

theorem shift_nu {X Y : PlaneRay} (hX : ProperLine X.tipLog) (hY : ProperLine Y.tipLog) {k₀ k₁ k₂ : ℤ}
    (h : Below X.tipLog (Y.addIndex (k₂ - k₁)).tipLog) :
    Below (X.addIndex (k₁ - k₀)).tipLog (Y.addIndex (k₂ - k₀)).tipLog := by
  have e : ∀ (Z : PlaneRay) (m : ℤ), (Z.addIndex m).tipLog = deck m ∘ Z.tipLog := fun Z m => line_index Z m
  rw [e] at h
  have h1 := N29_9Fin.below_shift hX (N29_2.properLine_deck hY _) h (k₁ - k₀)
  rw [N29_9Fin.deck_comp, show k₂ - k₁ + (k₁ - k₀) = k₂ - k₀ by ring] at h1
  rwa [e, e]

/-- The middle ray meets the first ray in a stretch off the third ray. -/
def meetSet : Set ((RayPath × RayPath) × RayPath) :=
  ⋃ t₁ : ℚ, ⋃ t₂ : ℚ, ⋃ _ : t₁ < t₂, (Prod.fst ⁻¹' hitSet t₁ t₂)ᶜ ∩ (fun q => (q.1.1, q.2)) ⁻¹' hitSet t₁ t₂

theorem meas_meetSet : MeasurableSet meetSet :=
  .iUnion fun _ => .iUnion fun _ => .iUnion fun _ => ((meas_hitSet _ _).preimage measurable_fst).compl.inter
    ((meas_hitSet _ _).preimage (by fun_prop))

theorem mem_meet {q : (RayPath × RayPath) × RayPath} : q ∈ meetSet ↔ ∃ t₁ t₂ : ℚ, t₁ < t₂ ∧
    (∀ s ∈ Icc (t₁ : ℝ) t₂, ∀ u, (rayDecode q.1.2).η u ≠ (rayDecode q.1.1).η s) ∧
      ∃ s ∈ Icc (t₁ : ℝ) t₂, ∃ u, (rayDecode q.2).η u = (rayDecode q.1.1).η s := by
  simp only [meetSet, mem_iUnion]
  constructor
  · rintro ⟨t₁, t₂, h, h1, h2⟩
    exact ⟨t₁, t₂, h, fun s hs u hu => h1 ⟨s, hs, u, hu⟩, h2⟩
  · rintro ⟨t₁, t₂, h, h1, h2⟩
    exact ⟨t₁, t₂, h, fun ⟨s, hs, u, hu⟩ => h1 s hs u hu, h2⟩

/-- **With positive probability contacts accumulate at a good point.** -/
theorem spot_pos (hp : p.good) (hk : p.q < 4) (hΦ : PlaneVersion p Φ) {α β φ ψ : ℝ} (h0 : 0 ≤ α) (h1 : α < β) (h2 : β < φ)
    (h3 : φ < ψ) (h4 : ψ < p.r / p.σ) (W₁ : Touch p ![α, φ, ψ]) (W₂ : Touch p ![α, β, φ]) :
    ∃ N : Set PlaneField, MeasurableSet N ∧ (¬ ∀ᵐ h ∂plaw p, h ∉ N) ∧
      ∀ᵐ h ∂plaw p, h ∈ N → ∃ n s, Lim (con Φ α h) (con Φ β h) n s := by
  choose S hS using exists_smp hp hk hΦ
  have hstd : N22_1Fin.StdAe (plaw p) := N24_2Fin.stdAe_std _
  obtain ⟨e, j, T⟩ := N29_9Fin.exists_smp3 hp hk (fam3 hp hS ![α, φ, ψ])
  obtain ⟨e', j', T'⟩ := N29_9Fin.exists_smp3 hp hk (fam3 hp hS ![α, β, φ])
  have hpr : ∀ {θ : Fin 3 → ℝ} {e : PlaneField → Fin 3 → PlaneRay} {j : PlaneField → Fin 3 → ℤ}
      (T : Smp3 (plaw p) p θ id (fun h k => S (θ k) h) e j), θ 1 < θ 2 → θ 2 - θ 1 < p.r / p.σ →
      ∀ᵐ x ∂plaw p, Pair p (θ 1) (θ 2) (e x 1) ((e x 2).addIndex (j x 2 - j x 1)) := fun T c1 c2 => by
    have T2 := T.pair (s := ![1, 2]) (by decide)
    filter_upwards [N29_8Geo.ae_pair (N29_2Closed.n29_1_of @N27_5Closed.n27_5 @N28_2Proof.n28_2)
      (N29_2Closed.n29_2_of @N27_5Closed.n27_5 @N28_2Proof.n28_2) hp hk T2.fam ⟨sub_pos.2 c1, c2⟩, T2.frozen, T.nice,
      T2.nu_fine] with x a1 a2 a3 a4
    exact a1 _ _ (a3 1).2 a4 a2.1 a2.2.1
  have hcode : AEMeasurable (fun h => (outs e j h, rayCode (nu3 e j 1 h))) (plaw p) :=
    ((measurable_rayCode.comp_aemeasurable (T.meas_e 0)).prodMk
      (measurable_rayCode.comp_aemeasurable (N29_9Fin.aem_nu3 T 2))).prodMk
        (measurable_rayCode.comp_aemeasurable (N29_9Fin.aem_nu3 T 1))
  refine ⟨hcode.mk _ ⁻¹' meetSet, meas_meetSet.preimage hcode.measurable_mk, fun hn => ?_, ?_⟩
  · refine stage_one T hstd h0 (h1.trans h2) h3 h4 W₁ ?_
    filter_upwards [hn, hcode.ae_eq_mk, read3 T] with x a1 a2 a3 t₁ t₂ ht hfree s hs u hu
    refine a1 (show hcode.mk _ x ∈ meetSet from ?_)
    rw [← a2, mem_meet]
    refine ⟨t₁, t₂, ht, ?_, s, hs, u, ?_⟩
    · show ∀ s ∈ Icc (t₁ : ℝ) t₂, ∀ u, (rayDecode (rayCode _)).η u ≠ (rayDecode (rayCode _)).η s
      rw [a3.1, a3.2.1]; exact hfree
    · show (rayDecode (rayCode _)).η u = (rayDecode (rayCode _)).η s
      rw [a3.1, a3.2.2]; exact hu
  filter_upwards [hcode.ae_eq_mk, read3 T, stage_two T' hstd h0 h1 h2 (h3.trans h4) W₂, canon3 hp hk hΦ hS T, canon3 hp hk hΦ hS T',
    pair3 T (k := 1) (by decide) ⟨sub_pos.2 (h1.trans h2), show φ - α < _ by linarith⟩,
    pair3 T (k := 2) (by decide) ⟨sub_pos.2 (h1.trans (h2.trans h3)), show ψ - α < _ by linarith⟩,
    pair3 T' (k := 1) (by decide) ⟨sub_pos.2 h1, show β - α < _ by linarith⟩,
    hpr T h3 (show ψ - φ < _ by linarith), hpr T' h2 (show φ - β < _ by linarith), (hS α).seq, (hS φ).seq, T.nice, T'.nice]
    with x a2 a3 b1 b2 b3 b4 b5 b6 b7 b8 ⟨iα, hα⟩ ⟨iφ, hφ⟩ b9 b10 hN
  change hcode.mk _ x ∈ meetSet at hN
  rw [← a2, mem_meet] at hN
  obtain ⟨t₁, t₂, ht, hfree, s, hs, u, hu⟩ := hN
  change ∀ s ∈ Icc (t₁ : ℝ) t₂, ∀ u, (rayDecode (rayCode _)).η u ≠ (rayDecode (rayCode _)).η s at hfree
  change (rayDecode (rayCode _)).η u = (rayDecode (rayCode _)).η s at hu
  rw [a3.1, a3.2.1] at hfree
  rw [a3.1, a3.2.2] at hu
  have c0 : e x 0 = con Φ α x := (b2 0).1
  have c0' : e' x 0 = con Φ α x := (b3 0).1
  have c1' : e' x 1 = con Φ β x := (b3 1).1
  have d0 : j x 0 = iα := (b2 0).2 _ hα
  have d0' : j' x 0 = iα := (b3 0).2 _ hα
  have d1 : j x 1 = iφ := (b2 1).2 _ hφ
  have d2' : j' x 2 = iφ := (b3 2).2 _ hφ
  have hF : nu3 e j 1 x = nu3 e' j' 2 x := by
    show (e x 1).addIndex _ = (e' x 2).addIndex _
    rw [(b2 1).1, (b3 2).1, d0, d0', d1, d2']; rfl
  have hA : e x 0 = e' x 0 := c0.trans c0'.symm
  have p1 : Below (nu3 e' j' 1 x).tipLog (nu3 e' j' 2 x).tipLog :=
    shift_nu (b10 1).2.line (b10 2).2.line b8.below.1
  have p2 : Below (nu3 e j 1 x).tipLog (nu3 e j 2 x).tipLog := shift_nu (b9 1).2.line (b9 2).2.line b7.below.1
  rw [hF] at p2 b4 hu
  rw [hA] at b4 b5 hu hfree
  have hsp := spot_of b6 b4 b5 p1 p2 hfree hs hu b1
  refine ⟨j' x 1 - j' x 0 - 1, s, ?_⟩
  have hB : upB (con Φ β x) (j' x 1 - j' x 0 - 1) = (nu3 e' j' 1 x).tipLog := by
    show N29_11Fin.line _ _ = ((e' x 1).addIndex _).tipLog
    rw [line_index, c1', sub_add_cancel]
  have hL : lowA (con Φ α x) = (e' x 0).tipLog := by rw [lowA_eq, c0']
  refine ⟨?_, ?_, fun s₁ s₂ h12 => ?_, ?_⟩
  · rw [hB, hL]; exact b6.below.1
  · rw [hB, hL]; exact b6.below.2
  · obtain ⟨q, hq, hq', -⟩ := off_time b6 h12
    exact ⟨q, hq, by rw [hB, hL]; exact hq'⟩
  · rw [hB, hL]; exact hsp

end Canon

end IGBlueprint.Lib.N48_1Fin
