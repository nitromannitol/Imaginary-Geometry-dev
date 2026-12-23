import IGBlueprint.Lib.N39_2FinFib

/-!
# Node 39.2: the lifts of the two rays

`duoStep`: the step `DuoStep`. The two properties of a fixed fibre are Borel conditions on the pair of coded rays.
`pocketStep`: the step `PocketStep`, without hypotheses.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N39_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_15Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N22_1Fin (rayDecode RayPath)

/-- Contacts at arbitrarily small times. -/
def BE : Set (RayPath × RayPath) := {z | ∀ n : ℕ, ∃ q : ℝ × ℝ, q.2 ≤ -(n : ℝ) ∧ z.2.2.2 q.2 = z.1.2.2 q.1}

theorem measurable_BE : MeasurableSet BE := by
  have e : BE = ⋂ n : ℕ, {z | ∃ q : ℝ × ℝ, q.2 ≤ -(n : ℝ) ∧ z.2.2.2 q.2 = z.1.2.2 q.1} := by ext z; simp [BE]
  rw [e]
  refine MeasurableSet.iInter fun n => ?_
  have c1 : IsClosed {q : (RayPath × RayPath) × (ℝ × ℝ) | q.2.2 ≤ -(n : ℝ)} := isClosed_le (by fun_prop) continuous_const
  have c2 : IsClosed {q : (RayPath × RayPath) × (ℝ × ℝ) | q.1.2.2.2 q.2.2 = q.1.1.2.2 q.2.1} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have h : IsClosed {q : (RayPath × RayPath) × (ℝ × ℝ) | q.2.2 ≤ -(n : ℝ) ∧ q.1.2.2.2 q.2.2 = q.1.1.2.2 q.2.1} := c1.inter c2
  exact measurableSet_setOfPred.2 (N29_8Plane.meas_ex h)

/-- The logarithm of the tip as a Borel function. -/
def Mt (t : ℝ) : PlaneRay → ℂ := Classical.choose (N29_2.exists_measurable_tipLog_at t)

theorem measurable_Mt (t : ℝ) : Measurable (Mt t) := (Classical.choose_spec (N29_2.exists_measurable_tipLog_at t)).1

theorem Mt_eq (t : ℝ) {e : PlaneRay} (h : Fine e) : Mt t e = e.tipLog t :=
  (Classical.choose_spec (N29_2.exists_measurable_tipLog_at t)).2 e h.gen (h.ne t)

/-- A contact with the next sheet, seen at rational times. -/
def BF : Set (RayPath × RayPath) := {z | ∃ N : ℕ, ∀ k : ℕ, ∃ s u : ℚ, |(s : ℝ)| ≤ N ∧ |(u : ℝ)| ≤ N ∧
  ‖Mt u (rayDecode z.2) - deck 1 (Mt s (rayDecode z.1))‖ < 1 / (k + 1 : ℝ)}

theorem measurable_BF : MeasurableSet BF := by
  have e : BF = ⋃ N : ℕ, ⋂ k : ℕ, ⋃ s : ℚ, ⋃ u : ℚ, {z | |(s : ℝ)| ≤ N ∧ |(u : ℝ)| ≤ N ∧
      ‖Mt u (rayDecode z.2) - deck 1 (Mt s (rayDecode z.1))‖ < 1 / (k + 1 : ℝ)} := by ext z; simp [BF]
  rw [e]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun k => MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun u => ?_
  have h1 : Measurable fun z : RayPath × RayPath => Mt u (rayDecode z.2) :=
    (measurable_Mt u).comp (N22_1Fin.measurable_rayDecode.comp measurable_snd)
  have h2 : Measurable fun z : RayPath × RayPath => deck 1 (Mt s (rayDecode z.1)) := by
    have hd : Continuous (deck 1) := by unfold deck; fun_prop
    exact hd.measurable.comp ((measurable_Mt s).comp (N22_1Fin.measurable_rayDecode.comp measurable_fst))
  have h3 : MeasurableSet {z : RayPath × RayPath |
      ‖Mt u (rayDecode z.2) - deck 1 (Mt s (rayDecode z.1))‖ < 1 / (k + 1 : ℝ)} :=
    measurableSet_lt (h1.sub h2).norm measurable_const
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter h3)

theorem mem_BF {z : RayPath × RayPath} (h1 : Fine (rayDecode z.1)) (h2 : Fine (rayDecode z.2)) :
    z ∈ BF ↔ ∃ s u, (rayDecode z.2).tipLog u = deck 1 ((rayDecode z.1).tipLog s) := by
  have hd : Continuous (deck 1) := by unfold deck; fun_prop
  set G : ℝ × ℝ → ℝ := fun q => ‖(rayDecode z.2).tipLog q.2 - deck 1 ((rayDecode z.1).tipLog q.1)‖ with hG
  have hGc : Continuous G := ((h2.cont.comp continuous_snd).sub (hd.comp (h1.cont.comp continuous_fst))).norm
  constructor
  · rintro ⟨N, hN⟩
    have hK : IsCompact (Icc (-(N : ℝ)) N ×ˢ Icc (-(N : ℝ)) N) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn ⟨(0, 0), by simp⟩ hGc.continuousOn
    refine ⟨q.1, q.2, ?_⟩
    have h0 : G q = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨s, u, hs, hu, h⟩ := hN k
      rw [Mt_eq _ h1, Mt_eq _ h2] at h
      have h3 : G q ≤ G (s, u) := hmin ⟨abs_le.1 hs, abs_le.1 hu⟩
      have h4 : G (s, u) < 1 / (k + 1 : ℝ) := h
      linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  · rintro ⟨s, u, h⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (|s| + |u| + 1)
    refine ⟨N, fun k => ?_⟩
    have h0 : G (s, u) < 1 / (k + 1 : ℝ) := by
      have : G (s, u) = 0 := by rw [hG]; simp [h]
      rw [this]; positivity
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (isOpen_lt hGc continuous_const) (s, u) h0
    obtain ⟨s', a1, a2⟩ := exists_rat_btwn (show s < s + min δ 1 by linarith [lt_min hδ one_pos])
    obtain ⟨u', b1, b2⟩ := exists_rat_btwn (show u < u + min δ 1 by linarith [lt_min hδ one_pos])
    have m1 := min_le_left δ 1
    have m2 := min_le_right δ 1
    refine ⟨s', u', ?_, ?_, ?_⟩
    · have := abs_add_le s (s' - s); rw [add_sub_cancel, abs_of_pos (sub_pos.2 a1)] at this
      linarith [abs_nonneg u]
    · have := abs_add_le u (u' - u); rw [add_sub_cancel, abs_of_pos (sub_pos.2 b1)] at this
      linarith [abs_nonneg s]
    · rw [Mt_eq _ h1, Mt_eq _ h2]
      have h5 : ((s' : ℝ), (u' : ℝ)) ∈ Metric.ball (s, u) δ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨by rw [abs_of_pos (sub_pos.2 a1)]; linarith, by rw [abs_of_pos (sub_pos.2 b1)]; linarith⟩
      exact hb h5

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}

/-- **The lifts of a pair of rays with a small gap.** -/
theorem ae_duo (hp : p.good) (hk : p.q < 4) (hσ : 0 < p.σ) (hinj : avoid p.q ≤ p.ρ) {e : Ω → Fin 2 → PlaneRay}
    {j : Ω → Fin 2 → ℤ} (S : Smp P p θ h γ e j) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ))
    (hs : (θ 1 - θ 0) * p.σ / lam p.q - 2 < avoid p.q) (hl : avoid p.q ≤ (p.r - (θ 1 - θ 0) * p.σ) / lam p.q - 2) :
    ∀ᵐ x ∂P, IsDuo (e x) := by
  have hI : ∀ k, ∀ᵐ x ∂P, Function.Injective (e x k).η := fun k => by
    have h1 := ae_injective_rayLaw_of_avoid hp hk hinj
    rw [← N24_5.Closed.map_fst_entrance hp, ← (S.law k).2] at h1
    exact ae_of_ae_map (S.law k).1 (ae_of_ae_map measurable_fst.aemeasurable h1)
  have h1 := from_fibres S hd (A := fun a => Function.Injective a.η ∧ Fine a) (B := BEᶜ ∪ BF)
    (measurable_BE.compl.union measurable_BF) fun a κ hA F => by
      filter_upwards [fibre_early hp hk hσ hd F hs hA.1, fibre_far hp hk hσ hd F hl hA.1, F.pair] with y h2 h3 h4
      rintro (h5 | h5)
      · refine h5 fun n => ?_
        obtain ⟨s, u, hu, he⟩ := h2 (-(n : ℝ))
        refine ⟨(s, u), hu.le, ?_⟩
        have := congrArg Complex.exp he
        rw [h4.new.exp, h4.old.exp] at this
        exact this
      · obtain ⟨s, u, he⟩ := (mem_BF (z := (a, y.1)) hA.2 h4.new).1 h5
        exact h3 s u he
  have h2 := ae_pair (N29_2Closed.n29_1_of @N27_5Closed.n27_5 @N28_2Proof.n28_2)
    (N29_2Closed.n29_2_of @N27_5Closed.n27_5 @N28_2Proof.n28_2) hp hk S.fam hd
  filter_upwards [h1, h2, S.nice, S.frozen, S.nu_fine, hI 0, hI 1] with x h3 h4 h5 h6 h7 h8 h9
  have hP := h4 _ _ (h5 0).2 h7 h6.1 h6.2.1
  obtain ⟨s, t, hs', ht', h10⟩ := h3 ⟨h8, (h5 0).2⟩
  have hne : ∀ t, (nu e j x).η t = (e x 1).η t := fun t => rfl
  refine ⟨(e x 0).tipLog, (nu e j x).tipLog, ⟨hP.old.line, hP.new.line, hP.below.1, hP.below.2, ?_, ?_, ?_, ?_, ?_⟩,
    hP.old.exp, fun t => by rw [hP.new.exp, hne]⟩
  · intro x y x' y' hxy hxy' he
    refine hP.noarc 0 hxy' ?_
    rw [← he, N29_5Fin.deck_zero_comp]
    exact image_subset_range _ _
  · intro s t hst
    simp only [Function.comp_apply, hP.old.exp] at hst
    exact h8 hst
  · intro s t hst
    simp only [Function.comp_apply, hP.new.exp, hne] at hst
    exact h9 hst
  · intro a b hab
    refine h10 (Or.inr ((mem_BF (z := (s, t)) (by rw [hs']; exact hP.old) (by rw [ht']; exact hP.new)).2 ⟨a, b, ?_⟩))
    show (rayDecode t).tipLog b = deck 1 ((rayDecode s).tipLog a)
    rw [hs', ht']; exact hab
  · intro N
    have h11 : (s, t) ∈ BE := by_contra fun h => h10 (Or.inl h)
    obtain ⟨n, hn⟩ := exists_nat_gt (-N)
    obtain ⟨⟨a, b⟩, hb, he⟩ := h11 n
    have he' : (nu e j x).η b = (e x 0).η a := by rw [← hs', ← ht']; exact he
    have hb' : b < N := by have : b ≤ -(n : ℝ) := hb; linarith
    refine ⟨a, b, hb', ?_⟩
    rcases on_walls hP he' with ⟨r, hr⟩ | ⟨r, hr⟩
    · have := congrArg Complex.exp hr
      rw [hP.old.exp, hP.new.exp, he'] at this
      rw [← hr, h8 this]
    · exfalso
      refine h10 (Or.inr ((mem_BF (z := (s, t)) (by rw [hs']; exact hP.old) (by rw [ht']; exact hP.new)).2 ⟨r, b, ?_⟩))
      show (rayDecode t).tipLog b = deck 1 ((rayDecode s).tipLog r)
      rw [hs', ht']; exact hr.symm

/-- **The step `DuoStep`.** -/
theorem duoStep : DuoStep := by
  intro θ F hF
  have hp := good hk2
  have hprob := isProb_plaw hp
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  have hσ : 0 < (sd 2).σ := N29_12Fin.σ_pos hp hk2.2
  have eσ : (sd 2).σ = 1 / Real.sqrt 2 := by
    change 2 / Real.sqrt 2 - Real.sqrt 2 / 2 = _
    field_simp; nlinarith
  have eσ' : (sd 2).σ * Real.sqrt 2 = 1 := by rw [eσ]; field_simp
  have el : lam (sd 2).q = π / Real.sqrt 2 := rfl
  have e0 : (sd 2).ρ = 0 := by change (2 : ℝ) - 2 + fullTurn * 0 / lam 2 = 0; simp
  have er : (sd 2).r = 2 * π * (sd 2).σ := by
    change ((sd 2).ρ + 2) * lam (sd 2).q = _
    rw [e0, el, eσ]; ring
  have hρ : avoid (sd 2).q ≤ (sd 2).ρ := by
    rw [e0]; change (2 : ℝ) / 2 - 2 ≤ 0; norm_num
  have hgap : ang θ (π / 4) 1 - ang θ (π / 4) 0 = π / 2 := by unfold ang; simp; ring
  have hrσ : (sd 2).r / (sd 2).σ = 2 * π := by rw [er, mul_div_cancel_right₀ _ hσ.ne']
  have ev : avoid (sd 2).q = -1 := by change (2 : ℝ) / 2 - 2 = -1; norm_num
  have hd : ang θ (π / 4) 1 - ang θ (π / 4) 0 ∈ Ioo 0 ((sd 2).r / (sd 2).σ) := by
    rw [hgap, hrσ]; constructor <;> linarith [Real.pi_pos]
  choose S hS using fun α => N29_12Fin.exists_smp hp hk2.2 hF α
  have hγ : Measurable fun h : PlaneField => fun i : Fin 2 => S (ang θ (π / 4) i) h :=
    measurable_pi_iff.2 fun i => (hS _).meas
  have hc : conicPair (sd 2) (plaw (sd 2)) (ang θ (π / 4)) id fun h i => S (ang θ (π / 4) i) h :=
    ⟨N29_12Fin.fits_conic hp, inferInstance, ⟨aemeasurable_id, Measure.map_id⟩, fun i => (hS _).sample,
      indep_graph measurable_id hγ⟩
  obtain ⟨e, j, hsm⟩ := IGBlueprint.Lib.N29_8Fin.exists_smp hp hk2.2 hc
  have h1 := ae_duo hp hk2.2 hσ hρ hsm hd (by
    rw [hgap, ev, el, eσ]; field_simp; norm_num) (by
    rw [hgap, ev, el, er, eσ]; field_simp; norm_num)
  have h2 : ∀ k, ∀ᵐ x ∂plaw (sd 2), e x k = ray F (ang θ (π / 4) k) 0 x := fun k => by
    have h3 := hF.2
    rw [← (hsm.law k).2] at h3
    exact (ae_of_ae_map (hsm.law k).1 h3).mono fun x hx => hx.symm
  filter_upwards [h1, ae_all_iff.2 h2] with x h3 h4
  have : e x = fun i => ray F (ang θ (π / 4) i) 0 x := funext h4
  rwa [this] at h3

/-- **The step `PocketStep`.** -/
theorem pocketStep : PocketStep := pocket_of_duo duoStep 
  (N28_4Fin.n28_3_of @N27_5Closed.n27_5 @N28_2Proof.n28_2 2 0 0 hk2 (by
    have := N29_12Fin.σ_pos (good hk2) hk2.2
    change 0 < chi 2 at this
    linarith)).2.2.2.1

end IGBlueprint.Lib.N39_2Fin
