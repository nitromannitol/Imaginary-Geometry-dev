import IGBlueprint.Lib.N73_1FinLift
import IGBlueprint.Lib.N73_1FinTwo
import IGBlueprint.Lib.N81_3FinStub

/-! # Node 81.3 (corrected): proof

`corrected : Corrected`. The circle Brownian motion is the law of `pr` on a sample space of two Wiener paths and a uniform angle. The first clause is `read_stub`,
the second `given_recent` with `tv_lim`, the third `Cut.κ_mid`. The laws of the tails and of the stubs are compared by `equiv_law`; the tail of the process is
trivial by `tail_trivial`, and the last clause follows on one level of the filtration (`stubs_trivial`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 QuantumZipper.RS RadTransfer

/-- The parameters of a good pair. -/
theorem pair_facts {p : PairParameters} (hp : p.good) : 0 < p.q ∧ -2 < p.ρ ∧ circleVariance p = 4*p.q/(p.ρ+2)^2 ∧
    ∀ β, circleDrift p β = 2*p.q*(-β/Real.sqrt p.q)/(p.ρ+2) := by
  have hq := hp.1.1
  have hr : 0 < p.r := hp.2.1.trans hp.2.2
  have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hq
  have hl : lam p.q = π/Real.sqrt p.q := rfl
  have hl0 : 0 < lam p.q := by rw [hl]; positivity
  have hρ : p.ρ + 2 = p.r/lam p.q := by
    unfold PairParameters.ρ PairParameters.left PairParameters.right; field_simp; ring
  have hρ0 : 0 < p.ρ + 2 := hρ ▸ div_pos hr hl0
  refine ⟨hq, by linarith, rfl, fun β => ?_⟩
  unfold circleDrift AnnularCut.γ fullTurn
  have hr2 : p.r = (p.ρ+2) * (π/Real.sqrt p.q) := by rw [hρ, ← hl, div_mul_cancel₀ _ hl0.ne']
  rw [hr2]
  have h2 : Real.sqrt p.q ^ 2 = p.q := Real.sq_sqrt hq.le
  have hπ := Real.pi_pos
  field_simp
  rw [h2]

/-- **The conditional law of the displacement over `[-S,S]`** given a tail. -/
theorem mid_cond {v m₀ m₁ : ℝ} (hv : 0 < v) {S : ℝ≥0} (hS : 0 < S) {n : ℕ} (hn : (S : ℝ) < n) :
    Conditional (Q0.map (pr v m₀ m₁)) (circleTails n) (midDisplacement S) (fun z J => NormalAt J (S*z.2.2/n) (2*v*S*(1-S/n))) := by
  have h := N73_1Fin.given_map_right (given_recent (m₀ := m₀) (m₁ := m₁) hv hS hn) (measurable_snd (α := ℝ → ℂ) (β := ℝ))
  refine ⟨_, h, ae_of_all _ fun z => ?_⟩
  have hS' : (0 : ℝ) < S := hS
  have hn0 : (0 : ℝ) < n := hS'.trans hn
  have h1 : (0 : ℝ) ≤ v*(n-S) := (mul_pos hv (sub_pos.2 hn)).le
  set C := cut m₀ m₁ hv hS hn
  have e : (kn hv hS hn m₀ m₁ z).map Prod.snd = gaussianReal (C.mm z.2.2) C.vm := by
    unfold kn
    rw [Measure.map_map measurable_snd (push_measurable _)]
    exact C.κ_mid z.2.2
  have hV : (C.V : ℝ) = v*(n-S) := Real.coe_toNNReal _ h1
  have hI : (C.vI : ℝ) = v*(2*S) := Real.coe_toNNReal _ (by positivity)
  have e1 : C.mm z.2.2 = S*z.2.2/n := by
    unfold Cut.mm
    rw [hV, hI, show C.mI = (m₀+m₁)*S from rfl, show C.ma = m₀*(n-S) from rfl, show C.mc = m₁*(n-S) from rfl]
    have : v*(2*S) + (v*(n-S) + v*(n-S)) = 2*v*n := by ring
    rw [this]; field_simp; ring
  have e2 : (C.vm : ℝ) = 2*v*S*(1-S/n) := by
    unfold Cut.vm
    push_cast
    rw [hV, hI]
    have : v*(2*S) + (v*(n-S) + v*(n-S)) = 2*v*n := by ring
    rw [this]; field_simp; ring
  show NormalAt ((kn hv hS hn m₀ m₁ z).map Prod.snd) (S*z.2.2/n) (2*v*S*(1-S/n))
  rw [e, ← e1, ← e2]
  exact normalAt_gaussian _ _

theorem limUnder_eventually {f g : ℕ → ℝ} (h : ∀ᶠ n in atTop, f n = g n) : limUnder atTop f = limUnder atTop g := by
  unfold limUnder
  rw [Filter.map_congr h]

/-- **The common tail of the two stubs is trivial** under every probability law which is absolutely continuous for two rays and an integer. -/
theorem stubs_trivial (p : PairParameters) (hq : 0 < p.q) (hρ : -2 < p.ρ) (μ μ' : ℝ) (Q : Measure ((PlaneRay × PlaneRay) × ℤ))
    (hQ : Q ≪ two p.q p.ρ μ μ') (V : (PlaneRay × PlaneRay) × ℤ → ℝ) (hV : commonTailValue Q (stubWithInteger p) V) : ∃ c, ∀ᵐ x ∂Q, V x = c := by
  obtain ⟨N, hN⟩ := hV
  have hN' : ∀ n, ∃ f : Curve × Curve × ℤ → ℝ, Measurable f ∧ (N ≤ n → ∀ᵐ x ∂Q, f (stubWithInteger p n x) = V x) := fun n => by
    by_cases h : N ≤ n
    · obtain ⟨-, f, hf, h1⟩ := hN n h; exact ⟨f, hf, fun _ => h1⟩
    · exact ⟨fun _ => 0, measurable_const, fun h' => absurd h' h⟩
  choose f hf hfV using hN'
  choose F hF hFs using fun n => exists_read p hq hρ μ μ' n
  let g : ℕ → Tl → ℝ := fun n => f n ∘ F n
  have hg : ∀ n, Measurable (g n) := fun n => (hf n).comp (hF n)
  let W : ℕ → Tl → ℝ := fun m y => limUnder atTop fun n => g n (low m n y)
  have hW : ∀ m, Measurable (W m) := fun m =>
    (StronglyMeasurable.limUnder fun n => ((hg n).comp (low_measurable m n)).stronglyMeasurable).measurable
  have hv : 0 < 4*p.q/(p.ρ+2)^2 := by have : 0 < p.ρ + 2 := by linarith
                                      positivity
  set v := 4*p.q/(p.ρ+2)^2
  set m₀ := 2*p.q*μ/(p.ρ+2)
  set m₁ := 2*p.q*μ'/(p.ρ+2)
  have hp := pr_measurable (v := v) (m₀ := m₀) (m₁ := m₁)
  obtain ⟨c, hc⟩ := tail_trivial (v := v) (m₀ := m₀) (m₁ := m₁) hv (G := fun x => limUnder atTop fun n => g n (circleTails n (pr v m₀ m₁ x))) 0
    (g := W) (fun m _ => hW m) (fun m _ => ae_of_all _ fun x => limUnder_eventually (by
      filter_upwards [eventually_ge_atTop m] with n hn
      rw [low_tails (pr_continuous x) hn]))
  refine ⟨c, ?_⟩
  have hset : MeasurableSet {y : Tl | W 1 y = c} := hW 1 (measurableSet_singleton c)
  have h1 : ∀ᵐ y ∂(Q0.map (pr v m₀ m₁)).map (circleTails 1), W 1 y = c := by
    rw [Measure.map_map (tails_measurable 1) hp, ae_map_iff ((tails_measurable 1).comp hp).aemeasurable hset]
    filter_upwards [hc] with x hx
    refine (limUnder_eventually ?_).trans hx
    filter_upwards [eventually_ge_atTop 1] with n hn
    show g n (low 1 n (circleTails 1 (pr v m₀ m₁ x))) = _
    rw [low_tails (pr_continuous x) hn]
  have h2 : ∀ᵐ y ∂(two p.q p.ρ μ μ').map (psi p.ρ 1), W 1 y = c := (equiv_law hq hρ μ μ' le_rfl).2.ae_le h1
  have h3 := ae_of_ae_map (psi_measurable p.ρ 1).aemeasurable h2
  have hcont : ∀ ν, ∀ᵐ e ∂wpLaw p.q p.ρ ν, Continuous (ph p.ρ e) := fun ν => by
    filter_upwards [(N38_6Fin.wp_law' ν hq hρ).2.1] with e he
    exact ph_continuous (continuous_of_generated he.1).1 he.2.1
  filter_upwards [hQ.ae_le h3, hQ.ae_le (two_fst hq hρ μ μ' (hcont μ)), hQ.ae_le (two_snd hq hρ μ μ' (hcont μ')),
    hQ.ae_le (ae_all_iff.2 hFs), ae_all_iff.2 fun n => ae_all_iff.2 fun h : N ≤ n => hfV n h] with x h4 h5 h6 h7 h8
  rw [← h4]
  symm
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop N] with n hn hnN
  show V x = f n (F n (low 1 n (psi p.ρ 1 x)))
  rw [low_psi h5 h6 hn, h7 n, h8 n hnN]

/-- **Node 81.3** (corrected). -/
theorem corrected : Corrected := by
  intro p hp j
  obtain ⟨hq, hρ, hv', hm⟩ := pair_facts hp
  have hv : 0 < circleVariance p := by
    have : 0 < p.ρ + 2 := by linarith
    rw [hv']; positivity
  set μ := -j.1/Real.sqrt p.q
  set μ' := -j.2/Real.sqrt p.q
  have hpr := pr_measurable (v := circleVariance p) (m₀ := circleDrift p j.1) (m₁ := circleDrift p j.2)
  have hRp : IsProbabilityMeasure (two p.q p.ρ μ μ') := two_prob hq hρ μ μ'
  refine ⟨fun β t => ?_, ⟨Q0.map (pr (circleVariance p) (circleDrift p j.1) (circleDrift p j.2)), circleBrownian_pr hv, fun S hS => ?_, fun S hS n hn => ?_, ?_⟩,
    fun Q hQ hQp V hV => stubs_trivial p hq hρ μ μ' Q hQ V hV⟩
  · obtain ⟨F, hF, h⟩ := read_stub (-β/Real.sqrt p.q) t hq hρ
    refine ⟨(measurable_pi_iff.2 fun s => N73_1Fin.measurable_cis.comp (ph_measurable p.ρ _)).aemeasurable, Prod.fst ∘ F, measurable_fst.comp hF, ?_⟩
    filter_upwards [h] with e he
    show (F _).1 = _
    exact congrArg Prod.fst he
  · lift S to ℝ≥0 using hS.le
    have hS' : 0 < S := hS
    obtain ⟨K, h1, h2⟩ := exists_kernels (m₀ := circleDrift p j.1) (m₁ := circleDrift p j.2) hv hS'
    exact ⟨K, h1, tv_lim hv hS' h2⟩
  · lift S to ℝ≥0 using hS.le
    exact mid_cond hv hS hn
  · choose F hF hFs using fun n => exists_read p hq hρ μ μ' n
    have hst : ∀ n, AEMeasurable (stubWithInteger p n) (two p.q p.ρ μ μ') := fun n =>
      ⟨_, (hF n).comp (psi_measurable p.ρ n), (hFs n).mono fun x hx => hx.symm⟩
    have h0 : IsProbabilityMeasure ((two p.q p.ρ μ μ').map (stubWithInteger p 0)) := (Measure.isProbabilityMeasure_map_iff (hst 0)).2 hRp
    obtain ⟨F0, hF0, hF0'⟩ := transport (v := circleVariance p) (m₀ := circleDrift p j.1) (m₁ := circleDrift p j.2) 0
      ((two p.q p.ρ μ μ').map (stubWithInteger p 0))
    refine ⟨fun n => if n = 0 then F0 else F n, fun n => ?_, fun V hV => ?_⟩
    · by_cases hn : n = 0
      · subst hn
        simp only [ite_true]
        exact Eqv.of_eq hF0'
      · simp only [hn, ite_false]
        have h1 := Eqv.map (equiv_law hq hρ μ μ' (Nat.one_le_iff_ne_zero.2 hn)) (hF n)
        rw [← hv', ← hm j.1, ← hm j.2] at h1
        refine Eqv.trans h1 (Eqv.of_eq ?_)
        rw [Measure.map_map (hF n) (psi_measurable p.ρ n)]
        exact Measure.map_congr (hFs n)
    · obtain ⟨N, hN⟩ := hV
      choose! f hf hfV using fun n (h : n ≥ N) => (hN n h).2
      obtain ⟨c, hc⟩ := tail_trivial (v := circleVariance p) (m₀ := circleDrift p j.1) (m₁ := circleDrift p j.2) hv (G := fun x => V (pr _ _ _ x)) N hf
        fun n hn => ae_of_ae_map hpr.aemeasurable (hfV n hn)
      refine ⟨c, ?_⟩
      have hT := tails_measurable N
      have h2 : ∀ᵐ X ∂Q0.map (pr (circleVariance p) (circleDrift p j.1) (circleDrift p j.2)), f N (circleTails N X) = c := by
        refine (ae_map_iff hpr.aemeasurable (((hf N le_rfl).comp hT) (measurableSet_singleton c))).2 ?_
        filter_upwards [hc, ae_of_ae_map hpr.aemeasurable (hfV N le_rfl)] with x h1 h2 using h2.trans h1
      filter_upwards [h2, hfV N le_rfl] with X h1 h2 using h2.symm.trans h1

end IGBlueprint.Lib.N81_3Fin
