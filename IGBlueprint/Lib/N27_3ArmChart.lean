import IGBlueprint.Lib.N27_3ArmInverse
import IGBlueprint.Lib.N27_3PanelDefs
import IGBlueprint.Lib.N27_3JointDefs
import IGBlueprint.Lib.N27_3ReportActual
import IGBlueprint.Lib.N27_3ReportPast
import IGBlueprint.Lib.N25_6CompactReader
import IGBlueprint.Lib.N21_3Cmp
import IGBlueprint.Lib.N21_3ExtLog

/-! Piece 1 of the arm lemma of node 27.3: the inverse of the collar map of an arm, and the
argument of its derivative, as measurable functions of the stored reading. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items

variable {k : ℝ} {Ω : Type} [MeasurableSpace Ω]

/-- Step 1: the transition map and its argument are read from the record. The ray is the stage
`(c i).2`, the one the record holds; `q` is any collar map extending the transition of an opening. -/
theorem ownArm_chart (hk : flowing k)
    (d : Background) (P : Measure Ω) [IsProbabilityMeasure P]
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray)
    (hF : OrdinaryFamily d k P z θ h γ) (V : Window) (hV : V ≤ d.U)
    (U' : Window) (hU' : ConformalDisk U') (hUV : closure (points U') ⊆ points V)
    (c : CutCode) (R : Ω → Store d.U) (M : Ω → Fld d.U) (hs : Saved d P z h γ c R M)
    (a : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ball a ρ ⊆ points U')
    (S : DiskSheet (U := d.U) z c U' a ρ) (sw : Bool) (pole : ℂ) (hpole : ‖pole‖ = 1)
    (K : HalfSheet S sw pole) (j : Fin 2 → ℤ) :
    ∃ F : Fin 2 → ℚ × ℚ → Store d.U → ℂ → ℂ, ∃ A : Fin 2 → ℚ × ℚ → Store d.U → ℂ → ℝ,
      (∀ i n, Measurable fun q : Store d.U × ℂ => F i n q.1 q.2) ∧
      (∀ i n, Measurable fun q : Store d.U × ℂ => A i n q.1 q.2) ∧
      ∀ᵐ x ∂P, (∀ i, Transfer.regular d.U (z i) (γ x i)) →
        (∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around d.U (z i)) (γ x i) (c i).2) →
        R x = cutReport d.U z c (γ x) (d.gauge.pin (M x)) →
        R x ∈ TipReports z c U' a → S.Ordered sw pole (R x) →
        ∀ (i : Fin 2) (n : ℚ × ℚ) (r₀ x₀ : ℝ), 0 < (n.2 : ℝ) → ∀ ρ' : ℝ,
          LaunchFlank (γ x i (c i).2) ((c i).1 : ℝ) k
              (fun w => K.m (R x, (spot sw i : ℂ) + w) - z i)
              (fun w => K.arg (R x, (spot sw i : ℂ) + w)) (j i) ρ' →
          let b := γ x i (c i).2
          let o : Opening := ⟨b.lifted (Seed.flow k 0 0).ρ ((c i).1), ⟨n.1, n.2⟩, r₀, x₀⟩
          ∀ (r : ℝ) (q : ℂ → ℂ), 0 < r → CollarMap q r →
            EqOn q (o.inv ∘ b.jCoord ((c i).1) ∘
              fun w => K.m (R x, (spot sw i : ℂ) + w) - z i) H →
            EqOn (F i n (R x)) (Function.invFunOn q H) (q '' H) ∧
            Lift (q '' H) (F i n (R x)) (A i n (R x)) ∧
            Tendsto (A i n (R x)) (𝓝[q '' H] 0) (𝓝 0)  := by
  have hfam : ∀ (i : Fin 2) (n : ℚ × ℚ), ∃ F : Store d.U → ℂ → ℂ, ∃ A : Store d.U → ℂ → ℝ,
      (Measurable fun p : Store d.U × ℂ => F p.1 p.2) ∧
      (Measurable fun p : Store d.U × ℂ => A p.1 p.2) ∧
      ∀ (v : Fin 2 → Ray) (N : Fld d.U), Transfer.regular d.U (z i) (v i) →
        ((c i).1 : ℝ) ≤ Ray.endTime (around d.U (z i)) (v i) (c i).2 →
        let X := cutReport d.U z c v N
        let b := v i (c i).2
        let s : ℝ := ((c i).1 : ℝ)
        let f : ℂ → ℂ := fun w => K.m (X, (spot sw i : ℂ) + w) - z i
        reciprocalDisk (b.trace s) s (b.inv s) → DifferentiableOn ℂ f H → InjOn f H →
        MapsTo f H (b.exterior s) →
        ∀ (r₀ x₀ : ℝ) (r : ℝ) (q : ℂ → ℂ), 0 < r → CollarMap q r →
          let o : Opening := ⟨b.lifted (Seed.flow k 0 0).ρ s, ⟨n.1, n.2⟩, r₀, x₀⟩
          EqOn q (o.inv ∘ b.jCoord s ∘ f) H →
            EqOn (F X) (invFunOn q H) (q '' H) ∧ Lift (q '' H) (F X) (A X) ∧
            Tendsto (A X) (𝓝[q '' H] 0) (𝓝 0) := by
    intro i n
    obtain ⟨F0, hF0m, hF0e, hF0⟩ :=
      N25_6.exists_measurable_recip_from_compact_trace ((c i).1 : ℝ)
    obtain ⟨e, he⟩ : ∃ e : Store d.U → PlaneRay, ∀ X, e X = (reported i X).2.2.2 (c i).2 :=
      ⟨_, fun _ => rfl⟩
    have hem : Measurable e := by
      rw [funext he]
      exact measurable_reported_ray i (c i).2
    have hrec : Measurable fun a : PlaneRay =>
        (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) :=
      comap_measurable _
    have hη : Measurable fun X => (e X).η := hrec.snd.snd.fst.comp hem
    have hU : Measurable fun X => (e X).U ((c i).1 : ℝ) :=
      (measurable_pi_apply ((c i).1 : ℝ)).comp (hrec.fst.comp hem)
    have hV' : IsOpen (ball (0 : ℂ) 1) := isOpen_ball
    obtain ⟨I, hIm, hI⟩ := measurable_openInverse (X := Store d.U × ℂ) hV'
      ⟨0, mem_ball_self one_pos⟩ (fun p w => F0 (e p.1).η w)
      (fun p => (K.m (p.1, (spot sw i : ℂ) + p.2) - z i)⁻¹)
      (fun w _ => (measurable_pi_apply w).comp (hF0m.comp (hη.comp measurable_fst)))
      ((K.measm.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))).sub_const
        _).inv
    obtain ⟨zz, hzz⟩ : ∃ zz : ℂ, zz = ⟨n.1, n.2⟩ := ⟨_, rfl⟩
    obtain ⟨P0, hPdef⟩ : ∃ P0 : Store d.U → ℂ, ∀ X,
        P0 X = cis (-(e X).U ((c i).1 : ℝ)) * star zz / zz := ⟨_, fun _ => rfl⟩
    have hPm : Measurable P0 := by
      rw [funext hPdef]
      have hc' : Continuous cis := by
        unfold cis
        fun_prop
      exact ((hc'.measurable.comp hU.neg).mul_const _).div_const _
    have hQm : Measurable fun p : Store d.U × ℂ =>
        (I p * star zz - P0 p.1 * zz) / (I p - P0 p.1) :=
      ((hIm.mul_const _).sub ((hPm.comp measurable_fst).mul_const _)).div
        (hIm.sub (hPm.comp measurable_fst))
    obtain ⟨F, A, hFm, hAm, hFA⟩ := measurable_collarInverse
      (fun X u => (I (X, u) * star zz - P0 X * zz) / (I (X, u) - P0 X)) hQm
    refine ⟨F, A, hFm, hAm, ?_⟩
    intro v N hreg hn X b s f hfr hfd hfi hmaps r₀ x₀ r q hr hq o hqe
    have hQ : ∀ u ∈ H, (I (X, u) * star zz - P0 X * zz) / (I (X, u) - P0 X) = q u := by
      intro u hu
      obtain ⟨m, heX⟩ : ∃ m : ℤ, e X = (b.absolute s).addIndex m := by
        obtain ⟨m, hj⟩ :=
          reported_cutReport (U := d.U) (z := z) (c := c) (y := v) (M := N) i
        rw [min_eq_left hn] at hj
        refine ⟨m, ?_⟩
        rw [he]
        show (reported i (cutReport d.U z c v N)).2.2.2 (c i).2 = _
        rw [hj]
        rfl
      have hreg' := hreg.2.2.1 (c i).2
      have hgood : N21_3.GoodRay b := ⟨hreg'.1.1.2, hreg'.2⟩
      have hηeq : F0 (e X).η = F0 b.η := by
        refine hF0e _ _ fun t ht => ?_
        rw [heX]
        show b.η (min s t) = b.η t
        rw [min_eq_right (show t ≤ s from ht)]
      have hcis : cis (-(e X).U ((c i).1 : ℝ)) = cis (-b.U s) := by
        rw [heX]
        show cis (-(b.U (min s s) + m * fullTurn)) = cis (-b.U s)
        rw [min_self]
        have h1 : Complex.exp (((-m : ℤ) : ℂ) * (2 * π * Complex.I)) = 1 :=
          Complex.exp_int_mul_two_pi_mul_I _
        have h2 : ((-(b.U s + m * fullTurn) : ℝ) : ℂ) * Complex.I =
            ((-b.U s : ℝ) : ℂ) * Complex.I + ((-m : ℤ) : ℂ) * (2 * π * Complex.I) := by
          unfold fullTurn
          push_cast
          ring
        unfold cis
        rw [h2, Complex.exp_add, h1, mul_one]
      have h0 : (0 : ℂ) ∈ b.trace s := N21_3.zero_mem_trace b s
      have heq : EqOn (fun w => F0 (e X).η w) (N21_3.recipChart (b.inv s)) (ball 0 1) := by
        intro w hw
        show F0 (e X).η w = _
        rw [hηeq]
        exact hF0 b hgood hfr w hw
      have hy : f u ∈ b.exterior s := hmaps hu
      have hv := N21_3.jCoord_mem hfr hy
      have hIv : I (X, u) = b.jCoord s (f u) := by
        refine hI (X, u) ((N21_3.differentiableOn_recipChart hfr h0).congr heq)
          ((N21_3.injOn_recipChart hfr h0).congr heq.symm) _ hv.1 ?_
        show F0 (e X).η (b.jCoord s (f u)) = (f u)⁻¹
        have h1 : F0 (e X).η (b.jCoord s (f u)) =
            N21_3.recipChart (b.inv s) (b.jCoord s (f u)) := heq hv.1
        rw [h1, N21_3.recipChart_eq hfr hv, N21_3.chart_jCoord hfr hy]
      have hP : P0 X = o.poleImage := by
        rw [hPdef, hcis, hzz]
        rfl
      have hz : zz = o.z := hzz
      rw [hqe hu, comp_apply, comp_apply, hIv, hP, hz]
      rfl
    obtain ⟨hinv, hAc, hAa, hA0⟩ := hFA X q r hq hQ
    have hinj : InjOn q H := hq.inj.mono subset_union_left
    refine ⟨?_, ⟨hAc, hAa⟩, ?_⟩
    · rintro w ⟨u, hu, rfl⟩
      rw [hinv u hu, hinj.leftInvOn_invFunOn hu]
    · have := hA0 0 ⟨neg_lt_zero.2 hr, hr⟩
      rwa [show ((0 : ℝ) : ℂ) = 0 from Complex.ofReal_zero, hq.zero] at this
  choose F A hFm hAm h using hfam
  refine ⟨F, A, hFm, hAm, Eventually.of_forall fun x hreg hn hR _ _ i n r₀ x₀ _ ρ' hflank => ?_⟩
  intro b o r q hr hq hqe
  obtain ⟨-, -, hfd, hfi, hmaps, -, _, -, -, -, hfr, -⟩ := hflank
  have key := h i n (γ x) (d.gauge.pin (M x)) (hreg i) (hn i)
  rw [hR] at hfd hfi hmaps hqe ⊢
  exact key hfr hfd hfi hmaps r₀ x₀ r q hr hq hqe

end IGBlueprint.Lib.N27_3
