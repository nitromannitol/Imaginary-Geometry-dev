import IGBlueprint.Lib.N34_4Read44
import IGBlueprint.Lib.N34_4Code44
import IGBlueprint.Lib.N34_4Clear44
import IGBlueprint.Lib.CurveBorel

/-! Node 34.4: `physicalTests44` from `read44`, `code_of_slot44`, `clear44_facts` and the open
piece `null44`, which is passed as the hypothesis `Null44`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4

/-- The statement of the open piece `null44`: on the clear event the pair read by a fixed code
and a fixed chart avoids every set which is null for the local reference. -/
def Null44 : Prop :=
  ∀ {k δ_col : ℝ} {e : Side} {g : GatePair} (hk : flowing k)
    (hg : g.ordered k e) {F : Policy44} (hf : Borel44 F) (hFc : Cont44 F)
    {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve}
    {t_L t_R : ℚ} {E : Set HField} {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ}
    {uL_of uR_of : HField → ℝ}
    (I : ClearInputs k e g p Ψ t_L t_R E f₀ a₀ uL_of uR_of)
    {M P : Set ℂ} (hM : Box44 M) (hP : Box44 P) (i : ℕ) (uq q : ℚ) (φ : C(M, ℂ))
    {S : Set (Curve × Fld (hCap 2))} (hS : MeasurableSet S)
    (h0 : localReference k (Word.one e.opp 0 (e.sign * g.height k / lam k - 2)) S = 0),
    ∀ᵐ h ∂refLaw k e g E, h ∈ clear44 k e g p Ψ f₀ a₀ M → ∀ o ∈ S,
      ¬ vrel44 F (ext44 M φ) e k g.β p.obsWin M P i uq q
        (boundaryPassage k g.α (Ψ (refVisible k e g p f₀ a₀ h)).1)
        (boundaryPassage k g.β (Ψ (refVisible k e g p f₀ a₀ h)).2)
        (refVisible k e g p f₀ a₀ h) o

/-! ### Charts on a compact set -/

/-- A jointly measurable family of functions gives a measurable family of continuous functions on
a compact set which agrees with it wherever it is continuous there. -/
theorem chart44 {X : Type*} [MeasurableSpace X] {M : Set ℂ} (hM : IsCompact M)
    {f : X → ℂ → ℂ} (hf : Measurable fun p : X × ℂ => f p.1 p.2) :
    ∃ Φ : X → C(M, ℂ), Measurable Φ ∧ ∀ x, ContinuousOn (f x) M → ∀ z : M, Φ x z = f x z := by
  haveI : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have hnet : ∀ n : ℕ, ∃ s ⊆ M, s.Finite ∧ M ⊆ ⋃ y ∈ s, ball y (1 / ((n : ℝ) + 1)) :=
    fun n => finite_cover_balls_of_compact hM (by positivity)
  choose s hsM hsf hcov using hnet
  let w : ℕ → ℂ → M → ℝ := fun n y z => max 0 (1 / ((n : ℝ) + 1) - dist (z : ℂ) y)
  let W : ℕ → M → ℝ := fun n z => ∑ y ∈ (hsf n).toFinset, w n y z
  have hw0 : ∀ n y z, 0 ≤ w n y z := fun n y z => le_max_left _ _
  have hwc : ∀ n y, Continuous (w n y) := fun n y =>
    continuous_const.max (continuous_const.sub (continuous_subtype_val.dist continuous_const))
  have hWpos : ∀ n z, 0 < W n z := by
    intro n z
    obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 (hcov n z.2)
    refine Finset.sum_pos' (fun y _ => hw0 n y z) ⟨y, (hsf n).mem_toFinset.2 hy, ?_⟩
    exact lt_max_of_lt_right (sub_pos.2 hz)
  have hWc : ∀ n, Continuous (W n) := fun n => continuous_finset_sum _ fun y _ => hwc n y
  let ρ : ℕ → ℂ → C(M, ℂ) := fun n y =>
    ⟨fun z => ((w n y z / W n z : ℝ) : ℂ),
      Complex.continuous_ofReal.comp ((hwc n y).div (hWc n) fun z => (hWpos n z).ne')⟩
  let G : ℕ → X → C(M, ℂ) := fun n x => ∑ y ∈ (hsf n).toFinset, f x y • ρ n y
  have hGm : ∀ n, Measurable (G n) := fun n => by
    refine Finset.measurable_sum _ fun y _ => ?_
    have h1 : Measurable fun x => f x y := hf.comp (measurable_id.prodMk measurable_const)
    exact (continuous_id.smul continuous_const :
      Continuous fun c : ℂ => c • ρ n y).measurable.comp h1
  let T : Set X := {x | ∃ l : C(M, ℂ), Tendsto (fun n => G n x) atTop (𝓝 l)}
  have hT : MeasurableSet T := measurableSet_exists_tendsto hGm
  let Φ : X → C(M, ℂ) := fun x => if h : x ∈ T then Classical.choose h else 0
  have hΦt : ∀ x, Tendsto (fun n => if x ∈ T then G n x else 0) atTop (𝓝 (Φ x)) := by
    intro x
    by_cases hx : x ∈ T
    · simp only [hx, if_true, Φ, dif_pos]
      exact Classical.choose_spec hx
    · simp only [hx, if_false, Φ, dif_neg, not_false_eq_true]
      exact tendsto_const_nhds
  refine ⟨Φ, measurable_of_tendsto_metrizable (fun n => Measurable.ite hT (hGm n)
    measurable_const) (tendsto_pi_nhds.2 hΦt), fun x hx z => ?_⟩
  let l : C(M, ℂ) := ⟨fun z => f x z, hx.restrict⟩
  have hlim : Tendsto (fun n => G n x) atTop (𝓝 l) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have huc : UniformContinuousOn (f x) M := hM.uniformContinuousOn_of_continuous hx
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    refine (ContinuousMap.dist_le (half_pos hε).le).2 fun z => ?_
    have hsum : ∑ y ∈ (hsf n).toFinset, w n y z / W n z = 1 := by
      rw [← Finset.sum_div]
      exact div_self (hWpos n z).ne'
    have hG : G n x z - l z =
        ∑ y ∈ (hsf n).toFinset, ((w n y z / W n z : ℝ) : ℂ) * (f x y - f x z) := by
      have h1 : G n x z =
          ∑ y ∈ (hsf n).toFinset, ((w n y z / W n z : ℝ) : ℂ) * f x y := by
        simp only [G, ρ, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
          Pi.smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
        exact Finset.sum_congr rfl fun y _ => mul_comm _ _
      have h2 : l z = ∑ y ∈ (hsf n).toFinset, ((w n y z / W n z : ℝ) : ℂ) * f x z := by
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]
        rfl
      rw [h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => (mul_sub _ _ _).symm
    rw [dist_eq_norm, hG]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ y ∈ (hsf n).toFinset,
        ‖((w n y z / W n z : ℝ) : ℂ) * (f x y - f x z)‖ ≤ w n y z / W n z * (ε / 2) := by
      intro y hy
      have h0 : 0 ≤ w n y z / W n z := div_nonneg (hw0 n y z) (hWpos n z).le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
      rcases eq_or_lt_of_le (hw0 n y z) with hzero | hpos
      · rw [← hzero, zero_div, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ h0
      have hd : dist (z : ℂ) y < 1 / ((n : ℝ) + 1) := by
        rcases lt_max_iff.1 hpos with h | h
        · exact absurd h (lt_irrefl _)
        · exact sub_pos.1 h
      have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := Nat.one_div_le_one_div hn
      rw [← dist_eq_norm]
      refine (hδ' y (hsM n ((hsf n).mem_toFinset.1 hy)) z z.2 ?_).le
      rw [dist_comm]
      exact hd.trans (hn'.trans_lt hN)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, hsum, one_mul]
  have hxT : x ∈ T := ⟨l, hlim⟩
  have hΦl : Φ x = l := by
    refine tendsto_nhds_unique (hΦt x) ?_
    simpa only [hxT, if_true] using hlim
  rw [hΦl]
  rfl

/-! ### Assembly -/

instance : Countable {S : Set ℂ // Box44 S} := by
  have hc : {S : Set ℂ | Box44 S}.Countable := by
    refine (countable_range fun q : ℚ × ℚ × ℚ =>
      closedBall (⟨q.1, q.2.1⟩ : ℂ) (q.2.2 : ℝ)).mono ?_
    rintro S ⟨u, v, r, -, rfl⟩
    exact ⟨(u, v, r), rfl⟩
  exact hc.to_subtype

theorem box44_compact {M : Set ℂ} (h : Box44 M) : IsCompact M := by
  obtain ⟨u, v, r, -, rfl⟩ := h
  exact isCompact_closedBall _ _

/-- The test set of one side. -/
theorem side_test44 (null44 : Null44) {k : ℝ} (hk : flowing k) {G : Readers44} (hG : Right44 k G)
    {F : Policy44} (hf : Borel44 F)
    (hFc : Cont44 F)
    {g : GatePair} {e : Side} (hg : g.ordered k e)
    {X : Type} [MeasurableSpace X] (C : X → GateChart) (W : Window)
    (hW : ∀ x, (C x).cap = W) (hm : Measurable fun p : X × ℂ => (C p.1).map p.2) :
    ∃ A : Set (X × HField), MeasurableSet A ∧ (∀ x, ∀ᵐ h ∂g.steps.law, (x, h) ∈ A) ∧
      ∀ x h, (x, h) ∈ A → ∀ O : Window, (C x).good O →
        let a := g.first k h
        let b := g.second k h
        ∀ s t : ℝ, (s, t) ∈ a.gateContacts b → a.pos s ∈ points (C x).cap →
          (∃ u > s, a.gateArc u) → (∃ v > t, b.gateArc v) →
          ∃ u > s, ∃ v > t, ∃ r > 0,
            a.gateArc u ∧ b.gateArc v ∧
            ∀ R, slot44 F (C x) e a b s t u v r R →
              G e (e.sign * g.height k / lam k - 2) (R.field k g.β h) = R.segment b := by
  set m : ℝ := e.sign * g.height k / lam k - 2 with hm_def
  have hm2 : -2 < m := by
    have h1 : 0 < e.sign * g.height k := hg.2.2
    have h2 : 0 < lam k := IGBlueprint.Lib.N4_3.lam_pos hk.1
    have := div_pos h1 h2
    rw [hm_def]
    linarith
  obtain ⟨hGm, hGae⟩ := hG e m hm2
  -- the reference data of every corridor
  obtain ⟨δ, hδ, hall⟩ := reference_supply hk hg
  choose Ψ t_L t_R E f₀ a₀ uL_of uR_of I hac hgate _hret using hall
  haveI hprob : IsProbabilityMeasure ((refWordL k (e.sign * g.height k)).field k) :=
    (refPair_couplings hk hg.2.2).1
  have hfin : ∀ p : CorridorNestSpec g δ, IsFiniteMeasure (refLaw k e g (E p)) := fun p => by
    unfold refLaw
    infer_instance
  have hres_m : ∀ p : CorridorNestSpec g δ,
      Measurable (restrictField p.obsWin : HField → Fld p.obsWin) := fun p =>
    N25_2.measurable_restrictField p.obsWin_sub_H
  set vis : (p : CorridorNestSpec g δ) → HField → Fld p.obsWin :=
    fun p => refVisible k e g p (f₀ p) (a₀ p) with hvis
  have hmove : ∀ (p : CorridorNestSpec g δ) {Q : Fld p.obsWin → Prop},
      (∀ᵐ h ∂refLaw k e g (E p), Q (vis p h)) →
      ∀ᵐ h ∂g.steps.law, Q (restrictField p.obsWin h) := fun p {Q} hQ =>
    ae_transfer_of_mixture (P_ref := (refWordL k (e.sign * g.height k)).field k) (E := E p)
      (I p).hT (hres_m p).aemeasurable (hac p) hQ
  have hC : ∀ p : CorridorNestSpec g δ, ∃ φ₁ φ₂ : HField → ℝ → ℝ, ∀ᵐ h ∂g.steps.law,
      PairClock p (boundaryPassage k g.α (Ψ p (restrictField p.obsWin h)).1)
        (boundaryPassage k g.β (Ψ p (restrictField p.obsWin h)).2)
        (g.first k h) (g.second k h) (φ₁ h) (φ₂ h) := fun p => by
    have hno := hmove p (Q := fun w => ∀ q₁ q₂ : ℚ, 0 < (q₁ : ℝ) → (q₁ : ℝ) < (q₂ : ℝ) →
        (q₂ : ℝ) < 1 → ∃ q : ℚ, (q₁ : ℝ) < (q : ℝ) ∧ (q : ℝ) < (q₂ : ℝ) ∧
          (Ψ p w).1.run q ∉ (Ψ p w).2.trace)
      (ae_ref_corridor_noSub hk hg (t_L p) (t_R p) (I p).htL (I p).htR p (I p).geom (I p).graph)
    exact ae_exists_pairClock hk hg p (hgate p) hno
  choose φ₁ φ₂ hPC using hC
  -- the visible passages determine their lifted arguments
  have hTm : ∀ p : CorridorNestSpec g δ, ∀ᵐ h ∂g.steps.law,
      Tame44 (boundaryPassage k g.α (Ψ p (restrictField p.obsWin h)).1) ∧
      Tame44 (boundaryPassage k g.β (Ψ p (restrictField p.obsWin h)).2) := fun p => by
    refine hmove p (Q := fun w => Tame44 (boundaryPassage k g.α (Ψ p w).1) ∧
      Tame44 (boundaryPassage k g.β (Ψ p w).2)) ?_
    filter_upwards [ae_refSample hg (I p).geom (I p).graph] with h hs
    obtain ⟨hx1, hx2, hx3, -⟩ := hs.read_x (refTimes_pos (I p)).1
    obtain ⟨hy1, hy2, hy3, -⟩ := hs.read_y (refTimes_pos (I p)).2
    exact ⟨tame44_boundaryPassage k g.α hx1 hx2 hx3, tame44_boundaryPassage k g.β hy1 hy2 hy3⟩
  -- the density supports of the clear events
  have hcf := fun p : CorridorNestSpec g δ => clear44_facts hk hg (I p)
  have hD : ∀ (p : CorridorNestSpec g δ) (M : {S : Set ℂ // Box44 S}),
      ∃ D : Set (Fld p.obsWin), MeasurableSet D ∧
        ((refLaw k e g (E p)).restrict (clear44 k e g p (Ψ p) (f₀ p) (a₀ p) M.1)).map (vis p)
          Dᶜ = 0 ∧
        ((refLaw k e g (E p)).map (vis p)).restrict D ≪
          ((refLaw k e g (E p)).restrict (clear44 k e g p (Ψ p) (f₀ p) (a₀ p) M.1)).map (vis p) := by
    intro p M
    haveI := hfin p
    exact exists_density_support (Measure.map_mono_of_aemeasurable
      Measure.restrict_le_self (I p).hT).absolutelyContinuous
  choose D hDm hDnull hDac using hD
  have hDclear : ∀ (p : CorridorNestSpec g δ) (M : {S : Set ℂ // Box44 S}),
      ∀ᵐ h ∂refLaw k e g (E p), h ∈ clear44 k e g p (Ψ p) (f₀ p) (a₀ p) M.1 → vis p h ∈ D p M := by
    intro p M
    have hn := (hcf p).1 M.1 M.2
    have hT' : AEMeasurable (vis p) ((refLaw k e g (E p)).restrict
        (clear44 k e g p (Ψ p) (f₀ p) (a₀ p) M.1)) := (I p).hT.restrict
    have h0 := hDnull p M
    rw [Measure.map_apply_of_aemeasurable hT' (hDm p M).compl] at h0
    exact (ae_restrict_iff'₀ hn).1 (ae_iff.2 h0)
  have hQ : ∀ p : CorridorNestSpec g δ, ∀ᵐ h ∂g.steps.law,
      let a := boundaryPassage k g.α (Ψ p (restrictField p.obsWin h)).1
      let b := boundaryPassage k g.β (Ψ p (restrictField p.obsWin h)).2
      ∀ q ∈ a.gateContacts b, p.captures a b q →
        ∃ r > 0, ∀ M : {S : Set ℂ // Box44 S}, M.1 ⊆ ball (a.pos q.1) r →
          restrictField p.obsWin h ∈ D p M := by
    intro p
    refine hmove p (Q := fun w =>
      let a := boundaryPassage k g.α (Ψ p w).1
      let b := boundaryPassage k g.β (Ψ p w).2
      ∀ q ∈ a.gateContacts b, p.captures a b q →
        ∃ r > 0, ∀ M : {S : Set ℂ // Box44 S}, M.1 ⊆ ball (a.pos q.1) r → w ∈ D p M) ?_
    filter_upwards [(hcf p).2, ae_all_iff.2 (hDclear p)] with h h1 h2
    intro a b q hq hcap
    obtain ⟨r, hr, hr'⟩ := h1 q hq hcap
    exact ⟨r, hr, fun M hM => h2 M (hr' M.1 M.2 hM)⟩
  -- the measurable core
  have hcover := (ae_corridorNestSpec_covers hk hg hδ).1
  have hcore : ∀ᵐ h ∂g.steps.law,
      (∀ q ∈ (g.first k h).gateContacts (g.second k h),
        ∃ p : CorridorNestSpec g δ, p.captures (g.first k h) (g.second k h) q) ∧
      InjOn (g.first k h).pos (Ico 0 1) ∧
      (g.steps.line k g.x g.α h).Simple ∧
      (∀ p : CorridorNestSpec g δ,
        PairClock p (boundaryPassage k g.α (Ψ p (restrictField p.obsWin h)).1)
          (boundaryPassage k g.β (Ψ p (restrictField p.obsWin h)).2)
          (g.first k h) (g.second k h) (φ₁ p h) (φ₂ p h)) ∧
      (∀ p : CorridorNestSpec g δ,
        let a := boundaryPassage k g.α (Ψ p (restrictField p.obsWin h)).1
        let b := boundaryPassage k g.β (Ψ p (restrictField p.obsWin h)).2
        ∀ q ∈ a.gateContacts b, p.captures a b q →
          ∃ r > 0, ∀ M : {S : Set ℂ // Box44 S}, M.1 ⊆ ball (a.pos q.1) r →
            restrictField p.obsWin h ∈ D p M) ∧
      (∀ p : CorridorNestSpec g δ,
        Tame44 (boundaryPassage k g.α (Ψ p (restrictField p.obsWin h)).1) ∧
        Tame44 (boundaryPassage k g.β (Ψ p (restrictField p.obsWin h)).2)) := by
    filter_upwards [hcover, ae_steps_line_simple hk hg.1.1 hg.1.2.2.1, ae_all_iff.2 hPC,
      ae_all_iff.2 hQ, ae_all_iff.2 hTm] with h h1 h2 h3 h4 h5
    refine ⟨h1, ?_, h2.1, h3, h4, h5⟩
    intro u hu v hv huv
    have hu' : (g.steps.line k g.x g.α h).run u ≠ pole := h2.2.2.2 u hu
    have hv' : (g.steps.line k g.x g.α h).run v ≠ pole := h2.2.2.2 v hv
    refine h2.1 ⟨hu.1, hu.2.le⟩ ⟨hv.1, hv.2.le⟩ ?_
    change value ((g.steps.line k g.x g.α h).run u) =
      value ((g.steps.line k g.x g.α h).run v) at huv
    have key : ∀ y z : Sph, y ≠ pole → z ≠ pole → value y = value z → y = z := by
      intro y z hy hz hyz
      induction y using OnePoint.rec with
      | infty => exact absurd rfl hy
      | coe a =>
        induction z using OnePoint.rec with
        | infty => exact absurd rfl hz
        | coe b => exact congrArg _ hyz
    exact key _ _ hu' hv' huv
  set bad := toMeasurable g.steps.law {h | ¬ _} with hbad
  have hbad0 : g.steps.law bad = 0 := by
    rw [hbad, measure_toMeasurable]
    exact ae_iff.1 hcore
  -- the codes
  have hread : ∀ (p : CorridorNestSpec g δ)
      (c : {S : Set ℂ // Box44 S} × {S : Set ℂ // Box44 S} × ℕ × ℚ × ℚ), _ :=
    fun p c => read44 k g.α g.β e hf hFc p.obsWin (I p).hΨ c.1.2 c.2.1.2 c.2.2.1 c.2.2.2.1 c.2.2.2.2
  choose ok obs hok hobs hiff using hread
  have hchart : ∀ M : {S : Set ℂ // Box44 S}, _ := fun M =>
    chart44 (f := fun x z => (C x).map z) (box44_compact M.2) hm
  choose Φ hΦm hΦ using hchart
  set S : Set (Curve × Fld (hCap 2)) := {o | G e m o.2 ≠ o.1} with hS_def
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun (hGm.comp measurable_snd) measurable_fst).compl
  have hS0 : localReference k (Word.one e.opp 0 m) S = 0 := ae_iff.1 hGae
  set A : Set (X × HField) := Prod.snd ⁻¹' badᶜ ∩
    ⋂ (p : CorridorNestSpec g δ)
      (c : {S : Set ℂ // Box44 S} × {S : Set ℂ // Box44 S} × ℕ × ℚ × ℚ),
      {z : X × HField | restrictField p.obsWin z.2 ∈ D p c.1 →
        (Φ c.1 z.1, restrictField p.obsWin z.2) ∈ ok p c →
        G e m (obs p c (Φ c.1 z.1, restrictField p.obsWin z.2)).2 =
          (obs p c (Φ c.1 z.1, restrictField p.obsWin z.2)).1} with hA
  refine ⟨A, ?_, ?_, ?_⟩
  · refine (measurable_snd (measurableSet_toMeasurable _ _).compl).inter ?_
    refine MeasurableSet.iInter fun p => MeasurableSet.iInter fun c => ?_
    have hw : Measurable fun z : X × HField => restrictField p.obsWin z.2 :=
      (hres_m p).comp measurable_snd
    have hpair : Measurable fun z : X × HField => (Φ c.1 z.1, restrictField p.obsWin z.2) :=
      ((hΦm c.1).comp measurable_fst).prodMk hw
    have ho : Measurable fun z : X × HField => obs p c (Φ c.1 z.1, restrictField p.obsWin z.2) :=
      (hobs p c).comp hpair
    have heq : MeasurableSet {z : X × HField |
        G e m (obs p c (Φ c.1 z.1, restrictField p.obsWin z.2)).2 =
          (obs p c (Φ c.1 z.1, restrictField p.obsWin z.2)).1} :=
      measurableSet_eq_fun (hGm.comp (measurable_snd.comp ho)) (measurable_fst.comp ho)
    have h1 : MeasurableSet {z : X × HField | restrictField p.obsWin z.2 ∈ D p c.1} :=
      hw (hDm p c.1)
    have h2 : MeasurableSet {z : X × HField |
        (Φ c.1 z.1, restrictField p.obsWin z.2) ∈ ok p c} := hpair (hok p c)
    exact h1.himp (h2.himp heq)
  · intro x
    have hsec : ∀ (p : CorridorNestSpec g δ)
        (c : {S : Set ℂ // Box44 S} × {S : Set ℂ // Box44 S} × ℕ × ℚ × ℚ),
        ∀ᵐ h ∂g.steps.law, restrictField p.obsWin h ∈ D p c.1 →
          (Φ c.1 x, restrictField p.obsWin h) ∈ ok p c →
          G e m (obs p c (Φ c.1 x, restrictField p.obsWin h)).2 =
            (obs p c (Φ c.1 x, restrictField p.obsWin h)).1 := by
      intro p c
      set B : Set (Fld p.obsWin) :=
        {w | (Φ c.1 x, w) ∈ ok p c ∧ obs p c (Φ c.1 x, w) ∈ S} with hB
      have hpair : Measurable fun w : Fld p.obsWin => (Φ c.1 x, w) :=
        measurable_const.prodMk measurable_id
      have hBm : MeasurableSet B := (hpair (hok p c)).inter (((hobs p c).comp hpair) hS)
      have hnull := null44 hk hg hf hFc (I p) c.1.2 c.2.1.2 c.2.2.1 c.2.2.2.1 c.2.2.2.2 (Φ c.1 x)
        hS hS0
      have hν : ((refLaw k e g (E p)).restrict
          (clear44 k e g p (Ψ p) (f₀ p) (a₀ p) c.1.1)).map (vis p) B = 0 := by
        have hT' : AEMeasurable (vis p) ((refLaw k e g (E p)).restrict
            (clear44 k e g p (Ψ p) (f₀ p) (a₀ p) c.1.1)) := (I p).hT.restrict
        rw [Measure.map_apply_of_aemeasurable hT' hBm, ← nonpos_iff_eq_zero]
        refine le_of_eq ?_
        rw [← compl_compl (vis p ⁻¹' B), ← mem_ae_iff]
        refine (ae_restrict_iff'₀ ((hcf p).1 c.1.1 c.1.2)).2 ?_
        filter_upwards [hnull] with h hh hcl hmem
        exact hh hcl _ hmem.2 ((hiff p c (Φ c.1 x) (vis p h) _).2 ⟨hmem.1, rfl⟩)
      have hμ : (refLaw k e g (E p)).map (vis p) (B ∩ D p c.1) = 0 := by
        have := hDac p c.1 hν
        rwa [Measure.restrict_apply hBm] at this
      have hlaw := Measure.le_map_apply (hres_m p).aemeasurable (μ := g.steps.law) (B ∩ D p c.1)
      rw [hac p hμ] at hlaw
      refine ae_iff.2 (measure_mono_null (fun h hh => ?_) (nonpos_iff_eq_zero.1 hlaw))
      simp only [mem_setOf_eq, Classical.not_imp] at hh
      exact ⟨⟨hh.2.1, hh.2.2⟩, hh.1⟩
    have hbadc : ∀ᵐ h ∂g.steps.law, h ∉ bad := measure_eq_zero_iff_ae_notMem.1 hbad0
    filter_upwards [hbadc, ae_all_iff.2 fun p => ae_all_iff.2 (hsec p)] with h h1 h2
    exact ⟨h1, mem_iInter₂.2 h2⟩
  · rintro x h ⟨hcoreh, hcodes⟩ O hgood a b s t hq _hz hu hv
    have hfacts := by
      have := fun hn => hcoreh (subset_toMeasurable g.steps.law _ hn)
      exact not_not.1 this
    obtain ⟨hcov, hinj, hsim, hpc, hQh, hTh⟩ := hfacts
    obtain ⟨p, hcap⟩ := hcov (s, t) hq
    obtain ⟨s', hs', t', ht', hst, hq', hcap'⟩ := (hpc p).pull hq hcap
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
    obtain ⟨uq, u, hus, v, hvt, r₁, hr₁, hau, hbv, hcode⟩ :=
      code_of_slot44 p F e h (hpc p) hsim hinj (hTh p).1 (hTh p).2 hs' ht' hq' hcap' hu hv
    obtain ⟨r₂, hr₂, hD₂⟩ := hQh p (s', t') hq' hcap'
    have hpos : (boundaryPassage k g.α (Ψ p (restrictField p.obsWin h)).1).pos s' =
        (g.first k h).pos (φ₁ p h s') := by
      obtain ⟨ψ, T, M₁, -⟩ := (hpc p).first
      exact M₁.hpos s' ⟨hs'.1.le, hs'.2.le⟩
    refine ⟨u, hus, v, hvt, min r₁ r₂, lt_min hr₁ hr₂, hau, hbv, fun R hR => ?_⟩
    obtain ⟨M, P, i, hAt⟩ := slot44_iff.1 hR
    have hAt₁ := slot44At_mono (min_le_left r₁ r₂) hAt
    obtain ⟨-, -, -, -, f, hMbox, hMsub, hMball, hPbox, -⟩ := hAt
    obtain ⟨q, hvrel⟩ := hcode (C x) O hgood M P i R hAt₁
    have hcont : ContinuousOn (C x).map M := hgood.2.2.1.continuousOn.mono hMsub
    have hφ : EqOn (ext44 M (Φ ⟨M, hMbox⟩ x)) (C x).map M := by
      intro z hz
      rw [ext44, dif_pos hz]
      exact hΦ ⟨M, hMbox⟩ x hcont ⟨z, hz⟩
    have hrel := hvrel _ hφ
    let c : {S : Set ℂ // Box44 S} × {S : Set ℂ // Box44 S} × ℕ × ℚ × ℚ :=
      (⟨M, hMbox⟩, ⟨P, hPbox⟩, i, uq, q)
    obtain ⟨hokm, hobsm⟩ := (hiff p c (Φ ⟨M, hMbox⟩ x) _ _).1 hrel
    have hDm' : restrictField p.obsWin h ∈ D p ⟨M, hMbox⟩ := by
      refine hD₂ ⟨M, hMbox⟩ ?_
      change M ⊆ ball _ r₂
      rw [hpos]
      exact hMball.trans (ball_subset_ball (min_le_right _ _))
    have hfin' := mem_iInter₂.1 hcodes p c hDm' hokm
    rw [hobsm] at hfin'
    exact hfin'

/-- `physicalTests44`, given `null44`. -/
theorem physicalTests44_of_null44 (null44 : Null44) {k : ℝ} (hk : flowing k) {G : Readers44}
    (hg : Right44 k G)
    {F : Policy44} (hf : Borel44 F)
    (hc : Cont44 F) :
    ChartTypical k (gateRead44 k F G) := by
  intro g hgv X _ C W hW hm _ _
  have hside : ∀ e : Side, ∃ A : Set (X × HField), MeasurableSet A ∧
      (∀ x, ∀ᵐ h ∂g.steps.law, (x, h) ∈ A) ∧
      ∀ x h, (x, h) ∈ A → ∀ O : Window, (C x).good O → g.ordered k e →
        let a := g.first k h
        let b := g.second k h
        ∀ s t : ℝ, (s, t) ∈ a.gateContacts b → a.pos s ∈ points (C x).cap →
          (∃ u > s, a.gateArc u) → (∃ v > t, b.gateArc v) →
          ∃ u > s, ∃ v > t, ∃ r > 0,
            a.gateArc u ∧ b.gateArc v ∧
            ∀ R, slot44 F (C x) e a b s t u v r R →
              G e (e.sign * g.height k / lam k - 2) (R.field k g.β h) = R.segment b := by
    intro e
    by_cases he : g.ordered k e
    · obtain ⟨A, h1, h2, h3⟩ := side_test44 null44 hk hg hf hc he C W hW hm
      exact ⟨A, h1, h2, fun x h hx O hO _ => h3 x h hx O hO⟩
    · exact ⟨univ, MeasurableSet.univ, fun _ => Eventually.of_forall fun _ => mem_univ _,
        fun _ _ _ _ _ he' => absurd he' he⟩
  obtain ⟨AL, hL1, hL2, hL3⟩ := hside Side.left
  obtain ⟨AR, hR1, hR2, hR3⟩ := hside Side.right
  refine ⟨AL ∩ AR, hL1.inter hR1, fun x => (hL2 x).and (hR2 x), fun x h hx O hO e he => ?_⟩
  cases e with
  | left => exact hL3 x h hx.1 O hO he
  | right => exact hR3 x h hx.2 O hO he

end IGBlueprint.Lib.N34_4
