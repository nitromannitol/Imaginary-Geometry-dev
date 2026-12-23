import IGBlueprint.Lib.N72_8FinWryMap
import IGBlueprint.Lib.N72_8FinWryFib
import IGBlueprint.Lib.N72_8FinWryLif
import IGBlueprint.Lib.N72_8FinWryPcs
import IGBlueprint.Lib.N29_2ChartPullback

/-!
# Node 72.8, `ChartRay`: the chart is random, one angle

`cov_fix`: a fixed chart; each rational time interval on which the ray of `g` is in a smaller ball is covered by finitely many pieces along rays of `h`.
`cov_rand`: the same for a random chart which is independent of `g`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Wry

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (Conf)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N43_4Fin (Phys)
open IGBlueprint.Lib.N28_4Fin (Germ)

variable {k θ : ℝ} {b b₀ : Steps} {z z₀ : ℕ → ℂ} {c : ℂ} {r : ℝ} {V : Window}

theorem sc_ball (c : ℂ) (hr : 0 < r) : N24_3Fin.SC (ball c r) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨fun w => c + r * w, by fun_prop, fun w hw => ?_, fun v _ w _ h => mul_left_cancel₀ hr' (add_left_cancel h), fun v hv => ⟨(v - c) / r, ?_, by field_simp; ring⟩⟩
  · have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hw'
  · refine mem_ball_zero_iff.2 ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
    exact mem_ball_iff_norm.1 hv

/-- A chart of a ball, as a chart onto its image. -/
theorem conf_ball {F : ℂ → ℂ} {A : ℂ → ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ F (ball c r)) (hi : InjOn F (ball c r)) (hA : Lift (ball c r) F A) :
    Conf (win (ball c r)) (win (F '' ball c r)) F (Function.invFunOn F (ball c r)) A := by
  have e : points (win (ball c r)) = ball c r := Rid.ball_pts c r
  have ho : IsOpen (F '' ball c r) := N24_3Fin.isOpen_image isOpen_ball hd hi
  have e' : points (win (F '' ball c r)) = F '' ball c r := ho.interior_eq
  have s1 := sc_ball c hr
  refine ⟨by rw [e]; exact s1, ?_, by rw [e]; exact hd, ?_, ?_, by rw [e]; exact hA.1, by rw [e]; exact hA.2⟩
  · obtain ⟨φ, h1, h2⟩ := s1
    rw [e']
    exact ⟨F ∘ φ, hd.comp h1 h2.mapsTo, (hi.bijOn_image).comp h2⟩
  · rw [e, e']; exact hi.bijOn_image
  · rw [e, e']; exact ⟨hi.leftInvOn_invFunOn, fun y hy => Function.invFunOn_eq hy⟩

theorem lv_dn {v : ℂ} {h : HField} : ∀ t ∈ Lv k θ b v h, ∀ s ≤ t, s ∈ Lv k θ b v h := fun _ ht _ hs => lv_down ht hs

/-- **A fixed chart.** -/
theorem cov_fix (hk : flowing k) (hb : b.valid) (θ : ℝ) (hz : denseList hWin z) (hz₀ : denseList hWin z₀) (hr : 0 < r) (hc : ball c r ⊆ H) (hV : points V ⊆ H)
    {F : ℂ → ℂ} {A : ℂ → ℝ} (hd : DifferentiableOn ℂ F (ball c r)) (hi : InjOn F (ball c r)) (hm : MapsTo F (ball c r) (points V)) (hA : Lift (ball c r) F A) {r₁ r₂ : ℝ} (h12 : r₁ < r₂) (h2 : r₂ < r) :
    ∀ᵐ g ∂b.law, ∀ (b₀ : Steps) (h : HField), restrictField (win (ball c r)) g = coordField (win (ball c r)) F A (chi k) h → (∀ j, Phys k θ b₀ (z₀ j) h) → ∀ i, ∀ p q : ℚ,
      p < q → (q : ℝ) ∈ Lv k θ b (z i) g → (∀ t : ℚ, p ≤ t → t ≤ q → Xr k θ b (z i) g t ∈ closedBall c r₁) →
        Cov F (closedBall c r₂) (Xr k θ b (z i) g) (Lv k θ b (z i) g) (fun j => Xr k θ b₀ (z₀ j) h) (fun j => Lv k θ b₀ (z₀ j) h) p q := by
  have hzH : ∀ i, z i ∈ H := fun i => hz.1 (mem_range_self i)
  have C := conf_ball hr hd hi hA
  have hW : points hWin = H := N7_3Fin.points_hWin
  have eD : points (win (ball c r)) = ball c r := Rid.ball_pts c r
  have hD : win (ball c r) ≤ hWin := by
    intro w hw
    have hw' : w ∈ ball c r := eD ▸ (show w ∈ points (win (ball c r)) from hw)
    exact show w ∈ points hWin from hW ▸ hc hw'
  have hV' : win (F '' ball c r) ≤ hWin := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ : w ∈ F '' ball c r := interior_subset hw
    exact show F v ∈ points hWin from hW ▸ hV (hm hv)
  filter_upwards [ae_all_iff.2 fun i => rayMap hk hb θ C hD hV' (hzH i) hz₀, ae_all_iff.2 fun i => N43_2Fin.ae_fine_half (θ := θ) hk hb (hzH i)] with g h1 h3 b₀ h hx hP i p q hpq hq hK
  have hpth := N43_2Fin.path_of_fine (h3 i)
  have hcx : ContinuousOn (Xr k θ b (z i) g) (Icc (p : ℝ) q) := hpth.cont.mono fun t ht => lv_down hq ht.2
  refine cov_of fun τ hτ => ?_
  have hτL := lv_down hq hτ.2
  have hτK : Xr k θ b (z i) g τ ∈ closedBall c r₁ := by
    refine isClosed_closedBall.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨δ, hδ, h4⟩ := Metric.continuousOn_iff.1 hcx τ hτ ε hε
    obtain ⟨t, t1, t2, t3⟩ := exists_rat hpq hτ hδ
    exact ⟨_, hK t t1 t2, by rw [dist_comm]; exact h4 t ⟨by exact_mod_cast t1, by exact_mod_cast t2⟩ (by rw [Real.dist_eq]; exact t3)⟩
  have hτO : Xr k θ b (z i) g τ ∈ ball c r₂ := closedBall_subset_ball h12 hτK
  obtain ⟨j, σ, hσ, hG⟩ := h1 i b₀ h hx hP τ hτL (by rw [eD]; exact ball_subset_ball h2.le hτO)
  exact ⟨j, runq_of_germ hpth.op lv_dn (N43_2Fin.path_of_fine (hP j).1).op (N43_2Fin.locArc_of_fine (h3 i) τ hτL) (N43_2Fin.locArc_of_fine (hP j).1 σ hσ) hpth.cont hτL hσ
    isOpen_ball ball_subset_closedBall hτO hG⟩

/-- A Borel set of full measure on which a property holds. -/
theorem exists_full {S : Type} [MeasurableSpace S] {μ : Measure S} {p : S → Prop} (h : ∀ᵐ s ∂μ, p s) : ∃ B : Set S, MeasurableSet B ∧ (∀ᵐ s ∂μ, s ∈ B) ∧ ∀ s ∈ B, p s := by
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  exact ⟨Nᶜ, h2.compl, compl_mem_ae_iff.2 h3, fun s hs => by_contra fun h4 => hs (h1 h4)⟩

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {ρ : Ω → X} {g h : Ω → HField} {F : X → ℂ → ℂ} {A : X → ℂ → ℝ}

/-- A family of charts, extended by `0`, is measurable in both variables. -/
theorem meas_fam (hF : ∀ w ∈ ball c r, Measurable fun x => F x w) (hd : ∀ x, DifferentiableOn ℂ (F x) (ball c r)) :
    Measurable fun p : X × ℂ => if p.2 ∈ ball c r then F p.1 p.2 else 0 := by
  have h1 : Measurable fun p : (ball c r) × X => F p.2 p.1 :=
    measurable_uncurry_of_continuous_of_measurable (fun x => continuousOn_iff_continuous_domRestrict.1 (hd x).continuousOn) fun w => hF w w.2
  have hB : MeasurableSet {p : X × ℂ | p.2 ∈ ball c r} := measurable_snd measurableSet_ball
  refine measurable_of_restrict_of_restrict_compl hB ?_ ?_
  · have h2 : Measurable fun p : {p : X × ℂ | p.2 ∈ ball c r} => F p.1.1 p.1.2 :=
      h1.comp (((measurable_snd.comp measurable_subtype_coe).subtype_mk (h := fun p => p.2)).prodMk (measurable_fst.comp measurable_subtype_coe))
    have e : (fun p : {p : X × ℂ | p.2 ∈ ball c r} => if p.1.2 ∈ ball c r then F p.1.1 p.1.2 else 0) = fun p => F p.1.1 p.1.2 := funext fun p => ite_eq_left p.2
    exact (e ▸ h2 : Measurable fun p : {p : X × ℂ | p.2 ∈ ball c r} => if p.1.2 ∈ ball c r then F p.1.1 p.1.2 else 0)
  · have e : (fun p : ({p : X × ℂ | p.2 ∈ ball c r}ᶜ : Set (X × ℂ)) => if p.1.2 ∈ ball c r then F p.1.1 p.1.2 else 0) = fun _ => 0 := funext fun p => ite_eq_right p.2
    exact (e ▸ measurable_const : Measurable fun p : ({p : X × ℂ | p.2 ∈ ball c r}ᶜ : Set (X × ℂ)) => if p.1.2 ∈ ball c r then F p.1.1 p.1.2 else 0)

/-- **A random chart, independent of `g`.** -/
theorem cov_rand (hk : flowing k) (hb : b.valid) (hb₀ : b₀.valid) (θ : ℝ) (hz : denseList hWin z) (hz₀ : denseList hWin z₀) (hρ : AEMeasurable ρ P) (hg : AEMeasurable g P)
    (hh : AEMeasurable h P) (hind : IndepFun ρ g P) (hgl : P.map g ≪ b.law) (hhl : P.map h ≪ b₀.law) (hr : 0 < r) (hc : ball c r ⊆ H) (hV : points V ⊆ H)
    (hF : ∀ w ∈ ball c r, Measurable fun x => F x w)
    (hE : ∀ x, DifferentiableOn ℂ (F x) (ball c r) ∧ InjOn (F x) (ball c r) ∧ MapsTo (F x) (ball c r) (points V) ∧ Lift (ball c r) (F x) (A x)) {r₁ r₂ : ℝ} (h12 : r₁ < r₂) (h2 : r₂ < r) :
    ∀ᵐ ω ∂P, restrictField (win (ball c r)) (g ω) = coordField (win (ball c r)) (F (ρ ω)) (A (ρ ω)) (chi k) (h ω) → ∀ i, ∀ p q : ℚ,
      p < q → (q : ℝ) ∈ Lv k θ b (z i) (g ω) → (∀ t : ℚ, p ≤ t → t ≤ q → Xr k θ b (z i) (g ω) t ∈ closedBall c r₁) →
        Cov (F (ρ ω)) (closedBall c r₂) (Xr k θ b (z i) (g ω)) (Lv k θ b (z i) (g ω)) (fun j => Xr k θ b₀ (z₀ j) (h ω)) (fun j => Lv k θ b₀ (z₀ j) (h ω)) p q := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : Nonempty HField := ⟨0⟩
  have : StandardBorelSpace (Fld (win (ball c r))) := LQGMetric.standardBorelSpace_distOn _
  have hzH : ∀ i, z i ∈ H := fun i => hz.1 (mem_range_self i)
  have hz₀H : ∀ i, z₀ i ∈ H := fun i => hz₀.1 (mem_range_self i)
  have hW : points hWin = H := N7_3Fin.points_hWin
  have eD : points (win (ball c r)) = ball c r := Rid.ball_pts c r
  have hD : win (ball c r) ≤ hWin := by
    intro w hw
    have hw' : w ∈ ball c r := eD ▸ (show w ∈ points (win (ball c r)) from hw)
    exact show w ∈ points hWin from hW ▸ hc hw'
  choose L Y hL hY hLY using fun i => ray_data hk hb (hzH i) θ
  choose M Z hM hZ hMZ using fun j => ray_data hk hb₀ (hz₀H j) θ
  obtain ⟨Ψ, mΨ, aΨ, pΨ⟩ := exists_full (ae_all_iff.2 fun i => N43_2Fin.ae_fine_half (θ := θ) hk hb (hzH i))
  obtain ⟨Φ, mΦ, aΦ, pΦ⟩ := exists_full (ae_all_iff.2 fun j => N43_4Fin.ae_phys (θ := θ) hk hb₀ (hz₀H j))
  have hcB : c ∈ ball c r := mem_ball_self hr
  -- the measurable lifts
  let A' : ℤ → X → ℂ → ℝ := fun n x w => A x w - A x c + (deriv (F x) c).arg + 2 * π * n
  have hA' : ∀ n x, Lift (ball c r) (F x) (A' n x) := fun n x => by
    obtain ⟨l1, l2⟩ := (hE x).2.2.2
    obtain ⟨m, hm⟩ := argOf_eq (l2 c hcB) (argOf_arg (l2 c hcB).1)
    refine ⟨((l1.sub continuousOn_const).add continuousOn_const).add continuousOn_const, fun w hw => ?_⟩
    have := argOf_turn (l2 w hw) (n - m)
    convert this using 1
    show A x w - A x c + (deriv (F x) c).arg + 2 * π * n = _
    rw [hm]; push_cast; ring
  have hAm : ∀ x, ∃ n, A' n x = A x := fun x => by
    obtain ⟨m, hm⟩ := argOf_eq ((hE x).2.2.2.2 c hcB) (argOf_arg ((hE x).2.2.2.2 c hcB).1)
    refine ⟨m, funext fun w => ?_⟩
    show A x w - A x c + (deriv (F x) c).arg + 2 * π * m = _
    linarith
  have hA'm : ∀ n, ∀ w ∈ ball c r, Measurable fun x => A' n x w := fun n w hw => (lift_meas hr hF (fun x => (hE x).1) (fun x => (hE x).2.2.2) hw).add_const _
  -- the relation of the fields
  let R : ℤ → Set (X × HField × HField) := fun n => {p | restrictField (win (ball c r)) p.2.1 = coordField (win (ball c r)) (F p.1) (A' n p.1) (chi k) p.2.2}
  have hR : ∀ n, MeasurableSet (R n) := fun n => by
    have h3 := N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := win (ball c r)) F (fun x w => -chi k * A' n x w) (fun x => by rw [eD]; exact (hE x).1) (fun x => by rw [eD]; exact (hE x).2.1)
      (fun x => by rw [eD, hW]; exact (hE x).2.2.1.mono_right hV) (by rw [eD]; exact hF) (fun x => by rw [eD]; exact continuousOn_const.mul (hA' n x).1)
      (by rw [eD]; exact fun w hw => (hA'm n w hw).const_mul _)
    exact measurableSet_eq_fun ((N25_2.measurable_restrictField hD).comp measurable_snd.fst) (h3.comp (measurable_snd.snd.prodMk measurable_fst))
  let G : X × HField × HField → ℂ → ℂ := fun p w => if w ∈ ball c r then F p.1 w else 0
  have hG : Measurable fun p : (X × HField × HField) × ℂ => G p.1 p.2 := (meas_fam hF fun x => (hE x).1).comp (measurable_fst.fst.prodMk measurable_snd)
  let T : ℕ → ℚ → ℚ → Set (X × HField × HField) := fun i p q => {w | Cov (G w) (closedBall c r₂) (fun t => Y i t w.2.1) {t | w ∈ (fun w => w.2.1) ⁻¹' L i t}
    (fun j t => Z j t w.2.2) (fun j => {t | w ∈ (fun w => w.2.2) ⁻¹' M j t}) p q}
  have hT : ∀ i p q, MeasurableSet (T i p q) := fun i p q => meas_cov hG isClosed_closedBall (fun t => (hY i t).comp measurable_snd.fst) (fun t => measurable_snd.fst (hL i t))
    (fun j t => (hZ j t).comp measurable_snd.snd) (fun j t => measurable_snd.snd (hM j t)) p q
  let U : ℕ → ℚ → ℚ → Set (X × HField × HField) := fun i p q => (fun w => w.2.1) ⁻¹' L i q ∩ ⋂ t : ℚ, ⋂ _ : p ≤ t, ⋂ _ : t ≤ q, (fun w => Y i t w.2.1) ⁻¹' closedBall c r₁
  have hU : ∀ i p q, MeasurableSet (U i p q) := fun i p q => (measurable_snd.fst (hL i q)).inter (MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    ((hY i t).comp measurable_snd.fst) measurableSet_closedBall)
  let Q : Set (X × HField × HField) := ⋂ n : ℤ, ⋂ i : ℕ, ⋂ p : ℚ, ⋂ q : ℚ, ⋂ _ : p < q, (R n ∩ ((fun w => w.2.1) ⁻¹' Ψ ∩ ((fun w => w.2.2) ⁻¹' Φ ∩ U i p q)))ᶜ ∪ T i p q
  have hQ : MeasurableSet Q := MeasurableSet.iInter fun n => MeasurableSet.iInter fun i => MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    ((hR n).inter ((measurable_snd.fst mΨ).inter ((measurable_snd.snd mΦ).inter (hU i p q)))).compl.union (hT i p q)
  have eF : ∀ w : X × HField × HField, EqOn (F w.1) (G w) (closedBall c r₂) := fun w v hv => (ite_eq_left (closedBall_subset_ball h2 hv)).symm
  have key : ∀ᵐ ω ∂P, (ρ ω, g ω, h ω) ∈ Q := by
    refine ae_random hρ hg hh hind hQ fun x => hgl.ae_le ?_
    have := ae_all_iff.2 fun n => cov_fix hk hb θ hz hz₀ hr hc hV (hE x).1 (hE x).2.1 (hE x).2.2.1 (hA' n x) h12 h2
    filter_upwards [this] with s hs t
    simp only [Q, mem_iInter]
    intro n i p q hpq
    by_cases hw : (x, s, t) ∈ R n ∩ ((fun w => w.2.1) ⁻¹' Ψ ∩ ((fun w => w.2.2) ⁻¹' Φ ∩ U i p q))
    · refine .inr ?_
      obtain ⟨w1, w2, w3, w4, w5⟩ := hw
      have y1 := fun i => hLY i s (pΨ s w2 i)
      have y2 := fun j => hMZ j t (pΦ t w3 j).1
      have e1 : {t' | (x, s, t) ∈ (fun w : X × HField × HField => w.2.1) ⁻¹' L i t'} = Lv k θ b (z i) s := by ext t'; exact (y1 i t').1.symm
      have e2 : (fun j => {t' | (x, s, t) ∈ (fun w : X × HField × HField => w.2.2) ⁻¹' M j t'}) = fun j => Lv k θ b₀ (z₀ j) t := by funext j; ext t'; exact (y2 j t').1.symm
      have hq : (q : ℝ) ∈ Lv k θ b (z i) s := (y1 i q).1.2 w4
      suffices h0 : Cov (G (x, s, t)) (closedBall c r₂) (fun t' => Y i t' s) {t' | (x, s, t) ∈ (fun w : X × HField × HField => w.2.1) ⁻¹' L i t'} (fun j t' => Z j t' t)
          (fun j => {t' | (x, s, t) ∈ (fun w : X × HField × HField => w.2.2) ⁻¹' M j t'}) p q from h0
      rw [e1, e2]
      refine cov_congr (eF (x, s, t)) lv_dn (fun j => lv_dn) (fun t' ht' => (y1 i t').2 ht') (fun j t' ht' => (y2 j t').2 ht') (hs n b₀ t w1 (pΦ t w3) i p q hpq hq fun t' k1 k2 => ?_)
      rw [(y1 i t').2 (lv_down hq (by exact_mod_cast k2))]
      exact mem_iInter.1 (mem_iInter.1 (mem_iInter.1 w5 t') k1) k2
    · exact .inl hw
  filter_upwards [key, ae_of_ae_map hg (hgl.ae_le aΨ), ae_of_ae_map hh (hhl.ae_le aΦ)] with ω h1 w2 w3 hx i p q hpq hq hK
  obtain ⟨n, hn⟩ := hAm (ρ ω)
  have y1 := fun i => hLY i (g ω) (pΨ _ w2 i)
  have y2 := fun j => hMZ j (h ω) (pΦ _ w3 j).1
  have e1 : {t' | (ρ ω, g ω, h ω) ∈ (fun w : X × HField × HField => w.2.1) ⁻¹' L i t'} = Lv k θ b (z i) (g ω) := by ext t'; exact (y1 i t').1.symm
  have e2 : (fun j => {t' | (ρ ω, g ω, h ω) ∈ (fun w : X × HField × HField => w.2.2) ⁻¹' M j t'}) = fun j => Lv k θ b₀ (z₀ j) (h ω) := by funext j; ext t'; exact (y2 j t').1.symm
  simp only [Q, mem_iInter] at h1
  have h3 := (h1 n i p q hpq).resolve_left fun h4 => h4 ⟨by show _ = coordField _ _ (A' n (ρ ω)) _ _; rw [hn]; exact hx, w2, w3, (y1 i q).1.1 hq,
    mem_iInter.2 fun t => mem_iInter.2 fun k1 => mem_iInter.2 fun k2 => by
      have h5 := hK t k1 k2
      rw [(y1 i t).2 (lv_down hq (by exact_mod_cast k2))] at h5; exact h5⟩
  replace h3 : Cov (G (ρ ω, g ω, h ω)) (closedBall c r₂) (fun t' => Y i t' (g ω)) {t' | (ρ ω, g ω, h ω) ∈ (fun w : X × HField × HField => w.2.1) ⁻¹' L i t'} (fun j t' => Z j t' (h ω))
      (fun j => {t' | (ρ ω, g ω, h ω) ∈ (fun w : X × HField × HField => w.2.2) ⁻¹' M j t'}) p q := h3
  rw [e1, e2] at h3
  exact cov_congr (eF (ρ ω, g ω, h ω)).symm lv_dn (fun j => lv_dn) (fun t' ht' => ((y1 i t').2 ht').symm) (fun j t' ht' => ((y2 j t').2 ht').symm) h3

end IGBlueprint.Lib.N72_8Fin.Wry
