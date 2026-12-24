import IGBlueprint.Lib.N72_8FinDryDefs
import IGBlueprint.Lib.N72_8FinWryCor
import IGBlueprint.Lib.N72_8FinWryHgt

/-!
# Node 72.8, `DiskRay`: `ChartAc`

`ChartRay` when the chart and the field `g` are not independent, but their joint law is absolutely continuous against a product. The proof is that of U8HO (`Wry.cov_rand`, `chartRay`);
only the passage to the fibres (`Wry.ae_random`) is replaced by `ae_joint`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Dry

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (Conf)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N43_4Fin (Phys)
open IGBlueprint.Lib.N28_4Fin (Germ)
open Wry

/-- **From the fibres to the joint law.** -/
theorem ae_joint {Ω X S T : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure X} [IsProbabilityMeasure ν] {μ : Measure S} [IsProbabilityMeasure μ] {ρ : Ω → X} {g : Ω → S} {h : Ω → T}
    (hρ : AEMeasurable ρ P) (hg : AEMeasurable g P) (hh : AEMeasurable h P) (hj : P.map (fun ω => (ρ ω, g ω)) ≪ ν.prod μ)
    {Q : Set (X × S × T)} (hQ : MeasurableSet Q) (hx : ∀ x, ∀ᵐ s ∂μ, ∀ t, (x, s, t) ∈ Q) : ∀ᵐ ω ∂P, (ρ ω, g ω, h ω) ∈ Q := by
  have hρg : AEMeasurable (fun ω => (ρ ω, g ω)) P := hρ.prodMk hg
  have : IsProbabilityMeasure (P.map fun ω => (ρ ω, g ω)) := (Measure.isProbabilityMeasure_map_iff hρg).2 inferInstance
  have h3 : AEMeasurable (fun ω => ((ρ ω, g ω), h ω)) P := hρg.prodMk hh
  let Q' : Set ((X × S) × T) := {q | (q.1.1, q.1.2, q.2) ∈ Q}
  have hQ' : MeasurableSet Q' := (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)) hQ
  set κ := condDistrib h (fun ω => (ρ ω, g ω)) P with hκ
  have e : P.map (fun ω => ((ρ ω, g ω), h ω)) = (P.map fun ω => (ρ ω, g ω)) ⊗ₘ κ := (compProd_map_condDistrib hρg hh).symm
  have mN : MeasurableSet {q : X × S | κ q (Prod.mk q ⁻¹' Q'ᶜ) = 0} := (Kernel.measurable_kernel_prodMk_left hQ'.compl) (measurableSet_singleton 0)
  have a1 : ∀ᵐ q ∂ν.prod μ, κ q (Prod.mk q ⁻¹' Q'ᶜ) = 0 := by
    refine (Measure.ae_prod_iff_ae_ae mN).2 (Eventually.of_forall fun x => ?_)
    filter_upwards [hx x] with s hs
    have : Prod.mk (x, s) ⁻¹' Q'ᶜ = (∅ : Set T) := eq_empty_of_forall_notMem fun t ht => ht (hs t)
    rw [this]; exact measure_empty
  have a2 : ∀ᵐ q ∂(P.map fun ω => (ρ ω, g ω)) ⊗ₘ κ, q ∈ Q' := by
    refine (Measure.ae_compProd_iff hQ').2 ?_
    filter_upwards [hj.ae_le a1] with q hq
    exact ae_iff.2 hq
  rw [← e] at a2
  exact ae_of_ae_map h3 a2

variable {k θ : ℝ} {b b₀ : Steps} {z z₀ : ℕ → ℂ} {c : ℂ} {r : ℝ} {V : Window}
variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {ρ : Ω → X} {g h : Ω → HField} {F : X → ℂ → ℂ} {A : X → ℂ → ℝ}

/-- **A random chart; the joint law with `g` is absolutely continuous against a product.** ADAPTED COPY of `Wry.cov_rand`. -/
theorem cov_ac (hk : flowing k) (hb : b.valid) (hb₀ : b₀.valid) (θ : ℝ) (hz : denseList hWin z) (hz₀ : denseList hWin z₀) (hρ : AEMeasurable ρ P) (hg : AEMeasurable g P)
    (hh : AEMeasurable h P) {ν : Measure X} [IsProbabilityMeasure ν] (hj : P.map (fun ω => (ρ ω, g ω)) ≪ ν.prod b.law) (hgl : P.map g ≪ b.law) (hhl : P.map h ≪ b₀.law) (hr : 0 < r) (hc : ball c r ⊆ H) (hV : points V ⊆ H)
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
    have := N43_2Fin.isProb_law hk hb
    refine ae_joint hρ hg hh hj hQ fun x => ?_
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

/-- **`ChartAc`.** ADAPTED COPY of `chartRay`. -/
theorem chartAc : ChartAc := by
  intro k hk θ θ₀ b b₀ hb hb₀ z z₀ hz hz₀ Ω X _ _ P _ ν _ ρ g h hρ hg hh hj hhl c r V E F A hr hc hV mE hF hE
  rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact Eventually.of_forall fun ω hω => absurd hω (notMem_empty _)
  have := N43_2Fin.isProb_law hk hb
  have hgl : P.map g ≪ b.law := by
    have h1 := hj.map measurable_snd
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hρ.prodMk hg)] at h1
    refine h1.trans ?_
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  let e : X → X := fun x => if x ∈ E then x else x₀
  have he : Measurable e := Measurable.ite mE measurable_id measurable_const
  have heE : ∀ x, e x ∈ E := fun x => by
    by_cases hx : x ∈ E
    · rw [show e x = x from ite_eq_left hx]; exact hx
    · rw [show e x = x₀ from ite_eq_right hx]; exact hx₀
  set u : ℝ := (θ₀ - θ) * chi k with hu
  have hb' := N43_3Fin.valid_height hb₀ u
  have hsm : Measurable fun f : HField => shift f u := N25_2.measurable_add_fld _
  have hhl' : P.map (fun ω => shift (h ω) u) ≪ (b₀.withHeight u).law := by
    have h1 := hhl.map hsm
    rwa [N42_4Fin.law_height hb₀ u, AEMeasurable.map_map_of_aemeasurable hsm.aemeasurable hh] at h1
  have hz₀H : ∀ j, z₀ j ∈ H := fun j => hz₀.1 (mem_range_self j)
  have hzH : ∀ i, z i ∈ H := fun i => hz.1 (mem_range_self i)
  have h1 := ae_all_iff.2 fun s : ℚ => ae_all_iff.2 fun hs : (s : ℝ) < r =>
    cov_ac (F := fun x => F (e x)) (A := fun x => A (e x)) hk hb hb' θ hz hz₀ hρ hg (hsm.comp_aemeasurable hh)
      hj hgl hhl' hr hc hV (fun w hw => (hF w hw).comp he) (fun x => hE _ (heE x)) (r₁ := s) (r₂ := (s + r) / 2) (by linarith) (by linarith)
  have h2 := ae_of_ae_map hh (hhl.ae_le (ae_all_iff.2 fun j => Wry.ray_height hk hb₀ (hz₀H j) θ θ₀))
  have h3 := ae_of_ae_map hg (hgl.ae_le (ae_all_iff.2 fun i => N43_2Fin.ae_fine_half (θ := θ) hk hb (hzH i)))
  have h4 := ae_of_ae_map (hsm.comp_aemeasurable hh) (hhl'.ae_le (ae_all_iff.2 fun j => N43_2Fin.ae_fine_half (θ := θ) hk hb' (hz₀H j)))
  filter_upwards [h1, h2, h3, h4] with ω k1 k2 k3 k4 hω k0 i τ hτ hτB
  have ee : e (ρ ω) = ρ ω := ite_eq_left hω
  obtain ⟨s, s1, s2⟩ := exists_rat_btwn (mem_ball.1 hτB)
  have hp := N43_2Fin.path_of_fine (k3 i)
  have hn : ∀ᶠ t in 𝓝 τ, t ∈ Lv k θ b (z i) (g ω) ∧ Xr k θ b (z i) (g ω) t ∈ ball c s :=
    Filter.inter_mem (hp.op.mem_nhds hτ) ((hp.cont.continuousAt (hp.op.mem_nhds hτ)).preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball.2 s1)))
  obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff.1 hn
  obtain ⟨p, p1, p2⟩ := exists_rat_btwn (show τ - ε < τ by linarith)
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show τ < τ + ε by linarith)
  have h6 : ∀ t : ℝ, (p : ℝ) ≤ t → t ≤ q → t ∈ Lv k θ b (z i) (g ω) ∧ Xr k θ b (z i) (g ω) t ∈ ball c s := fun t t1 t2 =>
    h5 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hpq : p < q := by exact_mod_cast p2.trans q1
  obtain ⟨S, c1, c2⟩ := k1 s s2 (by show _ = coordField _ (F (e (ρ ω))) (A (e (ρ ω))) _ _; rw [ee]; exact k0) i p q hpq (h6 q (by exact_mod_cast hpq.le) le_rfl).1
    fun t t1 t2 => ball_subset_closedBall (h6 t (by exact_mod_cast t1) (by exact_mod_cast t2)).2
  obtain ⟨d, hd, d1, d2⟩ := c1 τ ⟨p2.le, q1.le⟩
  have hK : closedBall c ((s + r) / 2) ⊆ ball c r := closedBall_subset_ball (by linarith)
  have hR := Wry.runq_of_pc (c2 d hd) d1 d2
  change Wry.Runq (F (e (ρ ω))) _ _ _ _ _ _ at hR
  rw [ee] at hR
  obtain ⟨σ, hσ, hG⟩ := Wry.germ_of_runq isClosed_closedBall ((hE _ hω).1.continuousOn.mono hK) ((hE _ hω).2.1.mono hK) Wry.lv_dn Wry.lv_dn hp.cont (N43_2Fin.path_of_fine (k4 d.1)).cont hR
  have e1 : halfRay k θ (b₀.withHeight u) (z₀ d.1) (shift (h ω) u) = halfRay k θ₀ b₀ (z₀ d.1) (h ω) := k2 d.1
  have e2 : Lv k θ (b₀.withHeight u) (z₀ d.1) (shift (h ω) u) = Lv k θ₀ b₀ (z₀ d.1) (h ω) := by unfold Lv; rw [e1]
  have e3 : Xr k θ (b₀.withHeight u) (z₀ d.1) (shift (h ω) u) = Xr k θ₀ b₀ (z₀ d.1) (h ω) := by unfold Xr; rw [e1]
  exact ⟨d.1, σ, e2 ▸ (show σ ∈ Lv k θ (b₀.withHeight u) (z₀ d.1) (shift (h ω) u) from hσ), e3 ▸ (show Germ _ (Xr k θ (b₀.withHeight u) (z₀ d.1) (shift (h ω) u)) τ σ from hG)⟩

end IGBlueprint.Lib.N72_8Fin.Dry
