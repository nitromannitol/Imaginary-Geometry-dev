import MoT.S05M2B

/-! # Piece M2, part (b): joint measurability of the Riemann maps, their inverses and derivatives -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory IGBlueprint TopologicalSpace InteractingSLE Function
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped ComplexOrder

namespace MoT.S05M2

open Classical in
/-- The moved component where it is simply connected and proper, the unit disk elsewhere. -/
def pat (p : Window × ℂ) : Set ℂ := if Disky p.1 p.2 then ctr p else ball 0 1

theorem pat_eq {p : Window × ℂ} (h : Disky p.1 p.2) : pat p = ctr p := ite_eq_left h

theorem pat_props (p : Window × ℂ) : IsOpen (pat p) ∧ IsConnected (pat p) ∧ IsSimplyConnected (pat p) ∧
    pat p ≠ univ ∧ 0 ∈ pat p := by
  by_cases h : Disky p.1 p.2
  · rw [pat_eq h]
    obtain ⟨h1, h2, h3, h4⟩ := ctr_props h.1
    exact ⟨isOpen_ctr p, h1, h3.2 h.2.1, fun h' => h.2.2 (h4.1 h'), h2⟩
  · rw [pat, ite_eq_right h]
    refine ⟨isOpen_ball, isConnected_ball one_pos, isSimplyConnected_ball 0 one_pos, fun h' => ?_, ball0⟩
    have : (1 : ℂ) ∈ ball (0 : ℂ) 1 := h' ▸ mem_univ _
    simp at this

theorem meas_pat (c : ℂ) (r : ℝ) : MeasurableSet {p | closedBall c r ⊆ pat p} := by
  have e : {p | closedBall c r ⊆ pat p} = ({p : Window × ℂ | Disky p.1 p.2} ∩ {p | closedBall c r ⊆ ctr p}) ∪
      ({p : Window × ℂ | Disky p.1 p.2}ᶜ ∩ {_p | closedBall c r ⊆ ball (0 : ℂ) 1}) := by
    ext p
    by_cases h : Disky p.1 p.2 <;> simp [pat, h]
  rw [e]
  exact (meas_disky.inter (meas_ctr c r)).union (meas_disky.compl.inter (MeasurableSet.const _))

/-- The library's measurable maps of the moved components give `rmap` and `rinv`. -/
theorem exists_charts : ∃ F φ : Window × ℂ → ℂ → ℂ,
    (∀ p, Disky p.1 p.2 → ∀ z ∈ ball (0 : ℂ) 1, rmap p.1 p.2 z = F p z + p.2) ∧
    (∀ p, Disky p.1 p.2 → ∀ w ∈ points (cpt p.1 p.2), rinv p.1 p.2 w = φ p (w - p.2)) ∧
    (Measurable fun q : (Window × ℂ) × ball (0 : ℂ) 1 => F q.1 q.2) ∧
    Measurable fun q : (Window × ℂ) × ℂ => φ q.1 q.2 := by
  have ho := fun p => (pat_props p).1
  have h0 := fun p => (pat_props p).2.2.2.2
  obtain ⟨F, hF, -, hFm⟩ := exists_measurable_normalizedRiemannMap ho (fun p => (pat_props p).2.1)
    (fun p => (pat_props p).2.2.1) (fun p => (pat_props p).2.2.2.1) h0 meas_pat
  obtain ⟨φ, hφ, hz, hφm⟩ := exists_measurable_normalizedChart ho (fun p => (pat_props p).2.1)
    (fun p => (pat_props p).2.2.1) (fun p => (pat_props p).2.2.2.1) h0 meas_pat
  -- the chart is the inverse of the map
  have hl : ∀ t, ∀ w ∈ ball (0 : ℂ) 1, φ t (F t w) = w := fun t w hw => by
    obtain ⟨⟨f1, f2⟩, f3, f4⟩ := hF t
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hφ t
    have hda : HasDerivAt (F t) (deriv (F t) 0) 0 := (f1.differentiableAt (isOpen_ball.mem_nhds ball0)).hasDerivAt
    have hdb : HasDerivAt (φ t) (deriv (φ t) 0) (F t 0) := by
      rw [f3]; exact (g1.differentiableAt ((ho t).mem_nhds (h0 t))).hasDerivAt
    have hpos : 0 < deriv (φ t ∘ F t) 0 := by rw [(hdb.comp 0 hda).deriv]; exact mul_pos g4 f4
    have hp := Complex.pos_iff.1 hpos
    exact isConformalBijection_unique_of_deriv_pos isOpen_ball ball0 (φ := φ t ∘ F t) (ψ := id)
      ⟨g1.comp f1 f2.mapsTo, g2.comp f2⟩ ⟨differentiableOn_id, bijOn_id _⟩
      (by rw [Function.comp_apply, f3, g3]) rfl hp.1 hp.2.symm
      (by rw [deriv_id]; exact one_pos) (by rw [deriv_id]; rfl) hw
  have hR : ∀ p : Window × ℂ, Disky p.1 p.2 → ∀ z ∈ ball (0 : ℂ) 1, rmap p.1 p.2 z = F p z + p.2 := fun p h => by
    have h1 := (hF p).1
    rw [pat_eq h] at h1
    refine isNorm_eq h (rmap_norm h) ⟨isConformalBijection_comp (shift_bij p) h1, ?_, ?_⟩
    · show F p 0 + p.2 = p.2
      rw [(hF p).2.1, zero_add]
    · show 0 < deriv (fun z => F p z + p.2) 0
      rw [deriv_add_const]
      exact (hF p).2.2
  refine ⟨F, φ, hR, fun p h w hw => ?_, hFm,
    Lib.N4_6ChartMeas.measurable_eval ho meas_pat hφm (fun p => (hφ p).1.1.continuousOn) hz⟩
  obtain ⟨z, hz1, rfl⟩ := (rmap_norm h).1.2.surjOn hw
  rw [(rinv_props h).2.1 z hz1, hR p h z hz1, add_sub_cancel_right, hl p z hz1]

theorem meas_dom : MeasurableSet {q : (Window × ℂ) × ℂ | q.2 ∈ points (cpt q.1.1 q.1.2)} :=
  ((meas_cpt.comp measurable_fst).prodMk measurable_snd :
    Measurable fun q : (Window × ℂ) × ℂ => (cpt q.1.1 q.1.2, q.2)) meas_mem

theorem meas_rmap' : Measurable fun q : (Window × ℂ) × ℂ => rmap q.1.1 q.1.2 q.2 := by
  classical
  obtain ⟨F, -, hF, -, hFm, -⟩ := exists_charts
  have hs : MeasurableSet {q : (Window × ℂ) × ℂ | Disky q.1.1 q.1.2 ∧ q.2 ∈ ball (0 : ℂ) 1} :=
    (measurable_fst meas_disky).inter (measurable_snd measurableSet_ball)
  have e : (fun q : (Window × ℂ) × ℂ => rmap q.1.1 q.1.2 q.2) = fun q =>
      if h : q ∈ {q : (Window × ℂ) × ℂ | Disky q.1.1 q.1.2 ∧ q.2 ∈ ball (0 : ℂ) 1} then F q.1 q.2 + q.1.2 else 0 := by
    funext q
    split_ifs with h
    · exact hF q.1 h.1 q.2 h.2
    · by_cases h1 : Disky q.1.1 q.1.2
      · rw [rmap, ite_eq_left h1, indicator_of_notMem fun h2 => h ⟨h1, h2⟩]
      · rw [rmap, ite_eq_right h1]; rfl
  rw [e]
  refine Measurable.dite (s := {q : (Window × ℂ) × ℂ | Disky q.1.1 q.1.2 ∧ q.2 ∈ ball (0 : ℂ) 1})
    (f := fun q => F q.1.1 q.1.2 + q.1.1.2) (g := fun _ => 0) ?_ measurable_const hs
  refine (hFm.comp (f := fun q : {q : (Window × ℂ) × ℂ | Disky q.1.1 q.1.2 ∧ q.2 ∈ ball (0 : ℂ) 1} =>
    (q.1.1, (⟨q.1.2, q.2.2⟩ : ball (0 : ℂ) 1))) ?_).add ?_
  · exact (measurable_fst.comp measurable_subtype_coe).prodMk
      ((measurable_snd.comp measurable_subtype_coe).subtype_mk)
  · exact measurable_snd.comp (measurable_fst.comp measurable_subtype_coe)

theorem meas_rinv' : Measurable fun q : (Window × ℂ) × ℂ => rinv q.1.1 q.1.2 q.2 := by
  classical
  obtain ⟨-, φ, -, hφ, -, hφm⟩ := exists_charts
  have hs : MeasurableSet {q : (Window × ℂ) × ℂ | Disky q.1.1 q.1.2 ∧ q.2 ∈ points (cpt q.1.1 q.1.2)} :=
    (measurable_fst meas_disky).inter meas_dom
  have e : (fun q : (Window × ℂ) × ℂ => rinv q.1.1 q.1.2 q.2) = fun q =>
      if Disky q.1.1 q.1.2 ∧ q.2 ∈ points (cpt q.1.1 q.1.2) then φ q.1 (q.2 - q.1.2) else 0 := by
    funext q
    split_ifs with h
    · exact hφ q.1 h.1 q.2 h.2
    · by_cases h1 : Disky q.1.1 q.1.2
      · rw [rinv, ite_eq_left h1, indicator_of_notMem fun h2 => h ⟨h1, h2⟩]
      · rw [rinv, ite_eq_right h1]; rfl
  rw [e]
  exact Measurable.ite hs (hφm.comp (measurable_fst.prodMk (measurable_snd.sub (measurable_snd.comp measurable_fst))))
    measurable_const

/-- All derivatives of a jointly measurable family of holomorphic functions on random open sets. -/
theorem meas_iter {Ω : Type*} [MeasurableSpace Ω] {D : Ω → Set ℂ} (hDo : ∀ ω, IsOpen (D ω))
    (hD : MeasurableSet {q : Ω × ℂ | q.2 ∈ D q.1}) {F : Ω → ℂ → ℂ} (hF : Measurable fun q : Ω × ℂ => F q.1 q.2)
    (hd : ∀ ω, DifferentiableOn ℂ (F ω) (D ω)) (k : ℕ) :
    Measurable fun q : Ω × ℂ => (D q.1).indicator (iteratedDeriv k (F q.1)) q.2 := by
  have hdk : ∀ ω k, DifferentiableOn ℂ (iteratedDeriv k (F ω)) (D ω) := fun ω k => by
    induction k with
    | zero => rw [iteratedDeriv_zero]; exact hd ω
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv (hDo ω)
  induction k with
  | zero =>
    have e : (fun q : Ω × ℂ => (D q.1).indicator (iteratedDeriv 0 (F q.1)) q.2) =
        {q : Ω × ℂ | q.2 ∈ D q.1}.indicator fun q => F q.1 q.2 := by
      funext q
      by_cases h : q.2 ∈ D q.1
      · rw [indicator_of_mem h, indicator_of_mem (show q ∈ {q : Ω × ℂ | q.2 ∈ D q.1} from h), iteratedDeriv_zero]
      · rw [indicator_of_notMem h, indicator_of_notMem (show q ∉ {q : Ω × ℂ | q.2 ∈ D q.1} from h)]
    rw [e]
    exact hF.indicator hD
  | succ k ih =>
    let I (q : Ω × ℂ) : ℂ := (D q.1).indicator (iteratedDeriv k (F q.1)) q.2
    let ε (n : ℕ) : ℂ := ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hm : ∀ n, Measurable ({q : Ω × ℂ | q.2 ∈ D q.1}.indicator
        fun q => (ε n)⁻¹ * (I (q.1, q.2 + ε n) - I q)) := fun n =>
      (((ih.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub ih).const_mul _).indicator hD
    have hε : Tendsto ε atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rwa [Complex.ofReal_zero] at this
      · have : (1 / ((n : ℝ) + 1) : ℝ) ≠ 0 := by positivity
        exact Complex.ofReal_ne_zero.2 this
    refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun q => ?_)
    by_cases h : q.2 ∈ D q.1
    · have hq : q ∈ {q : Ω × ℂ | q.2 ∈ D q.1} := h
      simp only [indicator_of_mem h, indicator_of_mem hq, iteratedDeriv_succ]
      have hder := ((hdk q.1 k).differentiableAt ((hDo q.1).mem_nhds h)).hasDerivAt
      have hs := (hasDerivAt_iff_tendsto_slope_zero.1 hder).comp hε
      have hev : ∀ᶠ n in atTop, q.2 + ε n ∈ D q.1 := by
        have h1 : Tendsto (fun n => q.2 + ε n) atTop (𝓝 (q.2 + 0)) :=
          tendsto_const_nhds.add (hε.mono_right nhdsWithin_le_nhds)
        rw [add_zero] at h1
        exact h1 ((hDo q.1).mem_nhds h)
      refine hs.congr' (hev.mono fun n hn => ?_)
      simp only [Function.comp_apply, smul_eq_mul, I, indicator_of_mem hn, indicator_of_mem h]
    · have hq : q ∉ {q : Ω × ℂ | q.2 ∈ D q.1} := h
      simp only [indicator_of_notMem h, indicator_of_notMem hq]
      exact tendsto_const_nhds

theorem rmap_diff (U : Window) (z : ℂ) : DifferentiableOn ℂ (rmap U z) (ball 0 1) := by
  by_cases h : Disky U z
  · exact (rmap_norm h).1.1
  · rw [rmap, ite_eq_right h]; exact differentiableOn_const 0

theorem rinv_diff (U : Window) (z : ℂ) : DifferentiableOn ℂ (rinv U z) (points (cpt U z)) := by
  by_cases h : Disky U z
  · exact (rinv_props h).1.1
  · rw [rinv, ite_eq_right h]; exact differentiableOn_const 0

theorem meas_deriv_rmap' (k : ℕ) : Measurable fun q : (Window × ℂ) × ℂ =>
    (ball (0 : ℂ) 1).indicator (iteratedDeriv k (rmap q.1.1 q.1.2)) q.2 :=
  meas_iter (D := fun _ => ball (0 : ℂ) 1) (F := fun p : Window × ℂ => rmap p.1 p.2) (fun _ => isOpen_ball)
    (measurable_snd measurableSet_ball) meas_rmap' (fun _ => rmap_diff _ _) k

theorem meas_deriv_rinv' (k : ℕ) : Measurable fun q : (Window × ℂ) × ℂ =>
    (points (cpt q.1.1 q.1.2)).indicator (iteratedDeriv k (rinv q.1.1 q.1.2)) q.2 :=
  meas_iter (D := fun p : Window × ℂ => points (cpt p.1 p.2)) (F := fun p : Window × ℂ => rinv p.1 p.2)
    (fun p => (cpt p.1 p.2).isOpen) meas_dom meas_rinv' (fun _ => rinv_diff _ _) k

end MoT.S05M2
