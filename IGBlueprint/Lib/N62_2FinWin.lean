import IGBlueprint.Lib.N62_2FinMob
import IGBlueprint.Lib.N27_1FinDsA
import IGBlueprint.Lib.N25_6FinRay
import IGBlueprint.Lib.N43_1FinCut

/-!
# Node 62.2: the windows of the model trial, and the field in the chart

`trialW ε δ`: the points of the half disc of radius 2 which are higher than `δ` or nearer to zero than `ε`. It is simply connected and
it touches the real line in `[-ε, ε]` only. `wall_ac`: the field read there through `mob` has the null sets of the flat wall field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N62_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Q3 (flat flat_valid flat_mean flat_field)

def trialS (ε δ : ℝ) : Set ℂ := {w | 0 < w.im ∧ ‖w‖ < 2 ∧ (δ < w.im ∨ ‖w‖ < ε)}

theorem trialS_open (ε δ : ℝ) : IsOpen (trialS ε δ) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter ((isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).union (isOpen_lt continuous_norm continuous_const)))

def trialW (ε δ : ℝ) : Window := ⟨trialS ε δ, trialS_open ε δ⟩

theorem points_trialW (ε δ : ℝ) : points (trialW ε δ) = trialS ε δ := rfl

variable {ε δ : ℝ}

theorem trialW_le : trialW ε δ ≤ hWin := fun _ hw => hw.1

theorem trialS_bdd : Bornology.IsBounded (trialS ε δ) :=
  isBounded_ball.subset fun w hw => mem_ball_zero_iff.2 (show ‖w‖ < 2 from hw.2.1)

theorem I_mem (h : δ < 1) : Complex.I ∈ trialS ε δ := ⟨by simp, by rw [Complex.norm_I]; norm_num, Or.inl (by simpa using h)⟩

/-- The window is star shaped. -/
theorem trialS_star (hδ : 0 < δ) (hδε : δ < ε) (hε : ε < 2) : ∃ p ∈ trialS ε δ, StarConvex ℝ p (trialS ε δ) := by
  set p : ℂ := (((δ + ε) / 2 : ℝ) : ℂ) * Complex.I with hp
  have h1 : p.im = (δ + ε) / 2 := by rw [hp]; simp
  have h2 : ‖p‖ = (δ + ε) / 2 := by
    rw [hp, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have c1 : Convex ℝ {w : ℂ | 0 < w.im ∧ ‖w‖ < 2 ∧ δ < w.im} := by
    have e : {w : ℂ | 0 < w.im ∧ ‖w‖ < 2 ∧ δ < w.im} = {w : ℂ | 0 < w.im} ∩ (ball 0 2 ∩ {w : ℂ | δ < w.im}) := by
      ext w; simp
    rw [e]; exact (convex_halfSpace_im_gt 0).inter ((convex_ball _ _).inter (convex_halfSpace_im_gt δ))
  have c2 : Convex ℝ {w : ℂ | 0 < w.im ∧ ‖w‖ < 2 ∧ ‖w‖ < ε} := by
    have e : {w : ℂ | 0 < w.im ∧ ‖w‖ < 2 ∧ ‖w‖ < ε} = {w : ℂ | 0 < w.im} ∩ (ball 0 2 ∩ ball 0 ε) := by
      ext w; simp
    rw [e]; exact (convex_halfSpace_im_gt 0).inter ((convex_ball _ _).inter (convex_ball _ _))
  have m1 : p ∈ {w : ℂ | 0 < w.im ∧ ‖w‖ < 2 ∧ δ < w.im} := ⟨by rw [h1]; linarith, by rw [h2]; linarith, by rw [h1]; linarith⟩
  have m2 : p ∈ {w : ℂ | 0 < w.im ∧ ‖w‖ < 2 ∧ ‖w‖ < ε} := ⟨by rw [h1]; linarith, by rw [h2]; linarith, by rw [h2]; linarith⟩
  have e : trialS ε δ = {w : ℂ | 0 < w.im ∧ ‖w‖ < 2 ∧ δ < w.im} ∪ {w : ℂ | 0 < w.im ∧ ‖w‖ < 2 ∧ ‖w‖ < ε} := by
    ext w; simp only [trialS, mem_ofPred_eq, mem_union]; tauto
  exact ⟨p, by rw [e]; exact Or.inl m1, by rw [e]; exact (c1.starConvex m1).union (c2.starConvex m2)⟩

theorem trialS_sc (hδ : 0 < δ) (hδε : δ < ε) (hε : ε < 2) : IsSimplyConnected (trialS ε δ) := by
  obtain ⟨p, hp, h⟩ := trialS_star hδ hδε hε
  have : ContractibleSpace (trialS ε δ) := h.contractibleSpace ⟨p, hp⟩
  exact (inferInstance : SimplyConnectedSpace (trialS ε δ))

theorem trialS_region (hδ : 0 < δ) (hδε : δ < ε) (hε : ε < 2) : IsRegion (trialS ε δ) := by
  obtain ⟨p, hp, h⟩ := trialS_star hδ hδε hε
  exact ⟨trialS_open ε δ, (h.isPathConnected hp).isConnected⟩

theorem trialS_contact (hδ : 0 < δ) {x : ℝ} (hx : (x : ℂ) ∈ closure (trialS ε δ)) : |x| ≤ ε := by
  have h1 : closure (trialS ε δ) ⊆ {w : ℂ | δ ≤ w.im ∨ ‖w‖ ≤ ε} :=
    closure_minimal (fun w hw => hw.2.2.imp le_of_lt le_of_lt)
      ((isClosed_le continuous_const Complex.continuous_im).union (isClosed_le continuous_norm continuous_const))
  rcases h1 hx with h | h
  · rw [Complex.ofReal_im] at h; linarith
  · rwa [Complex.norm_real, Real.norm_eq_abs] at h

theorem trialS_touch (hε : ε < 2) {x : ℝ} (hx : |x| < ε) : (x : ℂ) ∈ closure (trialS ε δ) := by
  have h1 : (x : ℂ) ∈ closure {w : ℂ | 0 < w.im} := by rw [Complex.closure_setOfPred_lt_im]; simp
  have h2 := isOpen_ball.inter_closure ⟨show (x : ℂ) ∈ ball (0 : ℂ) ε by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs], h1⟩
  refine closure_mono (fun w hw => ?_) h2
  have h3 : ‖w‖ < ε := mem_ball_zero_iff.1 hw.1
  exact ⟨hw.2, h3.trans hε, Or.inr h3⟩

/-- **The field near the wall.** -/
theorem wall_ac {k θ μ q y t : ℝ} {n : ℤ} {b : Steps} (hk : 0 < k) (hb : b.valid) (hy : 0 < y) (hδ : 0 < δ) (hδε : δ < ε) (hε : ε < 2)
    (hreal : ∀ x : ℝ, |x| < 2 * ε → 0 < 1 - t * x ∧ q + y * ((x + t) / (1 - t * x)) ∉ (b.changes : Set ℝ) ∧
      b.value (q + y * ((x + t) / (1 - t * x))) + θ * chi k = μ + n * (2 * π * chi k)) :
    Equivalent (b.law.map (coordField (trialW ε δ) (mob q y t) (fun w => turn t n w - θ) (chi k)))
      ((gffLaw hWin fun _ => μ).map (restrictField (trialW ε δ))) := by
  obtain ⟨hHG, -, -, -⟩ := N43_1Fin.half_greenian
  have hbm := N25_6Fin.mean_spec hb
  set A := trialW ε δ with hA
  have hε0 : 0 < ε := hδ.trans hδε
  have hc : ContinuousOn b.mean (points hWin) := fun w hw => (hbm.1 w hw).1.continuousAt.continuousWithinAt
  have hm' : Harmonic (points hWin) fun w => b.mean w + chi k * θ := fun w hw =>
    (hbm.1 w hw).add (N21_3.harmonicAt_const _ _)
  let C : Corridor := ⟨hWin, A, 0, ε / 2, mob q y t, turn t n⟩
  have hcon : ∀ x : ℝ, |x| < ε → x ∈ interior C.contacts := fun x hx => by
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with u hu using trialS_touch hε hu
  have hlim : ∀ x : ℝ, |x| < 2 * ε → Tendsto (mob q y t) (𝓝[H] (x : ℂ)) (𝓝 ((q + y * ((x + t) / (1 - t * x)) : ℝ) : ℂ)) := fun x hx => by
    rw [← mob_real]
    refine ((mob_deriv q y t ?_).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    rw [den_real]; exact Complex.ofReal_ne_zero.2 (hreal x hx).1.ne'
  have hnear : ∀ x ∈ C.contacts, ∀ s ∈ Ioo (x - ε) (x + ε), |s| < 2 * ε := fun x hx s hs => by
    have h1 := abs_le.1 (trialS_contact hδ hx)
    rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
  have hreg := trialS_region hδ hδε hε
  have hfit : C.fits hWin := by
    refine ⟨hHG, ⟨QuantumZipper.isOpen_H, ⟨Complex.I, show 0 < Complex.I.im by simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩, subset_rfl,
      hreg, trialS_bdd.isCompact_closure, inter_subset_right, fun w hw => hw.1, ?_, hcon 0 (by simpa using hε0),
      hcon (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith), mob_diff q y t, mob_inj hy, fun w hw => mob_im hy hw,
      turn_lift q hy t n, fun x hx => ⟨ε, hε0, inter_subset_right, fun s hs K hK hKc => ?_⟩⟩
    · show (0 : ℝ) ≠ ε / 2; linarith
    · refine (hlim s (hnear x hx s hs)).eventually (hKc.isClosed.isOpen_compl.mem_nhds fun h => ?_)
      exact lt_irrefl (0 : ℝ) (by have := hK h; exact this)
  have key := (IGBlueprint.n4_1 k hk).2 C hWin ((flat μ).word k 0 0) (fun w => b.mean w + chi k * θ) hfit (N5_2.word_ordered _ k 0 0) hm'
    fun x hx => ⟨ε, hε0, fun s hs => by
      have hs' := hnear x hx s hs
      obtain ⟨h1, h2, h3⟩ := hreal s hs'
      have h4 : Tendsto (mob q y t) (𝓝[H] (s : ℂ)) (𝓝[H] ((q + y * ((s + t) / (1 - t * s)) : ℝ) : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨hlim s hs', by filter_upwards [self_mem_nhdsWithin] with w hw using mob_im hy hw⟩
      have h5 := ((((hbm.2.2 _ h2).comp h4).add_const (chi k * θ)).sub ((turn_tendsto n h1).const_mul (chi k))).sub_const μ
      rw [show b.value (q + y * ((s + t) / (1 - t * s))) + chi k * θ - chi k * (n * (2 * π)) - μ = 0 by linarith] at h5
      refine h5.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [flat_mean hk μ hu]; rfl⟩
  change Equivalent ((gffLaw hWin fun w => b.mean w + chi k * θ).map (coordField A (mob q y t) (turn t n) (chi k)))
    ((((flat μ).word k 0 0).field k).map (restrictField A)) at key
  have k1 : DifferentiableOn ℂ (mob q y t) (points A) := (mob_diff q y t).mono fun w hw => hw.1
  have k2 : InjOn (mob q y t) (points A) := (mob_inj hy).mono fun w hw => hw.1
  have k3 : MapsTo (mob q y t) (points A) (points hWin) := fun w hw => mob_im hy hw.1
  have k4 : ContinuousOn (turn t n) (points A) := (turn_lift q hy t n).1.mono fun w hw => hw.1
  rw [flat_field hk μ, ← N27_1Fin.law_shift hHG.2 hc, Measure.map_map (N27_1Fin.coord_meas (chi k) k1 k2 k3 k4)
    (N28_2Fin.measurable_moveField (N27_1Fin.zero_maps hWin))] at key
  have e : (coordField A (mob q y t) (fun w => turn t n w - θ) (chi k) : HField → Fld A) =
      coordField A (mob q y t) (turn t n) (chi k) ∘ moveField hWin 0 (chi k * θ) := by
    funext u
    have h2 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := A) (f := fun w => w + 0) (g := mob q y t)
      (a := fun _ => chi k * θ) (b := fun w => -chi k * turn t n w) (by fun_prop) (add_left_injective 0).injOn (N27_1Fin.zero_maps hWin)
      continuousOn_const k1 k2 k3 (continuousOn_const.mul k4) u
    refine Eq.trans ?_ h2.symm
    exact N14_1.pullAdd_congrOn (fun w _ => (add_zero _).symm) (fun w _ => by ring) u
  rw [e]
  exact key

end IGBlueprint.Lib.N62_2Fin
