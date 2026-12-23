import IGBlueprint.Lib.N72_2FinLegSlt
import IGBlueprint.Lib.N7_4FinI
import IGBlueprint.Lib.N7_4FinA
import IGBlueprint.Lib.N44_2FinFrm
import IGBlueprint.Lib.N35_3Sums

/-!
# Node 72.2, the input 42.2: the target map in the coordinates of a slit disc

`sym_frame`: the target map read in a slit chart which avoids `-e`. `match_steps`: words over a common real coordinate (after the file
`N42_2FinMatch.lean` of the finished proof of 42.2 on the shared main). `match_target`: the word and the retargeted word, in normal form, have the
same marks and heights in this coordinate. `field_target`: the field seen from `e`, read in the coordinate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_2Fin.Leg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N44_2Fin (psi psi_val psi_real psi_deriv psi_H psi_inj target_pt targ_lift)
open IGBlueprint.Lib.N7_4Fin (can can_facts base base_valid)

variable {R : ℝ} {Q E : ℂ → ℂ} {e : ℝ}

theorem sym_not_real (hQ : Sym R Q) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) (h : (Q z).im = 0) : z.im = 0 := by
  rcases lt_trichotomy z.im 0 with h1 | h1 | h1
  · have hs : star z ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff] at hz ⊢; rwa [norm_star]
    have h2 := hQ.up (star z) hs (by show 0 < -z.im; linarith)
    rw [hQ.conj_eq hz] at h2
    have h3 : 0 < -(Q z).im := h2
    linarith
  · exact h1
  · exact absurd h (hQ.up z hz h1).ne'

theorem sym_avoid (hQ : Sym R Q) (h : ∀ x : ℝ, |x| < R → (Q x).re ≠ -e) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) : Q z ≠ -e := by
  intro h1
  have h2 : z.im = 0 := sym_not_real hQ hz (by rw [h1]; simp)
  have h3 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h2])
  rw [h3] at hz h1
  exact h _ (Sym.mem_ball_real.1 hz) (by rw [h1]; simp)

/-- The target map in a slit chart which avoids `-e`. -/
theorem sym_frame (he : e ≠ 0) (hQ : Sym R Q) (h : ∀ x : ℝ, |x| < R → (Q x).re ≠ -e) : Sym R (fun z => psi e (Q z)) where
  pos := hQ.pos
  diff := fun z hz => ((psi_deriv (sym_avoid hQ h hz)).differentiableAt.comp z
    (hQ.diff.differentiableAt (isOpen_ball.mem_nhds hz))).differentiableWithinAt
  inj := fun z hz v hv hh => hQ.inj hz hv (psi_inj he (sym_avoid hQ h hz) (sym_avoid hQ h hv) hh)
  real := fun x hx => by rw [hQ.real_eq hx, psi_real (h x hx), Complex.ofReal_im]
  up := fun z hz hi => psi_H he (hQ.up z hz hi)
  zero := by
    rw [hQ.zero, psi_val (by simpa using he)]
    simp

/-! ### Words over a common coordinate -/

theorem sym_tendsto (hQ : Sym R Q) {x : ℝ} (hx : |x| < R) :
    Tendsto (fun z : ℝ => (Q z).re) (𝓝[<] x) (𝓝[<] (Q x).re) ∧
      Tendsto (fun z : ℝ => (Q z).re) (𝓝[>] x) (𝓝[>] (Q x).re) := by
  have hO : IsOpen {x : ℝ | |x| < R} := isOpen_lt continuous_abs continuous_const
  have hc : ContinuousAt (fun z : ℝ => (Q z).re) x := by
    have h1 : ContinuousAt Q (x : ℂ) :=
      hQ.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (Sym.mem_ball_real.2 hx))
    exact Complex.continuous_re.continuousAt.comp
      (ContinuousAt.comp (f := fun z : ℝ => (z : ℂ)) h1 Complex.continuous_ofReal.continuousAt)
  constructor
  · refine tendsto_nhdsWithin_iff.2 ⟨hc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hx), self_mem_nhdsWithin] with z hz hzx
    exact hQ.strictMono hz hx hzx
  · refine tendsto_nhdsWithin_iff.2 ⟨hc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hx), self_mem_nhdsWithin] with z hz hzx
    exact hQ.strictMono hx hz hzx

theorem sym_re_zero (hQ : Sym R Q) {x : ℝ} (hx : |x| < R) (h : (Q x).re = 0) : x = 0 := by
  have h1 : Q x = Q 0 := by rw [hQ.real_eq hx, h, hQ.zero, Complex.ofReal_zero]
  exact Complex.ofReal_eq_zero.1 (hQ.inj (Sym.mem_ball_real.2 hx) (mem_ball_self hQ.pos) h1)

theorem finite_near {F : Set ℝ} (hF : F.Finite) (x : ℝ) : ∀ᶠ z in 𝓝[≠] x, z ∉ F := by
  have h1 : IsClosed (F \ {x}) := (hF.subset sdiff_subset).isClosed
  filter_upwards [nhdsWithin_le_nhds (h1.isOpen_compl.mem_nhds fun h => h.2 rfl),
    self_mem_nhdsWithin] with z hz hzx hzF
  exact hz ⟨hzF, hzx⟩

/-- **Words over a common real coordinate.** -/
theorem match_steps {b' c : Steps} (hb : b'.valid) (he : c.valid) (hQ : Sym R Q) (hE : Sym R E)
    {F : Set ℝ} (hF : F.Finite)
    (h : ∀ x : ℝ, |x| < R → x ≠ 0 → x ∉ F → b'.value (Q x).re = c.value (E x).re) {K : ℝ}
    (hK : 0 < K) {x : ℝ} (hx : |x| < R) :
    ((Q x).re ∈ (b'.word K 0 0).marks ↔ (E x).re ∈ (c.word K 0 0).marks) ∧
      ((Q x).re ∉ (b'.word K 0 0).marks →
        (b'.word K 0 0).heights K (Q x).re = (c.word K 0 0).heights K (E x).re) := by
  rw [word_marks hb, word_marks he]
  have hO : IsOpen {x : ℝ | |x| < R} := isOpen_lt continuous_abs continuous_const
  rcases eq_or_ne x 0 with h0 | h0
  · have e1 : (Q x).re = 0 := by rw [h0, Complex.ofReal_zero, hQ.zero, Complex.zero_re]
    have e2 : (E x).re = 0 := by rw [h0, Complex.ofReal_zero, hE.zero, Complex.zero_re]
    exact ⟨iff_of_true (Or.inl e1) (Or.inl e2), fun h' => absurd (Or.inl e1) h'⟩
  have q0 : (Q x).re ≠ 0 := fun h' => h0 (sym_re_zero hQ hx h')
  have e0 : (E x).re ≠ 0 := fun h' => h0 (sym_re_zero hE hx h')
  have hgood : ∀ᶠ z : ℝ in 𝓝[≠] x, b'.value (Q z).re = c.value (E z).re := by
    filter_upwards [finite_near hF x, nhdsWithin_le_nhds (hO.mem_nhds hx),
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with z hz1 hz2 hz3
    exact h z hz2 hz3 hz1
  have hL : limL b'.value (Q x).re = limL c.value (E x).re := by
    obtain ⟨z, h1, h2, h3⟩ := (((sym_tendsto hQ hx).1.eventually (eventually_limL hb _)).and
      (((sym_tendsto hE hx).1.eventually (eventually_limL he _)).and
        (hgood.filter_mono (nhdsWithin_mono x fun z hz => ne_of_lt hz)))).exists
    rw [← h1.2, ← h2.2, h3]
  have hR : limR b'.value (Q x).re = limR c.value (E x).re := by
    obtain ⟨z, h1, h2, h3⟩ := (((sym_tendsto hQ hx).2.eventually (eventually_limR hb _)).and
      (((sym_tendsto hE hx).2.eventually (eventually_limR he _)).and
        (hgood.filter_mono (nhdsWithin_mono x fun z hz => ne_of_gt hz)))).exists
    rw [← h1.2, ← h2.2, h3]
  simp only [add_zero, hL, hR]
  have hiff : ((Q x).re = 0 ∨ limL c.value (E x).re ≠ limR c.value (E x).re) ↔
      ((E x).re = 0 ∨ limL c.value (E x).re ≠ limR c.value (E x).re) := by simp [q0, e0]
  refine ⟨hiff, fun hn => ?_⟩
  have hn' := fun h' => hn (hiff.2 h')
  rw [word_heights hK hb 0 0 (by rw [word_marks hb]; simpa only [add_zero, hL, hR] using hn),
    word_heights hK he 0 0 (by rw [word_marks he]; simpa only [add_zero] using hn')]
  simp only [add_zero, hR]

/-- **The word and the word seen from `e`** in the coordinate `E` which stays on the side of `0` of the point `-e`. -/
theorem match_target {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) (he : e ≠ 0) (hQ : Sym R Q) (hE : Sym R E)
    (hrel : ∀ x : ℝ, |x| < R → psi e (E x) = Q x) (hs : ∀ x : ℝ, |x| < R → 0 < e * ((E x).re + e)) {x : ℝ} (hx : |x| < R) :
    ((Q x).re ∈ (can K w).marks ↔ (E x).re ∈ (can K (w.retarget K e)).marks) ∧
      ((Q x).re ∉ (can K w).marks → (can K w).heights K (Q x).re = (can K (w.retarget K e)).heights K (E x).re) := by
  obtain ⟨S, hS, hv⟩ := N33_1FinBd.heights_retarget hw hK he
    fun h => N35_3.positive_ordered (N15_3.ordered_swap hw) K (neg_pos.2 h)
  have hinj : InjOn (fun x : ℝ => (E x).re) {x : ℝ | |x| < R} := hE.strictMono.injOn
  refine match_steps (base_valid K w) (base_valid K _) hQ hE (F := {x : ℝ | |x| < R} ∩ (fun x : ℝ => (E x).re) ⁻¹' S) ?_
    (fun x hx _ hxF => ?_) hK hx
  · refine Set.Finite.of_finite_image (hS.subset ?_) (hinj.mono inter_subset_left)
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · have h1 := hs x hx
    have h2 : (E x).re ≠ -e := fun h => by rw [h] at h1; simp at h1
    have h3 := hrel x hx
    rw [hE.real_eq hx, psi_real h2] at h3
    have h4 : (Q x).re = e * (E x).re / (e + (E x).re) := by rw [← h3, Complex.ofReal_re]
    show w.heights K (Q x).re = (w.retarget K e).heights K (E x).re
    rw [hv _ fun h => hxF ⟨hx, h⟩, h4]
    have h5 : N33_1FinBd.turnAt e (E x).re = 0 := by
      unfold N33_1FinBd.turnAt
      rcases lt_or_gt_of_ne he with h | h
      · have h6 : (E x).re + e < 0 := by nlinarith
        rw [ite_eq_left h6, ite_eq_left h]; ring
      · have h6 : ¬(E x).re + e < 0 := by have := pos_of_mul_pos_right h1 h.le; linarith
        rw [ite_eq_right h6, ite_eq_right (not_lt.2 h.le)]; ring
    rw [h5, mul_zero, add_zero]

/-! ### The field -/

theorem arg_zero (he : e ≠ 0) : Tendsto (targetArgument e) (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 0) := by
  have h2 : Tendsto (fun v : ℂ => v + (e : ℂ)) (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝[{z : ℂ | 0 ≤ z.im}] (e : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun v : ℂ => v + (e : ℂ)) (𝓝 0) (𝓝 (0 + (e : ℂ))) := (continuous_id.add continuous_const).tendsto 0
      rw [zero_add] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      have h3 : 0 < v.im := hv
      show 0 ≤ (v + (e : ℂ)).im
      simpa using h3.le
  have h1 : Tendsto Complex.arg (𝓝[{z : ℂ | 0 ≤ z.im}] (e : ℂ)) (𝓝 (if e < 0 then π else 0)) := by
    rcases lt_or_gt_of_ne he with h | h
    · rw [ite_eq_left h, ← Complex.arg_ofReal_of_neg h]
      exact Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (by simpa using h) (Complex.ofReal_im e)
    · rw [ite_eq_right (not_lt.2 h.le), ← Complex.arg_ofReal_of_nonneg h.le]
      exact (Complex.continuousAt_arg (Or.inl (by simpa using h))).tendsto.mono_left nhdsWithin_le_nhds
  have h3 := ((h1.comp h2).sub_const (if e < 0 then π else 0)).const_mul (-2)
  rw [sub_self, mul_zero] at h3
  exact h3

/-- **The field seen from `e`** in the coordinate `E` is the field in the coordinate `psi e ∘ E`. -/
theorem field_target (he : e ≠ 0) (hQ : Sym R Q) (hE : Sym R E) {aQ aE : ℂ → ℝ} (hlQ : Lift (ball 0 R) Q aQ)
    (hlE : Lift (ball 0 R) E aE) (h0Q : aQ 0 = 0) (h0E : aE 0 = 0)
    (hrel : ∀ z ∈ IGBlueprint.H ∩ ball (0 : ℂ) R, psi e (E z) = Q z)
    {V : Window} (hV : points V ⊆ IGBlueprint.H ∩ ball (0 : ℂ) R) (K : ℝ) (h : HField) :
    coordField V Q aQ (chi K) h = coordField V E aE (chi K) (targetField K e h) := by
  set D := IGBlueprint.H ∩ ball (0 : ℂ) R with hD
  have hDo : IsOpen D := isOpen_hball R
  have hHo : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  have hEm : MapsTo E D IGBlueprint.H := fun z hz => hE.up z hz.2 hz.1
  have hEd : DifferentiableOn ℂ E D := hE.diff.mono inter_subset_right
  have hpd : DifferentiableOn ℂ (psi e) IGBlueprint.H := fun z hz =>
    (psi_deriv (N44_2Fin.H_ne' hz)).differentiableAt.differentiableWithinAt
  have hpi : InjOn (psi e) IGBlueprint.H := fun z hz v hv hh => psi_inj he (N44_2Fin.H_ne' hz) (N44_2Fin.H_ne' hv) hh
  have hl := targ_lift he
  have h1 : Lift D (psi e ∘ E) (fun z => targetArgument e (E z) + aE z) :=
    N14_1.lift_comp_on hDo hHo hpd hEd hEm hl (lift_mono hlE inter_subset_right)
  have h3 := lift_congr hDo h1 (g := Q) hrel
  have := neBot_hball hQ.pos
  have hb0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hQ.pos
  have t1 : Tendsto aQ (𝓝[D] 0) (𝓝 0) := by
    have := (hlQ.1.continuousAt (isOpen_ball.mem_nhds hb0)).tendsto
    rw [h0Q] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto aE (𝓝[D] 0) (𝓝 0) := by
    have := (hlE.1.continuousAt (isOpen_ball.mem_nhds hb0)).tendsto
    rw [h0E] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t3 : Tendsto E (𝓝[D] 0) (𝓝[IGBlueprint.H] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (hE.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hb0)).tendsto
      rw [hE.zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using hEm hz
  have t4 : Tendsto (fun z => targetArgument e (E z) + aE z) (𝓝[D] 0) (𝓝 0) := by
    have := ((arg_zero he).comp t3).add t2
    simpa using this
  have harg := N14_1.lift_eq_of_common_limit (preconnected_hball R) h3 (lift_mono hlQ inter_subset_right) t4 t1
  have hVb : points V ⊆ ball 0 R := hV.trans inter_subset_right
  exact (N14_1.coordField_comp_on (U := hWin) (V := hWin) (chi K) hpd hpi (fun z hz => psi_H he hz) hl.1 (hE.diff.mono hVb)
    (hE.inj.mono hVb) (fun z hz => hEm (hV hz)) (hlE.1.mono hVb) (fun z hz => hrel z (hV hz)) (fun z hz => harg (hV hz)) h).symm

end IGBlueprint.Lib.N72_2Fin.Leg
