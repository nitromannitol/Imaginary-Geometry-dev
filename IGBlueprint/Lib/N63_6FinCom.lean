import IGBlueprint.Lib.N63_6FinCmp

/-!
# Node 63.6: a common curve of two samples

`side`: for almost every small real shift and random chart, the composition with a real symmetric chart is in the full set of `Rdg`.
`common`: if the fields of two samples agree in two charts, then for every compact connected set around the seed one curve with an
end beyond this set goes to beginnings of both paths.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (codeO Conf imW Pair ratW ratW_basis RatIx)
open IGBlueprint.Lib.N62_4ChartLaw IGBlueprint.Lib.N62_4

variable {k R : ℝ} {L l : ℂ → ℂ} {z : ℂ} {A : HField} {Q : Curve}

/-- The logarithm of the derivative after a real shift. -/
abbrev lsh (l : ℂ → ℂ) (t : ℝ) (v : ℂ) : ℂ := l ((t : ℂ) + v)

theorem cap_pts (r : ℝ) : points (hCap r) = halfDisk r := (QuantumZipper.isOpen_H.inter isOpen_ball).interior_eq

/-- The composed sample. -/
def cmpS (L l : ℂ → ℂ) (o : Smp) : Smp := ((L o.1).re, composeCode (lsh l o.1) o.2)

theorem sh_ball {t : ℝ} (ht : |t| < R - 1) {v : ℂ} (hv : v ∈ ball (0:ℂ) 1) : (t : ℂ) + v ∈ ball (0:ℂ) R := by
  rw [mem_ball_zero_iff] at hv ⊢
  have h := norm_add_le (t : ℂ) v
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  linarith

theorem lsh_hol (C : Cht R L l) {t : ℝ} (ht : |t| < R - 1) : DifferentiableOn ℂ (lsh l t) (ball 0 1) :=
  C.lhol.comp (differentiableOn_id.const_add _) fun _ hv => sh_ball ht hv

/-- **Almost every shift and chart go to the full set.** -/
theorem side (C : Cht R L l) (hr : Rdg k z A Q) : ∀ᵐ t : ℝ, |t| < R - 1 → ∀ᵐ X ∂gauss, Good X →
    (cmpS L l (t,X)).2 ∈ ChartCodeGood → Rdo k 0 z (cmpS L l (t,X)) A Q := by
  have h1 : volume {s : ℝ | ¬ ∀ᵐ X ∂gauss, X ∈ ChartCodeGood → Rdo k 0 z (s,X) A Q} = 0 := hr
  filter_upwards [C.shift_null h1] with t h2 ht
  have h3 : ∀ᵐ X ∂gauss, X ∈ ChartCodeGood → Rdo k 0 z ((L t).re,X) A Q :=
    not_not.1 (h2 (by linarith))
  have h4 := ae_of_ae_map (measurable_composeCode _).aemeasurable ((compose_ac (lsh_hol C ht)).ae_le h3)
  exact ae_imp_of_ae_restrict h4

/-- The composed chart. -/
theorem cmp_eq (C : Cht R L l) {o : Smp} (ht : |o.1| < R - 1) (hX : Good o.2) (hU : Univ o.2) {ρ : ℝ} (hρ : ρ < 1)
    (hK : primCode o.2 '' closedBall (0:ℂ) 1 ⊆ closedBall 0 ρ) :
    (cmpS L l o).2 ∈ ChartCodeGood ∧ (∀ v ∈ ball (0:ℂ) 1, cf (cmpS L l o) v = L (cf o v)) ∧
      ∀ v ∈ ball (0:ℂ) 1, logCode (cmpS L l o).2 v = logCode o.2 v + l (cf o v) := by
  have ht' : |o.1| < R := by linarith
  have hs : MapsTo (fun v : ℂ => (o.1 : ℂ) + v) (ball 0 1) (ball 0 R) := fun v hv => sh_ball ht hv
  obtain ⟨h1, h2, h3⟩ := chart_compose_univ (L := fun v => L ((o.1 : ℂ) + v) - L o.1) (ℓ := lsh l o.1)
    ((C.hol.comp (differentiableOn_id.const_add _) hs).sub_const _)
    (fun x hx y hy h => add_left_cancel (C.inj (hs hx) (hs hy) (sub_left_injective h))) (by simp) (lsh_hol C ht)
    (fun v hv => by
      have h1 := (C.hasDeriv (hs hv)).comp_const_add (o.1 : ℂ) v
      rw [(h1.sub_const _).deriv])
    (symmetric_real_jets fun v hv => by
      show l _ = conj (l _)
      rw [← C.lcj _ (hs hv), map_add, Complex.conj_ofReal]) hX hU hρ hK
  refine ⟨h1, fun v hv => ?_, fun v hv => h2 hv⟩
  have h4 : primCode (cmpS L l o).2 v = L ((o.1 : ℂ) + primCode o.2 v) - L o.1 := h3 hv
  show (((L o.1).re : ℝ) : ℂ) + primCode (cmpS L l o).2 v = L ((o.1 : ℂ) + primCode o.2 v)
  rw [h4, ← C.real ht']
  exact add_sub_cancel _ _

/-- A chart keeps the side of the real line. -/
theorem cf_side {o : Smp} (ho : o.2 ∈ ChartCodeGood) {v : ℂ} (hv : v ∈ ball (0:ℂ) 1) (h : 0 < (cf o v).im) : 0 < v.im := by
  by_contra hn
  have h1 : (cf o v).im = (primCode o.2 v).im := by simp [cf]
  have h2 := (chart_code_geometry ho).2.2.2.2.2.1 v hv
  rcases (not_lt.1 hn).lt_or_eq with h3 | h3
  · have h4 := chart_code_upper ho (x := conj v) ⟨by show 0 < (conj v).im; rw [Complex.conj_im]; linarith, by
      rw [mem_ball_zero_iff, Complex.norm_conj]; exact mem_ball_zero_iff.1 hv⟩
    rw [h2] at h4
    have h5 : 0 < (conj (primCode o.2 v)).im := h4
    rw [Complex.conj_im] at h5
    linarith
  · rw [Complex.conj_eq_iff_im.2 h3] at h2
    have := Complex.conj_eq_iff_im.1 h2.symm
    linarith

/-- The field in the composed chart is the field of the first chart, read in the random chart. -/
theorem fq_cmp (C : Cht R L l) {o : Smp} (ho : o.2 ∈ ChartCodeGood)
    (h2 : ∀ v ∈ ball (0:ℂ) 1, cf (cmpS L l o) v = L (cf o v))
    (h3 : ∀ v ∈ ball (0:ℂ) 1, logCode (cmpS L l o).2 v = logCode o.2 v + l (cf o v))
    (hb : ∀ v ∈ ball (0:ℂ) 1, cf o v ∈ ball (0:ℂ) R) {u : ℂ} (hu : 0 < u.im) {O : Window} (hO : points O ⊆ points (dw u)) :
    fq k (cmpS L l o) u O A = pullAdd O (cq o u) (fun v => -chi k * ca o u v) (coordField (hCap R) L (fun v => (l v).im) (chi k) A) := by
  have hs : points (hCap R) ⊆ ball 0 R := fun v hv => by rw [cap_pts] at hv; exact hv.2
  unfold coordField
  have h4 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hCap R) (W := O) (f := L) (g := cq o u)
    (a := fun v => -chi k * (l v).im) (b := fun v => -chi k * ca o u v) (C.hol.mono hs) (C.inj.mono hs)
    (fun v hv => by rw [cap_pts] at hv; exact C.up v hv.2 hv.1)
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (C.lhol.continuousOn.mono hs)))
    ((cq_hol ho).mono hO) ((cq_inj ho hu).mono hO)
    (fun v hv => by rw [cap_pts]; exact ⟨cq_up ho hu (hO hv), hb _ (af_ball (hO hv))⟩)
    (continuousOn_const.mul ((ca_cont ho).mono hO)) A
  refine Eq.trans ?_ h4.symm
  refine N14_1.pullAdd_congrOn (fun v hv => h2 _ (af_ball (hO hv))) (fun v hv => ?_) A
  show -chi k * (logCode _ _).im = -chi k * (l (cf o (af u v))).im + -chi k * (logCode _ _).im
  rw [h3 _ (af_ball (hO hv)), Complex.add_im]; ring

end IGBlueprint.Lib.N63_6Fin
