import IGBlueprint.Lib.PrintedP16CutoffCollar
import IGBlueprint.Lib.N24_3ExteriorLogContinuity

/-!
# Components cut off by the path: logarithms along the good points

`step7` is the piece `Step7`. In the disk the two logarithms are written down from the normalized
exterior logarithms, and the identity holds with the constant `0`. They extend to the good points
by the joint limits of `CutoffCollar`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.PrintedIV.Cutoff

open IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (hull_trace ray_trace ray_spec mapOf_trace)
open QuantumZipper.CA.Koebe (koebeCovConst koebeDistExp)

/-! ## The two logarithms in the disk -/

def P₀ (e : PlaneRay) (F LF : ℂ → ℂ) (t : ℝ) (x : ℂ) : ℂ :=
  e.extLog t (fun x => x * e.jCoord t x / Real.exp t) (F x) + t - LF x

def Q₀ (e : PlaneRay) (F LF LD : ℂ → ℂ) (t : ℝ) (x : ℂ) : ℂ :=
  e.extLog t (fun x => -x ^ 2 * deriv (e.jCoord t) x / Real.exp t) (F x) + t + π * Complex.I -
    2 * LF x + LD x

section Disk

variable {e : PlaneRay} {F LF LD : ℂ → ℂ} {S : ℝ} (h : AtCut e F S) (hB : Branches F LF LD)
include h hB

omit hB in
theorem F_diff : DifferentiableOn ℂ F D := by
  obtain ⟨-, V, -, hF, -⟩ := h
  exact hF.2.1

theorem P₀_diff {t : ℝ} (ht : t < S) : DifferentiableOn ℂ (P₀ e F LF t) D :=
  (((N21_3.extLog_Q_spec (ray_spec h.1 ht.le)).1.comp (F_diff h) (h.mapsTo ht)).add_const _).sub
    hB.1

theorem Q₀_diff {t : ℝ} (ht : t < S) : DifferentiableOn ℂ (Q₀ e F LF LD t) D :=
  ((((((N21_3.extLog_L_spec (ray_spec h.1 ht.le)).1.comp (F_diff h) (h.mapsTo ht)).add_const
    _).add_const _).sub (hB.1.const_mul 2))).add hB.2.1

theorem exp_P₀ {t : ℝ} (ht : t < S) {x : ℂ} (hx : x ∈ D) :
    Complex.exp (P₀ e F LF t x) = psi e F t x := by
  have h1 := (N21_3.extLog_Q_spec (ray_spec h.1 ht.le)).2.2 _ (h.mapsTo ht x hx)
  have h2 : F x ≠ 0 := (hB.2.2 x hx).1 ▸ Complex.exp_ne_zero _
  have h3 : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne'
  rw [P₀, Complex.exp_sub, Complex.exp_add, h1, (hB.2.2 x hx).1, ← Complex.ofReal_exp, psi]
  field_simp

theorem exp_Q₀ {t : ℝ} (ht : t < S) {x : ℂ} (hx : x ∈ D) :
    Complex.exp (Q₀ e F LF LD t x) = deriv (psi e F t) x := by
  have h1 := (N21_3.extLog_L_spec (ray_spec h.1 ht.le)).2.2 _ (h.mapsTo ht x hx)
  have h2 : F x ≠ 0 := (hB.2.2 x hx).1 ▸ Complex.exp_ne_zero _
  have h3 : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne'
  have h4 : deriv (psi e F t) x = deriv (e.jCoord t) (F x) * deriv F x :=
    ((N21_3.hasDerivAt_jCoord (ray_spec h.1 ht.le)
      (h.mapsTo ht x hx)).differentiableAt.hasDerivAt.comp x
        ((F_diff h).differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt).deriv
  rw [Q₀, Complex.exp_add, Complex.exp_sub, Complex.exp_add, Complex.exp_add, h1, two_mul,
    Complex.exp_add, (hB.2.2 x hx).1, (hB.2.2 x hx).2, ← Complex.ofReal_exp, Complex.exp_pi_mul_I, h4]
  field_simp

theorem logs_cont {t₀ : ℝ} :
    ContinuousOn (Function.uncurry (P₀ e F LF)) (Ico t₀ S ×ˢ D) ∧
      ContinuousOn (Function.uncurry (Q₀ e F LF LD)) (Ico t₀ S ×ˢ D) := by
  have hFc := (F_diff h).continuousOn
  -- the logarithms in the coordinate of the exterior chart
  have key : ∀ (G : ℂ → ℂ) (t : ℝ), t < S → ∀ x ∈ D,
      N21_3.extDisc e t G (psi e F t x) = G (F x) := fun G t ht x hx => by
    obtain ⟨⟨-, h1⟩, h2⟩ := h.psi_mem ht hx
    rw [N21_3.extDisc_of_ne G h1]
    rw [N24_3Fin.F, mapOf_trace h.1 ht.le] at h2
    rw [h2]
  have seq : ∀ (q : ℕ → ↥(Ico t₀ S ×ˢ D)) (a : ↥(Ico t₀ S ×ˢ D)), Tendsto q atTop (𝓝 a) →
      Tendsto (fun n => N21_3.extQ e (q n).1.1 (psi e F (q n).1.1 (q n).1.2)) atTop
        (𝓝 (N21_3.extQ e a.1.1 (psi e F a.1.1 a.1.2))) ∧
      Tendsto (fun n => N21_3.extL e (q n).1.1 (psi e F (q n).1.1 (q n).1.2)) atTop
        (𝓝 (N21_3.extL e a.1.1 (psi e F a.1.1 a.1.2))) := by
    intro q a hq
    have hv : Tendsto (fun n => (q n).1) atTop (𝓝 a.1) := (continuous_subtype_val.tendsto a).comp hq
    have ht : Tendsto (fun n => (q n).1.1) atTop (𝓝 a.1.1) := (continuous_fst.tendsto _).comp hv
    have hx : Tendsto (fun n => (q n).1.2) atTop (𝓝 a.1.2) := (continuous_snd.tendsto _).comp hv
    have hF : Tendsto (fun n => F (q n).1.2) atTop (𝓝 (F a.1.2)) :=
      ((hFc.continuousAt (isOpen_ball.mem_nhds a.2.2)).tendsto).comp hx
    have hle : ∀ n, (q n).1.1 ≤ S := fun n => (q n).2.1.2.le
    have ha : a.1.1 ≤ S := a.2.1.2.le
    have hH := N24_3Fin.hconv_trace h.1 ha hle ht
    have hψ : Tendsto (fun n => psi e F (q n).1.1 (q n).1.2) atTop
        (𝓝 (psi e F a.1.1 a.1.2)) := by
      have := (N24_3Fin.J_tendsto (fun n => hull_trace h.1 (hle n)) (hull_trace h.1 ha) hH
        ((ray_trace h.1 ha).2.1 ▸ h.mapsTo a.2.1.2 _ a.2.2) hF).2
      refine (this.congr fun n => ?_).trans_eq ?_
      · rw [psi, (ray_trace h.1 (hle n)).2.2]
      · rw [psi, (ray_trace h.1 ha).2.2]
    exact N24_3.exterior_logs_moving_limit (e := fun _ => e) ht (fun n => ray_spec h.1 (hle n))
      (ray_spec h.1 ha) (hull_trace h.1 ha).comp hH
      (mem_D.2 (h.psi_mem a.2.1.2 a.2.2).1.1) hψ
  have hfst : ContinuousOn (fun p : ℝ × ℂ => (p.1 : ℂ)) (Ico t₀ S ×ˢ D) :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousOn
  have hsnd : MapsTo Prod.snd (Ico t₀ S ×ˢ D) D := fun p hp => hp.2
  have hLF := hB.1.continuousOn.comp continuousOn_snd hsnd
  have hLD := hB.2.1.continuousOn.comp continuousOn_snd hsnd
  have cQ : ContinuousOn (fun p : ℝ × ℂ => e.extLog p.1
      (fun x => x * e.jCoord p.1 x / Real.exp p.1) (F p.2)) (Ico t₀ S ×ˢ D) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro q a hq
    refine ((seq q a hq).1.congr fun n => ?_).trans_eq ?_
    · exact key _ _ (q n).2.1.2 _ (q n).2.2
    · exact congrArg 𝓝 (key _ _ a.2.1.2 _ a.2.2)
  have cL : ContinuousOn (fun p : ℝ × ℂ => e.extLog p.1
      (fun x => -x ^ 2 * deriv (e.jCoord p.1) x / Real.exp p.1) (F p.2)) (Ico t₀ S ×ˢ D) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro q a hq
    refine ((seq q a hq).2.congr fun n => ?_).trans_eq ?_
    · exact key _ _ (q n).2.1.2 _ (q n).2.2
    · exact congrArg 𝓝 (key _ _ a.2.1.2 _ a.2.2)
  exact ⟨(cQ.add hfst).sub hLF,
    (((cL.add hfst).add continuousOn_const).sub (continuousOn_const.mul hLF)).add hLD⟩

end Disk

theorem step7 : Step7 := by
  intro p e F LF LD S t₀ _ h hB ht₀
  obtain ⟨hPc, hQc⟩ := logs_cont h hB (t₀ := t₀)
  set A : Set (ℝ × ℂ) := Ico t₀ S ×ˢ D with hA
  have hgc : good e F S t₀ ⊆ circle := fun Z hZ => hZ.1
  have hcl : Ico t₀ S ×ˢ (D ∪ good e F S t₀) ⊆ closure A := by
    rw [hA, closure_prod_eq]
    exact prod_mono subset_closure
      (union_subset subset_closure (hgc.trans circle_subset_closure))
  -- the joint limits at the good points
  have lim : ∀ q ∈ Ico t₀ S ×ˢ (D ∪ good e F S t₀),
      (∃ L, Tendsto (Function.uncurry (P₀ e F LF)) (𝓝[A] q) (𝓝 L)) ∧
        ∃ L, Tendsto (Function.uncurry (Q₀ e F LF LD)) (𝓝[A] q) (𝓝 L) := by
    rintro ⟨t, Z⟩ ⟨ht, hZ | hZ⟩
    · exact ⟨⟨_, hPc (t, Z) ⟨ht, hZ⟩⟩, ⟨_, hQc (t, Z) ⟨ht, hZ⟩⟩⟩
    obtain ⟨δ, hδ, hΨ⟩ := h.collar ht₀ hZ
    have hUo : IsOpen (D ∩ ball Z (δ / 2)) := isOpen_ball.inter isOpen_ball
    have hUc : Convex ℝ (D ∩ ball Z (δ / 2)) := (convex_ball _ _).inter (convex_ball _ _)
    have hZc := circle_subset_closure (hgc hZ)
    constructor
    · refine joint_limit (C := 2 / (koebeCovConst * δ)) hPc hZc ht (half_pos hδ) fun s hs => ?_
      obtain ⟨Ψ, hd, hi, he, h0⟩ := hΨ s hs
      exact lip_of_exp hUo hUc ((P₀_diff h hB hs.2).mono inter_subset_left)
        (fun x hx => exp_P₀ h hB hs.2 hx.1) fun x hx => (koebe_bounds hδ hd hi he h0 x hx).1
    · refine joint_limit (C := 2 * koebeDistExp / δ) hQc hZc ht (half_pos hδ) fun s hs => ?_
      obtain ⟨Ψ, hd, hi, he, h0⟩ := hΨ s hs
      exact lip_of_exp hUo hUc ((Q₀_diff h hB hs.2).mono inter_subset_left)
        (fun x hx => exp_Q₀ h hB hs.2 hx.1) fun x hx => (koebe_bounds hδ hd hi he h0 x hx).2
  refine ⟨fun t x => extendFrom A (Function.uncurry (P₀ e F LF)) (t, x),
    fun t x => extendFrom A (Function.uncurry (Q₀ e F LF LD)) (t, x), 0, ⟨0, 0, by simp⟩,
    continuousOn_extendFrom hcl fun q hq => (lim q hq).1,
    continuousOn_extendFrom hcl fun q hq => (lim q hq).2, fun t ht x hx => ?_⟩
  have hP : extendFrom A (Function.uncurry (P₀ e F LF)) (t, x) = P₀ e F LF t x :=
    extendFrom_extends hPc (t, x) ⟨ht, hx⟩
  have hQ : extendFrom A (Function.uncurry (Q₀ e F LF LD)) (t, x) = Q₀ e F LF LD t x :=
    extendFrom_extends hQc (t, x) ⟨ht, hx⟩
  simp only [hP, hQ]
  refine ⟨exp_P₀ h hB ht.2 hx, exp_Q₀ h hB ht.2 hx, ?_⟩
  simp only [Ht, corrected, PlaneRay.extMean, PlaneRay.chartTerm, psi, P₀, Q₀, Seed.a,
    Complex.add_im, Complex.sub_im, Complex.add_re, Complex.sub_re, Complex.ofReal_im,
    Complex.ofReal_re, Complex.mul_im, Complex.I_im, Complex.I_re, Complex.re_ofNat,
    Complex.im_ofNat]
  ring

end IGBlueprint.PrintedIV.Cutoff
