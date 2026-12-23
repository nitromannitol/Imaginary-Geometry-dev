import IGBlueprint.Lib.N34_5FinPinAr

/-!
# Node 34.5, step `PinStep`: the argument of the normalized map

`Pha`: the argument of the difference quotients of the normalized map `F` of a mark, read by the chart. It is continuous on pairs which
are close (`pha_cont`), an argument (`pha_arg`), and its value at the centre is the integer of the mark (`pha_lim`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N34_5Fin.Pin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_1Fin (norm_cis cis_add cis_neg cis_zero norm_cis_sub_le)
open IGBlueprint.Lib.N27_3Fin (argOf_mul argOf_diff argOf_arg)
open IGBlueprint.Lib.N29_7Fin (argOf_div mem_clH LiftOK H_open)

/-- The closed disk without the two ends. -/
def Kd (v w : ℝ) : Set ℂ := {ω | ‖ω‖ ≤ 1 ∧ ω ≠ cis v ∧ ω ≠ cis w}

/-- The logarithm of the map of the disk. -/
def fm (l : Lens) (v : ℝ) (ζ ω : ℂ) : ℂ := l.liftMap (mob v ζ ω)

def Pha (l : Lens) (v : ℝ) (ζ ω ω' : ℂ) : ℝ := phs l (mob v ζ ω) (mob v ζ ω') + lm v ω ω'

variable {l : Lens} {z u ζ : ℂ} {F : ℂ → ℂ} {w v : ℝ} {g : ℤ}

theorem zero_mem : (0 : ℂ) ∈ Kd v w :=
  ⟨by simp, (Complex.exp_ne_zero _).symm, (Complex.exp_ne_zero _).symm⟩

theorem re_pos {ω : ℂ} (h : ‖ω‖ ≤ 1) (h1 : ω ≠ cis v) : 0 < (1 - cis (-v) * ω).re := by
  have h2 := ne_iff.2 h1
  have h3 : ‖cis (-v) * ω‖ ≤ 1 := by rwa [norm_mul, norm_cis, one_mul]
  generalize cis (-v) * ω = c at *
  rw [Complex.sub_re, Complex.one_re, sub_pos]
  refine lt_of_le_of_ne ((Complex.re_le_norm c).trans h3) fun h4 => h2 ?_
  have h5 : c.re * c.re + c.im * c.im ≤ 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith [norm_nonneg c]
  have h6 : c.im = 0 := by rw [h4] at h5; nlinarith [mul_self_nonneg c.im]
  exact sub_eq_zero.2 (Complex.ext (by simp [h4]) (by simp [h6]))

variable (d : Dsk l z u F w v g ζ)
include d

theorem Dsk.mem {ω : ℂ} (h : ω ∈ Kd v w) : mob v ζ ω ∈ closure H \ {0} :=
  mob_mem_cl d.up d.ends d.gap h.1 h.2.1 h.2.2

theorem fm_cont : ContinuousOn (fm l v ζ) (Kd v w) :=
  d.ok.cont.comp (mob_cont.mono fun _ h => h.2.1) fun _ h => d.mem h

theorem fm_inj {ω ω' : ℂ} (h : ω ∈ Kd v w) (h' : ω' ∈ Kd v w) (he : fm l v ζ ω = fm l v ζ ω') : ω = ω' :=
  mob_inj d.up h.2.1 h'.2.1 (d.ok.inj (d.mem h) (d.mem h') he)

theorem pha_cont {X : Type} [TopologicalSpace X] {S : Set X} {a b : X → ℂ} (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (hma : ∀ x ∈ S, a x ∈ Kd v w) (hmb : ∀ x ∈ S, b x ∈ Kd v w) (hab : ∀ x ∈ S, a x ≠ b x)
    (hs : ∀ x ∈ S, |(fm l v ζ (b x) - fm l v ζ (a x)).im| < π) : ContinuousOn (fun x => Pha l v ζ (a x) (b x)) S := by
  have h1 : ContinuousOn (fun x => mob v ζ (a x)) S := mob_cont.comp ha fun x hx => (hma x hx).2.1
  have h2 : ContinuousOn (fun x => mob v ζ (b x)) S := mob_cont.comp hb fun x hx => (hmb x hx).2.1
  have h3 : ContinuousOn (fun x => l.turn (mob v ζ (a x)) (mob v ζ (b x))) S :=
    d.turn.1.comp (h1.prodMk h2) fun x hx => ⟨d.mem (hma x hx), d.mem (hmb x hx), fun h =>
      hab x hx (mob_inj d.up (hma x hx).2.1 (hmb x hx).2.1 h)⟩
  have h4 := N27_1Q5.expTurn_cont ((fm_cont d).comp ha hma) ((fm_cont d).comp hb hmb) hs
  have h5 : ∀ {c : X → ℂ}, ContinuousOn c S → (∀ x ∈ S, c x ∈ Kd v w) →
      ContinuousOn (fun x => (1 - cis (-v) * c x).arg) S := fun {c} hc hm x hx => by
    have h6 : ContinuousWithinAt (fun x => 1 - cis (-v) * c x) S x := (continuousOn_const.sub (continuousOn_const.mul hc)) x hx
    exact ContinuousAt.comp_continuousWithinAt (f := fun x => 1 - cis (-v) * c x)
      (Complex.continuousAt_arg (Or.inl (re_pos (hm x hx).1 (hm x hx).2.1))) h6
  exact (h3.add h4).add ((continuousOn_const.sub (h5 ha hma)).sub (h5 hb hmb))

theorem pha_arg {ω ω' : ℂ} (h : ω ∈ Kd v w) (h' : ω' ∈ Kd v w) (hne : ω ≠ ω')
    (hs : |(fm l v ζ ω' - fm l v ζ ω).im| < π) :
    ArgOf (Pha l v ζ ω ω') ((Complex.exp (fm l v ζ ω') - Complex.exp (fm l v ζ ω)) / (ω' - ω)) := by
  have hm : mob v ζ ω ≠ mob v ζ ω' := fun h1 => hne (mob_inj d.up h.2.1 h'.2.1 h1)
  have hf : fm l v ζ ω ≠ fm l v ζ ω' := fun h1 => hne (fm_inj d h h' h1)
  have h1 := (d.turn.2 _ (d.mem h) _ (d.mem h') hm).1
  have h2 := N27_1Q5.argOf_expTurn hs
  have h3 := argOf_mob d.up h.2.1 h'.2.1 hne
  have h4 := argOf_mul (argOf_mul h1 h2) h3
  rw [N4_2.dd, ite_eq_right hf] at h4
  have e : (l.liftMap (mob v ζ ω') - l.liftMap (mob v ζ ω)) / (mob v ζ ω' - mob v ζ ω) *
      ((Complex.exp (fm l v ζ ω) - Complex.exp (fm l v ζ ω')) / (fm l v ζ ω - fm l v ζ ω')) *
      ((mob v ζ ω' - mob v ζ ω) / (ω' - ω)) = (Complex.exp (fm l v ζ ω') - Complex.exp (fm l v ζ ω)) / (ω' - ω) := by
    have e1 : mob v ζ ω' - mob v ζ ω ≠ 0 := sub_ne_zero.2 hm.symm
    have e2 : fm l v ζ ω - fm l v ζ ω' ≠ 0 := sub_ne_zero.2 hf
    have e3 : ω' - ω ≠ 0 := sub_ne_zero.2 hne.symm
    change (fm l v ζ ω' - fm l v ζ ω) / _ * _ * _ = _
    field_simp
    ring
  rw [e] at h4
  exact h4

theorem pha_lim : Tendsto (fun x => Pha l v ζ 0 x) (𝓝[≠] 0) (𝓝 (g * fullTurn)) := by
  have hH : H ⊆ closure H \ {0} := fun x hx => ⟨subset_closure hx, by rintro rfl; exact lt_irrefl (0:ℝ) hx⟩
  obtain ⟨Θ, hc, -, hE⟩ := N29_7Fin.turn_diag d.ok.diff (d.ok.inj.mono hH) (N27_3Fin.pairLift_mono d.turn hH)
  have hA : l.argument ζ = Θ (ζ, ζ) := N29_7Fin.turn_lim hc hE d.up
  have hD : D ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have hK : ∀ x ∈ D, x ∈ Kd v w := fun x hx => by
    have h1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    exact ⟨h1.le, by rintro rfl; rw [norm_cis] at h1; exact lt_irrefl _ h1, by rintro rfl; rw [norm_cis] at h1; exact lt_irrefl _ h1⟩
  have hm : ContinuousAt (mob v ζ) 0 := (mob_cont.mono fun x hx => (hK x hx).2.1).continuousAt hD
  have h1 : Tendsto (fun x => l.turn (mob v ζ 0) (mob v ζ x)) (𝓝[≠] 0) (𝓝 (l.argument ζ)) := by
    rw [hA]
    have h2 : Tendsto (fun x => Θ (ζ, mob v ζ x)) (𝓝[≠] 0) (𝓝 (Θ (ζ, ζ))) := by
      have h3 : ContinuousAt Θ (ζ, ζ) := hc.continuousAt ((H_open.prod H_open).mem_nhds ⟨d.up, d.up⟩)
      have h4 : Tendsto (fun x => (ζ, mob v ζ x)) (𝓝 0) (𝓝 (ζ, ζ)) := by
        have := hm.tendsto
        rw [mob_zero] at this
        exact tendsto_const_nhds.prodMk_nhds this
      exact (h3.tendsto.comp h4).mono_left nhdsWithin_le_nhds
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hD] with x hx hxD
    rw [mob_zero]
    refine (hE (ζ, mob v ζ x) ⟨d.up, mob_mem d.up hxD⟩ fun h => hx ?_).symm
    exact (mob_inj d.up (hK 0 (mem_ball_self one_pos)).2.1 (hK x hxD).2.1 (by rw [mob_zero]; exact h)).symm
  have hf : ContinuousAt (fm l v ζ) 0 := ((fm_cont d).mono hK).continuousAt hD
  obtain ⟨O, hO, hOo, h0⟩ : ∃ O ⊆ D ∩ {x | |(fm l v ζ x - fm l v ζ 0).im| < π}, IsOpen O ∧ (0 : ℂ) ∈ O := by
    refine mem_nhds_iff.1 (inter_mem hD ?_)
    have : ContinuousAt (fun x => |(fm l v ζ x - fm l v ζ 0).im|) 0 := by fun_prop
    exact this.eventually_lt continuousAt_const (by simp [Real.pi_pos])
  have h2 : Tendsto (fun x => expTurn (fm l v ζ 0) (fm l v ζ x)) (𝓝[≠] 0) (𝓝 (l.liftMap ζ).im) := by
    have h3 := (N27_1Q5.expTurn_cont (S := O) (a := fun _ => fm l v ζ 0) (b := fm l v ζ) continuousOn_const
      ((fm_cont d).mono fun x hx => hK x (hO hx).1) fun x hx => (hO hx).2).continuousAt (hOo.mem_nhds h0)
    have h4 := h3.tendsto
    rw [N27_1Q5.expTurn_self] at h4
    rw [show (l.liftMap ζ).im = (fm l v ζ 0).im by unfold fm; rw [mob_zero]]
    exact h4.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun x => lm v 0 x) (𝓝[≠] 0) (𝓝 (π / 2 - v)) := by
    have h4 : ContinuousAt (fun x => (1 - cis (-v) * x).arg) 0 :=
      ContinuousAt.comp (Complex.continuousAt_arg (Or.inl (by simp))) (by fun_prop)
    have h5 := (tendsto_const_nhds (x := π / 2 - v - (1 - cis (-v) * 0).arg)).sub h4.tendsto
    simp only [mul_zero, sub_zero, Complex.arg_one] at h5
    refine (h5.mono_left nhdsWithin_le_nhds).congr fun x => ?_
    unfold lm; simp
  have h5 := (h1.add h2).add h3
  rw [show l.argument ζ + (l.liftMap ζ).im + (π / 2 - v) = g * fullTurn by linarith [d.turns]] at h5
  exact h5

end IGBlueprint.Lib.N34_5Fin.Pin
