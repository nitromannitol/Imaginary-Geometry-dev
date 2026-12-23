import IGBlueprint.Lib.N79_1FedPdcImg
import IGBlueprint.Lib.N79_1Cut

/-!
# `DoorChart` of node 79.1

`M` is the logarithm of `Q` on the branch of `refArg`. The lifted inverse map after the time `s` is a bijection of the half-plane onto the points over the domain,
so `f = L⁻¹ ∘ M` is univalent in the open door, on the right branch. By `escape` its imaginary part tends to 0 at the flat side, and reflection gives the chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPdc

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedPtd
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1FedRwc (points_half half_eq half_convex half_nonempty mem_ball_neg)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverInv_bijOn)

/-- **Reflection.** A univalent map of the half disc into the half-plane, with imaginary part tending to 0 at the flat side. -/
theorem exists_good {g : ℂ → ℂ} {x₀ δ : ℝ} (hδ : 0 < δ) (hd : DifferentiableOn ℂ g (ball (x₀ : ℂ) δ ∩ QuantumZipper.H))
    (hu : ∀ z ∈ ball (x₀ : ℂ) δ ∩ QuantumZipper.H, 0 < (g z).im) (hi : InjOn g (ball (x₀ : ℂ) δ ∩ QuantumZipper.H))
    (h0 : ∀ t ∈ Ioo (x₀ - δ) (x₀ + δ), Tendsto (fun z => (g z).im) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0)) :
    ∃ f : ℂ → ℂ, Cha.Good f x₀ δ ∧ EqOn f g (ball (x₀ : ℂ) δ ∩ QuantumZipper.H) := by
  obtain ⟨G, g1, g2, g3, -, g5⟩ := N27_4.exists_schwarz_inj_extension_of_im_zero hδ hd hu hi h0
  obtain ⟨f, f1, f2⟩ := Cha.exists_ext hδ (g1.mono inter_subset_right) (g5.mono inter_subset_right) (g1.continuousOn.mono inter_subset_right) g3
    fun z hz => by rw [g2 ⟨hz.2, hz.1⟩]; exact hu z ⟨hz.2, hz.1⟩
  exact ⟨f, f1, fun z hz => (f2 z hz.1 (le_of_lt hz.2)).trans (g2 hz)⟩

variable {I : AnnularCut} {x : ℝ} {r : Radial} {A : Curve} {τ s : ℝ≥0} {Pt : ℝ≥0 → ℂ} {d : Door} {k : ℤ} {o ρ : ℝ}

/-- The logarithm of `Q`, divided by `i`. -/
def M (I : AnnularCut) (d : Door) (ζ : ℂ) : ℂ := (refArg I (wp d ζ) : ℂ) + (-Real.log ‖Q I d ζ‖ : ℝ) * Complex.I

theorem M_re (ζ : ℂ) : (M I d ζ).re = refArg I (wp d ζ) := by simp [M]

theorem M_exp {ζ : ℂ} (h : ArgOf (refArg I (wp d ζ)) (Q I d ζ)) : Complex.exp (Complex.I * M I d ζ) = Q I d ζ := by
  have h1 : 0 < ‖Q I d ζ‖ := norm_pos_iff.2 h.1
  have e : Complex.I * M I d ζ = (Real.log ‖Q I d ζ‖ : ℂ) + (refArg I (wp d ζ) : ℂ) * Complex.I := by
    unfold M; push_cast
    linear_combination (-(Real.log ‖Q I d ζ‖ : ℂ)) * Complex.I_mul_I
  rw [e, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log h1]
  exact h.2.symm

theorem M_cont (S : Sml I x r s k o ρ d) (hI : I.marked) (ht : TipRead I) : ContinuousOn (M I d) (op d) := by
  obtain ⟨-, -, -, -, -, -, -, h8, h9⟩ := ref_read I hI ht
  have h1 : ContinuousOn (fun ζ => refArg I (wp d ζ)) (op d) := h8.comp (wp_cont S) fun _ h => wp_strip S h
  have h2 : ContinuousOn (fun ζ => Real.log ‖Q I d ζ‖) (op d) :=
    (Q_diff S hI ht).continuousOn.norm.log fun ζ h => norm_ne_zero_iff.2 (h9 _ (wp_strip S h)).1
  exact (Complex.continuous_ofReal.comp_continuousOn h1).add ((Complex.continuous_ofReal.comp_continuousOn h2.neg).mul continuousOn_const)

theorem chart (S : Sml I x r s k o ρ d) (hI : I.marked) (ht : TipRead I) (hA : N23_1Fin.AllGen r.W)
    (hq : ∀ ζ ∈ op d, Q I d ζ ∈ radialDomain r.W s) : ∃ f a, After I r s d f a := by
  have hW := hA.cont
  have hg := hA.gen0 s
  obtain ⟨l1, l2, l3, l4, l5, l6, -⟩ := radialCoverInv_spec hW hg
  have hb := radialCoverInv_bijOn hW hg
  set L := radialCoverInv r.W s with hL
  have hop : IsOpen (op d) := by rw [op, half_eq]; exact isOpen_ball.inter QuantumZipper.isOpen_H
  have h9 : ∀ ζ ∈ op d, ArgOf (refArg I (wp d ζ)) (Q I d ζ) := fun ζ h => (ref_read I hI ht).2.2.2.2.2.2.2.2 _ (wp_strip S h)
  have hMe : ∀ ζ ∈ op d, Complex.exp (Complex.I * M I d ζ) = Q I d ζ := fun ζ h => M_exp (h9 ζ h)
  have hMi : ∀ ζ ∈ op d, M I d ζ ∈ L '' H := fun ζ h => hb.surjOn (by show Complex.exp (Complex.I * M I d ζ) ∈ radialDomain r.W s; rw [hMe ζ h]; exact hq ζ h)
  have hMd : DifferentiableOn ℂ (M I d) (op d) := by
    have h1 : DifferentiableOn ℂ (fun ζ => Complex.I * M I d ζ) (op d) := fun ζ h =>
      (differentiableAt_of_exp_eq hop (Q_diff S hI ht) (continuousOn_const.mul (M_cont S hI ht)) hMe h).differentiableWithinAt
    refine (h1.const_mul (-Complex.I)).congr fun ζ _ => ?_
    linear_combination (M I d ζ) * Complex.I_mul_I
  -- the univalent map
  set g : ℂ → ℂ := fun ζ => Function.invFunOn L H (M I d ζ) with hgd
  have gH : ∀ ζ ∈ op d, 0 < (g ζ).im := fun ζ h => Function.invFunOn_mem (hMi ζ h)
  have gL : ∀ ζ ∈ op d, L (g ζ) = M I d ζ := fun ζ h => Function.invFunOn_eq (hMi ζ h)
  have gQ : ∀ ζ ∈ op d, radialInv r.W s (Complex.exp (Complex.I * g ζ)) = Q I d ζ := fun ζ h => by
    rw [← l6 _ (gH ζ h).le, gL ζ h, hMe ζ h]
  have gd : DifferentiableOn ℂ g (op d) := (N79_1Cut.isOpen_image_and_inverse N27_1Fin.isOpen_H l2 l5).2.comp hMd fun ζ h => hMi ζ h
  have gone : InjOn (fun ζ => Complex.exp (Complex.I * g ζ)) (op d) := fun ζ h ζ' h' e => by
    refine Q_inj S hI ht h h' ?_
    rw [← gQ ζ h, ← gQ ζ' h']; exact congrArg _ e
  have gi : InjOn g (op d) := fun ζ h ζ' h' e => gone h h' (by simp only [e])
  -- the flat side
  have g0 : ∀ t : ℝ, |t + d.c| < 2 * (d.ε : ℝ) → Tendsto (fun z => (g z).im) (𝓝[op d] (t : ℂ)) (𝓝 0) := fun t hr => by
    rw [Metric.tendsto_nhds]
    intro e he
    have hsub : closedBall (0 : ℂ) (Real.exp (-e)) ⊆ D := closedBall_subset_ball (Real.exp_lt_one_iff.2 (by linarith))
    have hC : IsCompact (radialInv r.W s '' closedBall (0 : ℂ) (Real.exp (-e))) :=
      (isCompact_closedBall _ _).image_of_continuousOn (hg.1.mono (hsub.trans subset_closure))
    have hCU : radialInv r.W s '' closedBall (0 : ℂ) (Real.exp (-e)) ⊆ radialDomain r.W s := by
      rintro _ ⟨z, hz, rfl⟩; exact hg.2.2.1.mapsTo (hsub hz)
    filter_upwards [escape S hI ht hA hC hCU hr, self_mem_nhdsWithin] with ζ h1 h2
    have h3 := gH ζ h2
    rw [Real.dist_eq, sub_zero, abs_of_pos h3]
    by_contra h4
    refine h1 ⟨_, ?_, gQ ζ h2⟩
    rw [mem_closedBall_zero_iff, Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have : (Complex.I * g ζ).re = -(g ζ).im := by simp
    rw [this]; linarith
  have hε : (0:ℝ) < 2 * (d.ε : ℝ) := by have : (0:ℝ) < d.ε := by exact_mod_cast S.on.pos
                                        linarith
  have eop : op d = ball ((-(d.c : ℝ) : ℝ) : ℂ) (2 * (d.ε : ℝ)) ∩ QuantumZipper.H := half_eq _ _
  obtain ⟨f, f1, f2⟩ := exists_good (g := g) (x₀ := -(d.c : ℝ)) hε (eop ▸ gd) (eop ▸ gH) (eop ▸ gi) fun t h => by
    have hr : |t + d.c| < 2 * (d.ε : ℝ) := by rw [abs_lt]; constructor <;> linarith [h.1, h.2]
    refine (g0 t hr).mono_left (nhdsWithin_le_iff.2 ?_)
    rw [eop]
    refine inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_neg.2 ?_))) self_mem_nhdsWithin
    rw [← Complex.ofReal_add, Complex.norm_real]; exact hr
  rw [← eop] at f2
  obtain ⟨a, a1, a2, a3⟩ := Cha.exists_turn f1
  refine ⟨f, a, ⟨f1, fun ζ h ζ' h' e => gone h h' ?_, a1, a2, a3⟩, fun ζ h => ⟨wp_strip S h, ?_, ?_⟩⟩
  · simp only at e ⊢
    rwa [f2 h, f2 h'] at e
  · rw [f2 h]; exact (gQ ζ h).symm
  · rw [f2 h]
    show _ = (L (g ζ)).re
    rw [gL ζ h, M_re]; rfl

/-- **The chart after the past.** -/
theorem doorChart : DoorChart := by
  intro p I _ hI _ ht x _ r hr A τ Pt hP s hs c ε h1 _ k o ρ h2 d hd hF ⟨ζ₀, h0, z, hz, e⟩
  have hA := hr.run.gen
  have S := sml h1 h2 hd
  rw [N36_2Fin.Rad.points_dWin] at hz
  have hq : Q I d ζ₀ ∈ radialDomain r.W s := by
    have := (hA.gen0 s).2.2.1.mapsTo hz
    show stubMap I (-Complex.I * d.Θ ζ₀) ∈ _
    rw [← e]; exact this
  exact chart S hI ht hA fun ζ h => in_dom S hI ht hA hP hs hF h0 hq h

end IGBlueprint.Lib.N79_1FedPdc
