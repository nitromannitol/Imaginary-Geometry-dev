import MoT.S03F2A
import MoT.S03S2C

/-!
# 3.S2a, part A: the even part of a zero boundary field on two disjoint conjugate domains

`even_zb`: let `V = B ∪ B̄` with `B`, `B̄` disjoint, and `Z` a zero boundary field on `V`. Then `(Z + Z ∘ conj)/√2`, read on `B`, is a
zero boundary field on `B`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper QuantumZipper.K3 LQGMetric
open scoped NNReal ENNReal Real Classical

namespace MoT.S03S2A
open MoT.Anc MoT.S03S2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : Window}

/-- The conjugate window. -/
def starWin (B : Window) : Window := ⟨star ⁻¹' (B : Set ℂ), B.isOpen.preimage continuous_star⟩

/-- `B ∪ B̄`. -/
def dbl (B : Window) : Window := ⟨(B : Set ℂ) ∪ starWin B, B.isOpen.union (starWin B).isOpen⟩

theorem le_dbl (B : Window) : B ≤ dbl B := fun _ h => Or.inl h

theorem dbl_star (B : Window) : MapsTo star (points (dbl B)) (points (dbl B)) := fun z hz => by
  rcases hz with h | h
  · exact Or.inr (show star (star z) ∈ (B : Set ℂ) by rwa [star_star])
  · exact Or.inl h

theorem mem_dbl_star (B : Window) (z : ℂ) : z ∈ (dbl B : Set ℂ) ↔ star z ∈ (dbl B : Set ℂ) :=
  ⟨fun h => dbl_star B h, fun h => by rw [← star_star z]; exact dbl_star B h⟩

theorem even_zb (hb : Bornology.IsBounded (points (dbl B))) (hd : Disjoint (B : Set ℂ) (starWin B)) [IsProbabilityMeasure P]
    {Z : Ω → Fld (dbl B)} (hZ : IsZeroBoundaryGFF (dbl B) Z P) :
    IsZeroBoundaryGFF B (fun ω => S03F1.evenFld B (Z ω)) P := by
  have hle := le_dbl B
  have hs := dbl_star B
  have hm : Measurable fun ω => S03F1.evenFld B (Z ω) := (S03F1.measurable_evenFld hs hle).comp hZ.measurable
  have he : ∀ φ : Test B, (fun ω => S03F1.evenFld B (Z ω) φ) = fun ω => Z ω (S03F1.evenTest (dbl B) φ) :=
    fun φ => funext fun ω => S03F1.evenFld_eval hs hle (Z ω) φ
  refine ⟨hm, fun φ => (S03F1.measurable_eval φ).comp hm, ?_, fun φ => ?_, fun φ ψ => ?_⟩
  · have h1 := hZ.process.gaussian.comp_right (S03F1.evenTest (dbl B) : Test B → Test (dbl B))
    have h2 : (fun (φ : Test B) ω => S03F1.evenFld B (Z ω) φ) =
      (fun (φ : Test (dbl B)) ω => Z ω φ) ∘ S03F1.evenTest (dbl B) := funext he
    rw [h2]; exact h1
  · rw [he]; exact hZ.process.centered _
  rw [he, he]
  let a : Test B → Test (dbl B) := fun φ => asTest (dbl B) φ
  let b : Test B → Test (dbl B) := fun φ => asTest (dbl B) fun z => φ (star z)
  have ea : ∀ φ, ⇑(a φ) = φ := fun φ => funext (S03F1.asTest_apply hle φ)
  have eb : ∀ φ, ⇑(b φ) = fun z => φ (star z) := fun φ => funext (S03F1.exists_flip hs hle φ)
  have h0 : ∀ φ : Test B, ∀ x ∉ (B : Set ℂ), φ x = 0 := fun φ x hx => φ.zero_on_compl hx
  have a2 : ∀ φ, ∀ x ∈ (starWin B : Set ℂ), a φ x = 0 := fun φ x hx => by
    rw [ea]; exact h0 φ x fun h => Set.disjoint_left.1 hd h hx
  have b1 : ∀ φ, ∀ x ∈ (B : Set ℂ), b φ x = 0 := fun φ x hx => by
    rw [eb]
    exact h0 φ _ fun h => Set.disjoint_left.1 hd hx h
  have adm := LQGMetric.zbAdmissible_of_isBounded hb
  have c1 : ∀ φ ψ, zeroGFFTestCov (dbl B) (a φ) (a ψ) = zeroGFFTestCov B φ ψ := fun φ ψ => by
    rw [LQGMetric.GM.zeroGFFTestCov_union_eq_left (U := (dbl B : Set ℂ)) rfl B.isOpen (starWin B).isOpen hd (a2 φ) (a2 ψ), ea, ea]
  have c2 : ∀ φ ψ, zeroGFFTestCov (dbl B) (a φ) (b ψ) = 0 := fun φ ψ =>
    LQGMetric.GM.zeroGFFTestCov_eq_zero_of_split (U := (dbl B : Set ℂ)) rfl B.isOpen (starWin B).isOpen hd (a2 φ) (b1 ψ)
      (adm (a φ)).1.2.2 (adm (a φ)).2.2.2 (adm (b ψ)).1.2.2 (adm (b ψ)).2.2.2
  have c3 : ∀ φ ψ, zeroGFFTestCov (dbl B) (b φ) (b ψ) = zeroGFFTestCov B φ ψ := fun φ ψ => by
    have h := S03F2.zcov_conj (dbl B) (LQGMetric.GM.testIncl B ⊤ φ) (LQGMetric.GM.testIncl B ⊤ ψ) (mem_dbl_star B)
    have e1 : ∀ φ : Test B, ⇑(LQGMetric.GM.testIncl B ⊤ φ) = φ := fun φ => LQGMetric.GM.coe_testIncl le_top φ
    have i1 : ∀ φ : Test B, (dbl B : Set ℂ).indicator (LQGMetric.GM.testIncl B ⊤ φ) = a φ := fun φ => by
      rw [e1, ea]
      exact indicator_eq_self.2 fun x hx => hle (by by_contra h; exact hx (h0 φ x h))
    have i2 : ∀ φ : Test B, (dbl B : Set ℂ).indicator (S03F2.cj (LQGMetric.GM.testIncl B ⊤ φ)) = b φ := fun φ => by
      have : ⇑(S03F2.cj (LQGMetric.GM.testIncl B ⊤ φ)) = fun z => φ (star z) := funext fun z => by rw [S03F2.cj_apply, e1]
      rw [this, eb]
      exact indicator_eq_self.2 fun x hx => Or.inr (by by_contra h; exact hx (h0 φ _ h))
    rw [S03F2.gq, S03F2.gq, i1, i1, i2, i2] at h
    exact h.trans (c1 φ ψ)
  have L : ∀ χ : Test (dbl B), MemLp (fun ω => Z ω χ) 2 P := fun χ => (hZ.process.gaussian.hasGaussianLaw_eval χ).memLp_two
  have cc : ∀ φ ψ, cov[fun ω => Z ω φ, fun ω => Z ω ψ; P] = zeroGFFTestCov (dbl B) φ ψ := hZ.process.covariance_eq
  have e : ∀ φ, (fun ω => Z ω (S03F1.evenTest (dbl B) φ)) =
      fun ω => (√2)⁻¹ * ((fun ω => Z ω (a φ)) + fun ω => Z ω (b φ)) ω := fun φ => funext fun ω => by
    unfold S03F1.evenTest
    rw [map_smul, map_add]; rfl
  refine (congrArg₂ (fun A B => cov[A, B; P]) (e φ) (e ψ)).trans ?_
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_add_left (L _) (L _) ((L _).add (L _)), covariance_add_right (L _) (L _) (L _),
    covariance_add_right (L _) (L _) (L _), cc, cc, cc, cc, c1, c2, c3]
  have c4 : zeroGFFTestCov (dbl B) (b φ) (a ψ) = 0 := by
    rw [← cc, covariance_comm, cc, c2]
  rw [c4]
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [← mul_assoc, h2]
  ring

/-- Restriction to a smaller window commutes with the even part. -/
theorem even_rest {U V W : Window} (hU : MapsTo star (points U) (points U)) (hV : MapsTo star (points V) (points V)) (hVU : V ≤ U)
    (hWV : W ≤ V) (h : Fld U) : S03F1.evenFld W (restrictField V h) = S03F1.evenFld W h := by
  refine fext fun φ => ?_
  rw [S03F1.evenFld_eval hV hWV, S03F1.restrict_eval hVU, S03F1.evenFld_eval hU (hWV.trans hVU)]
  congr 1
  ext z
  rw [S03F1.asTest_apply hVU, evenTest_app hV hWV, evenTest_app hU (hWV.trans hVU)]

theorem rest_even {U V W : Window} (hU : MapsTo star (points U) (points U)) (hVU : V ≤ U)
    (hWV : W ≤ V) (h : Fld U) : restrictField W (S03F1.evenFld V h) = S03F1.evenFld W h := by
  refine fext fun φ => ?_
  rw [S03F1.restrict_eval hWV, S03F1.evenFld_eval hU hVU, S03F1.evenFld_eval hU (hWV.trans hVU)]
  congr 1
  ext z
  rw [evenTest_app hU hVU, evenTest_app hU (hWV.trans hVU), S03F1.asTest_apply hWV, S03F1.asTest_apply hWV]

/-! ## The three clauses -/

theorem dom_ball {z z' : ℂ} {r r' : ℝ} {μ : Measure (Fld (ballW z r))} (H : DomGFF (ballW z r) μ)
    (h : Metric.ball z' r' ⊆ Metric.ball z r) : DomGFF (ballW z' r') (μ.map (restrictField (ballW z' r'))) := by
  have hle : ballW z' r' ≤ ballW z r := h
  have h1 := domGFF_chg 1 (show Bornology.IsBounded (points (ballW z r)) from Metric.isBounded_ball) (conf_incl hle) H
  rwa [show chg 1 (ballW z' r') id = restrictField (U := ballW z r) (ballW z' r') from funext fun k => chg_incl 1 hle k] at h1

theorem mixed_half {x r x' r' : ℝ} {μ : Measure (Fld (halfBallW x r))} (H : DomMixed x r μ)
    (h : Metric.ball (x' : ℂ) r' ⊆ Metric.ball (x : ℂ) r) : DomMixed x' r' (μ.map (restrictField (halfBallW x' r'))) := by
  have hle : halfBallW x' r' ≤ halfBallW x r := inf_le_inf_right _ h
  have h1 := domMixed_chg 1 (Ψ := id) (x := x) (r := r) (y := x') (s := r') (conf_incl h) (fun z hz => ⟨h hz.1, hz.2⟩)
    (fun z hz => hle hz) (fun z _ => rfl) H
  rwa [show chg 1 (halfBallW x' r') id = restrictField (U := halfBallW x r) (halfBallW x' r') from
    funext fun k => chg_incl 1 hle k] at h1

/-- A window `B` inside the half-disk: `B` and `B̄` are disjoint in the double. -/
theorem mixed_inner {x r : ℝ} {μ : Measure (Fld (halfBallW x r))} (H : DomMixed x r μ) (hB : B ≤ halfBallW x r) :
    DomGFF B (μ.map (restrictField B)) := by
  obtain ⟨Ω, _, P, Z, u, h1, h2, h3, h4⟩ := H
  have hV : dbl B ≤ ballW x r := fun z hz => by
    rcases hz with h | h
    · exact half_le x r (hB h)
    · rw [← star_star z]
      exact ball_star (half_le x r (hB h))
  have hD : Bornology.IsBounded (points (ballW (x : ℂ) r)) := Metric.isBounded_ball
  have hd : Disjoint (B : Set ℂ) (starWin B) := Set.disjoint_left.2 fun w k1 k2 => by
    have a1 : 0 < w.im := (hB k1).2
    have a2 : 0 < (star w).im := (hB k2).2
    simp at a2; linarith
  obtain ⟨Z', g, k1, k2, k3⟩ := markov_core hD hV h1
  obtain ⟨hP, hz⟩ := gff_iff_zb.1 k1
  have hZ' := even_zb (hD.subset hV) hd hz
  have hH : points (halfBallW x r) ⊆ Metric.ball (x : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} :=
    fun z hz => ⟨hz.1, le_of_lt (show 0 < z.im from hz.2)⟩
  have c1 : ∀ ω, ContinuousOn (evenFn (g ω)) (points B) := fun ω => (evenFn_cont (dbl_star B) (k2 ω)).mono (le_dbl B)
  have c2 : ∀ ω, ContinuousOn (u ω) (points B) := fun ω => (h2 ω).mono fun z hz => hH (hB hz)
  have hr := Lib.N2_3R.measurable_restrictField hB
  have he : (fun ω => restrictField B (S03F1.evenFld (halfBallW x r) (Z ω) + regular (halfBallW x r) (u ω))) =ᵐ[P]
      fun ω => S03F1.evenFld B (Z' ω) + regular B fun z => evenFn (g ω) z + u ω z := by
    filter_upwards [k3] with ω hω
    rw [rest_add hB, rest_reg hB (loc_cont ((h2 ω).mono hH)), rest_even ball_star (half_le x r) hB,
      ← even_rest ball_star (dbl_star B) hV (le_dbl B), hω, even_add (dbl_star B) (le_dbl B),
      even_reg (dbl_star B) (le_dbl B) (k2 ω), reg_add (loc_cont (c1 ω)) (loc_cont (c2 ω)), add_assoc]
  refine ⟨Ω, _, P, fun ω => S03F1.evenFld B (Z' ω), fun ω z => evenFn (g ω) z + u ω z, gff_iff_zb.2 ⟨hP, hZ'⟩,
    fun ω => (c1 ω).add (c2 ω), (hr.comp_aemeasurable h3).congr he, ?_⟩
  rw [← Measure.map_congr he]
  have := h4.map hr
  rwa [AEMeasurable.map_map_of_aemeasurable hr.aemeasurable h3] at this

end MoT.S03S2A
