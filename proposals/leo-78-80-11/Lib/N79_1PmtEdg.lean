import IGBlueprint.Lib.N79_1FedPdm

/-!
# `DoorMarksT` of node 79.1, second line: the flat side of a door in the cover, for any mark

Port of `N79_1FedPdmEdg`. The proofs of the first line use of the word only one mark `v` such that `v + 2π - W` solves the equation of a force point. This is `Rv r v`.
On the second line it holds for `v = V 2` and for `v = V 0 - 2π`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N79_1Pmt

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedPtd
open IGBlueprint.Lib.N79_1FedPdm (deck_strip arg_deck flat_low flat_ball flat_real)
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq)

/-- What is used of the path, with one mark `v`. -/
structure Rv (r : Radial) (v : ℝ≥0 → ℝ) : Prop where
  gen : AllGen r.W
  force : ForceEq r.W fun t => v t + 2 * π - r.W t
  cont : Continuous (radialCoverTip r.W)
  inj : Function.Injective (radialCoverTip r.W)
  exp : ∀ t : ℝ≥0, Complex.exp (Complex.I * radialCoverTip r.W t) = radialTip r.W t

variable {I : AnnularCut} {x : ℝ} {r : Radial} {v : ℝ≥0 → ℝ} {s : ℝ≥0} {k : ℤ} {o ρ : ℝ} {d : Door} {f : ℂ → ℂ} {a : ℂ → ℝ}

/-- **The flat side in the cover.** -/
theorem edge_read (hI : I.marked) (ht : TipRead I) (hr : Rv r v) (hd : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ) (hf : After I r s d f a)
    {t : ℝ} (htt : |t + d.c| < 2 * (d.ε : ℝ)) : ∃ u ≤ s, radialCoverInv r.W s (f t) = radialCoverTip r.W u + k * (2 * π) ∧
      ∃ (A : Curve) (τ : ℝ≥0) (Pt : ℝ≥0 → ℂ), Rp I x r A τ Pt ∧ u ≤ τ ∧ -Complex.I * d.Θ t + (k * (2 * π) : ℝ) * Complex.I = Pt u := by
  have hgen := hr.gen
  obtain ⟨-, A, τ, Pt, hP, u, hus, huτ, e⟩ := hd.wall t htt
  have e : -Complex.I * d.Θ t + (k * (2 * π) : ℝ) * Complex.I = Pt u := OnePoint.coe_injective e
  refine ⟨u, hus, ?_, A, τ, Pt, hP, huτ, e⟩
  set w₀ : ℂ := -Complex.I * d.Θ t with hw₀
  have ew : w₀ = deck (-k) (Pt u) := by rw [← e]; unfold deck fullTurn; push_cast; ring
  obtain ⟨-, hlt, -, -, -, -, hnorm, hac, -⟩ := ref_read I hI ht
  obtain ⟨α, -, -, hper, -, -, -, ⟨-, -, -, -, hα⟩, -⟩ := ref_data hI ht
  have hspec := radialCoverInv_spec hgen.cont (hgen.gen0 s)
  -- the filter of the open half disc
  set S : Set ℂ := points (halfDisc d.c (2 * (d.ε : ℝ))) with hS
  have hSm : ∀ ζ, ζ ∈ S ↔ 0 < ζ.im ∧ ‖ζ + ((d.c : ℝ) : ℂ)‖ < 2 * (d.ε : ℝ) := fun ζ => by
    have h1 : S = {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + ((d.c : ℝ) : ℂ)‖ < 2 * (d.ε : ℝ)} :=
      IsOpen.interior_eq ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt (continuous_id.add continuous_const).norm continuous_const))
    rw [h1]; rfl
  have hne : (𝓝[S] (t : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have h1 : S = ball ((-(d.c : ℝ) : ℝ) : ℂ) (2 * (d.ε : ℝ)) ∩ Complex.im ⁻¹' Ioi 0 := by
      ext ζ; rw [hSm, mem_inter_iff, mem_ball_iff_norm, Complex.ofReal_neg, sub_neg_eq_add]; exact and_comm
    rw [h1]
    refine isOpen_ball.inter_closure ⟨flat_ball htt, ?_⟩
    rw [Complex.closure_preimage_im, closure_Ioi]; simp
  have hlow : S ⊆ d.low := fun ζ hζ => ⟨((hSm ζ).1 hζ).1.le, ((hSm ζ).1 hζ).2⟩
  have l1 : Tendsto (fun ζ => -Complex.I * d.Θ ζ) (𝓝[S] (t : ℂ)) (𝓝[I.openStrip] w₀) :=
    tendsto_nhdsWithin_iff.2 ⟨((hd.cont _ (flat_low htt)).mono hlow).tendsto.const_mul _, eventually_nhdsWithin_of_forall fun ζ hζ => (hf.eq ζ hζ).1⟩
  have l2 : Tendsto (fun ζ => radialCoverInv r.W s (f ζ)) (𝓝[S] (t : ℂ)) (𝓝 (radialCoverInv r.W s (f t))) := by
    have h1 : ContinuousAt f t := (hf.into.good.cht.diff.differentiableAt (isOpen_ball.mem_nhds (flat_ball htt))).continuousAt
    refine (hspec.1 (f t) (by rw [mem_ofPred_eq, flat_real hf htt]; simp)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h1.tendsto.mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun ζ hζ => ?_⟩)
    refine (hf.into.good.cht.up ζ ?_ ((hSm ζ).1 hζ).1).le
    rw [mem_ball_iff_norm, Complex.ofReal_neg, sub_neg_eq_add]; exact ((hSm ζ).1 hζ).2
  have hexp : ∀ ζ ∈ S, stubMap I (-Complex.I * d.Θ ζ) = Complex.exp (Complex.I * radialCoverInv r.W s (f ζ)) := fun ζ hζ => by
    have h1 : 0 < (f ζ).im := hf.into.good.cht.up ζ (by rw [mem_ball_iff_norm, Complex.ofReal_neg, sub_neg_eq_add]; exact ((hSm ζ).1 hζ).2) ((hSm ζ).1 hζ).1
    rw [(hf.eq ζ hζ).2.1, hspec.2.2.2.2.2.1 _ h1.le]; rfl
  have hnormE : ∀ z : ℂ, ‖Complex.exp (Complex.I * z)‖ = Real.exp (-z.im) := fun z => by rw [Complex.norm_exp]; simp
  have l3 : Tendsto (fun ζ => ‖stubMap I (-Complex.I * d.Θ ζ)‖) (𝓝[S] (t : ℂ)) (𝓝 (Real.exp (-(radialCoverInv r.W s (f t)).im))) := by
    refine (((Real.continuous_exp.comp Complex.continuous_im.neg).tendsto _).comp l2).congr' (eventually_nhdsWithin_of_forall fun ζ hζ => ?_)
    show _ = ‖stubMap I (-Complex.I * d.Θ ζ)‖
    rw [hexp ζ hζ, hnormE]; rfl
  have l4 : Tendsto (fun ζ => refArg I (-Complex.I * d.Θ ζ)) (𝓝[S] (t : ℂ)) (𝓝 (radialCoverInv r.W s (f t)).re) :=
    ((Complex.continuous_re.tendsto _).comp l2).congr' (eventually_nhdsWithin_of_forall fun ζ hζ => (hf.eq ζ hζ).2.2.symm)
  have hre : w₀.re = (Pt u).re := by rw [ew]; unfold deck; simp
  rcases (hP.re u huτ).1.eq_or_lt with h0 | h0
  · -- on the inner edge
    have h1 : w₀ = ((w₀.im : ℝ) : ℂ) * Complex.I := Complex.ext (by simp [hre, ← h0]) (by simp)
    rw [h1] at l1
    have m1 := tendsto_nhds_unique l3 ((hnorm _).comp l1)
    have m2 := tendsto_nhds_unique l4 ((hα _).comp l1)
    have h2 : w₀.im = (Pt u).im + (-k : ℤ) * (2 * π) := by rw [ew]; unfold deck fullTurn; simp; ring
    rw [edge_val hgen hr.cont hr.exp hα hP huτ h0.symm]
    rw [h2, alpha_turn hper] at m2
    refine Complex.ext ?_ ?_
    · rw [m2]; simp
    · have : -(radialCoverInv r.W s (f t)).im = 0 := by rw [← Real.exp_eq_one_iff]; exact m1
      simp; linarith
  · -- in the strip
    obtain ⟨h1, h2, h3⟩ := hP.ins u huτ h0
    have h4 : w₀ ∈ I.openStrip := ew ▸ deck_strip h1
    have m1 := tendsto_nhds_unique l3 (((ref_read I hI ht).1.continuousOn w₀ h4).norm.tendsto.comp l1)
    have m2 := tendsto_nhds_unique l4 ((hac w₀ h4).tendsto.comp l1)
    rw [ew, N79_1FedLor.stub_deck hI ht _ h1, h2, tip_norm hr.exp] at m1
    rw [ew, arg_deck hI ht _ h1, h3] at m2
    refine Complex.ext ?_ ?_
    · rw [m2]; simp
    · have := Real.exp_injective m1
      simp; linarith

/-- **The inverse map is one to one on the flat side.** -/
theorem flat_inj (hI : I.marked) (ht : TipRead I) (hr : Rv r v) (hd : d.On (N79_1FedPsd.pastWall I x r s k o ρ) o ρ) (hf : After I r s d f a)
    {t t' : ℝ} (h1 : |t + d.c| < 2 * (d.ε : ℝ)) (h2 : |t' + d.c| < 2 * (d.ε : ℝ)) (e : radialCoverInv r.W s (f t) = radialCoverInv r.W s (f t')) : t = t' := by
  obtain ⟨u, -, a1, A, τ, Pt, hP, a2, a3⟩ := edge_read hI ht hr hd hf h1
  obtain ⟨u', -, b1, A', τ', Pt', hP', b2, b3⟩ := edge_read hI ht hr hd hf h2
  obtain rfl : u = u' := hr.inj (add_right_cancel (a1.symm.trans (e.trans b1)))
  have h3 : Pt u = Pt' u := by
    rcases le_total τ τ' with hl | hl
    · exact path_eq hI ht hr.gen hP hP' hl ⟨zero_le, a2⟩
    · exact (path_eq hI ht hr.gen hP' hP hl ⟨zero_le, b2⟩).symm
  have h4 := mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) (add_right_cancel (a3.trans (h3.trans b3.symm)))
  exact_mod_cast hd.inj (flat_low h1) (flat_low h2) h4

/-- **Between two turns of the force point.** -/
theorem arc_turn (hr : Rv r v) (s : ℝ≥0) (j : ℤ) {b : ℝ} (h1 : v s + j * (2 * π) ≤ b) (h2 : b ≤ v s + 2 * π + j * (2 * π)) :
    (∃ u ≤ s, radialCoverInv r.W s b = radialCoverTip r.W u + j * (2 * π)) ∨ (radialCoverInv r.W s b).im = 0 := by
  have hgen := hr.gen
  have e : radialCoverInv r.W s b = radialCoverInv r.W s ((b - j * (2 * π) : ℝ) : ℂ) + j * (2 * π) := by
    rw [← deck_at hgen]; congr 1; push_cast; ring
  have key : radialCoverInv r.W s ((b - j * (2 * π) : ℝ) : ℂ) ∈ radialCoverTip r.W '' Icc 0 s ∨ (radialCoverInv r.W s ((b - j * (2 * π) : ℝ) : ℂ)).im = 0 := by
    rcases le_total (r.W s) (b - j * (2 * π)) with h | h
    · rcases N80_3Fin.Loc.arc_left hgen hr.force s (b - j * (2 * π)) ⟨h, by linarith⟩ with h3 | ⟨y, -, h3⟩
      · exact Or.inl h3
      · exact Or.inr (by rw [← h3]; simp)
    · rcases N80_3Fin.Loc.arc_right hgen hr.force s (b - j * (2 * π)) ⟨by linarith, h⟩ with h3 | ⟨y, -, h3⟩
      · exact Or.inl h3
      · exact Or.inr (by rw [← h3]; simp)
  rcases key with ⟨u, hu, h3⟩ | h3
  · exact Or.inl ⟨u, hu.2, by rw [e, h3]⟩
  · refine Or.inr ?_
    rw [e, Complex.add_im, h3]; simp

end IGBlueprint.Lib.N79_1Pmt
