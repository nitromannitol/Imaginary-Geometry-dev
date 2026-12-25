import IGBlueprint.Lib.N38_3FinRadStep
import IGBlueprint.Lib.N53_1FinCRaw
import IGBlueprint.Lib.N76_7Fin
import IGBlueprint.Lib.N77_3FinPull
import IGBlueprint.Lib.N78_MhdTrn
import IGBlueprint.Lib.N78_ThnSle
import IGBlueprint.S76Quantum
import MoT.S08GA
import MoT.S08S1B
import MoT.S13C0

/-!
# Piece 9h, part B: from a strip chart to a piece

A conformal map `G` of the strip onto a component of the slit plane, with limits along the curve on the two edges and at the two ends (`StripPiece`),
gives the chart `G ∘ log` from `(ℍ; 0, ∞)`. The upper edge is the left bank. It is a piece in the sense of `SrfCut.IsPiece` (`exists_piece`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Real

namespace MoT.S09H

open Anc8 S08S1

/-- The height of the edge of the strip which is the bank `s`. -/
def lev (s : Side) : ℝ := s.select π 0

/-- `G` maps the strip onto the component `U` of the plane without the curve `c`. The bank `s` is run by `c` outwards during `(a s, b s)`, and the
edge point with the coordinate `x` is met at the time `w s x`. -/
structure StripPiece (c : Curve) (G : ℂ → ℂ) (U : Set ℂ) (a b : Side → ℝ) (w : Side → ℝ → ℝ) : Prop where
  diff : DifferentiableOn ℂ G S
  bij : BijOn G S U
  comp : IsComp (slitReg c) (pt '' U)
  mono : ∀ s, StrictMono (w s)
  cont : ∀ s, Continuous (w s)
  range : ∀ s, range (w s) = Ioo (a s) (b s)
  lo : ∀ s, 0 ≤ a s
  hi : ∀ s, b s ≤ 1
  bank : ∀ s x, Tendsto (fun z => pt (G z)) (edge x (lev s)) (𝓝 (c.run (w s x)))
  neg : ∀ s, Tendsto (fun z => pt (G z)) endNeg (𝓝 (c.run (a s)))
  pos : ∀ s, Tendsto (fun z => pt (G z)) endPos (𝓝 (c.run (b s)))

/-! ### The logarithm at the boundary of the half-plane -/

theorem log_tendsto_right {x : ℝ} (hx : 0 < x) : Tendsto Complex.log (𝓝[H] (x : ℂ)) (edge (Real.log x) 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using S08G.log_mem_S hz⟩
  have h1 : ContinuousAt Complex.log (x : ℂ) := continuousAt_clog (Or.inl (by simpa using hx))
  have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := H))
  rw [← Complex.ofReal_log hx.le] at h2
  simpa using h2

theorem log_tendsto_left {x : ℝ} (hx : 0 < x) : Tendsto Complex.log (𝓝[H] ((-x : ℝ) : ℂ)) (edge (Real.log x) π) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using S08G.log_mem_S hz⟩
  have h1 := Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := ((-x : ℝ) : ℂ)) (by simpa using hx) (by simp)
  have h2 : ‖((-x : ℝ) : ℂ)‖ = x := by rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg hx.le]
  rw [h2] at h1
  exact h1.mono_left (nhdsWithin_mono _ fun z hz => le_of_lt (show 0 < z.im from hz))

theorem log_tendsto_bank (s : Side) {x : ℝ} (hx : 0 < x) :
    Tendsto Complex.log (𝓝[H] ((s.sign * x : ℝ) : ℂ)) (edge (Real.log x) (lev s)) := by
  cases s
  · have := log_tendsto_left hx
    simpa [Side.sign, lev, Side.select] using this
  · have := log_tendsto_right hx
    simpa [Side.sign, lev, Side.select] using this

theorem log_tendsto_zero : Tendsto Complex.log (𝓝[H] (0 : ℂ)) endNeg :=
  S08G.log_zero_tendsto (f := id) (tendsto_id.mono_left nhdsWithin_le_nhds) (by filter_upwards [self_mem_nhdsWithin] with w hw using hw)

theorem nhds_half (z : ℂ) : 𝓝[half] (pt z) = map pt (𝓝[H] z) := OnePoint.nhdsWithin_coe_image H z

theorem log_tendsto_pole : Tendsto (fun p : Sph => Complex.log (value p)) (𝓝[half] pole) endPos := by
  refine S08G.log_top_tendsto (f := value) ?_ ?_
  · have h1 : 𝓝[half] pole ≤ map pt (cocompact ℂ) := by
      have h2 : 𝓝[half] pole ≤ 𝓝[≠] pole := nhdsWithin_mono _ fun p hp h => by
        obtain ⟨z, -, rfl⟩ := hp; exact OnePoint.coe_ne_infty z h
      refine h2.trans_eq ?_
      rw [← coclosedCompact_eq_cocompact]; exact OnePoint.nhdsNE_infty_eq
    exact Tendsto.mono_left (tendsto_map'_iff.2 (tendsto_norm_cocompact_atTop (E := ℂ))) h1
  · filter_upwards [self_mem_nhdsWithin] with p hp
    obtain ⟨z, hz, rfl⟩ := hp; exact hz

theorem isOpen_slitReg (c : Curve) : IsOpen (slitReg c) :=
  S13C0.isOpen_planeRegion.sdiff ((N9_8.isClosed_trace c).union (N9_8.isClosed_trace c))

theorem isRegion_comp {c : Curve} {U : Region} (h : IsComp (slitReg c) U) : IsRegion U := by
  obtain ⟨z, hz, rfl⟩ := h
  have : LocallyConnectedSpace Sph := inferInstance
  exact ⟨(isOpen_slitReg c).connectedComponentIn, isConnected_connectedComponentIn_iff.2 hz⟩

theorem bijOn_log : BijOn Complex.log H S := by
  have hne : ∀ z ∈ H, z ≠ 0 := fun z hz h => by rw [h] at hz; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)
  exact ⟨fun z hz => S08G.log_mem_S hz, fun z hz w hw h => by rw [← Complex.exp_log (hne z hz), h, Complex.exp_log (hne w hw)],
    fun z hz => ⟨Complex.exp z, S08G.exp_mem_H hz, S08G.log_exp_Sb (S08G.S_sub hz)⟩⟩

theorem diff_log : DifferentiableOn ℂ Complex.log H := fun z hz =>
  (Complex.differentiableAt_log (Or.inr (ne_of_gt (show 0 < z.im from hz)))).differentiableWithinAt

section
variable {c : Curve} {G : ℂ → ℂ} {U : Set ℂ} {a b : Side → ℝ} {w : Side → ℝ → ℝ}

/-- **The piece of a strip chart.** Its chart is `G ∘ log`, continued to the boundary. -/
theorem StripPiece.exists_piece (h : StripPiece c G U a b w) :
    ∃ P : Piece, P.U = pt '' U ∧ P.a = a ∧ IsPiece planeRegion (slitWalls fun _ => c) P ∧
      EqOn (localCoord P.F) (fun z => G (Complex.log z)) H := by
  set f : SphereMap := fun p => pt (G (Complex.log (value p))) with hf
  have hop : IsOpen H := QuantumZipper.isOpen_H
  have dG : DifferentiableOn ℂ (fun z => G (Complex.log z)) H := h.diff.comp diff_log bijOn_log.mapsTo
  have bG : BijOn (fun z => G (Complex.log z)) H U := h.bij.comp bijOn_log
  have gen : ∀ {z : ℂ} {F : Filter ℂ} {y : Sph}, Tendsto Complex.log (𝓝[H] z) F → Tendsto (fun z => pt (G z)) F (𝓝 y) →
      Tendsto f (𝓝[half] (pt z)) (𝓝 y) := fun h1 h2 => by
    rw [nhds_half]; exact tendsto_map'_iff.2 (h2.comp h1)
  have l0 : ∀ s, Tendsto f (𝓝[half] (pt 0)) (𝓝 (c.run (a s))) := fun s => gen log_tendsto_zero (h.neg s)
  have l1 : ∀ s, Tendsto f (𝓝[half] pole) (𝓝 (c.run (b s))) := fun s => (h.pos s).comp log_tendsto_pole
  have lb : ∀ s, ∀ x > 0, Tendsto f (𝓝[half] (realPt (s.sign * x))) (𝓝 (c.run (w s (Real.log x)))) :=
    fun s x hx => gen (log_tendsto_bank s hx) (h.bank s _)
  have li : ∀ z ∈ H, Tendsto f (𝓝[half] (pt z)) (𝓝 (f (pt z))) := fun z hz => by
    rw [nhds_half]
    exact tendsto_map'_iff.2 ((OnePoint.continuous_coe.tendsto _).comp (dG.continuousOn z hz))
  have hcl : ∀ {z : ℂ}, pt z ∈ closure half → 0 ≤ z.im := fun {z} hz => by
    have h1 : z ∈ closure H := by
      rw [half, mem_closure_iff_nhdsWithin_neBot] at hz
      rw [mem_closure_iff_nhdsWithin_neBot]
      have h2 := nhds_half z
      unfold half at h2
      rw [h2] at hz
      exact Filter.map_neBot_iff _ |>.1 hz
    rwa [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im] at h1
  have hlim : ∀ x ∈ closure half, ∃ y, Tendsto f (𝓝[half] x) (𝓝 y) := fun x hx => by
    induction x using OnePoint.rec with
    | infty => exact ⟨_, l1 .left⟩
    | coe z =>
      rcases (hcl hx).lt_or_eq with h1 | h1
      · exact ⟨_, li z h1⟩
      · have h2 : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h1.symm)
        rcases lt_trichotomy z.re 0 with h3 | h3 | h3
        · have h4 := lb .left (-z.re) (by linarith)
          rw [show Side.left.sign * -z.re = z.re by simp [Side.sign]] at h4
          rw [h2]; exact ⟨_, h4⟩
        · rw [h2, h3]; exact ⟨_, l0 .left⟩
        · have h4 := lb .right z.re h3
          rw [show Side.right.sign * z.re = z.re by simp [Side.sign]] at h4
          rw [h2]; exact ⟨_, h4⟩
  set F : SphereMap := extendFrom half f with hF
  have Fc : ContinuousOn F (closure half) := continuousOn_extendFrom subset_rfl hlim
  have Fe : ∀ z ∈ H, F (pt z) = pt (G (Complex.log z)) := fun z hz => extendFrom_eq (subset_closure ⟨z, hz, rfl⟩) (li z hz)
  have mem0 : pt 0 ∈ closure half := by simpa [realPt] using real_mem 0
  have mem1 : pole ∈ closure half := N1_1.pole_mem_closure_half
  have F0 : ∀ s, F (pt 0) = c.run (a s) := fun s => extendFrom_eq mem0 (l0 s)
  have F1 : ∀ s, F pole = c.run (b s) := fun s => extendFrom_eq mem1 (l1 s)
  have Fb : ∀ s, ∀ x > 0, F (realPt (s.sign * x)) = c.run (w s (Real.log x)) := fun s x hx => extendFrom_eq (real_mem _) (lb s x hx)
  have lc : EqOn (localCoord F) (fun z => G (Complex.log z)) H := fun z hz => congrArg value (Fe z hz)
  have hbij : BijOn F half (pt '' U) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; rw [Fe z hz]; exact ⟨_, bG.mapsTo hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ e
      rw [Fe z hz, Fe z' hz'] at e
      rw [bG.injOn hz hz' (OnePoint.coe_injective e)]
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := bG.surjOn hy
      exact ⟨pt z, ⟨z, hz, rfl⟩, Fe z hz⟩
  have hext : Extended F half (pt '' U) := by
    refine ⟨⟨N1_2.isRegion_half, isRegion_comp h.comp, hbij, Fc.mono subset_closure, fun z hz _ => ?_⟩, Fc⟩
    have hz' : z ∈ H := S13C0.pt_mem.1 hz
    exact ((dG.differentiableAt (hop.mem_nhds hz')).congr_of_eventuallyEq (by filter_upwards [hop.mem_nhds hz'] with y hy using lc hy))
  refine ⟨⟨pt '' U, F, a, b, fun s x => w s (Real.log x)⟩, rfl, rfl, ⟨h.comp, fun s => ⟨⟨hext, F0 s, F1 s⟩, h.lo s, ?_, h.hi s, ?_, ?_, ?_, Fb s⟩⟩, lc⟩
  · have h1 : w s 0 ∈ Ioo (a s) (b s) := h.range s ▸ mem_range_self 0
    exact h1.1.trans h1.2
  · exact (h.cont s).comp_continuousOn (Real.continuousOn_log.mono fun x hx => ne_of_gt hx)
  · exact fun x hx y hy hxy => h.mono s (Real.log_lt_log hx hxy)
  · show (fun x => w s (Real.log x)) '' Ioi 0 = Ioo (a s) (b s)
    rw [← h.range s]
    ext t
    constructor
    · rintro ⟨x, -, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨Real.exp x, Real.exp_pos x, by simp⟩

/-- The field in the strip chart, read on `ℍ`, is the field of the piece. -/
theorem StripPiece.field_eq (h : StripPiece c G U a b w) (γ : ℝ) {F : SphereMap}
    (hF : EqOn (localCoord F) (fun z => G (Complex.log z)) H) (k : PlaneField) :
    Anc6.ofStrip γ (chg γ quantumStrip G k) = chg γ hWin (localCoord F) k := by
  have c1 : Conf G quantumStrip ⊤ := ⟨h.diff, h.bij.injOn, fun _ _ => trivial⟩
  have c2 : Conf Complex.log hWin quantumStrip := ⟨diff_log, bijOn_log.injOn, bijOn_log.mapsTo⟩
  unfold Anc6.ofStrip
  rw [chg_comp γ c1 c2]
  exact S13C0.chg_congr k fun z hz => (hF hz).symm

end

end MoT.S09H
