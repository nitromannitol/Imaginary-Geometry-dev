import IGBlueprint.Lib.N25_6CalibratedLaunch
import IGBlueprint.Lib.N25_6CollarPhaseOrder
import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.N29_1HarmonicBank
import IGBlueprint.Lib.N25_6TerminalBankMean

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N29_1

/-- A disk angle in one of the two open mark intervals is distinct
from both marks. This elementary argument uses only the stored gap,
so it applies to a compact proper record. -/
theorem separated_phase_marks {U X δ : ℝ} (hX : X∈Ioo 0 fullTurn)
    (hδ : δ+U∈Ioo 0 (fullTurn-X)∨δ+U∈Ioo (-X) 0) :
    cis δ≠cis (-U) ∧ cis δ≠cis (-(U+X)) := by
  have ht : 0<fullTurn := by unfold fullTurn;positivity
  have hX1 : 0<X := hX.1
  have hX2 : X<2*π := by have := hX.2; unfold fullTurn at this; exact this
  constructor
  · intro he
    have hlt : δ-(-U)<2*π := by rcases hδ with h|h <;> unfold fullTurn at * <;> linarith [h.1,h.2,hX1,hX2,Real.pi_pos]
    have hgt : (-U)-δ<2*π := by rcases hδ with h|h <;> unfold fullTurn at * <;> linarith [h.1,h.2,hX1,hX2,Real.pi_pos]
    have he':=SectorSeparation.eq_of_cis_eq he hlt hgt
    rcases hδ with h|h <;> linarith [h.1,h.2]
  · intro he
    have hlt : δ-(-(U+X))<2*π := by rcases hδ with h|h <;> unfold fullTurn at * <;> linarith [h.2]
    have hgt : (-(U+X))-δ<2*π := by rcases hδ with h|h <;> unfold fullTurn at * <;> linarith [h.1,h.2,hX1,hX2,Real.pi_pos]
    have he':=SectorSeparation.eq_of_cis_eq he hlt hgt
    rcases hδ with h|h <;> linarith [h.1,h.2,hX1,hX2]

/-- The harmonic part and geometric correction have the exact
unforced real bank heights on the calibrated launch interval. -/
theorem separated_corrected_bank_limit {k : ℝ} (hk : flowing k)
    {e : PlaneRay} {s : ℝ} (hX : e.X s∈Ioo 0 fullTurn)
    {F : ℂ→ℂ} {z : ℂ} {δ θ : ℂ→ℝ} {u b : ℝ} {p : ℂ}
    (hmap : MapsTo (fun w=>F w-z) H (e.exterior s))
    (hG : Tendsto (fun w=>e.jCoord s (F w-z)) (𝓝[H] (u:ℂ)) (𝓝 (cis b)))
    (hδ : Tendsto δ (𝓝[H] (u:ℂ)) (𝓝 b))
    (hθ : Tendsto θ (𝓝[H] (u:ℂ)) (𝓝 (b+π/2)))
    (hside : b+e.U s∈Ioo 0 (fullTurn-e.X s)∨b+e.U s∈Ioo (-(e.X s)) 0) :
    Tendsto (fun w=>e.mean (Seed.flow k 0 0) s (F w-z)-
      chi k*(exteriorPhase e s (F w-z)-2*δ w+θ w))
      (𝓝[H] (u:ℂ)) (𝓝 (if 0<b+e.U s then lam k else -lam k)) := by
  let P:=Seed.flow k 0 0
  obtain ⟨hw,hv⟩:=separated_phase_marks hX hside
  have hcont := harmonic_continuousAt_cis (e.lifted P.ρ s) P.q P.C b hw
    (fun i=>by
      have hi : i=(show (e.lifted P.ρ s).Idx from (0:Fin 1)) := by
        change (show Fin 1 from i)=0
        exact Subsingleton.elim _ _
      subst i;exact hv)
  have hh:=hcont.tendsto.comp hG
  have h := (hh.add (hδ.const_mul (2*chi k))).sub (hθ.const_mul (chi k))
  have hval : (e.lifted P.ρ s).harmonic P.q P.C (cis b)+
      (2*chi k)*b-chi k*(b+π/2)=(if 0<b+e.U s then lam k else -lam k) := by
    rcases hside with hr|hl
    · have he:=flow_bank_right hk hX hr
      change (e.lifted P.ρ s).harmonic P.q P.C (cis b)=_ at he
      rw [he,if_pos hr.1];ring
    · have he:=flow_bank_left hk hX hl
      change (e.lifted P.ρ s).harmonic P.q P.C (cis b)=_ at he
      rw [he,if_neg (not_lt_of_gt hl.2)];ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [flow_corrected_mean k hk.1 e s F δ θ z w (hmap hw)]
  dsimp only [Function.comp_apply]
  try ring

end IGBlueprint.Lib.N25_6
