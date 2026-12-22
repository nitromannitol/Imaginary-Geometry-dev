import IGBlueprint.Lib.N28_4Graph
import IGBlueprint.Lib.N26_3_MoveCode
import IGBlueprint.Lib.N26_3_PlanePaths
import IGBlueprint.Lib.N26_3_PlaneRead
import IGBlueprint.Lib.N30_2AroundBase
import IGBlueprint.Lib.N30_1SelectedCut
import IGBlueprint.Lib.N25_1LocalExits

/-!
# Node 28.4: every ray sample is read from the field

In the plane case the normalized entrance ray is a measurable function of the translated field
modulo a full turn, and the exit sequence does not depend on the branch index. In the proper
case the translated window has proper data and the proper graph applies.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_4

variable {Ω : Type} [MeasurableSpace Ω] {k θ : ℝ} {P : Measure Ω} {z : ℂ} {X : Ω → Ray}

theorem coordinate_plane {m : ℂ → ℝ} {g : Gauge} (hk : flowing k)
    {h : Ω → Fld (⊤ : Window)} (hh : AEMeasurable h P)
    (hs : RaySample ⟨⊤, m, g⟩ (.flow k 0 0) P z θ h X) :
    Recovers P h (fun x => Ray.geometry ⊤ z (X x)) := by
  obtain ⟨hp, -, hrec, -⟩ := flow_graph hk
  obtain ⟨-, -, hbr⟩ := hs
  change if (⊤ : Window) = ⊤ then _ else _ at hbr
  rw [if_pos rfl] at hbr
  obtain ⟨e, hl, ha⟩ := hbr
  set p : Seed := .flow k 0 0 with hpdef
  set c : ℝ := θ * p.σ with hc
  obtain ⟨_, F, hF, hFe⟩ := hrec
  obtain ⟨hZm0, -⟩ := Lib.N26_3.plane_read hp 0
  set Z : PlanePair p → OpenPath := fun y n => y.1.exitPath (exhauster ⊤ n) with hZ
  obtain ⟨Z', hZ'm, hZ'e⟩ : AEMeasurable Z (entrance p) := hZm0
  set RH : Fld (⊤ : Window) → WPField p.r :=
    fun H => reduceField p.r (moveField ⊤ z c H) with hRH
  have hmv : Measurable (moveField (U := (⊤ : Window)) ⊤ z c) :=
    Lib.N25_1.measurable_moveField z c (fun _ _ => trivial)
  have hRHm : Measurable RH :=
    (show Measurable (reduceField (U := (⊤ : Window)) p.r) from fun _ hs => hs).comp hmv
  refine ⟨hh, fun H => Lib.N26_3.shiftCode z (Z' (F (RH H), RH H)),
    (Lib.N26_3.shift_code z).1.comp (hZ'm.comp ((hF.comp hRHm).prodMk hRHm)), ?_⟩
  have hE : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  have hadm : ∀ᵐ y ∂entrance p, y.1.admissible := hE.2.1.2.2.1
  have hall : ∀ᵐ y ∂entrance p,
      y.1.admissible ∧ F y.2 = y.1 ∧ Z y = Z' y := by
    filter_upwards [hadm, hFe, hZ'e] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rw [← hl.2] at hall
  have hall' := ae_of_ae_map hl.1 hall
  filter_upwards [hall', ha] with x hx hax
  obtain ⟨i, -, hi⟩ := hax
  obtain ⟨hax', hFx, hZx⟩ := hx
  have hFx' : F (RH (h x)) = e x := hFx
  have hZx' : Z (e x, RH (h x)) = Z' (e x, RH (h x)) := hZx
  have hgen : (e x).generated := fun T => (hax'.2 T).1
  have hcont : Continuous (e x).η := (N21_3.admissible_cont hax').1.2
  have htop : around ⊤ z = (⊤ : Window) := if_pos rfl
  show Lib.N26_3.shiftCode z (Z' (F (RH (h x)), RH (h x))) = Ray.geometry ⊤ z (X x)
  rw [hFx', ← hZx']
  funext n
  show (Z (e x, RH (h x)) n).map (translate z) = (Ray.code (around ⊤ z) (X x) n).map (translate z)
  rw [htop, hi, Lib.N26_3.plane_paths hgen hcont i n]

theorem coordinate_proper {U : Window} {m : ℂ → ℝ} {g : Gauge} (hk : flowing k) (hU : U ≠ ⊤)
    (hG : Greenian U) (hm : Harmonic (points U) m) (hconn : IsConnected (points U))
    {h : Ω → Fld U} (hh : AEMeasurable h P)
    (hs : RaySample ⟨U, m, g⟩ (.flow k 0 0) P z θ h X) :
    Recovers P h (fun x => Ray.geometry U z (X x)) := by
  obtain ⟨-, -, -, hproper⟩ := flow_graph hk
  obtain ⟨hz, -, hbr⟩ := hs
  change if U = ⊤ then _ else _ at hbr
  rw [if_neg hU] at hbr
  set p : Seed := .flow k 0 0 with hpdef
  set c : ℝ := θ * p.σ with hc
  change z ∈ points U at hz
  change HasLawOn P (fun x => (X x, moveField (around U z) z c (h x)))
    (maximal p (around U z) (fun w => m (w + z) + c)) at hbr
  have hdata : properData (around U z) (fun w => m (w + z) + c) :=
    Lib.N30_2Around.properData_around c hG hU hconn hm hz
  obtain ⟨_, f, hf, hfe⟩ := hproper _ _ hdata
  set RH : Fld U → ModField (around U z) p.r :=
    fun H => reduceField p.r (moveField (around U z) z c H) with hRH
  have hmv : Measurable (moveField (U := U) (around U z) z c) :=
    Lib.N25_1.measurable_moveField z c (fun _ hw => Lib.N30_1SelectedCut.mem_around_iff.1 hw)
  have hRHm : Measurable RH :=
    (show Measurable (reduceField (U := around U z) p.r) from fun _ hs => hs).comp hmv
  refine ⟨hh, fun H => Lib.N26_3.shiftCode z (f (RH H)),
    (Lib.N26_3.shift_code z).1.comp (hf.comp hRHm), ?_⟩
  rw [← hbr.2] at hfe
  filter_upwards [ae_of_ae_map hbr.1 hfe] with x hx
  have hx' : f (RH (h x)) = Ray.code (around U z) (X x) := hx
  show Lib.N26_3.shiftCode z (f (RH (h x))) = Ray.geometry U z (X x)
  rw [hx']
  rfl

/-- **The coordinate of a ray sample** (IG 12043–50, 12108–11). -/
theorem coordinate {b : Background} {h : Ω → Fld b.U} (hk : flowing k)
    (hb : b.fits (.flow k 0 0))
    (_hp : IsProbabilityMeasure P) (hh : HasLawOn P h b.law)
    (hs : RaySample b (.flow k 0 0) P z θ h X) :
    Recovers P h (fun x => Ray.geometry b.U z (X x)) := by
  obtain ⟨U, m, g⟩ := b
  obtain ⟨hv, hconn, -⟩ := hb
  by_cases hU : U = ⊤
  · subst hU
    exact coordinate_plane hk hh.1 hs
  · rcases hv with ⟨hG, -, hm, -⟩ | ⟨h1, -⟩
    · exact coordinate_proper hk hU hG hm hconn hh.1 hs
    · exact absurd h1 hU

end IGBlueprint.Lib.N28_4
