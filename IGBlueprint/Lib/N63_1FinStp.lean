import IGBlueprint.Lib.N63_1FinGeo

/-!
# Node 63.1: the remaining steps, and one host from them

As in node 50.2 the sample space is the space of plane fields; `Every Φ` says that almost surely `Φ` holds for each clean host of a list.

* `SitStep`: the charts of the two disks extend to the line, and the closing point of the upper disk is not in the closure of the common disk.
* `HostStep`: a property of almost every closing field, for each pair of depths, holds for the closing field of each clean host.
* `NatStep`: the boundary values of the native field on the two shores of the upper disk.
* `OldStep`: near a visit to an old shore the arc is a piece of a plane ray of the list.
* `FolStep`: the projected bank is the plane ray from the second label up to the switch, then the arc.
* `PosStep`: a clean host has positive probability.

`lau_cum`: the two weights at the launch. `two_of`: the clauses `twoShores` for one host.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N50_2Fin (Inp Rays Cln Every hst lst)
open IGBlueprint.Lib.N28_4Fin (plaw sd)
open IGBlueprint.Lib.N19_1Cor (outS outS_valid half_angle lam_dual_eq)
open IGBlueprint.Lib.N17_1Fin (lam_pos chi_crit crit_gt crit_lt dual_pos')

variable {K : ℝ} {e : Side → ℝ} {s : Side} {d : Host}

/-- **The weights at the launch**: none behind, and `k - 4` in front. -/
theorem lau_cum (hK : narrow K) (he : Dep e) (hs : ft e s ≠ pole) :
    (lau K e s).cum s.opp 0 = 0 ∧ (lau K e s).cum s 0 = dual K - 4 := by
  have hk := dual_flow hK
  obtain ⟨l, hl, e1, e2, e3, hc, hc'⟩ := consts' hK
  have hp := pos_ray he hs
  have hK0 : 0 < K := by linarith [hK.1]
  have e4 : s.θ * chi (dual K) = -s.sign * (l * (crit K + 2) / 2) := by rw [← e3]; unfold Side.θ; ring
  have h4c : (4 + crit K) ≠ 0 := by linarith
  rw [lau_eq]
  constructor
  · rw [cum_of (F := ∅) (A := l * (4 + crit K) / 2) hk.1 (moved_valid outS_valid _) finite_empty le_rfl hp fun y hy _ => ?_]
    · rw [e2, div_self (by positivity : l * (4 + crit K) / 2 ≠ 0), sub_self]
    · show s.opp.sign * (vl K e (y + 0 + pos e s) + s.θ * chi (dual K)) = _
      have h1 : 0 < s.sign * (y + pos e s) := by cases s <;> simp only [Side.sign, Side.opp] at hy hp ⊢ <;> linarith [hy.2]
      have h2 : s.sign * (y + pos e s) < s.sign * pos e s := by cases s <;> simp only [Side.sign, Side.opp] at hy hp ⊢ <;> linarith [hy.1]
      rw [add_zero, e4, vl, val_old hK he h1 fun _ => h2, e1]
      cases s <;> simp only [Side.sign, Side.opp] <;> ring
  · rw [cum_of (F := ∅) (A := -(l * (3 * crit K + 4) / 2)) hk.1 (moved_valid outS_valid _) finite_empty le_rfl one_pos fun y hy _ => ?_]
    · rw [e2]
      have hd : dual K = 8 / (4 + crit K) := by
        have := hK0.ne'
        unfold dual crit; rw [show 4 + (K / 2 - 4) = K / 2 by ring]; field_simp; norm_num
      rw [hd]
      field_simp; ring
    · show s.sign * (vl K e (y + 0 + pos e s) + s.θ * chi (dual K)) = _
      rw [add_zero, e4, vl, val_new hK he hs (by rw [mul_add]; linarith [hy.1]), e1]
      cases s <;> simp only [Side.sign] <;> ring

/-! ### The steps -/

/-- **The charts of the two disks.** -/
def SitStep : Prop := Inp → Every Sit

/-- **The law of the closing field**: a property which holds for almost every field, for each pair of depths, holds for each clean host. -/
def HostStep : Prop := Inp → ∀ K z L R, narrow K → Rays K z L R → ∀ E : Set ((Side → ℝ) × HField),
  (∀ μ : Measure ((Side → ℝ) × HField), IsFiniteMeasure μ → NullMeasurableSet E μ) →
    (∀ e, Dep e → ∀ᵐ g ∂(wd K e).field K, (e, g) ∈ E) → Cln K z L R fun d => (depth d, field d) ∈ E

/-- **The arcs of the closing chord of a host.** -/
def ArcsStep : Prop := Inp → Every fun d => Arcs d.K (depth d) (field d)

/-- **The native heights.** -/
def NatStep : Prop := Inp → Every fun d => ∀ s e, boundaryValue (d.native s) e.ray (d.genuine s e)

/-- **The visits to the old shores.** -/
def OldStep : Prop := Inp → Every fun d => ∀ s, active d s → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ e, (finalArc d s).run t ∈ old d e →
  ∃ i, (finalArc d s).throughVisit t (outD d) (d.b.arm i s)

/-- **The banks before the switch are the plane rays from the second label.** -/
def FolStep : Prop := Inp → Every fun d => ∀ s, ∃ A, follows d s A

/-- **A clean host has positive probability.** -/
def PosStep : Prop := Open34_4 → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (K : ℝ) (B : Ω → PlaneList), narrow K → PlaneList.law (dual K) P B →
  ∃ i j, 0 < P {x | (Host.mk K (B x) i j).clean}

/-! ### One host -/

theorem genuine_eq (d : Host) (s s' : Side) : d.genuine s s' = nativeHeight (dual d.K) (s.θ+π) s' := rfl

/-- **The fresh shores.** -/
theorem gen_of (hr : resolved d) (hS : Shr (common d) (depth d)) (hA : Arcs d.K (depth d) (field d))
    (hN : ∀ s e, boundaryValue (d.native s) e.ray (d.genuine s e)) (s s' : Side) : genuineSide d s s' :=
  ⟨hN s s', hA.read s s', hS.mono (depths hr), hS.maps (depths hr), fun _ hx => hS.nhd (depths hr) hx⟩

/-- **The arc.** -/
theorem res_of (hK : narrow d.K) (hr : resolved d) (hS : Shr (common d) (depth d)) (hA : Arcs d.K (depth d) (field d))
    (hO : active d s → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ e, (finalArc d s).run t ∈ old d e → ∃ i, (finalArc d s).throughVisit t (outD d) (d.b.arm i s)) :
    restarts d s := by
  have he := depths hr
  have hE : finalArc d s = arc d.K (depth d) (field d) s := finalArc_eq d s
  refine ⟨by rw [hE]; exact hA.start s, by rw [hE]; exact hA.finish s, fun ha => ?_⟩
  have ha' : ft (depth d) s ≠ pole := ha
  refine ⟨lau_legal hK he ha', (lau_cum hK he ha').1, (lau_cum hK he ha').2, ?_, ?_, ?_, ?_, fun t ht e => ⟨hO ha t ht e, fun hm => ?_⟩⟩
  · show (finalArc d s).Nontrivial; rw [hE]; exact hA.non s ha'
  · show (finalArc d s).Simple; rw [hE]; exact hA.simple s ha'
  · show (finalArc d s).trace ⊆ _; rw [hE]; exact hA.sub s ha'
  · show ∀ e, foot d e ∉ (finalArc d s).openTrace
    rw [hE]; exact hA.miss s ha'
  · have hm' : (finalArc d s).run t ∈ fr (depth d) e := hm
    rw [hE] at hm'
    show (((finalArc d s).part 0 t).map (common d)).recordAt 1 e
    rw [hE]
    exact hS.record he (hA.sub s ha') (hA.order s ha' e) ht hm'

theorem two_of (hc : d.clean) (hK : narrow d.K) (hS : N50_2Fin.Site d) (hr : resolved d) (hX : Sit d) (hA : Arcs d.K (depth d) (field d))
    (hN : ∀ s e, boundaryValue (d.native s) e.ray (d.genuine s e))
    (hO : ∀ s, active d s → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ e, (finalArc d s).run t ∈ old d e → ∃ i, (finalArc d s).throughVisit t (outD d) (d.b.arm i s))
    (hF : ∀ s, ∃ A, follows d s A) (s : Side) : twoShores d s :=
  have h := shr_of hX hc hr hS
  ⟨hF s, gen_of hr h hA hN s, res_of hK hr h hA (hO s)⟩

end IGBlueprint.Lib.N63_1Fin
