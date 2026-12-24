import IGBlueprint.Lib.N53_3FinMeL
import IGBlueprint.Lib.N53_3FinMeE
import IGBlueprint.Lib.N53_3FinMeF

/-!
# Node 53.3: the view of the disk is read from the record

`good_ae`: the lift `Λ` of the past in spherical area at almost every visit. `read_v`, `read_w`: the two marks. **`measStep : MeasStep`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_3Fin

open scoped IGBlueprint.Lib.N46_2Fin
namespace Me

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)
open IGBlueprint.Lib.N29_5Fin (pk continuous_pk)
open IGBlueprint.Lib.N53_2Fin (imp)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {i : ℕ} {o : WPField p.r → OuterView}

/-- The lift of the past at one visit. -/
def Good (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (i : ℕ) (h : WPField p.r) (Λ : ℝ → ℂ) : Prop :=
  ∃ T φ ψ S S' q l x₀ l₀ h₀ τ, Sit G (cutAt K G p z i h) T φ ψ S S' q l x₀ l₀ h₀ ∧
    Tr ((lowVisits K G p z).past h i).sPath (((lowVisits K G p z).past h i).sTime 1) S x₀ τ ∧ Λ = fun a => S (τ a)

theorem good_ae (E : Env K G p z) (i : ℕ) : ∃ Λ : WPField p.r → ℝ → ℂ, ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i, Good K G p z i h (Λ h) := by
  refine ⟨fun h => Classical.epsilon (Good K G p z i h), (sit_ae E i).mono fun h h1 => Classical.epsilon_spec ?_⟩
  obtain ⟨T, φ, ψ, S, S', q, l, x₀, l₀, h₀, H, a1, a2, a3, τ, a4, a5, a6, a7, a8⟩ := h1
  exact ⟨_, T, φ, ψ, S, S', q, l, x₀, l₀, h₀, τ, H, ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, rfl⟩

/-- The lifted past from the lift. -/
def Cl (Λ : ℝ → ℂ) (A : ℝ) : Set Sph := closure ((fun r : ℚ => pt (pk (Λ r))) '' {r : ℚ | 0 < (r : ℝ) ∧ (r : ℝ) < A})

/-- The past in the plane from the path in area. -/
def Cp (γ : ℝ → Sph) (a : ℝ) : Set Sph := closure ((fun r : ℚ => γ r) '' {r : ℚ | 0 < (r : ℝ) ∧ (r : ℝ) < a})

/-- **The lifted past is read.** -/
theorem read_seen (E : Env K G p z) (ho : IsView K G p z i o) {Λ : WPField p.r → ℝ → ℂ}
    (hΛ : ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i, Good K G p z i h (Λ h)) (x : ℝ) :
    Evt ((lowVisits K G p z).event (wpField p.r) i) (record' (lowVisits K G p z) i)
      fun h => imp (o h).f (o h).time x ∈ Cl (Λ h) (((lowVisits K G p z).past h i).sTime 1) := by
  obtain ⟨hA, hγ⟩ := read_path E i
  have h1 : ∀ r : ℝ, Recovers ((lowVisits K G p z).event (wpField p.r) i) (record' (lowVisits K G p z) i)
      fun h => if 0 < r ∧ r < ((lowVisits K G p z).past h i).sTime 1 then Λ h r else 0 := by
    refine read_lift hγ hA (read_lab E i) (hΛ.mono ?_) (hΛ.mono ?_)
    · rintro h ⟨T, φ, ψ, S, S', q, l, x₀, l₀, h₀, τ, H, R, -⟩; exact R.cont
    · rintro h ⟨T, φ, ψ, S, S', q, l, x₀, l₀, h₀, τ, H, R, e⟩
      rw [e]
      exact ⟨H.cfg.era.one.cS.comp_continuousOn R.tcont, by simp only [R.last]; exact H.fin, fun t ht => R.val t ht⟩
  refine Evt.congr (E := fun h => ∀ n : ℕ, ∃ r : ℚ, (0 < (r : ℝ) ∧ (r : ℝ) < ((lowVisits K G p z).past h i).sTime 1) ∧
    dist (imp (o h).f (o h).time x) (pt (pk (if 0 < (r : ℝ) ∧ (r : ℝ) < ((lowVisits K G p z).past h i).sTime 1 then Λ h r else 0))) < 1 / ((n : ℝ) + 1)) ?_
    (ae_of_all _ fun h => ?_)
  · refine Evt.all fun n => Evt.ex fun r => Evt.and (Evt.and (Evt.const _) (evt_lt (Recovers.cst hA.1 (r : ℝ)) hA)) ?_
    refine evt_mem (Recovers.pair (read_imp E ho x) (h1 r)) (C := {q : Sph × ℂ | dist q.1 (pt (pk q.2)) < 1 / ((n : ℝ) + 1)}) ?_
    refine measurableSet_lt ?_ measurable_const
    exact measurable_fst.dist ((OnePoint.continuous_coe.comp continuous_pk).measurable.comp measurable_snd)
  · unfold Cl
    rw [close_iff]
    refine forall_congr' fun n => exists_congr fun r => and_congr_right fun hr => ?_
    rw [ite_eq_left hr]

/-- **The past in the plane is read.** -/
theorem read_vis (E : Env K G p z) (ho : IsView K G p z i o) (a x : ℝ) :
    Evt ((lowVisits K G p z).event (wpField p.r) i) (record' (lowVisits K G p z) i)
      fun h => (o h).f (cpt x) ∈ Cp ((lowVisits K G p z).past h i).sPath a := by
  obtain ⟨hA, hγ⟩ := read_path E i
  refine Evt.congr (E := fun h => ∀ n : ℕ, ∃ r : ℚ, (0 < (r : ℝ) ∧ (r : ℝ) < a) ∧
    dist ((o h).f (cpt x)) (((lowVisits K G p z).past h i).sPath r) < 1 / ((n : ℝ) + 1)) ?_ (ae_of_all _ fun h => close_iff)
  refine Evt.all fun n => Evt.ex fun r => Evt.and (Evt.const _) ?_
  refine evt_mem (Recovers.pair (read_bdry E ho x) (Recovers.mp hγ (measurable_pi_apply (r : ℝ)))) (C := {q : Sph × Sph | dist q.1 q.2 < 1 / ((n : ℝ) + 1)}) ?_
  exact measurableSet_lt (measurable_fst.dist measurable_snd) measurable_const

theorem turn_len (v x : ℝ) : (x < v + fullTurn) = (x - fullTurn < v) := propext ⟨fun h => by linarith, fun h => by linarith⟩

/-- **The second mark is read.** -/
theorem read_v (E : Env K G p z) (ho : IsView K G p z i o) :
    Recovers ((lowVisits K G p z).event (wpField p.r) i) (record' (lowVisits K G p z) i) fun h => (o h).v := by
  obtain ⟨Λ, hΛ⟩ := good_ae E i
  refine rec_real (read_self E i).1 fun b => ?_
  refine Evt.congr (E := fun h => ∃ p' r : ℚ, (p' < r ∧ (p' : ℝ) < (b : ℝ)) ∧ ∀ x : ℚ, p' < x ∧ x < r →
    imp (o h).f (o h).time x ∈ Cl (Λ h) (((lowVisits K G p z).past h i).sTime 1)) ?_ ?_
  · exact Evt.ex fun p' => Evt.ex fun r => Evt.and (Evt.const _) (Evt.all fun x => Evt.imp (Evt.const _) (read_seen E ho hΛ x))
  · filter_upwards [hΛ, ho] with h ⟨T, φ, ψ, S, S', q, l, x₀, l₀, h₀, τ, H, R, e⟩ hv
    have h1 : Cl (Λ h) (((lowVisits K G p z).past h i).sTime 1) = Pk S x₀ := by rw [e]; exact (Pk_closure H hv R).symm
    rw [h1]; exact v_iff H hv b

/-- **The first mark is read.** -/
theorem read_w (E : Env K G p z) (ho : IsView K G p z i o) :
    Recovers ((lowVisits K G p z).event (wpField p.r) i) (record' (lowVisits K G p z) i) fun h => (o h).w := by
  obtain ⟨Λ, hΛ⟩ := good_ae E i
  have hX := (read_self E i).1
  have hv' := read_v E ho
  have hA := (read_path E i).1
  have hin : ∀ x : ℚ, Evt ((lowVisits K G p z).event (wpField p.r) i) (record' (lowVisits K G p z) i)
      fun h => (o h).v < (x : ℝ) ∧ (x : ℝ) < (o h).v + fullTurn := fun x => by
    simp only [turn_len]
    exact Evt.and (evt_lt hv' (Recovers.cst hX (x : ℝ))) (evt_lt (Recovers.cst hX ((x : ℝ) - fullTurn)) hv')
  refine rec_real hX fun b => ?_
  refine Evt.congr (E := fun h => ∃ a : ℚ, (0 < (a : ℝ) ∧ (a : ℝ) < ((lowVisits K G p z).past h i).sTime 1) ∧
    (∃ x : ℚ, ((o h).v < x ∧ (x : ℝ) < (o h).v + fullTurn) ∧ ¬ (o h).f (cpt x) ∈ Cp ((lowVisits K G p z).past h i).sPath a) ∧
      ∃ b' : ℚ, (b' : ℝ) < (b : ℝ) ∧ ∀ x : ℚ, ((o h).v < x ∧ (x : ℝ) < (o h).v + fullTurn) →
        ¬ (o h).f (cpt x) ∈ Cp ((lowVisits K G p z).past h i).sPath a → x < b') ?_ ?_
  · refine Evt.ex fun a => Evt.and (Evt.and (Evt.const _) (evt_lt (Recovers.cst hX (a : ℝ)) hA)) (Evt.and ?_ ?_)
    · exact Evt.ex fun x => Evt.and (hin x) (read_vis E ho a x).not
    · exact Evt.ex fun b' => Evt.and (Evt.const _) (Evt.all fun x => Evt.imp (hin x) (Evt.imp (read_vis E ho a x).not (Evt.const _)))
  · filter_upwards [hΛ, ho] with h ⟨T, φ, ψ, S, S', q, l, x₀, l₀, h₀, τ, H, R, _⟩ hv
    refine (w_iff H hv R b).trans (exists_congr fun a => and_congr_right fun ha => ?_)
    rw [phy_closure R ⟨ha.1, ha.2.le⟩]
    rfl

end Me

/-- **The view is read from the record.** -/
theorem measStep : MeasStep := by
  intro K G p z E i o ho
  exact Me.Recovers.cg (IGBlueprint.Lib.N30_4Fin.Recovers.pair (Me.read_time E ho) (IGBlueprint.Lib.N30_4Fin.Recovers.pair (Me.read_w E ho)
    (IGBlueprint.Lib.N30_4Fin.Recovers.pair (Me.read_v E ho) (Me.read_map E ho)))) (ae_of_all _ fun _ => rfl)

end IGBlueprint.Lib.N53_3Fin
