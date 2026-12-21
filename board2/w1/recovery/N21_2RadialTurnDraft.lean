import IGBlueprint.Lib.N21_2Inward
import IGBlueprint.Lib.N21_1PairCanonicalLaw
import IGBlueprint.Lib.N20_1R

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N20_1R

/-- Shift both raw lifted angles of a one-force path by the same turn,
retaining the zero-padded unused force coordinates. -/
def turnRadial (c : ℝ) (r : Radial) : Radial :=
  ⟨fun t=>r.W t+c,(Sh c r).V,r.life⟩

theorem turnRadial_G (c : ℝ) (r : Radial) (k : ℤ) : G (turnRadial c r) k=G r k := by
  funext t
  simp [G,turnRadial,Sh]
  ring

theorem turnRadial_solves {q μ w v ρ c : ℝ} {k : ℤ} {r : Radial} {B : Angle}
    (h : r.solves q μ (a1 w v ρ k) B) :
    (turnRadial c r).solves q μ (a1 (w+c) (v+c) ρ k) B := by
  rw [solves_iff] at h ⊢
  unfold NF at h ⊢
  rw [turnRadial_G]
  obtain ⟨⟨hW,hV,hpad,hfrozen⟩,heq⟩ := h
  refine ⟨⟨hW.add continuous_const,?_,?_,?_⟩,?_⟩
  · intro i
    by_cases hi : i=0
    · subst i
      exact (hV 0).add continuous_const
    · simpa only [turnRadial,Sh,if_neg hi] using hV i
  · intro i hi
    simpa only [turnRadial,Sh,if_neg (show i≠0 by omega)] using hpad i hi
  · intro t ht
    have h := hfrozen t ht
    refine ⟨by simpa only [turnRadial] using congrArg (fun x : ℝ=>x+c) h.1,?_⟩
    intro i
    by_cases hi : i=0
    · subst i
      simpa [turnRadial,Sh] using congrArg (fun x : ℝ=>x+c) (h.2 0)
    · simpa only [turnRadial,Sh,if_neg hi] using h.2 i
  · intro t ht
    obtain ⟨ha,hb,⟨hc,hd⟩,he⟩ := heq t ht
    refine ⟨ha,hb,⟨hc,?_⟩,?_⟩
    · simp [turnRadial,Sh] at ⊢ hd
      linarith
    · change r.W t+c=w+c+Real.sqrt q*B t+q*μ*t-ρ*cotInt (G r k) t/2
      linarith

theorem measurable_turnRadial (c : ℝ) : Measurable (turnRadial c) := by
  have hm := RadTransfer.measurable_obs
  apply measurable_comap_iff.2
  have hcont (r : Radial) : (Continuous (turnRadial c r).W ∧ ∀ i,Continuous ((turnRadial c r).V i)) ↔
      (Continuous r.W ∧ ∀ i,Continuous (r.V i)) := by
    constructor
    · intro h
      refine ⟨?_,?_⟩
      · have h' := h.1.sub (continuous_const (y:=c))
        simpa only [turnRadial,Pi.sub_def,add_sub_cancel_right] using h'
      · intro i
        by_cases hi : i=0
        · subst i
          have h' := (h.2 0).sub (continuous_const (y:=c))
          simpa only [turnRadial,Sh,ite_true,Pi.sub_def,add_sub_cancel_right] using h'
        · simpa only [turnRadial,Sh,if_neg hi] using h.2 i
    · intro h
      refine ⟨h.1.add continuous_const,?_⟩
      intro i
      by_cases hi : i=0
      · subst i
        exact (h.2 0).add continuous_const
      · simpa only [turnRadial,Sh,if_neg hi] using h.2 i
  change Measurable (fun r : Radial=>((turnRadial c r).W,(turnRadial c r).V,(turnRadial c r).life,
    decide (Continuous (turnRadial c r).W∧∀ i,Continuous ((turnRadial c r).V i))))
  simp only [hcont]
  refine (Measurable.of_eval fun t=>((measurable_pi_apply t).comp hm.fst).add_const c).prodMk ?_
  exact ((RadTransfer.measurable_obs.comp (measurable_Sh c)).snd.fst).prodMk hm.snd.snd

theorem turnRadial_radialLaw {q μ w v ρ c : ℝ} {k : ℤ} {ν : Measure Radial}
    (h : RadialLaw q μ (a1 w v ρ k) ν) :
    RadialLaw q μ (a1 (w+c) (v+c) ρ k) (ν.map (turnRadial c)) := by
  obtain ⟨e,F,X,B,hs,hl⟩ := h
  refine ⟨e,F,turnRadial c ∘ X,B,⟨hs.1,(measurable_turnRadial c).comp hs.2.1,hs.2.2.1,?_ ,?_⟩,?_⟩
  · intro t
    let H (p : (ℝ≥0→ℝ)×(ℕ→ℝ≥0→ℝ)×ℝ≥0∞) :=
      (fun u=>p.1 u+c,fun i u=>if i=0 then p.2.1 0 u+c else p.2.1 i u,p.2.2)
    have hV (i : ℕ) (u : ℝ≥0) : Measurable (fun p : (ℝ≥0→ℝ)×(ℕ→ℝ≥0→ℝ)×ℝ≥0∞=>
        if i=0 then p.2.1 0 u+c else p.2.1 i u) := by
      by_cases hi : i=0
      · simp only [hi,ite_true]
        have hm : Measurable (fun p : (ℝ≥0→ℝ)×(ℕ→ℝ≥0→ℝ)×ℝ≥0∞=>p.2.1 0 u) := (measurable_pi_apply u).comp ((measurable_pi_apply 0).comp measurable_snd.fst)
        exact hm.add_const c
      · simp only [ite_eq_right hi]
        exact (measurable_pi_apply u).comp ((measurable_pi_apply i).comp measurable_snd.fst)
    have hH : Measurable H := (Measurable.of_eval fun u=>((measurable_pi_apply u).comp measurable_fst).add_const c).prodMk
      ((Measurable.of_eval fun i=>Measurable.of_eval (hV i)).prodMk measurable_snd.snd)
    have hEq : (fun ω=>(turnRadial c (X ω)).past t)=H ∘ fun ω=>(X ω).past t := by
      funext ω
      simp only [turnRadial,Sh,Radial.past,H,Function.comp_apply,Prod.mk.injEq,true_and,and_true]
      refine ⟨?_,rfl⟩
      funext i u
      by_cases hi : i=0 <;> simp [hi]
    change Measurable[F t] (fun ω=>(turnRadial c (X ω)).past t)
    rw [hEq]
    exact hH.comp (hs.2.2.2.1 t)
  · exact hs.2.2.2.2.mono fun ω hw=>turnRadial_solves hw
  · refine ⟨(measurable_turnRadial c).comp_aemeasurable hl.1,?_⟩
    rw [← hl.2,Measure.map_map (measurable_turnRadial c) hs.2.1]

end IGBlueprint.Lib.N21_2
