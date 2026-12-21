import IGBlueprint.Lib.N28_2ActualLocalArc
import IGBlueprint.Lib.N28_2LoopCover
import IGBlueprint.Lib.N29_1V

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- The single plane sample in representsReturns has the actual
aligned entrance lift, including the simultaneous finite-loop chain
from 28.1. Its complete live log line has the prescribed deck. -/
theorem ae_plane_sample_geometry {Ω : Type*} [MeasurableSpace Ω] {p : Seed}
    (hp : p.good) (hk : p.q < 4) (hcut : p.ρ < avoid p.q)
    {b : Background} (hb : b.U = ⊤) {P : Measure Ω} {θ : ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Ray}
    (hs : RaySample b p P 0 θ h γ) :
    ∀ᵐ x ∂P, ∃ e : PlaneRay, LogProps e ∧ Continuous e.tipLog ∧ e.generated ∧
      (∀ L T : ℝ, ∃ n : ℕ, ∃ c : ℕ → ℝ, c 0 < min L T ∧ e.clean (c 0) ∧ c n≤T ∧
        (∀ i<n,e.nextLoop (c i) (c (i+1))) ∧ (∀ i≤n,e.intervalRule (c i)) ∧ InjOn e.η (Icc (c n) T)) ∧
      ∃ i : ℤ, γ x = (e.addIndex i).sequence := by
  have hQ := (ae_logProps hp hk).and ((ae_continuous_tipLog hp hk).and
    (((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ h => h.1).and
      (ae_finite_clean_chain (n28_1 p hp hk hcut))))
  have hsam := hs.2.2
  simp only [hb,if_pos] at hsam
  obtain ⟨e,hLaw,hAlign⟩ := hsam
  have hEntrance := ae_entrance_fst hp hQ
  rw [← hLaw.2] at hEntrance
  have hActual := ae_of_ae_map hLaw.1 hEntrance
  filter_upwards [hActual,hAlign] with x hx ha
  obtain ⟨i,_,hi⟩ := ha
  exact ⟨e x,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2,i,hi⟩

/-- Under the actual aligned plane representation, every projected
live visit is a local arc and the physical clock is continuous. -/
theorem plane_passage_geometry {e : PlaneRay} (he : LogProps e) (hc : Continuous e.tipLog)
    {U : Window} (hU : U=⊤) (p : Seed) (θ : ℝ) (i j : ℤ) :
    let a := Passage.fromRay U 0 (e.addIndex i).sequence p θ j
    a.I = univ ∧ Continuous a.pos ∧ ∀ t, a.localArc t := by
  subst U
  let a := Passage.logLine ⊤ (e.addIndex i).sequence p θ j
  have hL := isLine_logLine he hc i j p θ
  have hProper : ProperLine a.pos := ⟨hL.2.1,hL.2.2.1,hL.2.2.2.1,hL.2.2.2.2⟩
  change (a.project 0).I = univ ∧ Continuous (a.project 0).pos ∧ ∀ t,(a.project 0).localArc t
  exact ⟨hL.1,(Complex.continuous_exp.comp hProper.cont).add continuous_const,
    fun t => project_localArc_of_logSecants hL.1 hProper rfl 0 t⟩

end IGBlueprint.Lib.N28_2
