import IGBlueprint.Lib.N28_2TerminalChartBank

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The original distinct-pair lift suffices to take the incoming
terminal limit. The first point is a fixed interior point, so
the terminal pair stays off the diagonal. -/
theorem terminal_pair_continuity {a : Passage} {x : ℝ} {j : ℤ}
    (hIndex : a.terminalIndex x j) {K : Set ℂ} {f : ℂ→ℂ} {M : ℂ→ℂ→ℝ}
    (hM : PairLift K f M) (hx : (x:ℂ)∈K) (hK : ∀ᶠ u in late a.I,a.pos u∈K) :
    ∀ᶠ u in late a.I,Tendsto (fun v=>M (a.pos u) (a.pos v)) (late a.I)
      (𝓝 (M (a.pos u) (x:ℂ))) := by
  let S : Set (ℂ×ℂ) := {p|p.1∈K ∧ p.2∈K ∧ p.1≠p.2}
  filter_upwards [hIndex.2,hK] with u hu huK
  have hne : a.pos u≠(x:ℂ) := by
    intro he
    have h : 0<(a.pos u).im := hu.1
    rw [he,Complex.ofReal_im] at h
    exact lt_irrefl _ h
  have hP : Tendsto (fun v=>(a.pos u,a.pos v)) (late a.I) (𝓝 ((a.pos u),(x:ℂ))) :=
    tendsto_const_nhds.prodMk_nhds hIndex.1
  have hAvoid : ∀ᶠ v in late a.I,a.pos v≠a.pos u :=
    hIndex.1.eventually (isOpen_compl_singleton.mem_nhds hne.symm)
  have hPS : Tendsto (fun v=>(a.pos u,a.pos v)) (late a.I) (𝓝[S] (a.pos u,(x:ℂ))) :=
    tendsto_nhdsWithin_iff.2 ⟨hP,by
      filter_upwards [hK,hAvoid] with v hv hvn
      exact ⟨huK,hv,hvn.symm⟩⟩
  exact (hM.1 (a.pos u,(x:ℂ)) ⟨huK,hx,hne⟩).tendsto.comp hPS

/-- Exact incoming physical branch after translating the actual
wall contact to zero. The physical pair lift is transported with
both variables, retaining the unshifted absolute field branch. -/
theorem translated_terminal_bank {a b : Passage} {x T : ℝ} {j : ℤ}
    {R : ℝ→ℝ} (hI : a.I.Nonempty) (hBelow : ∀ u∈a.I,R u<T)
    (hCover : ∀ s∈a.I,∀ v∈Ioo (R s) T,∃ u∈a.I,s<u ∧ R u=v)
    {K : Set ℂ} {f : ℂ→ℂ} {M : ℂ→ℂ→ℝ} (hPos : ∀ u∈a.I,b.pos (R u)=f (a.pos u))
    (hRead : ∀ᶠ u in late a.I,a.pos u∈H ∧ a.pos u∈K ∧
      b.arg (R u) T-M (a.pos u) (x:ℂ)=((x:ℂ)-a.pos u).arg+j*fullTurn) :
    ∀ᶠ v in 𝓝[<] T,∃ w∈H,w+(x:ℂ)∈K ∧
      b.pos v=f (w+(x:ℂ)) ∧ b.arg v T-M (w+(x:ℂ)) (x:ℂ)=(-w).arg+j*fullTurn := by
  obtain ⟨s,hs,hS⟩ := (eventually_late_iff hI).1 hRead
  filter_upwards [Ioo_mem_nhdsLT (hBelow s hs)] with v hv
  obtain ⟨u,hu,hsu,he⟩ := hCover s hs v hv
  have h := hS u hu hsu
  let w := a.pos u-(x:ℂ)
  have hw : w∈H := by simpa [w,Complex.sub_im] using h.1
  refine ⟨w,hw,?_,?_,?_⟩
  · simpa [w] using h.2.1
  · simpa [w,←he] using hPos u hu
  · have hEq : -w=(x:ℂ)-a.pos u := by dsimp [w];ring
    simpa [w,hEq,←he] using h.2.2

end IGBlueprint.Lib.N28_2
