import IGBlueprint.Lib.N28_2LateChartSecants
import IGBlueprint.Lib.N28_2IncomingTerminalLimit

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The normalized terminal-index read transfers to the actual
physical incoming argument, through the continuous relative
chart lift at the two distinct boundary points. -/
theorem terminal_chart_bank {a b : Passage} {x T : ℝ} {j : ℤ}
    (hIndex : a.terminalIndex x j) (hLate : NeBot (late a.I))
    {R : ℝ→ℝ} (hr : Tendsto R (late a.I) (𝓝[<] T)) (hArc : b.localArc T)
    {M : ℂ→ℂ→ℝ}
    (hSec : ∀ᶠ u in late a.I,∀ᶠ v in late a.I,
      b.arg (R u) (R v)=a.arg u v+M (a.pos u) (a.pos v))
    (hM : ∀ᶠ u in late a.I,Tendsto (fun v=>M (a.pos u) (a.pos v))
      (late a.I) (𝓝 (M (a.pos u) (x:ℂ)))) :
    ∀ᶠ u in late a.I,b.arg (R u) T-M (a.pos u) (x:ℂ)=((x:ℂ)-a.pos u).arg+j*fullTurn := by
  letI := hLate
  obtain ⟨ε,hε,hI,hc,hi,hLift⟩ := hArc
  have hNear : ∀ᶠ u in late a.I,R u∈Ioo (T-ε) T :=
    hr.eventually (Ioo_mem_nhdsLT (sub_lt_self _ hε))
  filter_upwards [hIndex.2,hSec,hM,hNear] with u hu hS hM' hU
  let v₀ := R u
  let J := Ioo v₀ (T+ε)
  have hJ : J⊆Icc (T-ε) (T+ε) := fun v hv=>⟨hU.1.le.trans hv.1.le,hv.2.le⟩
  have hv₀ : v₀∈Icc (T-ε) (T+ε) := ⟨hU.1.le,hU.2.le.trans (le_add_of_nonneg_right hε.le)⟩
  have hTJ : T∈J := ⟨hU.2,lt_add_of_pos_right _ hε⟩
  have hRead : ContinuousOn (fun v=>b.arg v₀ v) J :=
    hLift.1.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv=>⟨hv₀,hJ hv,hv.1⟩)
  have hPhysical := ((hRead T hTJ).continuousAt (isOpen_Ioo.mem_nhds hTJ)).tendsto.comp
    (hr.mono_right nhdsWithin_le_nhds)
  have hCompare := (hu.2.add hM').congr' hS.symm
  have he := tendsto_nhds_unique hPhysical hCompare
  linarith

/-- The physical pointwise bank read holds throughout a left-hand
neighborhood whenever the actual glued chart clock covers it. -/
theorem terminal_chart_bank_physical {a b : Passage} {x T : ℝ} {j : ℤ}
    (hI : a.I.Nonempty) {R : ℝ→ℝ}
    (hBelow : ∀ u∈a.I,R u<T)
    (hCover : ∀ s∈a.I,∀ v∈Ioo (R s) T,∃ u∈a.I,s<u ∧ R u=v)
    {M : ℂ→ℂ→ℝ} {f : ℂ→ℂ}
    (hPos : ∀ u∈a.I,b.pos (R u)=f (a.pos u))
    (hRead : ∀ᶠ u in late a.I,a.pos u∈H ∧
      b.arg (R u) T-M (a.pos u) (x:ℂ)=((x:ℂ)-a.pos u).arg+j*fullTurn) :
    ∀ᶠ v in 𝓝[<] T,∃ w∈H,b.pos v=f w ∧
      b.arg v T-M w (x:ℂ)=((x:ℂ)-w).arg+j*fullTurn := by
  obtain ⟨s,hs,hS⟩ := (eventually_late_iff hI).1 hRead
  filter_upwards [Ioo_mem_nhdsLT (hBelow s hs)] with v hv
  obtain ⟨u,hu,hsu,he⟩ := hCover s hs v hv
  have h := hS u hu hsu
  exact ⟨a.pos u,h.1,he ▸ hPos u hu,he ▸ h.2⟩

end IGBlueprint.Lib.N28_2
