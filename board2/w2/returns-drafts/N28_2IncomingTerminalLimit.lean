import IGBlueprint.Lib.N28_2LateBankFilter
import IGBlueprint.Lib.N28_2ContactBranches

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Transport the original terminal-index predicate to the actual
live physical contact. First hold an incoming source clock fixed,
then take the second clock to the landing. The complete carried
relative secant correction is retained, rather than choosing an
argument representative at the limiting contact. -/
theorem incoming_terminal_secant_transfer {a b : Passage} {x t : ℝ} {j : ℤ}
    (hIndex : a.terminalIndex x j) (hLate : NeBot (late a.I))
    (r : ℝ→ℝ) (hr : Tendsto r (late a.I) (𝓝[<] t))
    (hArc : b.localArc t) {F : Flattening} (hF : PairLift univ F.F F.L)
    (D : ℝ→ℝ→ℝ) (d : ℝ→ℝ)
    (hRel : ∀ᶠ u in late a.I,∀ᶠ v in late a.I,
      F.angle b (r u) (r v)=a.arg u v+D u v)
    (hD : ∀ᶠ u in late a.I,Tendsto (D u) (late a.I) (𝓝 (d u))) :
    ∀ᶠ u in late a.I,
      F.angle b (r u) t=((x:ℂ)-a.pos u).arg+j*fullTurn+d u := by
  letI := hLate
  obtain ⟨ε,hε,hI,hc,hi,hSec⟩ := hArc
  have hNear : ∀ᶠ u in late a.I,r u∈Ioo (t-ε) t :=
    hr.eventually (Ioo_mem_nhdsLT (sub_lt_self _ hε))
  filter_upwards [hIndex.2,hRel,hD,hNear] with u hu hRel' hD' hNear'
  let v₀ := r u
  let J := Ioo v₀ (t+ε)
  have hJ : J⊆Icc (t-ε) (t+ε) := fun v hv=>⟨hNear'.1.le.trans hv.1.le,hv.2.le⟩
  have hv₀ : v₀∈Icc (t-ε) (t+ε) := ⟨hNear'.1.le,
    hNear'.2.le.trans (le_add_of_nonneg_right hε.le)⟩
  have htJ : t∈J := ⟨hNear'.2,lt_add_of_pos_right _ hε⟩
  have hArg : ContinuousOn (fun v=>b.arg v₀ v) J :=
    hSec.1.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv=>⟨hv₀,hJ hv,hv.1⟩)
  have hLift : ContinuousOn (fun v=>F.L (b.pos v₀) (b.pos v)) J :=
    hF.1.comp (continuousOn_const.prodMk (hc.mono hJ))
      (fun v hv=>⟨mem_univ _,mem_univ _,hi.ne hv₀ (hJ hv) hv.1.ne⟩)
  have hCont : ContinuousAt (fun v=>F.angle b v₀ v) t :=
    ((hArg.add hLift) t htJ).continuousAt (isOpen_Ioo.mem_nhds htJ)
  have hPhysical : Tendsto (fun v=>F.angle b (r u) (r v)) (late a.I)
      (𝓝 (F.angle b (r u) t)) := hCont.tendsto.comp (hr.mono_right nhdsWithin_le_nhds)
  exact tendsto_nhds_unique hPhysical ((hu.2.add hD').congr' hRel'.symm)

end IGBlueprint.Lib.N28_2
