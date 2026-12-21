import IGBlueprint.Lib.N27_5RepresentedPull
import IGBlueprint.Lib.N27_5PhysicalPhase
import IGBlueprint.Lib.N22_1SeamCutoffs

/-! Choose the actual compactly supported grounded plateau first.
The protected physical opening shrinks into its plateau-one
neighborhood, so the actual Green potential of the centered mean
has its genuine odd correction across that individual bank. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Classical N25Bank
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N27_5CenteredGroundedBank
open N27_5PhysicalOpening N27_5OpeningBoundaryRead N27_5GroundedBank N22_1 N21_3

/-- The centered coordinate is the physical chart minus its seed
translation, identically on its full domain. -/
theorem center_eq (e : PlaneRay) (q : ℝ) (z₀ : ℂ) (o : Opening) :
    physical e q 0 o=(fun w=>physical e q z₀ o w-z₀) := by
  funext w
  simp [physical]

/-- The original centered grounded record has an actual harmonic
representative on its full survivor with the genuine odd remainder
on a smaller protected opening. -/
theorem exists_centered_bank {e : PlaneRay} {q ρ : ℝ} {z₀ : ℂ} {S : Set ℂ}
    (hf : reciprocalDisk (e.trace q) q (e.inv q)) (hK : IsCompact (e.trace q))
    (P : Protected e q z₀ ρ S) {U A : Window}
    (hUne : (points U).Nonempty) (hU : ZBAdmissible U) (hAU : A≤U)
    (hA : points A=points U\\e.trace q) (hKU : e.trace q⊆points U)
    (hMapU : ∀ w∈S,w-z₀∈points U)
    (hOwn : Disjoint ((fun w : ℂ=>w+z₀) '' e.trace q) S)
    (p : Seed) {m : ℂ→ℝ} (hm : Harmonic (points U) m) {M : Fld U}
    (hM : e.grounded p m q M) :
    ∃ g : ℂ→ℝ,Harmonic (points A) g ∧ Represents M (points A) g ∧
      ∃ r>0,r<3*P.o.R ∧ OddAcrossHyp[r,(g-e.mean p q)∘physical e q 0 P.o] := by
  obtain ⟨δ,hδ,hδU⟩ := hK.exists_thickening_subset_open U.isOpen hKU
  obtain ⟨ψ,hψ,_,_⟩ := exists_supported_seam_plateau hK subset_rfl (half_pos hδ)
    (half_lt_self hδ) hδU
  obtain ⟨V,hVo,hKV,hOne⟩ := hψ.2.2.2
  let f := physical e q 0 P.o
  have hLaunch : e.η q∈V := hKV (Or.inr ⟨q,le_rfl,rfl⟩)
  have hLim : Tendsto f (𝓝[H] (0:ℂ)) (𝓝 (e.η q)) := by
    rw [show f=(fun w=>physical e q z₀ P.o w-z₀) from center_eq e q z₀ P.o]
    simpa using P.launch_limit.sub (tendsto_const_nhds (x:=z₀))
  obtain ⟨ε,hε,hεV⟩ := Metric.mem_nhdsWithin_iff.1 (hLim.eventually (hVo.mem_nhds hLaunch))
  let r := min (3*P.o.R) ε/2
  have hr₀ : 0<3*P.o.R := by linarith [P.valid.2.1]
  have hr : 0<r := half_pos (lt_min hr₀ hε)
  have hrR : r<3*P.o.R := (half_lt_self (lt_min hr₀ hε)).trans_le (min_le_left _ _)
  have hrε : r<ε := (half_lt_self (lt_min hr₀ hε)).trans_le (min_le_right _ _)
  have hSub : halfDisk r⊆halfDisk (3*P.o.R) := fun w hw=>⟨hw.1,ball_subset_ball hrR.le hw.2⟩
  have hDiff : DifferentiableOn ℂ f (halfDisk r) := by
    rw [show f=(fun w=>physical e q z₀ P.o w-z₀) from center_eq e q z₀ P.o]
    exact (P.diff.mono hSub).sub_const _
  have hInj : InjOn f (halfDisk r) := by
    intro u hu v hv he
    apply P.inj (hSub hu) (hSub hv)
    exact sub_right_inj.1 (by simpa [f,center_eq e q z₀ P.o] using he)
  have hMap : MapsTo f (halfDisk r) (points A) := by
    intro w hw
    have hS := P.maps (hSub hw)
    rw [hA,show f w=physical e q z₀ P.o w-z₀ from congrFun (center_eq e q z₀ P.o) w]
    refine ⟨hMapU _ hS,?_⟩
    intro hHit
    exact Set.disjoint_left.1 hOwn ⟨physical e q z₀ P.o w-z₀,hHit,sub_add_cancel _ _⟩ hS
  have hBank : BankChartHyp[points A,r,f] := by
    refine ⟨hr,hDiff,hInj,hMap,?_⟩
    intro t ht K' hK' hK'c
    have hz : 0<P.target.im := by
      rcases P.target_mem with he|he
      · rw [he];simp
      · rw [mem_singleton_iff] at he;rw [he];simp
    obtain ⟨y,hy,hY⟩ := physical_real_limit hf hK 0 (-e.U q) (-(e.U q+e.X q)) ρ
      P.target (N27_5SmallOpening.radius P.index) P.anchor t hz
    have hyTrace : y∈e.trace q := by simpa using hy
    have hNot : y∉K' := fun h=>((hA ▸ hK' h).2 hyTrace)
    have hY' : Tendsto f (𝓝[H] (t:ℂ)) (𝓝 y) := P.o_eq.symm ▸ hY
    exact (hY'.eventually (hK'c.isClosed.isOpen_compl.mem_nhds hNot)).filter_mono
      (nhdsWithin_mono _ inter_subset_left)
  have hFlat : ∀ u∈f '' halfDisk r,ψ u=1 := by
    rintro _ ⟨w,hw,rfl⟩
    exact hOne (hεV ⟨ball_subset_ball hrε.le hw.2,hw.1⟩)
  obtain ⟨g,hg,hRep,hOdd⟩ := grounded_bank_oddAcross p q hUne hU hAU hA hm hK hKU hψ hM hBank hFlat
  exact ⟨g,hg,hRep,r,hr,hrR,hOdd⟩

end IGBlueprint.Lib.N27_5CenteredGroundedBank

#print axioms IGBlueprint.Lib.N27_5CenteredGroundedBank.exists_centered_bank
