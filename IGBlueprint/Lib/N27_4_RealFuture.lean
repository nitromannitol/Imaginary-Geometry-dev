import IGBlueprint.Lib.N27_4StageRestart
import IGBlueprint.Lib.N27_4TwoSlitChain
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N4_3Start

/-!
# Node 27.4: the future of a simple chord after a positive time

The lifted future starts at zero, stays in the closed half plane, is simple, and each of its finite
nonzero points lies in the open half plane and opens to a later point of the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar)

theorem fromTime_injective {R : Stage} (hi : Function.Injective R.η) (hl : R.life = ⊤) :
    ∀ u v : unitInterval, R.fromTime u = R.fromTime v → u = v := by
  have hlt : ∀ u : unitInterval, (u : ℝ) < 1 →
      R.fromTime u = pt (R.η ((u : ℝ) / (1 - (u : ℝ))).toNNReal) := fun u hu => if_pos hu
  have hge : ∀ u : unitInterval, ¬ (u : ℝ) < 1 → R.fromTime u = pole := fun u hu => by
    have h1 : R.fromTime u = R.endPoint := if_neg hu
    exact h1.trans (if_pos hl)
  intro u v h
  by_cases hu : (u : ℝ) < 1 <;> by_cases hv : (v : ℝ) < 1
  · rw [hlt u hu, hlt v hv] at h
    have h1 := hi (OnePoint.coe_injective h)
    have h2 : (0 : ℝ) < 1 - u := by linarith
    have h3 : (0 : ℝ) < 1 - v := by linarith
    have h4 := (Real.toNNReal_eq_toNNReal_iff (div_nonneg u.2.1 h2.le) (div_nonneg v.2.1 h3.le)).1 h1
    rw [div_eq_div_iff h2.ne' h3.ne'] at h4
    exact Subtype.ext (by linarith)
  · rw [hlt u hu, hge v hv] at h
    exact absurd h (OnePoint.coe_ne_infty _)
  · rw [hge u hu, hlt v hv] at h
    exact absurd h.symm (OnePoint.coe_ne_infty _)
  · exact Subtype.ext ((le_antisymm u.2.2 (not_lt.1 hu)).trans (le_antisymm v.2.2 (not_lt.1 hv)).symm)

/-- A real tip cannot open to a point off the hull, so a tip that does lies in the open half plane. -/
theorem unzip_of_ext {S : Stage} (hg : S.generated) (hW : Continuous S.W) (h0 : S.W 0 = 0)
    (hl : S.life = ⊤) {s : ℝ≥0} {ζ q : ℂ} (hζ : ζ ∈ Hbar)
    (hq : q ∈ H \ InteractingSLE.fillH (S.track s))
    (he : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv S.toDrive.realDriver s) ζ = q) :
    ζ ∈ H ∧ S.unzip s ζ = q := by
  let V : ℝ → ℝ := S.toDrive.realDriver
  have hV : Continuous V := hW.comp continuous_real_toNNReal
  have hV0 : V 0 = 0 := by
    change S.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, h0]
  have hγ : IsLoewnerTrace V (fun u : ℝ => S.η u.toNNReal) :=
    isLoewnerTrace_of_isGeneratingTrace (hl ▸ hg.1)
  have hhull : QuantumZipper.fwdHull V (s : ℝ) = InteractingSLE.fillH (S.track s) :=
    Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg.1 (alive_of_life_top hl s)
  have hq' : q ∈ QuantumZipper.H \ QuantumZipper.fwdHull V (s : ℝ) := by
    rw [hhull]
    exact hq
  have hz : QuantumZipper.fwdMap V s q ∈ QuantumZipper.H :=
    QuantumZipper.FwdHolo.mapsTo_fwdMap hV s.coe_nonneg hq'
  have hzi : extendFrom QuantumZipper.H (QuantumZipper.fwdMapInv V s) (QuantumZipper.fwdMap V s q) = q := by
    rw [WangWu.extendFrom_fwdMapInv_eq hV hV0 s.coe_nonneg hz]
    exact QuantumZipper.RS.fwdMapInv_fwdMap hV hV0 s.coe_nonneg hq'
  have him : ζ ∈ QuantumZipper.H := by
    refine lt_of_le_of_ne (show 0 ≤ ζ.im from hζ) fun h => ?_
    exact (hγ.fiber_hyps hV hV0 s.coe_nonneg).2.2.2 ζ h.symm ⟨_, hz, hzi.trans he.symm⟩
  refine ⟨him, ?_⟩
  show QuantumZipper.fwdMapInv V s ζ = q
  rw [← WangWu.extendFrom_fwdMapInv_eq hV hV0 s.coe_nonneg him]
  exact he

theorem stage_liftedFuture_points {S : Stage} {s : ℝ≥0}
    (hS : S.generated ∧ Continuous S.W ∧ S.W 0 = 0 ∧ S.life = ⊤ ∧
      S.path.Simple ∧ halfChord S.path ∧ MapsTo S.path.run (Ioo 0 1) half)
    (hs : 0 < s) :
    let c := S.liftedFuture s
    c.start = pt 0 ∧ c.trace ⊆ closure half ∧ c.Simple ∧
      ∀ p ∈ c.trace, p ≠ pt 0 → p ≠ pole →
        ∃ z ∈ H, pt z = p ∧ ∃ t > s, S.unzip s z = S.η t := by
  obtain ⟨hg, hW, h0, hl, hsi, hch, hint⟩ := hS
  obtain ⟨R, hRg, -, hRp, hR0, hRH, hRe⟩ := N27_4StageRestart.exists_restart hg hW h0 hl hs
  have hηi := eta_injective_of_simple hg hW h0 hl hsi
  have hRi : Function.Injective R.η := fun u v h => by
    have h1 : S.η (s + u) = S.η (s + v) := (hRe u).symm.trans ((congrArg _ h).trans (hRe v))
    exact add_left_cancel (hηi h1)
  have hRl : R.life = ⊤ := by
    by_contra hne
    have hle : R.life ≤ ((R.life.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_add, ENNReal.coe_toNNReal hne]
      exact le_self_add
    exact (lt_add_one R.life.toNNReal).ne' (hRi (hRg.2.2.1 _ hle))
  have hgood := PathMeasurable.good_of_generated hRg
  have hval : ∀ u : unitInterval, PathMeasurable.raw R u = R.fromTime u := fun u => by
    rw [PathMeasurable.raw_apply, if_pos hgood]
  have hpath : S.liftedFuture s = Curve.ofRaw (PathMeasurable.raw R) :=
    hRp.trans (PathMeasurable.path_eq_raw hgood)
  intro c
  have hcp : c = Curve.ofRaw (PathMeasurable.raw R) := hpath
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (S.liftedFuture s).start = pt 0
    rw [hRp, N4_3Start.path_start hRg]
    show pt ((0 : ℝ) : ℂ) = pt 0
    rw [Complex.ofReal_zero]
  · rw [hcp]
    exact N3_2.trace_raw hRg
  · rw [hcp]
    refine N4_5B.simple_ofRaw fun u v h => ?_
    rw [hval, hval] at h
    exact fromTime_injective hRi hRl u v h
  · intro p hp hp0 hpo
    rw [hcp, N4_1.trace_ofRaw] at hp
    obtain ⟨u, rfl⟩ := hp
    have hu : (u : ℝ) < 1 := by
      by_contra h
      have h1 : R.fromTime u = R.endPoint := if_neg h
      exact hpo ((hval u).trans (h1.trans (if_pos hRl)))
    let r : ℝ≥0 := ((u : ℝ) / (1 - (u : ℝ))).toNNReal
    have hr : PathMeasurable.raw R u = pt (R.η r) := (hval u).trans (if_pos hu)
    have hr0 : 0 < r := by
      refine pos_iff_ne_zero.2 fun h => hp0 ?_
      rw [hr, h, hR0]
    have hlt : s < s + r := lt_add_of_pos_right s hr0
    have hmem := tail_subset_compl_fillH hg hW h0 hl hsi hch hint (s + r) hlt
    obtain ⟨hH, hun⟩ := unzip_of_ext hg hW h0 hl (hRH r) hmem (hRe r)
    exact ⟨R.η r, hH, hr.symm, s + r, hlt, hun⟩

end IGBlueprint.Lib.N27_4
