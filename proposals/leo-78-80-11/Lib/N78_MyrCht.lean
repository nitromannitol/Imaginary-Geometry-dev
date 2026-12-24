import IGBlueprint.Lib.N78_MyrStg
import IGBlueprint.Lib.N78_MyqDet
import IGBlueprint.Lib.N78_MxuFin
import IGBlueprint.Lib.N43_5FinWnd
import IGBlueprint.Lib.N4_1DiffMean

/-!
# Node 78.1, `VanishStep`, 4: the mean of the head, read in the head chart

`Frame`: the head chart maps the half plane onto a component of what the head leaves, and in it the density `g` of the head is the mean of the word after the head,
with the correction of the argument. `frame_none`: a stop at the time zero. `frame_some`: a prefix stop with its tip in the open half plane. `frame_of`: both.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Myr

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Kmv IGBlueprint.Lib.N78_Mxw IGBlueprint.Lib.N78_Mxf
open IGBlueprint.Lib.N78_Mxu (headOf ruleOf atStart stop_seg)
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.StrongMarkov (GoodSt hitE segWord segChart)
open QuantumZipper (fwdHull fwdMap)

attribute [-instance] IGBlueprint.curveTopology

variable {q : ℝ} {w : Word} {a : Stage} {T : ℝ≥0}

/-- The mean of the head in the head chart. -/
def Frame (q : ℝ) (w : Word) (S : Stop) (y : Curve) (g : ℂ → ℝ) : Prop :=
  (∃ V, IsComp (H \ y.finiteTrace) V ∧ SupercriticalConformalCovariance.IsConformalBijection (localCoord (headChart S y)) H V) ∧
    ∀ u ∈ H, g (localCoord (headChart S y) u) = (headWord S w y).mean q u + chi q * headArg S y u

/-- The mean of a stage at a time is that of the word at this time, carried by the Loewner map. -/
theorem mean_read (hF : Facts w a) {u : ℂ} (hu : u ∈ H) :
    N4_5W.stageMean q w a T (a.unzip T u) = (a.reword w T).mean q u + chi q * -N37_3.logTerm a.toDrive.realDriver T u := by
  have h1 := N2_2Integrand.uExt_spec q w (fun _ : Unit => a) () T
  have h0 : InteractingSLE.IsBoundedHarmonicExtension (InteractingSLE.forceBoundaryData q w.ρL w.ρR
      (fun i => N2_2Integrand.drvL w (fun _ : Unit => a) i T () - N2_2Integrand.drvW (fun _ : Unit => a) T ())
      (fun i => N2_2Integrand.drvR w (fun _ : Unit => a) i T () - N2_2Integrand.drvW (fun _ : Unit => a) T ()))
      (a.reword w T).marks ((a.reword w T).mean q) := N4_1Diff.isBHE_reword q w a T
  have h2 := N37_3K0.eqOn_of_isBHE (N37_3K0.forceJumpSet_finite _ _) (N37_3K0.forceJumpSet_finite _ _) h1 h0 hu
  have h3 : fwdMap (drv a) T (a.unzip T u) = u := QuantumZipper.RS.fwdMap_fwdMapInv (cont_drv hF) (by simpa [drv] using hF.zero) T.coe_nonneg hu
  show N2_2Integrand.uExt q w (fun _ : Unit => a) () T (fwdMap (drv a) T (a.unzip T u)) - _ = _
  rw [h3, h2]
  show _ - chi q * N37_3.logTerm a.toDrive.realDriver T u = _
  ring

theorem frame_some (S : PrefixStop) (h : N78_Myq.Cut w a T) {g : ℂ → ℝ} (hg : EqOn g (N4_5W.stageMean q w a T) (H \ fwdHull (drv a) T)) :
    Frame q w (some S) (a.segment T) g := by
  obtain ⟨c, hcG, -, hseg, -, -⟩ := N11_4Gate.exists_word_stage h.fac h.rat h.lt
  obtain ⟨U, hU, hch⟩ := StrongMarkov.segChart_chord hcG h.pos
  rw [hseg] at hU hch
  obtain ⟨z₀, hz₀, eU⟩ := N78_Myq.comp_flat hU
  refine ⟨⟨_, ⟨z₀, hz₀, rfl⟩, N43_5Fin.conf_of_ext (eU ▸ hch.1)⟩, fun u hu => ?_⟩
  have e1 : localCoord (headChart (some S) (a.segment T)) u = a.unzip T u := h.loc hu
  have e2 : headWord (some S) w (a.segment T) = a.reword w T := h.word.symm
  have hm : a.unzip T u ∈ H \ fwdHull (drv a) T :=
    QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull h.live.driver_cont h.live.driver_zero T.coe_nonneg hu
  rw [e1, e2, hg hm, mean_read h.fac hu, (h.arg S).2 hu]

theorem lift_id : Lift H (localCoord id) fun _ => 0 := by
  refine ⟨continuousOn_const, fun z _ => ?_⟩
  have e : localCoord id = fun z : ℂ => z := rfl
  rw [e, deriv_id'']
  refine ⟨one_ne_zero, ?_⟩
  simp [cis]

theorem frame_none {y : Curve} (hy : y = Curve.const (pt 0)) {g : ℂ → ℝ} (hg : EqOn g (w.mean q) H) : Frame q w none y g := by
  have hf : H \ y.finiteTrace = H := by
    rw [hy]
    refine sdiff_eq_left.2 (disjoint_left.2 fun z hz h1 => ?_)
    have h2 : pt z ∈ (Curve.const (pt 0)).trace := h1
    rw [DefectA06.trace_const] at h2
    have h3 : z = 0 := OnePoint.coe_injective h2
    rw [h3] at hz
    exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  refine ⟨⟨H, ?_, ?_⟩, fun u hu => ?_⟩
  · rw [hf]
    exact ⟨Complex.I, hI, (N29_7Fin.convex_H.isPreconnected.connectedComponentIn hI).symm⟩
  · exact ⟨differentiableOn_id, bijOn_id _⟩
  · have h1 := (N78_Myq.arg_spec (S := none) (y := y) (a := fun _ => 0) lift_id tendsto_const_nhds).2 hu
    show g u = w.mean q u + chi q * headArg none y u
    rw [h1, hg hu]; ring

/-- **The head in its chart**, for a line which goes on after the stop. -/
theorem frame_of {S : Stop} (hS : S.good) {X : Curve} (h0 : X.start = pt 0) (ha : goes S X) {g : ℂ → ℝ} (hp : a.path = X) (hF : Facts w a)
    (hR : N42_1Fin.Reg w a) (hl : 0 < a.life) (hrat : N11_4Gate.Rat w a) (hG : a ∈ GoodSt)
    (hg : ∀ T : ℝ≥0, (T : ℝ≥0∞) < a.life → a.segment T = headOf (ruleOf S) X → EqOn g (N4_5W.stageMean q w a T) (H \ fwdHull (drv a) T)) :
    Frame q w S (S.head X) g := by
  subst hp
  cases S with
  | none =>
    refine frame_none rfl ?_
    have h1 : a.segment 0 = headOf (ruleOf none) a.path := by
      rw [StrongMarkov.segment_zero hF.gen]
      exact (ite_eq_left (show a.path.start = pt 0 from h0)).symm
    have h2 := hg 0 hl h1
    rw [hull_zero hF, sdiff_empty] at h2
    exact fun z hz => (h2 hz).trans (stageMean_zero hF hl hz)
  | some S =>
    obtain ⟨hv, hc⟩ := hS
    obtain ⟨hlive, hfin⟩ := ha
    have ht := StrongMarkov.hitE_lt_top hv hG hlive
    set T := (hitE S a).toNNReal with hT
    have hTe : (T : ℝ≥0∞) = hitE S a := ENNReal.coe_toNNReal ht.ne
    have hT0 : 0 < T := pos_iff_ne_zero.2 fun h => StrongMarkov.hitE_ne_zero hv hc hG (by rw [← hTe, h]; rfl)
    have hTl : (T : ℝ≥0∞) < a.life := by rw [hG.2.1]; exact ENNReal.coe_lt_top
    have hseg : a.segment T = S.cut a.path := StrongMarkov.segment_hitE hv hG hlive
    have hhead : Stop.head (some S) a.path = S.cut a.path := ite_eq_left hlive.1
    have htip : a.η T ∈ H := by
      have h1 : (a.segment T).finish = pt (a.η T) := by
        obtain ⟨d, hd⟩ := (N8_2Fin.Pre.of_facts hF).exists_cuts hT0 hTl
        rw [hd.tip]
        exact (⟨hF.gen, hF.frozen.1, hF.zero, hT0, hTl.le⟩ : N7_4.ZipConj.LiveStage a T).closed.2.2.2.1
      rw [← hseg, h1] at hfin
      obtain ⟨z, hz, e⟩ := hfin
      rwa [OnePoint.coe_injective e] at hz
    have hcut : N78_Myq.Cut w a T := ⟨hF, hR, hrat, ⟨hF.gen, hF.frozen.1, hF.zero⟩, hT0, hTl, htip⟩
    have h2 := frame_some (q := q) S hcut (hg T hTl (hseg.trans hhead.symm))
    rwa [hseg, ← hhead] at h2

end IGBlueprint.Lib.N78_Myr
