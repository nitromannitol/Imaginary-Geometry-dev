import IGBlueprint.Lib.N22_1ReverseSeamLaw
import IGBlueprint.CompactExits

/-!
# Node 80.5: the seam comparison of node 22.1 for a hull in place of a trace (1 of 4)

The deterministic seam theorems of node 22.1 read of the ray only a compact set and a function which is harmonic off it.
`Hull` is such a pair, with the words of `PlaneRay` (`trace`, `outside`, `mean`, `sourceTerm`, `grounded`); the parameters
`p` and `s` are kept in these words but not read. The theorems below are the theorems of the files `N22_1*` with the same
names, with `Hull` in place of `PlaneRay`; words and proofs are otherwise unchanged. Applied to the filled trace and to
`extMean` they need no banks of closed pockets.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N22_1.HullForm

open IGBlueprint Set

/-- A set and a function. -/
structure Hull where
  T : Set ℂ
  f : ℂ → ℝ

namespace Hull

def trace (e : Hull) (_ : ℝ) : Set ℂ := e.T
def outside (e : Hull) (s : ℝ) : Set ℂ := (e.trace s)ᶜ
def mean (e : Hull) (_ : Seed) (_ : ℝ) : ℂ → ℝ := e.f
/-- Only the harmonicity is left of the banks. -/
def hasBanks (e : Hull) (p : Seed) (s : ℝ) : Prop := Harmonic (e.outside s) (e.mean p s) ∧ True
def sourceTerm (e : Hull) (p : Seed) (s : ℝ) (m ψ : ℂ → ℝ) : ℂ → ℝ :=
  (e.outside s).indicator (fun z => -negLap (ψ * (e.mean p s - m)) z)
def grounded (e : Hull) (p : Seed) {U : Window} (m : ℂ → ℝ) (s : ℝ) (M : Fld U) :=
  let A := points U \ e.trace s
  e.hasBanks p s ∧ ∀ ψ, plateau (e.trace s) U ψ 1 →
    ∀ φ : Test U, tsupport φ ⊆ A →
      M φ = against (m + ψ*(e.mean p s - m)) φ + greenCov A (e.sourceTerm p s m ψ) φ
/-- What the seam uses of an admissible ray: the set is closed, its complement carries the free field, and the mean can be cut
off near the set to a bounded smooth function of finite energy. -/
def seamGood (e : Hull) (p : Seed) (s : ℝ) : Prop :=
  ∃ h : IsClosed (e.trace s), LQGMetric.ZBAdmissible (⟨e.outside s, h.isOpen_compl⟩ : Window) ∧
    ∀ O : Window, Bornology.IsBounded (points O) → e.trace s ⊆ points O →
      ∃ f : ℂ → ℝ, smooth f ∧ tsupport f ⊆ e.outside s ∧ EqOn f (e.mean p s) (points O)ᶜ ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ z, |f z| ≤ C) ∧ MeasureTheory.Integrable (fun z => ‖fderiv ℝ f z‖^2)

end Hull

end IGBlueprint.Lib.N22_1.HullForm

/-! ### From `N22_1GroundSource` -/

section

open Set Filter Topology MeasureTheory
open scoped Real Classical
open IGBlueprint
namespace IGBlueprint.Lib.N22_1.HullForm

/-- The source in the frozen grounded identity is a genuine smooth
compact test supported away from the traced set. Harmonicity removes
the apparently singular part near the plateau. -/
theorem sourceTerm_test {e : Hull} {U : Window} (p : Seed) (s : ℝ)
    {m ψ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hK : IsClosed (e.trace s)) (hKU : e.trace s⊆points U) (hψ : plateau (e.trace s) U ψ 1) :
    ∃ φ : Test U,(φ : ℂ→ℝ)=e.sourceTerm p s m ψ ∧ tsupport φ⊆points U\e.trace s := by
  obtain ⟨hψs,hψc,hψU,N,hN,hKN,hone⟩ := hψ
  let f := ψ*(e.mean p s-m)
  let S := e.sourceTerm p s m ψ
  have hf (z : ℂ) (hz : z∈points U) (he : z∈e.outside s) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f z :=
    hψs.contDiffAt.mul ((_root_.HarmonicAt.analyticAt (hb.1 z he)).contDiffAt.sub (_root_.HarmonicAt.analyticAt (hm z hz)).contDiffAt)
  have hSoutside (z : ℂ) (hz : z∈e.outside s) : S =ᶠ[𝓝 z] fun w=>-negLap f w := by
    filter_upwards [hK.isOpen_compl.mem_nhds hz] with w hw
    exact indicator_of_mem hw _
  have hSnear (z : ℂ) (hz : z∈N∩points U) : S z=0 := by
    by_cases he : z∈e.outside s
    · have hEq : f=ᶠ[𝓝 z] fun w=>e.mean p s w-m w := by
        filter_upwards [hN.mem_nhds hz.1] with w hw
        simp only [f,Pi.mul_apply,Pi.sub_apply,hone hw,one_mul]
      have hh : InnerProductSpace.HarmonicAt f z := (InnerProductSpace.harmonicAt_congr_nhds hEq).2 ((hb.1 z he).sub (hm z hz.2))
      change (e.outside s).indicator (fun w=>-negLap f w) z=0
      rw [indicator_of_mem he,negLap_eq_at hh.1,hh.2.eq_of_nhds]
      simp
    · exact indicator_of_notMem he _
  have hSfar (z : ℂ) (hz : z∉tsupport ψ) : S z=0 := by
    have hEq : f=ᶠ[𝓝 z] fun _=>0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with w hw
      simp only [f,Pi.mul_apply,image_eq_zero_of_notMem_tsupport hw,zero_mul]
    have hh : InnerProductSpace.HarmonicAt f z := (InnerProductSpace.harmonicAt_congr_nhds hEq).2 (InnerProductSpace.harmonicAt_const 0)
    have hl : negLap f z=0 := by rw [negLap_eq_at hh.1,hh.2.eq_of_nhds];simp
    by_cases he : z∈e.outside s
    · change (e.outside s).indicator (fun w=>-negLap f w) z=0
      rw [indicator_of_mem he,hl,neg_zero]
    · exact indicator_of_notMem he _
  have hSsup : tsupport S⊆tsupport ψ := closure_minimal (fun z hz=>by by_contra hn;exact hz (hSfar z hn)) (isClosed_tsupport ψ)
  have hSnot : Disjoint (tsupport S) (N∩points U) := by
    apply Set.disjoint_left.2
    intro z hz hzn
    have he : z∈closure (Function.support S) := hz
    have hn : (N∩points U)∈𝓝 z := (hN.inter U.isOpen).mem_nhds hzn
    obtain ⟨w,hw,hws⟩ := mem_closure_iff_nhds.1 he _ hn
    exact hws (hSnear w hw)
  have hScomp : tsupport S⊆points U\e.trace s := by
    intro z hz
    exact ⟨hψU (hSsup hz),fun h=>Set.disjoint_left.1 hSnot hz ⟨hKN h,hKU h⟩⟩
  have hSm : smooth S := by
    apply contDiff_iff_contDiffAt.2
    intro z
    by_cases hfar : z∈tsupport ψ
    · have hu := hψU hfar
      by_cases he : z∈e.outside s
      · exact (negLap_smooth_at (hf z hu he)).neg.congr_of_eventuallyEq (hSoutside z he)
      · have hn : z∈N∩points U := ⟨hKN (by exact not_not.mp he),hu⟩
        have hEq : S=ᶠ[𝓝 z] fun _=>0 := (show ∀ᶠ w in 𝓝 z,w∈N∩points U from (hN.inter U.isOpen).mem_nhds hn).mono fun w hw=>hSnear w hw
        exact contDiffAt_const.congr_of_eventuallyEq hEq
    · have hEq : S=ᶠ[𝓝 z] fun _=>0 := (show ∀ᶠ w in 𝓝 z,w∉tsupport ψ from (isClosed_tsupport ψ).isOpen_compl.mem_nhds hfar).mono fun w hw=>hSfar w hw
      exact contDiffAt_const.congr_of_eventuallyEq hEq
  let φ : Test U := ⟨S,hSm,hψc.of_isClosed_subset (isClosed_tsupport S) hSsup,hScomp.trans sdiff_subset⟩
  exact ⟨φ,rfl,hScomp⟩

end IGBlueprint.Lib.N22_1.HullForm

end

/-! ### From `N22_1GroundSourceSupport` -/

section

open Set Filter Topology
namespace IGBlueprint.Lib.N22_1.HullForm
open IGBlueprint

/-- The grounded source is supported in the transition of the
chosen plateau. It pairs to zero with residual energies on either
untouched side of that transition. -/
theorem ground_source_support {e : Hull} {U : Window}
    (p : Seed) (s : ℝ) {m ψ : ℂ→ℝ}
    (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    {N : Set ℂ} (hN : IsOpen N) (hNU : N⊆points U) (hOne : EqOn ψ 1 N) :
    tsupport (e.sourceTerm p s m ψ)⊆tsupport ψ ∧
      Disjoint (tsupport (e.sourceTerm p s m ψ)) N := by
  let f := ψ*(e.mean p s-m)
  let S := e.sourceTerm p s m ψ
  have hNear (z : ℂ) (hz : z∈N) : S z=0 := by
    by_cases he : z∈e.outside s
    · have hEq : f=ᶠ[𝓝 z] fun w=>e.mean p s w-m w := by
        filter_upwards [hN.mem_nhds hz] with w hw
        simp only [f,Pi.mul_apply,Pi.sub_apply,hOne hw,Pi.one_apply,one_mul]
      have hh : InnerProductSpace.HarmonicAt f z :=
        (InnerProductSpace.harmonicAt_congr_nhds hEq).2 ((hb.1 z he).sub (hm z (hNU hz)))
      change (e.outside s).indicator (fun w=>-negLap f w) z=0
      rw [indicator_of_mem he,negLap_eq_at hh.1,hh.2.eq_of_nhds]
      simp
    · exact indicator_of_notMem he _
  have hFar (z : ℂ) (hz : z∉tsupport ψ) : S z=0 := by
    have hEq : f=ᶠ[𝓝 z] fun _=>0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with w hw
      simp only [f,Pi.mul_apply,image_eq_zero_of_notMem_tsupport hw,zero_mul]
    have hh : InnerProductSpace.HarmonicAt f z :=
      (InnerProductSpace.harmonicAt_congr_nhds hEq).2 (InnerProductSpace.harmonicAt_const 0)
    have hl : negLap f z=0 := by rw [negLap_eq_at hh.1,hh.2.eq_of_nhds];simp
    by_cases he : z∈e.outside s
    · change (e.outside s).indicator (fun w=>-negLap f w) z=0
      rw [indicator_of_mem he,hl,neg_zero]
    · exact indicator_of_notMem he _
  refine ⟨closure_minimal (fun z hz=>by by_contra hn;exact hz (hFar z hn)) (isClosed_tsupport ψ),?_⟩
  apply Set.disjoint_left.2
  intro z hz hzN
  obtain ⟨w,hw,hws⟩ := mem_closure_iff_nhds.1 hz _ (hN.mem_nhds hzN)
  exact hws (hNear w hw)

end IGBlueprint.Lib.N22_1.HullForm

end

/-! ### From `N22_1GroundCutoff` -/

section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Real Classical
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
namespace IGBlueprint.Lib.N22_1.HullForm
open IGBlueprint

/-- The difference of any two cutoffs of the prescribed mean is a
smooth compactly supported function in the surviving open complement. -/
theorem plateau_difference_test {e : Hull} {U : Window} (p : Seed) (s : ℝ)
    {m ψ χ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hK : IsClosed (e.trace s)) (hKU : e.trace s⊆points U)
    (hψ : plateau (e.trace s) U ψ 1) (hχ : plateau (e.trace s) U χ 1) :
    (fun z=>(ψ z-χ z)*(e.mean p s z-m z))∈zeroSpace (points U\e.trace s) := by
  obtain ⟨hψs,hψc,hψU,N,hN,hKN,hψone⟩ := hψ
  obtain ⟨hχs,hχc,hχU,M,hM,hKM,hχone⟩ := hχ
  let d := fun z=>ψ z-χ z
  have hds : tsupport d⊆tsupport ψ∪tsupport χ := by
    apply closure_minimal _ ((isClosed_tsupport ψ).union (isClosed_tsupport χ))
    intro z hz
    by_contra h
    have hψz : z∉tsupport ψ := fun h'=>h (Or.inl h')
    have hχz : z∉tsupport χ := fun h'=>h (Or.inr h')
    exact hz (by simp [d,image_eq_zero_of_notMem_tsupport hψz,image_eq_zero_of_notMem_tsupport hχz])
  have hK' : Disjoint (tsupport d) (N∩M) := by
    apply Set.disjoint_left.2
    intro z hz hz'
    obtain ⟨w,hw,hws⟩ := mem_closure_iff_nhds.1 hz _ ((hN.inter hM).mem_nhds hz')
    exact hws (by simp [d,hψone hw.1,hχone hw.2])
  have hdA : tsupport d⊆points U\e.trace s := by
    intro z hz
    refine ⟨(union_subset hψU hχU) (hds hz),?_⟩
    exact fun h=>Set.disjoint_left.1 hK' hz ⟨hKN h,hKM h⟩
  let f := fun z=>d z*(e.mean p s z-m z)
  have hfS : tsupport f⊆tsupport d := tsupport_mul_subset_left
  have hfC : HasCompactSupport f := (hψc.union hχc).of_isClosed_subset (isClosed_tsupport f) (hfS.trans hds)
  refine ⟨?_,hfC,hfS.trans hdA⟩
  apply contDiff_iff_contDiffAt.2
  intro z
  by_cases hz : z∈tsupport d
  · have hzA := hdA hz
    exact (hψs.contDiffAt.sub hχs.contDiffAt).mul
      ((_root_.HarmonicAt.analyticAt (hb.1 z hzA.2)).contDiffAt.sub
        (_root_.HarmonicAt.analyticAt (hm z hzA.1)).contDiffAt)
  · have he : f=ᶠ[𝓝 z] fun _=>0 := by
      filter_upwards [(isClosed_tsupport d).isOpen_compl.mem_nhds hz] with w hw
      simp only [f,image_eq_zero_of_notMem_tsupport hw,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he

end IGBlueprint.Lib.N22_1.HullForm

end

/-! ### From `N22_1GroundedCorrection` -/

section

open Set Filter Topology
open scoped Real
namespace IGBlueprint.Lib.N22_1.HullForm
open IGBlueprint

/-- The deterministic correction between the full-plane and proper
bank means is smooth throughout the proper domain, including the
trace itself. -/
theorem grounded_correction_smooth {e : Hull} {U : Window} (p : Seed) (s : ℝ)
    {m ψ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hψ : plateau (e.trace s) U ψ 1) :
    ∀ z∈points U,ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w=>(1-ψ w)*(m w-e.mean p s w)) z := by
  intro z hz
  by_cases he:z∈e.outside s
  · exact (contDiffAt_const.sub hψ.1.contDiffAt).mul
      ((_root_.HarmonicAt.analyticAt (hm z hz)).contDiffAt.sub
        (_root_.HarmonicAt.analyticAt (hb.1 z he)).contDiffAt)
  · obtain ⟨N,hN,hKN,hOne⟩ := hψ.2.2.2
    have hzN := hKN (not_not.mp he)
    have hEq : (fun w=>(1-ψ w)*(m w-e.mean p s w))=ᶠ[𝓝 z] 0 := by
      filter_upwards [hN.mem_nhds hzN] with w hw
      simp [hOne hw]
    exact contDiffAt_const.congr_of_eventuallyEq hEq


/-- On a region where the grounded multiplier is one, its deterministic
correction has zero derivative and zero Laplacian. -/
theorem grounded_correction_harmonic_one {e : Hull} (p : Seed) (s : ℝ)
    {m ψ : ℂ→ℝ} {N : Set ℂ} (hN : IsOpen N) (hOne : EqOn ψ 1 N) :
    Harmonic N (fun z=>(1-ψ z)*(m z-e.mean p s z)) := by
  intro z hz
  have hEq : (fun w=>(1-ψ w)*(m w-e.mean p s w))=ᶠ[𝓝 z] 0 := by
    filter_upwards [hN.mem_nhds hz] with w hw
    simp [hOne hw]
  exact (InnerProductSpace.harmonicAt_congr_nhds hEq).2 (InnerProductSpace.harmonicAt_const 0)

end IGBlueprint.Lib.N22_1.HullForm

end

/-! ### From `N22_1GroundedCorrectionLimit` -/

section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1.HullForm
open IGBlueprint N30_2CompletedMultiplier

/-- The correction between the two bank means has the common collar
prediction limit even for tests crossing the removed trace. The
compactly supported representative is identically zero near it. -/
theorem grounded_correction_predictor_limit {e : Hull} {U O : Window} (p : Seed) (s : ℝ)
    (hU : ZBAdmissible U) (hOU : insideCompactly O U)
    (hK : IsClosed (e.trace s)) (hKO : e.trace s⊆points O)
    {m ψ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hψ : plateau (e.trace s) U ψ 1)
    (V : Window) (hV : points V=points U\e.trace s) (hVne : (points V).Nonempty)
    {B N : Set ℂ} (hN : IsOpen N) (hBN : B⊆points O∩N)
    (hH : Harmonic N (fun z=>(1-ψ z)*(m z-e.mean p s z)))
    (φ : Test U) (hφ : tsupport φ⊆points O)
    (χ : ℕ→Test U) (hχO : ∀ n,tsupport (χ n)⊆points O)
    {w : gradClosure V (zeroSpace V)} (hw : w∈supportedEnergy V B)
    (hχ : Tendsto (fun n=>ambientVector V (χ n)) atTop (𝓝 (ambientVector V φ-w))) :
    Tendsto (fun n=>against (fun z=>(1-ψ z)*(m z-e.mean p s z)) (χ n)) atTop
      (𝓝 (against (fun z=>(1-ψ z)*(m z-e.mean p s z)) φ)) := by
  let d (z : ℂ) := (1-ψ z)*(m z-e.mean p s z)
  obtain ⟨f,hf,hfd⟩ := exists_smooth_cutoff hOU.1 hOU.2
    (g:=d) (grounded_correction_smooth p s hm hb hψ)
  have hVU : V≤U := by change points V⊆points U;rw [hV];exact sdiff_subset
  have hfV : f∈zeroSpace V := by
    refine ⟨hf.1,hf.2.1,?_⟩
    change tsupport f⊆points V
    rw [hV]
    intro x hx
    refine ⟨hf.2.2 hx,?_⟩
    intro hxK
    obtain ⟨A,hA,hKA,hOne⟩ := hψ.2.2.2
    have hh : f=ᶠ[𝓝 x] 0 := by
      filter_upwards [(hA.inter O.isOpen).mem_nhds ⟨hKA hxK,hKO hxK⟩] with y hy
      rw [hfd y hy.2]
      simp [d,hOne hy.1]
    exact (notMem_tsupport_iff_eventuallyEq.2 hh) hx
  have hHf : Harmonic (points O∩N) f := by
    intro z hz
    have hNear : ∀ᶠ y in 𝓝 z,y∈points O := O.isOpen.mem_nhds hz.1
    have he : f=ᶠ[𝓝 z] d := hNear.mono fun y hy=>hfd y hy
    exact (InnerProductSpace.harmonicAt_congr_nhds he).2 (hH z hz.2)
  exact compact_mean_predictor_limit hU hVU hVne hfV hfd (O.isOpen.inter hN) hHf hBN φ hφ χ hχO hw hχ

end IGBlueprint.Lib.N22_1.HullForm

end

/-! ### From `N22_1GroundedHarmonic` -/

section

open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1.HullForm
open IGBlueprint N30_2AmbientCov N30_2EnergyDistribution N30_2LocalEnergySpace

/-- The frozen grounded formula represents a genuine harmonic
function on the surviving domain. For each Laplacian test choose
the plateau disjoint from its compact potential support. -/
theorem grounded_represents_harmonic {e : Hull} {U D : Window}
    (p : Seed) (s : ℝ) (hU : ZBAdmissible U) (hDU : D≤U)
    (hD : points D=points U\e.trace s)
    {m : ℂ→ℝ} (hm : Harmonic (points U) m)
    (hK : IsCompact (e.trace s)) (hKU : e.trace s⊆points U)
    {M : Fld U} (hM : e.grounded p m s M) :
    ∃ g : ℂ→ℝ,Harmonic (points D) g ∧ Represents M (points D) g := by
  let T := restrictDist D M
  have hT (f : zsSub D) : T (cmTestOn f)=0 := by
    let φ := testIncl D U (cmTestOn f)
    have hφD : tsupport φ⊆points D := by rw [coe_testIncl hDU];exact (cmTestOn f).tsupport_subset
    have hφ : (φ:ℂ→ℝ)=negLap f.1 := by
      funext z
      rw [coe_testIncl hDU,cmTestOn_apply,cmTest_apply,N2_2Integrand.negLap_eq (f.2.1.of_le (by simp))]
      rfl
    let W : Window := ⟨points U\tsupport f.1,U.isOpen.sdiff (isClosed_tsupport f.1)⟩
    have hKW : e.trace s⊆points W := by
      intro z hz
      have hfD : tsupport f.1⊆points D := f.2.2.2
      rw [hD] at hfD
      exact ⟨hKU hz,fun hf=>(hfD hf).2 hz⟩
    obtain ⟨δ,hδ,hδW⟩ := hK.exists_cthickening_subset_open W.isOpen hKW
    obtain ⟨ψ,hψ,hOne⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D:=W)
      (hK.cthickening (r:=δ)) hδW
    have hPlateau : plateau (e.trace s) U ψ 1 :=
      ⟨ψ.contDiff,ψ.hasCompactSupport,ψ.tsupport_subset.trans sdiff_subset,
        thickening δ (e.trace s),isOpen_thickening,self_subset_thickening hδ _,
        fun z hz=>hOne (thickening_subset_cthickening _ _ hz)⟩
    obtain ⟨S,hS,hSsup⟩ := sourceTerm_test p s hm hM.1 hK.isClosed hKU hPlateau
    have hSψ := (ground_source_support p s hm hM.1 isOpen_thickening
      ((thickening_subset_cthickening _ _).trans (hδW.trans sdiff_subset))
      (fun z hz=>hOne (thickening_subset_cthickening _ _ hz))).1
    have hSdis : Disjoint (tsupport S) (tsupport f.1) := by
      apply Set.disjoint_left.2
      intro z hz hf
      have h := ψ.tsupport_subset (hSψ (by rw [←hS];exact hz))
      exact h.2 hf
    have hφsup : tsupport φ⊆tsupport f.1 := by
      rw [hφ]
      apply closure_minimal _ (isClosed_tsupport f.1)
      intro z hz
      by_contra hn
      have he : f.1=ᶠ[𝓝 z] 0 := by
        filter_upwards [isClosed_tsupport f.1 |>.isOpen_compl.mem_nhds hn] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      have hh : InnerProductSpace.HarmonicAt f.1 z :=
        (InnerProductSpace.harmonicAt_congr_nhds he).2 (InnerProductSpace.harmonicAt_const 0)
      apply hz
      rw [negLap_eq_at hh.1,hh.2.eq_of_nhds]
      simp
    have hAgainst : against (m+ψ*(e.mean p s-m)) φ=0 := by
      have he : (fun z=>(m+ψ*(e.mean p s-m)) z*φ z)=fun z=>m z*φ z := by
        funext z
        by_cases hz : z∈tsupport φ
        · have hψz := image_eq_zero_of_notMem_tsupport (fun h=> (ψ.tsupport_subset h).2 (hφsup hz))
          simp [hψz]
        · simp [image_eq_zero_of_notMem_tsupport hz]
      unfold against
      rw [he]
      let fP : TestC := ⟨f.1,f.2.1,f.2.2.1,subset_univ _⟩
      have hfP : (cmTest fP : ℂ→ℝ)=φ := by
        funext z
        rw [cmTest_apply,congrFun hφ z,negLap_eq_at (f.2.1.contDiffAt.of_le (by simp))]
        rfl
      rw [←hfP]
      exact LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic U.isOpen hm fP (f.2.2.2.trans hDU)
    have hCov : greenCov (points D) S φ=0 := by
      have hSymm : greenCov (points D) S φ=greenCov (points D) φ S := by
        change zeroGFFTestCov D S φ=zeroGFFTestCov D φ S
        rw [ambient_cov_eq_inner hU hDU,ambient_cov_eq_inner hU hDU,real_inner_comm]
      rw [hSymm,hφ,ambient_green_laplacian hU hDU]
      exact integral_eq_zero_of_ae (ae_of_all _ fun z=>by
        change f.1 z*S z=0
        by_cases hz : z∈tsupport f.1
        · rw [image_eq_zero_of_notMem_tsupport (fun ht=>Set.disjoint_left.1 hSdis ht hz),mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport hz,zero_mul])
    change M φ=0
    rw [hM.2 ψ hPlateau φ (hD ▸ hφD),hAgainst,←hS,←hD,hCov,add_zero]
  obtain ⟨g,hg,hRep⟩ := MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero T hT
  refine ⟨g,hg,?_⟩
  intro φ hφ
  let ξ : Test D := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
  have he : testIncl D U ξ=φ := by ext z;rw [coe_testIncl hDU];rfl
  have hh := hRep ξ
  change M (testIncl D U ξ)=_ at hh
  rwa [he] at hh

end IGBlueprint.Lib.N22_1.HullForm

end

/-! ### From `N22_1GroundedMeanLimit` -/

section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1.HullForm
open IGBlueprint N25_2 N30_2EnergyDistribution N30_2CompletedMultiplier

/-- The full grounded mean difference has the same limit along the
common collar predictors as on the retained test. The compact
correction and Green source both vanish against the residual. -/
theorem grounded_mean_difference_predictor {e : Hull} {U V O : Window}
    (p : Seed) (s : ℝ) (hUne : (points U).Nonempty)
    (hU : ZBAdmissible U) (hOU : insideCompactly O U)
    (hK : IsClosed (e.trace s)) (hKO : e.trace s⊆points O)
    (hVU : V≤U) (hV : points V=points U\e.trace s) (hVne : (points V).Nonempty)
    {m ψ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hψ : plateau (e.trace s) U ψ 1)
    {MW : PlaneField} {MP : Fld U} (S : Test U)
    (hMean : MP=restrictField U MW+
      regular U (fun z=>(1-ψ z)*(m z-e.mean p s z))+
      ambientCovDist hUne hU hVU S)
    {B N : Set ℂ} (hN : IsOpen N) (hBN : B⊆points O∩N)
    (hH : Harmonic N (fun z=>(1-ψ z)*(m z-e.mean p s z)))
    (hS : Disjoint (tsupport S) B)
    (φ : Test U) (hφ : tsupport φ⊆points O)
    (χ : ℕ→Test U) (hχO : ∀ n,tsupport (χ n)⊆points O)
    {w : gradClosure V (zeroSpace V)} (hw : w∈supportedEnergy V B)
    (hχ : Tendsto (fun n=>ambientVector V (χ n)) atTop (𝓝 (ambientVector V φ-w))) :
    Tendsto (fun n=>MP (χ n)-MW (testIncl U ⊤ (χ n))) atTop
      (𝓝 (MP φ-MW (testIncl U ⊤ φ))) := by
  let d (z : ℂ) := (1-ψ z)*(m z-e.mean p s z)
  have hd : ContinuousOn d (points U) := fun z hz=>
    ((grounded_correction_smooth p s hm hb hψ z hz).continuousAt).continuousWithinAt
  have hdl := hd.locallyIntegrableOn (μ:=volume) U.isOpen.measurableSet
  have he (ξ : Test U) : MP ξ-MW (testIncl U ⊤ ξ)=against d ξ+greenCov (points V) S ξ := by
    rw [hMean]
    change restrictField U MW ξ+regular U d ξ+ambientCovDist hUne hU hVU S ξ-
      MW (testIncl U ⊤ ξ)=_
    rw [restrictField_eq le_top,restrictDist_apply,regular_apply hdl,
      ambientCovDist_apply hUne hU hVU S ξ]
    unfold against
    change _ + _ + greenCov (points V) S ξ - _ = _
    ring
  have hD := grounded_correction_predictor_limit p s hU hOU hK hKO hm hb hψ V hV hVne
    hN hBN hH φ hφ χ hχO hw hχ
  have hS' := grounded_predictor_limit hU hVU hVne S φ hS χ hw hχ
  have h := hD.add hS'
  rw [←he φ] at h
  exact h.congr fun n=>(he (χ n)).symm

end IGBlueprint.Lib.N22_1.HullForm

end

/-! ### From `N22_1ProperOuterMean` -/

section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1.HullForm
open IGBlueprint N25_2 N30_2EnergyDistribution N30_2CompletedMultiplier

/-- For the outer comparison of proper fields, both the compact
prescribed-mean change and its Green source are orthogonal to the
residual in the untouched outer region. Use a second cutoff vanishing
on every tested window, so the mean change is smooth even at the trace. -/
theorem proper_outer_mean_predictor {e : Hull} {U V O : Window}
    (p : Seed) (s : ℝ) (hU : ZBAdmissible U)
    (hVU : V≤U) (hV : points V=points U\e.trace s) (hVne : (points V).Nonempty)
    (hOV : O≤V) (hK : IsClosed (e.trace s)) (hKU : e.trace s⊆points U)
    {m ψ θ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hψ : plateau (e.trace s) U ψ 1) (hθ : plateau (e.trace s) U θ 1)
    (hθO : Disjoint (tsupport θ) (points O))
    {B : Set ℂ} (hψB : Disjoint (tsupport ψ) B) (hθB : Disjoint (tsupport θ) B)
    (S : Test U) (hS : Disjoint (tsupport S) B)
    (hSource : (S:ℂ→ℝ)=e.sourceTerm p s m ψ)
    {M : Fld U} (hM : e.grounded p m s M)
    (φ : Test U) (hφ : tsupport φ⊆points O) (χ : ℕ→Test U)
    (hχO : ∀ n,tsupport (χ n)⊆points O)
    {w : gradClosure V (zeroSpace V)} (hw : w∈supportedEnergy V B)
    (hLim : Tendsto (fun n=>ambientVector V (χ n)) atTop (𝓝 (ambientVector V φ-w))) :
    Tendsto (fun n=>M (χ n)-against m (χ n)) atTop (𝓝 (M φ-against m φ)) := by
  let f (z : ℂ) := (ψ z-θ z)*(e.mean p s z-m z)
  have hf : f∈zeroSpace V := by
    change f∈zeroSpace (points V)
    rw [hV]
    exact plateau_difference_test p s hm hb hK hKU hψ hθ
  let F : zsSub V := ⟨f,hf⟩
  let T := testIncl V U (cmTestOn F)
  have hT : (T:ℂ→ℝ)=negLap f := by
    funext z
    rw [coe_testIncl hVU,cmTestOn_apply,cmTest_apply,N2_2Integrand.negLap_eq (hf.1.of_le (by simp))]
    rfl
  have hfB : Disjoint (tsupport f) B := by
    apply (hψB.union_left hθB).mono_left
    exact tsupport_mul_subset_left.trans (tsupport_sub _ _)
  have hTB : Disjoint (tsupport T) B := by
    apply Set.disjoint_left.2
    intro z hz hzB
    have hz' : z∉tsupport f := fun h=>Set.disjoint_left.1 hfB h hzB
    have he : (T:ℂ→ℝ)=ᶠ[𝓝 z] 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hz'] with y hy
      rw [hT]
      have he : f=ᶠ[𝓝 y] (fun _=>0) := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hy] with v hv
        exact image_eq_zero_of_notMem_tsupport hv
      have hH : InnerProductSpace.HarmonicAt f y := (InnerProductSpace.harmonicAt_congr_nhds he).2 (InnerProductSpace.harmonicAt_const 0)
      rw [negLap_eq_at (hf.1.contDiffAt.of_le (by simp)),hH.2.eq_of_nhds]
      simp
    exact (notMem_tsupport_iff_eventuallyEq.2 he) hz
  have hTlim := grounded_predictor_limit hU hVU hVne T φ hTB χ hw hLim
  have hSlim := grounded_predictor_limit hU hVU hVne S φ hS χ hw hLim
  have he (ξ : Test U) (hξ : tsupport ξ⊆points O) :
      M ξ-against m ξ=greenCov (points V) T ξ+greenCov (points V) S ξ := by
    have hξV := hξ.trans hOV
    have hξK : tsupport ξ⊆points U\e.trace s := hV ▸ hξV
    rw [hM.2 ψ hψ ξ hξK,←hSource,←hV,hT,show f=F.1 from rfl,
      ambient_green_laplacian hU hVU F ξ]
    have hm' : Integrable (fun z=>m z*ξ z) :=
      integrable_mul_test (continuousOn_of_harmonic hm) ξ
    have hf' : Integrable (fun z=>f z*ξ z) := (hf.1.continuous.mul ξ.continuous).integrable_of_hasCompactSupport ξ.hasCompactSupport.mul_left
    have hEq : (fun z=>(m z+ψ z*(e.mean p s z-m z))*ξ z)=
        (fun z=>m z*ξ z+f z*ξ z) := by
      funext z
      by_cases hz : z∈tsupport ξ
      · have hzθ : θ z=0 := image_eq_zero_of_notMem_tsupport
          (fun ht=>Set.disjoint_left.1 hθO ht (hξ hz))
        simp [f,hzθ]
        ring
      · rw [image_eq_zero_of_notMem_tsupport hz]
        ring
    unfold against
    rw [show (fun z=>(m+ψ*(e.mean p s-m)) z*ξ z)=_ from hEq,integral_add hm' hf']
    ring
  have h := hTlim.add hSlim
  rw [←he φ hφ] at h
  exact h.congr fun n=>(he (χ n) (hχO n)).symm

end IGBlueprint.Lib.N22_1.HullForm

end

end
