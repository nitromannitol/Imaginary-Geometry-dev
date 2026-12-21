import IGBlueprint.Lib.N27_5OpeningBankTransition
import IGBlueprint.Lib.N22_1GroundClip
import IGBlueprint.Lib.N27_5SurveyFiber

/-! Read the actual earlier-record bank assertion of a fixed
countable survey at its successful requested clock. The grounded
mean, bank correction and exterior map are those of the literal
absolute cut record used to choose the physical gate. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical N25Bank

namespace IGBlueprint.Lib.N27_5RecordedBankRead
open N22_1 N27_5ClippedSchedule N27_5SurveyFiber N27_5LivePath
open N27_5OwnOpeningRead N27_5PhysicalOpening N27_5ExposedCollar
open N27_5BankCharts N27_5BankEligibility N27_5OpeningBankTransition

/-- The actual bank assertions at a single fixed successful survey
record, retaining the original centered mean and physical union
mean. -/
structure Recorded (W : Window) (e : PlaneRay) (q : ℝ) (z : ℂ) (k θ : ℝ)
    (m : ℂ→ℝ) (M₀ : Fld (around W z)) (M : Fld W) (B : Window) where
  trace_inside : e.trace q⊆points (around W z)
  grounded : e.grounded (Seed.flow k 0 0) m q M₀
  odd : ∀ (α : ℚ) (a : ℕ) (j : ℚ×ℚ×ℚ),
    buffer j⊆points W→MapsTo (actual e q z α) (halfDisk (radius a)) (buffer j)→
    MapsTo (actual e q z α) (halfDisk (radius a)) (points B)→
    ∀ u∈Ioo 0 (radius a),OddAcrossHyp[u,hvalue (M-backField W z k θ M₀)∘actual e q z α]

/-- On the chosen actual array sample, the successful survey record
is exactly the actual selected live prefix and transfers the
original grounded formula under absolute clipping. -/
theorem recorded_of_survey {Ω : Type} [MeasurableSpace Ω] {b : Background}
    {n : ℕ} [NeZero n] (k : ℝ) (z : Fin n→ℂ) (θ : Fin n→ℝ) (γ : Ω→Fin n→Ray)
    (q : Fin n→ℝ) (N : Fin n→ℕ) (M : Ω→Fld b.U)
    (M₀ : (i : Fin n)→Ω→Fld (around b.U (z i))) (x : Ω)
    (hBank : BankGood (b:=b) k z θ γ q N M M₀ x) (i : Fin n)
    (hEx : Exhausts (around b.U (z i)) (exhauster (around b.U (z i))))
    (hCons : Ray.consistent (exhauster (around b.U (z i))) (γ x i))
    (hc : ∀ n,Continuous (γ x i n).η) (h0 : ∀ n,Tendsto (γ x i n).η atBot (𝓝 0))
    (hAdm : (γ x i (N i)).admissibleTo (Ray.endTime (around b.U (z i)) (γ x i) (N i)))
    (hCut : q i≤Ray.endTime (around b.U (z i)) (γ x i) (N i)) :
    Recorded b.U (Ray.atClock (around b.U (z i)) (γ x i) (q i)) (q i) (z i) k (θ i)
      (fun w=>b.m (w+z i)+θ i*(Seed.flow k 0 0).σ) (M₀ i x) (M x)
      (N27_5SurveyFiber.survivor (b:=b) z γ q N x) := by
  let U := around b.U (z i)
  let e := Ray.atClock U (γ x i) (q i)
  let E := γ x i (N i)
  let p := Seed.flow k 0 0
  have hEq : e=E.absolute (q i) := atClock_eq_prefix hEx hCons hc h0 hCut
  have hClip : clipTime b.U z (γ x) q N i=q i := min_eq_left hCut
  have hR : individualRecord (b:=b) z γ q N i x=(q i,e) := by
    unfold individualRecord
    rw [hClip,hEq]
  have hTrace : e.trace (q i)⊆points U := by
    rw [hEq,trace_absolute,min_self]
    exact (stopped_trace_subset_closure (hEx.1 (N i)).1.1 (hCons (N i)).1 hAdm hCut).trans
      (hEx.1 (N i)).1.2.2.2
  have hGround := hBank.1 i
  rw [hClip] at hGround
  refine ⟨hTrace,?_,?_⟩
  · rw [hEq]
    exact grounded_absolute le_rfl p _ _ (h0 (N i)) (hc (N i)).continuousOn hGround
  · intro α a j hJ hMap hB u hu
    have h := hBank.2 i α a j
    change buffer j⊆points b.U→(individualRecord (b:=b) z γ q N i x).1=q i→
      MapsTo (actual (individualRecord (b:=b) z γ q N i x).2 (q i) (z i) α) (halfDisk (radius a)) (buffer j)→
      MapsTo (actual (individualRecord (b:=b) z γ q N i x).2 (q i) (z i) α) (halfDisk (radius a))
        (points (N27_5SurveyFiber.survivor (b:=b) z γ q N x))→
      ∀ u∈Ioo 0 (radius a),OddAcrossHyp[u,hvalue (M x-backField b.U (z i) k (θ i) (M₀ i x))∘
        actual (individualRecord (b:=b) z γ q N i x).2 (q i) (z i) α] at h
    rw [hR] at h
    exact h hJ rfl hMap hB u hu

/-- The exact earlier-record odd assertion is available on a
selected protected rational collar, chosen with the true future
inward coordinate and clearance against the opposite old prefix. -/
theorem exists_recorded_remainder {X : Type} {l : Filter X} [NeBot l]
    {W B : Window} {e : PlaneRay} {z : ℂ} {q k θ : ℝ} (hf : e.atTip q)
    {m mUnion : ℂ→ℝ} {M₀ : Fld (around W z)} {M : Fld W}
    (R : Recorded W e q z k θ m M₀ M B) {O L S : Set ℂ} {x₀ : ℂ}
    (hO : IsOpen O) (hOW : O⊆points W) (hL : IsClosed L)
    (hLaunch : e.η q+z∈O\\L)
    (hS : S=connectedComponentIn (O\\((fun w : ℂ=>w+z) '' e.trace q∪L)) x₀)
    (hSB : S⊆points B) (P : Protected e q z (Seed.flow k 0 0).ρ S)
    (own : OwnRead W e q z k θ P M₀)
    (hBA : B≤N27_5OwnOpeningRead.survivor W e q z) (hBW : B≤W)
    (hUnion : Harmonic (points B) mUnion) (hM : Represents M (points B) mUnion)
    {d : X→ℂ} (hT : Tendsto d l (𝓝 (cis (e.w q))))
    (hD : ∀ᶠ u in l,d u∈D)
    (hFuture : ∀ᶠ u in l,chart (e.inv q) (d u)+z∈S) :
    ∃ δ>0,δ<3*P.o.R ∧
      (∃ C : ℝ,∀ w∈halfDisk δ,|mUnion (physical e q z P.o w)-own.mean (physical e q z P.o w)|≤C) ∧
      ∀ t∈Ioo (-δ) δ,Tendsto (fun w=>mUnion (physical e q z P.o w)-own.mean (physical e q z P.o w))
        (𝓝[H] (t:ℂ)) (𝓝 0) := by
  obtain ⟨α,n,j,t,hJ,hMap,ht,hTip,hInside⟩ := exists_exposed_collar z hf.1 (IGBlueprint.Lib.norm_cis _)
    hf.2 hO hL rfl hLaunch hS hT hD hFuture
  have hTip' : diskBank α (t:ℂ)=cis (-e.U q) := hTip.trans (N29_1.cis_neg_fracTurn _)
  have ht' : |t|<radius n := abs_lt.2 ht
  let r := (|t|+radius n)/2
  have hr : 0<r := by dsimp [r];linarith [abs_nonneg t,radius_pos n]
  have hrn : r<radius n := by dsimp [r];linarith
  have htr : t∈Ioo (-r) r := abs_lt.1 (by dsimp [r];linarith)
  have hBank : MapsTo (actual e q z α) (halfDisk (radius n)) (points B) :=
    fun _ hw=>hSB (hInside hw)
  have hOdd := R.odd α n j (hJ.trans (diff_subset.trans hOW)) hMap hBank r ⟨hr,hrn⟩
  exact exists_opening_remainder P hBA hBW hUnion own.mean_harmonic hM own.mean_represents htr hTip'
    (hBank.mono_left fun w hw=>⟨hw.1,ball_subset_ball hrn.le hw.2⟩) hOdd

end IGBlueprint.Lib.N27_5RecordedBankRead

#print axioms IGBlueprint.Lib.N27_5RecordedBankRead.recorded_of_survey
#print axioms IGBlueprint.Lib.N27_5RecordedBankRead.exists_recorded_remainder
