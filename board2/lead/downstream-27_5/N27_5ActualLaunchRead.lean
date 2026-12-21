import IGBlueprint.Lib.N27_5PairedMeanMatch
import IGBlueprint.Lib.N27_5RecordedBankRead
import IGBlueprint.Lib.N27_5SelectedTransitions

/-! The actual own and union mean collars, together with the genuine
normalized common-chart transition, give the calibrated launch read.
All three radii are restricted to one positive common radius. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical

namespace IGBlueprint.Lib.N27_5ActualLaunchRead
open N27_5PhysicalOpening N27_5OwnOpeningRead N27_5PhysicalPhase
open N27_5RecordedBankRead N27_5PairedMeanMatch N27_5SelectedOpenings
open N27_5SelectedGeometry N27_5LiveHistory N27_5SampleLiveLog

/-- Restrict the actual three analytic collars without changing
their phase, common mean, own mean, or chart. -/
theorem assemble {W : Window} {e : PlaneRay} {z : ℂ} {q k θ x : ℝ} {S : Set ℂ}
    {M₀ : Fld (around W z)} (P : Protected e q z (Seed.flow k 0 0).ρ S)
    (own : OwnRead W e q z k θ P M₀) {F T : ℂ→ℂ} {m : ℂ→ℝ}
    {s δ : ℝ} (hs : 0<s) (hδ : 0<δ)
    (hT : DifferentiableOn ℂ T (ball (0:ℂ) s))
    (hR : ∀ w∈ball (0:ℂ) s,w.im=0→(T w).im=0)
    (hMap : MapsTo T (halfDisk s) H) (hInj : InjOn T (halfDisk s))
    (hBase : T 0=(x:ℂ)) (hChart : EqOn (F∘T) (physical e q z P.o) (halfDisk s))
    (hBound : ∃ C : ℝ,∀ w∈halfDisk δ,|m (physical e q z P.o w)-own.mean (physical e q z P.o w)|≤C)
    (hZero : ∀ t∈Ioo (-δ) δ,Tendsto (fun w=>m (physical e q z P.o w)-own.mean (physical e q z P.o w))
      (𝓝[H] (t:ℂ)) (𝓝 0)) :
    ∃ d : LaunchRead F m k θ x,d.f=physical e q z P.o ∧ d.T=T ∧ d.b=ownPhase e q P.o := by
  let r := min own.r (min s δ)
  have hr : 0<r := lt_min own.pos (lt_min hs hδ)
  have hrO : r≤own.r := min_le_left _ _
  have hrS : r≤s := (min_le_right _ _).trans (min_le_left _ _)
  have hrD : r≤δ := (min_le_right _ _).trans (min_le_right _ _)
  have hSub {a b : ℝ} (hab : a≤b) : halfDisk a⊆halfDisk b :=
    fun w hw=>⟨hw.1,ball_subset_ball hab hw.2⟩
  have hI {a b : ℝ} (hab : a≤b) : Ioo (-a) a⊆Ioo (-b) b :=
    fun t ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨C,hC⟩ := hBound
  obtain ⟨C₀,hC₀⟩ := own.bound
  exact ⟨⟨r,hr,physical e q z P.o,T,ownPhase e q P.o,own.mean,
    ⟨own.phase.1.mono (hSub (hrO.trans own.small.le)),fun w hw=>own.phase.2 w (hSub (hrO.trans own.small.le) hw)⟩,
    hT.mono (ball_subset_ball hrS),fun w hw=>hR w (ball_subset_ball hrS hw),
    hMap.mono_left (hSub hrS),hInj.mono (hSub hrS),hBase,hChart.mono (hSub hrS),
    ⟨C,fun w hw=>hC w (hSub hrD hw)⟩,fun t ht=>hZero t (hI hrD ht),
    ⟨C₀,fun w hw=>hC₀ w (hSub hrO hw)⟩,fun t ht=>own.flank t (hI hrO ht)⟩,rfl,rfl,rfl⟩

/-- For a genuine live cut, use precisely the successful original
survey record, its physical field and the previously selected
actual continuation. The analytic launch read is derived from
these data. -/
theorem from_record {W B : Window} (hW : W≠⊤) {k θ : ℝ} (hk : flowing k)
    {z : ℂ} {γ : Ray} {q : ℚ} {v : ℝ} {S O L : Set ℂ} {x₀ : ℂ}
    (hLog : LiveLogGood (around W z) γ) (hHist : LiveHistoryGood (around W z) γ)
    (hGeo : ∀ n,(γ n).geometricTo (Ray.endTime (around W z) γ n))
    (hFresh : (Passage.ray W z γ k θ).freshInterval q v)
    (A : ActualOpening W z γ k θ q v S)
    (hO : IsOpen O) (hOW : O⊆points W) (hL : IsClosed L)
    (hLaunch : (Passage.ray W z γ k θ).pos q∈O\\L)
    (hS : S=connectedComponentIn (O\\((Passage.ray W z γ k θ).earlier q∪L)) x₀)
    (hTail : (Passage.ray W z γ k θ).pos '' Ioc (q:ℝ) v⊆S)
    (hSB : S⊆points B) (hBW : B≤W)
    {m mUnion : ℂ→ℝ} {M : Fld W} {M₀ : Fld (around W z)}
    (hPD : properData (around W z) m)
    (R : Recorded W (Ray.atClock (around W z) γ q) q z k θ m M₀ M B)
    (hBA : B≤survivor W (Ray.atClock (around W z) γ q) q z)
    (hUnion : Harmonic (points B) mUnion) (hM : Represents M (points B) mUnion)
    {F T : ℂ→ℂ} {s x : ℝ} (hs : 0<s)
    (hT : DifferentiableOn ℂ T (ball (0:ℂ) s))
    (hReal : ∀ w∈ball (0:ℂ) s,w.im=0→(T w).im=0)
    (hMap : MapsTo T (halfDisk s) H) (hInj : InjOn T (halfDisk s))
    (hBase : T 0=(x:ℂ))
    (hChart : EqOn (F∘T) (physical (Ray.atClock (around W z) γ q) q z A.opening.o) (halfDisk s)) :
    ∃ d : LaunchRead F mUnion k θ x,
      d.f=physical (Ray.atClock (around W z) γ q) q z A.opening.o ∧ d.T=T ∧
      d.b=ownPhase (Ray.atClock (around W z) γ q) q A.opening.o := by
  let e := Ray.atClock (around W z) γ q
  let D₀ := Passage.ray W z γ k θ
  have hq := hFresh.2.1 ⟨le_rfl,hFresh.1.le⟩
  obtain ⟨he,hK⟩ := N27_5SelectedTransitions.cut_data hHist hGeo hq
  have hOld : D₀.earlier q=(fun w : ℂ=>w+z) '' e.trace q :=
    earlier_eq_marked_trace hLog hHist (.flow k 0 0) θ 0 hq
  have hPos : D₀.pos q=e.η q+z := pos_eq_atPoint hLog (.flow k 0 0) θ 0 hq
  have hS' := hS
  rw [hOld] at hS'
  have hOwn : Disjoint ((fun w : ℂ=>w+z) '' e.trace q) S := by
    rw [hS']
    exact Set.disjoint_left.2 fun w hw hC=>(connectedComponentIn_subset _ _ hC).2 (Or.inl hw)
  obtain ⟨own⟩ := exists_own_read hW hk A.gap he.1 hK A.opening (hSB.trans hBW) hOwn R.trace_inside hPD R.grounded
  have hd : ∀ᶠ u in 𝓝[>] (0:ℝ),A.d u∈D := by
    filter_upwards [Ioc_mem_nhdsGT (sub_pos.2 hFresh.1)] with u hu
    exact (A.path u hu).1.1
  have hFuture : ∀ᶠ u in 𝓝[>] (0:ℝ),chart (e.inv q) (A.d u)+z∈S := by
    filter_upwards [Ioc_mem_nhdsGT (sub_pos.2 hFresh.1)] with u hu
    rw [(A.path u hu).2]
    exact hTail (mem_image_of_mem _ ⟨by linarith [hu.1],by linarith [hu.2]⟩)
  obtain ⟨δ,hδ,_,hBound,hZero⟩ := exists_recorded_remainder he R hO hOW hL
    (hPos ▸ hLaunch) hS' hSB A.opening own hBA hBW hUnion hM A.access hd hFuture
  exact assemble A.opening own hs hδ hT hReal hMap hInj hBase hChart hBound hZero

end IGBlueprint.Lib.N27_5ActualLaunchRead

#print axioms IGBlueprint.Lib.N27_5ActualLaunchRead.assemble
#print axioms IGBlueprint.Lib.N27_5ActualLaunchRead.from_record
