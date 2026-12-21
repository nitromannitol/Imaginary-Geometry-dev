import IGBlueprint.Lib.N28_2TerminalPairContinuity
import IGBlueprint.Lib.N28_2CalibratedFirstMerger

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Translate a genuine chart and its divided-difference lift by
one physical wall coordinate, keeping the same real branch. -/
theorem translate_pairLift {K S : Set ℂ} {F : ℂ→ℂ} {M : ℂ→ℂ→ℝ} (hM : PairLift K F M)
    (x : ℂ) (hS : MapsTo (fun z=>z+x) S K) :
    PairLift S (fun z=>F (z+x)) (fun z w=>M (z+x) (w+x)) := by
  have hMap : MapsTo (fun p : ℂ×ℂ=>(p.1+x,p.2+x))
      {p|p.1∈S ∧ p.2∈S ∧ p.1≠p.2} {p|p.1∈K ∧ p.2∈K ∧ p.1≠p.2} :=
    fun p hp=>⟨hS hp.1,hS hp.2.1,fun h=>hp.2.2 (add_right_cancel h)⟩
  refine ⟨hM.1.comp (((continuous_fst.add continuous_const).prodMk
    (continuous_snd.add continuous_const)).continuousOn) hMap,?_⟩
  intro z hz w hw hne
  obtain ⟨hArg,hSym⟩ := hM.2 (z+x) (hS hz) (w+x) (hS hw) (fun h=>hne (add_right_cancel h))
  exact ⟨by simpa only [add_sub_add_right_eq_sub] using hArg,hSym⟩

/-- The actual marked helper's normalized successful trial lands
with the exact signed gap zero at the physical receiver. This
combines the true terminal index, the cofinal physical clock,
continuous chart-pair correction, and its real forward bank. -/
theorem terminal_success_signed_zero {a b d : Passage} {s T x k r : ℝ} (hr : 0<r)
    {e : Side} (hIndex : d.terminalIndex x (e.select (0:ℤ) 1))
    (hIn : d.I.Nonempty) (hLate : NeBot (late d.I))
    (hPair : a.pairedAt b s T) (hOffset : a.offset=b.offset)
    {R : ℝ→ℝ} (hR : Tendsto R (late d.I) (𝓝[<] T))
    (hBelow : ∀ u∈d.I,R u<T)
    (hCover : ∀ u∈d.I,∀ v∈Ioo (R u) T,∃ q∈d.I,u<q ∧ R q=v)
    {K : Set ℂ} {f : ℂ→ℂ} {M : ℂ→ℂ→ℝ} (hM : PairLift K f M)
    (hx : (x:ℂ)∈K) (hK : ∀ᶠ u in late d.I,d.pos u∈K)
    (hPos : ∀ u∈d.I,b.pos (R u)=f (d.pos u))
    (hSec : ∀ᶠ u in late d.I,∀ᶠ v in late d.I,
      b.arg (R u) (R v)=d.arg u v+M (d.pos u) (d.pos v))
    (hSub : MapsTo (fun z=>z+(x:ℂ)) (closure (halfDisk r)) K)
    (hC : ContinuousOn (fun z=>f (z+(x:ℂ))) (closure (halfDisk r)))
    (hCi : InjOn (fun z=>f (z+(x:ℂ))) (closure (halfDisk r)))
    (hMeet : f (x:ℂ)=a.pos s) {F : Flattening} (hF : F.straight a s)
    (hSide : ∀ z∈halfDisk r,0< -e.sign*(F.F (f (z+(x:ℂ)))).im)
    (hClosedSide : ∀ z∈closure (halfDisk r),0≤ -e.sign*(F.F (f (z+(x:ℂ)))).im)
    (w : ℝ→ℝ)
    (hForward : ∀ᶠ u in 𝓝[>] s,
      (w u:ℂ)∈closure (halfDisk r) ∧ w u∈e.opp.ray ∧ f ((w u:ℂ)+(x:ℂ))=a.pos u ∧
      a.arg s u-M (x:ℂ) ((w u:ℂ)+(x:ℂ))=e.select 0 Real.pi) :
    a.signed b k s T e 0 := by
  have hLimit := terminal_pair_continuity hIndex hM hx hK
  have hRead := terminal_chart_bank hIndex hLate hR hPair.2.1 hSec hLimit
  have hCap : ∀ᶠ u in late d.I,d.pos u-(x:ℂ)∈halfDisk r := by
    have hNear := hIndex.1.eventually (Metric.ball_mem_nhds (x:ℂ) hr)
    filter_upwards [hIndex.2,hNear] with u hu huN
    exact ⟨by simpa [H,Complex.sub_im] using hu.1,
      mem_ball_zero_iff.2 (by simpa [dist_eq_norm] using huN)⟩
  have hWitness : ∀ᶠ v in 𝓝[<] T,∃ z∈halfDisk r,
      f (z+(x:ℂ))=b.pos v ∧
      b.arg v T-M (z+(x:ℂ)) (x:ℂ)=(-z).arg+(e.select (0:ℤ) 1:ℝ)*fullTurn := by
    obtain ⟨u,hu,hTail⟩ := (eventually_late_iff hIn).1 (hCap.and hRead)
    filter_upwards [Ioo_mem_nhdsLT (hBelow u hu)] with v hv
    obtain ⟨q,hq,huq,he⟩ := hCover u hu v hv
    have h := hTail q hq huq
    let z := d.pos q-(x:ℂ)
    have hEq : z+(x:ℂ)=d.pos q := by dsimp [z];ring
    have hNeg : -z=(x:ℂ)-d.pos q := by dsimp [z];ring
    refine ⟨z,h.1,?_,?_⟩
    · rw [hEq,←he,hPos q hq]
    · rw [hEq,hNeg,←he]
      exact h.2
  let P (v : ℝ) (z : ℂ) := z∈halfDisk r ∧ f (z+(x:ℂ))=b.pos v ∧
    b.arg v T-M (z+(x:ℂ)) (x:ℂ)=(-z).arg+(e.select (0:ℤ) 1:ℝ)*fullTurn
  let v := fun t=>Classical.epsilon (P t)
  have hIncoming : ∀ᶠ u in 𝓝[<] T,P u (v u) := hWitness.mono (fun u hu=>Classical.epsilon_spec hu)
  exact signed_zero_of_wall_calibration hr hPair hOffset hC hCi (translate_pairLift hM (x:ℂ) hSub)
    (by simpa using hMeet) e hSide hClosedSide w v
    (by simpa only [zero_add] using hForward) (by simpa only [P,zero_add] using hIncoming)

end IGBlueprint.Lib.N28_2
