import IGBlueprint.Lib.N27_5IndividualMean
import IGBlueprint.Lib.N27_5ClippedSchedule
import IGBlueprint.Lib.N27_5LivePath
import IGBlueprint.Lib.N27_5StopRead
import IGBlueprint.Lib.N30_1PrefixParts
import IGBlueprint.Lib.N25_5BankComplete

/-! The individual grounded split belongs to the completed germ of
the actual common finite ordinary survey. Its survivor contains the
union survivor. All positive cuts use the same original field and
the whole earlier absolute record. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical unitInterval N25Bank

namespace IGBlueprint.Lib.N27_5UnionMean
open N27_5LivePath N27_5ClippedSchedule N27_5IndividualMean N27_5ProperRecords
open N30_1PrefixParts N22_1 N20_0

/-- The full translated compact prefix reads its true trace. This
lower statement needs only continuity and the seed limit. -/
theorem prefix_trace {e : PlaneRay} (hc : Continuous e.η)
    (h0 : Tendsto e.η atBot (𝓝 0)) (z : ℂ) (t : ℝ) :
    ((e.prefixTo t).map (translate z)).finiteTrace=(fun w=>w+z) '' e.trace t := by
  let η (s : ℝ) := e.η s+z
  let P := prefixRaw η z t (hc.add continuous_const).continuousOn
    (by simpa [η] using h0.add tendsto_const_nhds (c:=z))
  let P₀ := prefixRaw e.η 0 t hc.continuousOn h0
  have hPre : e.prefixTo t=Curve.ofRaw P₀ := N17_2Chart.ofFun_eq fun _=>rfl
  have hEq : (e.prefixTo t).map (translate z)=Curve.ofRaw P := by
    rw [hPre,N17_2Chart.map_ofRaw isCompact_univ (fun _=>mem_univ _)
      (Homeomorph.addRight z).onePointCongr.continuous.continuousOn]
    congr 1
    ext r
    change translate z (pt (prefixParam e.η 0 t r))=pt (prefixParam η z t r)
    by_cases hr : (r:ℝ)≤0
    · simp [prefixParam,hr,translate,atInfinity,pt]
    · simp [prefixParam,hr,η,translate,atInfinity,pt]
  unfold Curve.finiteTrace
  rw [hEq,N15_3G1Cut.trace_ofRaw,range_prefixRaw,OnePoint.coe_injective.preimage_image]
  simp [PlaneRay.trace,η,image_insert,image_image]

/-- The actual schedule cut, at its chosen compact coordinate, gives
the literal frozen physical front. -/
theorem front_trace {U : Window} {z : ℂ} {γ : Ray}
    (hEx : Exhausts (around U z) (exhauster (around U z)))
    (hCons : Ray.consistent (exhauster (around U z)) γ)
    (hc : ∀ n,Continuous (γ n).η) (h0 : ∀ n,Tendsto (γ n).η atBot (𝓝 0))
    {t : ℝ} {n : ℕ} (ht : t≤Ray.endTime (around U z) γ n) :
    (Ray.front U z γ t).finiteTrace=(fun w=>w+z) '' (γ n).trace t := by
  unfold Ray.front
  rw [atClock_eq_prefix hEx hCons hc h0 ht,N27_5StopRead.prefixTo_absolute_eq]
  exact prefix_trace (hc n) (h0 n) z t

/-- The marked compact record of any label is a measurable function
of the full proper all-disclosure report, hence belongs to the
completed union germ. -/
theorem individual_read_le_germ {Ω : Type} [MeasurableSpace Ω] {b : Background}
    (hU : b.U≠⊤) {P : Measure Ω} {n : ℕ} [NeZero n]
    (z : Fin n→ℂ) (γ : Ω→Fin n→Ray) (q : Fin n→ℝ) (N : Fin n→ℕ)
    (h : Ω→Fld b.U) (B : Ω→Window)
    (hZ : AEMeasurable (fun x=>Schedule.record b.U z (γ x) (schedule b.U z (γ x) q N) .all) P)
    (i : Fin n) :
    readSigma P (fun x=>(clipTime b.U z (γ x) q N i,
        (γ x i (N i)).absolute (clipTime b.U z (γ x) q N i)))≤
      germ b P h (fun x=>Schedule.record b.U z (γ x) (schedule b.U z (γ x) q N) .all) B := by
  let e (x : Ω) : Fin n×RayCut×Bool×Ray := (i,.cut (clipTime b.U z (γ x) q N i),
    true,fun l=>(γ x i l).absolute (clipTime b.U z (γ x) q N i))
  let cutRead (c : RayCut) : ℝ := (c.encode.getD none).getD 0
  have hCut : Measurable cutRead :=
    (N21_1Pair.measurable_option_getD 0).comp ((N21_1Pair.measurable_option_getD none).comp (comap_measurable RayCut.encode))
  let F (r : Fin n×RayCut×Bool×Ray) := (cutRead r.2.1,r.2.2.2 (N i))
  have hF : Measurable F := (hCut.comp measurable_snd.fst).prodMk
    ((measurable_pi_apply (N i)).comp measurable_snd.snd.snd)
  have hEntry : readSigma P e≤germ b P h
      (fun x=>Schedule.record b.U z (γ x) (schedule b.U z (γ x) q N) .all) B := by
    simpa [e,schedule,RayCut.sample] using entry_readSigma_le_union_germ b hU P z γ
      (fun x=>schedule b.U z (γ x) q N) h B hZ i
  exact (N21_3.readSigma_mono P (N21_3.observed_comp_le (F:=e) hF)).trans hEntry

/-- Apply the exact union-germ conclusion of 25.1 to the genuinely
adapted clipped schedule. Positivity holds on every sample. -/
theorem clipped_union_split {Ω : Type} [MeasurableSpace Ω] {b : Background}
    (hU : b.U≠⊤) {P : Measure Ω} {n : ℕ} [NeZero n]
    (k : ℝ) (z : Fin n→ℂ) (θ : Fin n→ℝ) (h : Ω→Fld b.U)
    (γ : Ω→Fin n→Ray) (hγ : Measurable γ)
    (hf : OrdinaryFamily b k P z θ h γ)
    (hCont : ∀ᵐ x∂P,∀ i l,γ x i l∈planeCont)
    (hCons : ∀ᵐ x∂P,∀ i,Ray.consistent (exhauster (around b.U (z i))) (γ x i))
    (q : Fin n→ℝ) (N : Fin n→ℕ) :
    let s := fun x=>schedule b.U z (γ x) q N
    let Z := fun x=>Schedule.record b.U z (γ x) (s x) .all
    let B := fun x=>Schedule.outside b.U z (γ x) (s x)
    ∃ M,AEMeasurable Z P ∧ Recovers P Z B ∧ GermMean b P h Z B M := by
  intro s Z B
  obtain ⟨ha,hpos⟩ := adapted_clipped_schedule b.U hU P z γ hγ hCont hCons q N
  obtain ⟨hZ,hB,hM,_,_⟩ := n25_1 b k P n n z θ h γ s hf ha .all
  have hE : {x | Schedule.positive (s x)}=univ := by ext x;simp [hpos x]
  rw [hE,Measure.restrict_univ] at hM
  obtain ⟨M,hG⟩ := hM
  exact ⟨M,hZ,hB,hG⟩

/-- The union survivor lies inside the individual actual survivor,
because the corresponding front is included in the union. -/
theorem union_survivor_le {U : Window} {n : ℕ} [NeZero n]
    (z : Fin n→ℂ) (γ : Fin n→Ray) (q : Fin n→ℝ) (N : Fin n→ℕ)
    (i : Fin n)
    (hEx : Exhausts (around U (z i)) (exhauster (around U (z i))))
    (hCons : Ray.consistent (exhauster (around U (z i))) (γ i))
    (hc : ∀ l,Continuous (γ i l).η) (h0 : ∀ l,Tendsto (γ i l).η atBot (𝓝 0))
    (hClosed : IsClosed ((γ i (N i)).trace (clipTime U z γ q N i))) :
    Schedule.outside U z γ (schedule U z γ q N)≤
      N27_5IndividualWindow.read U (z i)
        (clipTime U z γ q N i,(γ i (N i)).absolute (clipTime U z γ q N i)) := by
  let t := clipTime U z γ q N i
  have htrace := front_trace hEx hCons hc h0 (t:=t) (n:=N i) (min_le_right _ _)
  have hRead := N27_5IndividualWindow.points_read_absolute U (z i) t (hc (N i)) hClosed
  intro w hw
  change w∈points (Schedule.outside U z γ (schedule U z γ q N)) at hw
  change w∈points (N27_5IndividualWindow.read U (z i) (t,(γ i (N i)).absolute t))
  rw [hRead,←htrace]
  have hW : w∈points U\Schedule.union U z γ (schedule U z γ q N) := interior_subset hw
  refine ⟨hW.1,?_⟩
  intro hHit
  exact hW.2 ⟨hW.1,subset_closure (mem_iUnion.2 ⟨i,hHit⟩)⟩

end IGBlueprint.Lib.N27_5UnionMean

#print axioms IGBlueprint.Lib.N27_5UnionMean.prefix_trace
#print axioms IGBlueprint.Lib.N27_5UnionMean.front_trace
#print axioms IGBlueprint.Lib.N27_5UnionMean.individual_read_le_germ
#print axioms IGBlueprint.Lib.N27_5UnionMean.clipped_union_split
#print axioms IGBlueprint.Lib.N27_5UnionMean.union_survivor_le
