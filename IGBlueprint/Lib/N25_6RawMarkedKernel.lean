import IGBlueprint.Lib.N25_6GivenRelabel
import IGBlueprint.Lib.N25_6AbsoluteKernelTurn
import IGBlueprint.Lib.N22_1MarkedKernel
import IGBlueprint.Lib.N22_1IndexedGiven
import IGBlueprint.Lib.N21_2NormalizeRestart

set_option autoImplicit false
noncomputable section
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_2 N22_1 LQGMetric

abbrev RawDiskPair := Radial×Fld punctured

/-- The full punctured disk restart, with both raw driver and raw
field shifted according to the integer in the marked observation. -/
def rawMarkedTurn (p : Seed) (z : MarkedHistory×RawDiskPair) : RawDiskPair :=
  let i := historyIndex z.1
  (turnRadial (-(i:ℝ)*fullTurn) z.2.1,shift z.2.2 ((i:ℝ)*p.r))

theorem measurable_rawMarkedTurn (p : Seed) : Measurable (rawMarkedTurn p) := by
  have hi : Measurable (fun z : MarkedHistory×RawDiskPair=>historyIndex z.1) :=
    measurable_historyIndex.comp measurable_fst
  have hR : Measurable (fun z : MarkedHistory×RawDiskPair=>
      turnRadial (-((historyIndex z.1:ℤ):ℝ)*fullTurn) z.2.1) := by
    exact measurable_select hi
      (f:=fun (i : ℤ) (z : MarkedHistory×RawDiskPair)=>turnRadial (-(i:ℝ)*fullTurn) z.2.1)
      (fun i=>(measurable_turnRadial _).comp measurable_snd.fst)
  have hF : Measurable (fun z : MarkedHistory×RawDiskPair=>shift z.2.2 ((historyIndex z.1:ℝ)*p.r)) :=
    measurable_shift_eval.comp (((measurable_of_countable (fun i : ℤ=>(i:ℝ))).comp hi).mul_const _ |>.prodMk measurable_snd.snd)
  exact hR.prodMk hF

def rawMarkedKernel (p : Seed) (K : Kernel CutRec RawDiskPair) : Kernel MarkedHistory RawDiskPair :=
  (Kernel.id ×ₖ K.comap (quotientHistory p) (measurable_quotientHistory p)).map (rawMarkedTurn p)

instance rawMarkedKernel_isMarkov (p : Seed) (K : Kernel CutRec RawDiskPair) [IsMarkovKernel K] :
    IsMarkovKernel (rawMarkedKernel p K) := Kernel.IsMarkovKernel.map _ (measurable_rawMarkedTurn p)

theorem rawMarkedKernel_apply (p : Seed) (K : Kernel CutRec RawDiskPair) [IsMarkovKernel K] (z : MarkedHistory) :
    rawMarkedKernel p K z=(K (quotientHistory p z)).map (fun g=>rawMarkedTurn p (z,g)) := by
  unfold rawMarkedKernel
  rw [Kernel.map_apply _ (measurable_rawMarkedTurn p),Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,
    Measure.map_map (measurable_rawMarkedTurn p) measurable_prodMk_left,Kernel.comap_apply]
  rfl

/-- A marked absolute record is measurably equivalent to the
normalized record on every deterministic earlier-anchor component.
The full radial-and-field conditional law can therefore be turned
by the exact observed integer, in one common kernel. -/
theorem raw_marked_given_of_cut {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (p : Seed) (a : ℝ) (i : ℤ) {e : Ω→PlaneRay} {t : Ω→ℝ} {G : Ω→RawDiskPair}
    (hc : ∀ᵐ x∂P,e x∈N20_0.planeCont) (ht : ∀ᵐ x∂P,a≤t x)
    (K : Kernel CutRec RawDiskPair) [IsMarkovKernel K]
    (hG : Given P (fun x=>(e x).record p.ρ (t x)) G K) :
    let M := fun x=>(t x,(anchoredRay a i (e x)).absolute (t x))
    Given P M (fun x=>rawMarkedTurn p (M x,G x)) (rawMarkedKernel p K) := by
  intro M
  obtain ⟨R,hR,hRead⟩ := exists_marked_record_read p a i
  let H := fun x : Ω=>(e x).record p.ρ (t x)
  have hM : R∘H=ᵐ[P]M := by
    filter_upwards [hc,ht] with x hx htx
    exact hRead (e x) hx (t x) htx
  have hH : quotientHistory p∘M=ᵐ[P]H := by
    filter_upwards [hc] with x hx
    exact (marked_read_inverse p hx a i (t x)).1
  have hGiven := given_relabel K hG hR (measurable_quotientHistory p) hM hH
  exact given_recode hGiven measurable_id (measurable_rawMarkedTurn p) (rawMarkedKernel p K)
    (ae_of_all _ fun z=>by
      rw [Kernel.comap_apply,rawMarkedKernel_apply]
      rfl)

/-- The marked turn commutes with restriction of the disk field.
The raw marked kernel is exactly the absolute lifted disk kernel. -/
theorem rawMarkedKernel_lifted {p : Seed} (hp : p.good)
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels p.q p.b p.C L)
    (K : Kernel CutRec RawDiskPair) [IsMarkovKernel K]
    (z : MarkedHistory) (hc : z.2∈N20_0.planeCont)
    (hX : z.2.X z.1∈Icc 0 fullTurn)
    (hK : K (quotientHistory p z)=(L (z.2.initial p.ρ z.1)).map
      (fun x : DiskPair=>(x.1,restrictField punctured x.2))) :
    rawMarkedKernel p K z=(L (z.2.lifted p.ρ z.1)).map
      (fun x : DiskPair=>(x.1,restrictField punctured x.2)) := by
  let P (x : DiskPair) : RawDiskPair := (x.1,restrictField punctured x.2)
  have hsub : punctured≤dWin := by
    change points punctured⊆points dWin
    rw [points_punctured_disk,N21_1Pair.points_diskWin]
    exact fun _ hz=>hz.1
  have hP : Measurable P :=
    measurable_fst.prodMk ((N2_3R.measurable_restrictField hsub).comp measurable_snd)
  have hI : historyIndex z=z.2.index z.1 := by
    simp [historyIndex,N20_0.planeContinuous,hc]
  let i := z.2.index z.1
  let T := turnPair (2*π*(-i:ℤ)) ((i:ℝ)*p.r)
  have hT : Measurable T := measurable_turnPair _ _
  have he : (fun g=>rawMarkedTurn p (z,g))∘P=P∘T := by
    funext x
    dsimp [rawMarkedTurn,P,T,turnPair]
    rw [hI,restrict_shift hsub]
    congr 1
    simp [i,fullTurn]
    ring
  have hturn := diskKernel_absolute_turn p hp hL z.2 z.1 hX
  rw [rawMarkedKernel_apply,hK]
  change ((L (z.2.initial p.ρ z.1)).map P).map (rawMarkedTurn p∘Prod.mk z)=
    (L (z.2.lifted p.ρ z.1)).map P
  rw [Measure.map_map ((measurable_rawMarkedTurn p).comp measurable_prodMk_left) hP,
    show (rawMarkedTurn p∘Prod.mk z)∘P=P∘T from he,←Measure.map_map hP hT]
  rw [hturn]

end IGBlueprint.Lib.N25_6
