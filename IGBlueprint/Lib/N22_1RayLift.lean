import IGBlueprint.Lib.N22_1LiftTransport
import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N21_2Lift

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib

/-- The absolute entrance lift before clipping. -/
def liftRay (e : PlaneRay) (i : ℤ) : PlaneRay := ⟨fun s=>e.U s+(i:ℝ)*fullTurn,e.X,e.η⟩

theorem liftRay_frac (e : PlaneRay) (i : ℤ) (t : ℝ) : fracTurn ((liftRay e i).U t)=fracTurn (e.U t) := by
  unfold fracTurn liftRay
  rw [show (i:ℝ)*fullTurn=2*π*i by unfold fullTurn;ring,N21_2.cis_add,N21_2.cis_int,mul_one]

theorem liftRay_inward (e : PlaneRay) (i : ℤ) (s : ℝ) : (liftRay e i).inward s=e.inward s := by
  have hW (t : ℝ≥0) : -fracTurn ((liftRay e i).U s)-((liftRay e i).U (s+t)-(liftRay e i).U s)=
      -fracTurn (e.U s)-(e.U (s+t)-e.U s) := by rw [liftRay_frac];dsimp [liftRay];ring
  unfold PlaneRay.inward PlaneRay.w
  simp only [hW]
  rfl

theorem liftRay_extMean (p : Seed) (hp : p.good) (e : PlaneRay) (i : ℤ) (s : ℝ) (z : ℂ) :
    (liftRay e i).extMean p s z=e.extMean p s z+(i:ℝ)*p.r := by
  have hV : -(liftRay e i).V s=-e.V s+2*π*(-i:ℤ) := by unfold liftRay PlaneRay.V fullTurn;push_cast;ring
  have hU : -(liftRay e i).U s=-e.U s+2*π*(-i:ℤ) := by unfold liftRay fullTurn;push_cast;ring
  unfold PlaneRay.extMean PlaneRay.lifted
  rw [hU,hV,N21_2.reciprocal_harmonic_turn p hp]
  change (CircleWord.reciprocal (-e.U s) (-e.V s) p.ρ).harmonic p.q p.C (e.jCoord s z)-((-i:ℤ):ℝ)*p.r+e.chartTerm p s z = _
  push_cast
  ring

theorem liftRay_index (e : PlaneRay) (i : ℤ) (t : ℝ) : (liftRay e i).index t=e.index t+i := by
  have h := index_spec (liftRay e i) t
  rw [liftRay_frac] at h
  change e.U t+(i:ℝ)*fullTurn-fracTurn (e.U t)=(((liftRay e i).index t):ℝ)*fullTurn at h
  have hf : fullTurn≠0 := by unfold fullTurn;positivity
  apply Int.cast_injective (α:=ℝ)
  push_cast
  apply mul_right_cancel₀ hf
  rw [←h]
  have he:=index_spec e t
  rw [add_mul]
  linarith

theorem liftRay_absolute (e : PlaneRay) (i : ℤ) (t : ℝ) :
    (liftRay e i).absolute t=liftRay (e.absolute t) i := rfl

theorem liftRay_noLift (e : PlaneRay) (i : ℤ) (t : ℝ) :
    (liftRay e i).absolute t=liftRay (e.noLift t) (e.index t+i) := by
  unfold PlaneRay.absolute PlaneRay.noLift liftRay
  congr 1
  funext s
  push_cast
  have h:=index_spec e t
  simp only [Function.comp_apply,min_comm t s]
  ring_nf at h ⊢
  linarith

theorem liftRay_banks (p : Seed) (hp : p.good) (e : PlaneRay) (i : ℤ) (s : ℝ)
    (hb : e.hasBanks p s) (ho : IsOpen (e.outside s)) :
    EqOn ((liftRay e i).mean p s) (fun z=>e.mean p s z+(i:ℝ)*p.r) (e.outside s) ∧
      (liftRay e i).hasBanks p s := by
  have hlim (z : ℂ) (hz : z∈e.outside s \ e.exterior s) :
      Tendsto (fun t=>(liftRay e i).extMean p t z) (𝓝[<] (e.loss z))
        (𝓝 (e.mean p s z+(i:ℝ)*p.r)) := by
    refine ((hb.2 z hz).add tendsto_const_nhds).congr' (Eventually.of_forall fun t=>?_)
    exact (liftRay_extMean p hp e i t z).symm
  have hm : EqOn ((liftRay e i).mean p s) (fun z=>e.mean p s z+(i:ℝ)*p.r) (e.outside s) := by
    intro z hz
    by_cases he : z∈e.exterior s
    · change (if z∈e.exterior s then (liftRay e i).extMean p s z else _) = _
      rw [if_pos he,liftRay_extMean p hp]
      unfold PlaneRay.mean
      simp only [if_pos he]
    · change (if z∈e.exterior s then _ else limUnder (𝓝[<] (e.loss z)) (fun t=>(liftRay e i).extMean p t z)) = _
      rw [if_neg he]
      exact (hlim z ⟨hz,he⟩).limUnder_eq
  refine ⟨hm,?_,?_⟩
  · intro z hz
    have he : (liftRay e i).mean p s =ᶠ[𝓝 z] fun w=>e.mean p s w+(i:ℝ)*p.r := (show ∀ᶠ w in 𝓝 z,w∈e.outside s from ho.mem_nhds hz).mono hm
    apply (InnerProductSpace.harmonicAt_congr_nhds he).2
    exact (hb.1 z hz).add (InnerProductSpace.harmonicAt_const _)
  · intro z hz
    change Tendsto (fun t=>(liftRay e i).extMean p t z) (𝓝[<] (e.loss z)) (𝓝 ((liftRay e i).mean p s z))
    rw [hm hz.1]
    exact hlim z hz

end IGBlueprint.Lib.N22_1
