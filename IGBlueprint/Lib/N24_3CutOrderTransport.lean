import IGBlueprint.Lib.N24_3ActualOldHistory
import IGBlueprint.Lib.N24_3CirclePoissonDifference
import IGBlueprint.Lib.N24_3LabelCoherence

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N24_3
open IGBlueprint

/-- A continuous strictly increasing degree-one lift is onto the full
real angle line. -/
theorem orderIso_of_circle_lift {ell : ℝ→ℝ}
    (hc : Continuous ell) (hm : StrictMono ell)
    (hturn : ∀ x,ell (x+fullTurn)=ell x+fullTurn) :
    ∃ E : ℝ≃oℝ,∀ x,E x=ell x := by
  have hp : 0< fullTurn := by unfold fullTurn;positivity
  have htop : Tendsto ell atTop atTop := hm.monotone.tendsto_atTop_atTop fun b=>by
    obtain ⟨n,hn⟩ := exists_nat_ge ((b-ell 0)/fullTurn)
    refine ⟨n*fullTurn,?_⟩
    have hh := lift_correction_int_turn hturn 0 (n:ℤ)
    simp only [Int.cast_natCast,zero_add] at hh
    rw [hh]
    linarith [(div_le_iff₀ hp).1 hn]
  have hbot : Tendsto ell atBot atBot := tendsto_atBot_atBot_of_monotone hm.monotone fun b=>by
    obtain ⟨n,hn⟩ := exists_nat_ge ((ell 0-b)/fullTurn)
    refine ⟨-(n:ℝ)*fullTurn,?_⟩
    have hh := lift_correction_int_turn hturn 0 (-(n:ℤ))
    simp only [Int.cast_neg,Int.cast_natCast,zero_add] at hh
    rw [hh]
    linarith [(div_le_iff₀ hp).1 hn]
  exact ⟨hm.orderIsoOfSurjective ell (hc.surjective htop hbot),fun _=>rfl⟩

/-- An actual forward and reverse real lift induce inverse cut order
maps, independently of which integer turn the driver carries. -/
theorem inverse_cut_lifts {ell ell' : ℝ→ℝ} (hL : Function.LeftInverse ell' ell)
    {u u' : ℝ} (hu : u'= -ell (-u)) (x : ℝ) :
    ell' ((ell (x-u)-ell (-u))-u')-ell' (-u')=x := by
  rw [hu,neg_neg,show ell (x-u)-ell (-u)- -ell (-u)=ell (x-u) by ring,hL,hL]
  ring

/-- The same two-way old-point identities preserve coherence even
when the passive-mark condition is not imposed. -/
theorem coherent_chart_transport {e y : PlaneRay} {T : ℝ} (σ : ℝ≃oℝ)
    (hsource : e.coherentTo (σ T)) (φ : ℝ→(ℝ≃oℝ))
    (hcut : ∀ t≤T,y.cut t=φ t (e.cut (σ t)))
    (hpoint : ∀ s t,s< t→ t≤T→∀ x z,
      y.oldPoint s t (φ s x) (φ t z)↔e.oldPoint (σ s) (σ t) x z) :
    y.coherentTo T := by
  intro s t hst ht x z h
  let a := (φ s).symm x
  let b := (φ t).symm z
  have ha : φ s a=x := (φ s).apply_symm_apply x
  have hb : φ t b=z := (φ t).apply_symm_apply z
  have he := (hpoint s t hst ht a b).1 (by rwa [ha,hb])
  have hh := hsource (σ s) (σ t) (σ.strictMono hst) (σ.monotone ht) a b he
  rw [←ha,←hb,hcut s (hst.le.trans ht),hcut t ht]
  exact ⟨fun h=>(φ t).strictMono (hh.1 ((φ s).lt_iff_lt.1 h)),
    fun h=>(φ t).strictMono (hh.2 ((φ s).lt_iff_lt.1 h))⟩

end IGBlueprint.Lib.N24_3
