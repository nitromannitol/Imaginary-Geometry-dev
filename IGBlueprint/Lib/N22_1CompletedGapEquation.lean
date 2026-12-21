import IGBlueprint.Lib.N22_1ExtendAngles
import IGBlueprint.Lib.N22_1GapAppend
import IGBlueprint.Lib.N22_1RelativeGapEq
import IGBlueprint.Lib.N20_0GapAllCuts
import IGBlueprint.Lib.N21_1PairPrefixCongr

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad

theorem noCollisionTime_mono {X : Angle} {u v : ℝ≥0}
    (h : noCollisionTime X v) (huv : u≤v) : noCollisionTime X u := by
  have hle : (u:ℝ)≤v := NNReal.coe_le_coe.2 huv
  have hs : Icc (0:ℝ) (u:ℝ)⊆Icc 0 (v:ℝ) := Icc_subset_Icc le_rfl hle
  have hsub : uIcc (0:ℝ) (u:ℝ)⊆uIcc 0 (v:ℝ) := by
    rw [uIcc_of_le (show (0:ℝ)≤(u:ℝ) from u.2),uIcc_of_le (show (0:ℝ)≤(v:ℝ) from v.2)]
    exact hs
  exact ⟨(Measure.restrict_mono hs le_rfl).absolutelyContinuous.ae_le h.1,
    h.2.1.mono_set hsub,h.2.2.mono_set hsub⟩

/-- Appending a canonical solution at the actual exit gives a complete
gap solution on the same absolute center clock at every earlier cut. -/
theorem completed_gap_equation {p : Seed} (hp : p.good) {e : PlaneRay} {s T : ℝ}
    (hs : s≤T) (hU : Continuous e.U) (hX : Continuous e.X)
    (hRange : ∀ t≤T,e.X t∈Icc 0 (2*π))
    (hn : ∀ t : ℝ≥0,t≤(T-s).toNNReal→noCollisionTime (fun u=>e.X (s+u)) t)
    (hForce : ∀ t : ℝ≥0,t≤(T-s).toNNReal→e.V (s+t)-e.V s=cotInt (fun u=>e.X (s+u)) t)
    {β : ℝ→ℝ} (hβ : Continuous β) {Z : Angle}
    (hZ : GoodGap p.q p.ρ p.μ (e.X T) (fun u=>β (T+u)-β T) Z) :
    GoodGap p.q p.ρ p.μ (e.X s)
      (fun t=>extendedCenter p e T β (s+t)-extendedCenter p e T β s)
      (fun t=>extendedGap e T Z (s+t)) := by
  let L := extendedCenter p e T β
  let G (u : ℝ≥0) := extendedGap e T Z (s+u)
  let B (u : ℝ≥0) := -(L (s+u)-L s)
  let v := (T-s).toNNReal
  have hv : s+(v:ℝ)=T := by change s+((T-s).toNNReal:ℝ)=T; rw [Real.coe_toNNReal _ (sub_nonneg.2 hs)];ring
  have hz0 : Z 0=e.X T := by simpa [cotInt_zero] using hZ.2.2.2 0
  have hGc : Continuous G :=
    (continuous_extendedGap hX hZ.1 hz0).comp (continuous_const.add NNReal.continuous_coe)
  have hG0 : G 0=e.X s := by simp [G,extendedGap,hs]
  have hB0 : B 0=0 := by simp [B]
  have hpre (t : ℝ≥0) (ht : t≤v) : G t∈Icc 0 (2*π) ∧ noCollisionTime G t ∧
      G t=G 0+Real.sqrt p.q*(B t-B 0)-p.q*p.μ*t+(p.ρ+2)/2*cotInt G t := by
    have hst : s+(t:ℝ)≤T := by linarith [NNReal.coe_le_coe.2 ht]
    have hEq : EqOn G (fun u : ℝ≥0=>e.X (s+u)) (Icc 0 t) := by
      intro u hu
      have hsu : s+(u:ℝ)≤T := by linarith [NNReal.coe_le_coe.2 hu.2]
      simp [G,extendedGap,hsu]
    have hGt := hEq (show t∈Icc 0 t from ⟨zero_le,le_rfl⟩)
    have hNC := N21_1Pair.noCollisionTime_congr_on (fun u hu=>(hEq ⟨zero_le,hu⟩).symm) (hn t ht)
    have hL : L (s+t)-L s=centerValue e p (s+t)-centerValue e p s := by
      simp [L,extendedCenter,hs,hst]
    have hV : e.V (s+t)-e.V s=∫ u in (0:ℝ)..t,Real.cot (e.X (s+u)/2) := by
      rw [hForce t ht]
      unfold cotInt
      apply intervalIntegral.integral_congr
      intro u hu
      have h0 := ((uIcc_of_le (show (0:ℝ)≤(t:ℝ) from t.2)) ▸ hu).1
      simp only [Real.coe_toNNReal _ h0]
    have hL' : (fun t : ℝ=>L (s+t)) t-(fun t : ℝ=>L (s+t)) 0=
        centerValue e p (s+t)-centerValue e p s := by simpa using hL
    have he := (relative_force_center_to_gap (e:=e) (L:=fun t=>L (s+t)) (t:=t) hp s hL' hV).1
    have hCot : cotInt G t=cotInt (fun u : ℝ≥0=>e.X (s+u)) t := by
      unfold cotInt
      apply intervalIntegral.integral_congr
      intro u hu
      have hu' : u∈Icc (0:ℝ) (t:ℝ) :=
        (uIcc_of_le (show (0:ℝ)≤(t:ℝ) from t.2)) ▸ hu
      change Real.cot (G u.toNNReal/2)=Real.cot (e.X (s+(u.toNNReal:ℝ≥0))/2)
      rw [hEq ⟨zero_le,Real.toNNReal_le_iff_le_coe.2 hu'.2⟩]
    refine ⟨hGt.symm ▸ hRange _ hst,hNC,?_⟩
    rw [hGt,hG0,hB0,hCot]
    dsimp only
    rw [he]
    simp [B]
    ring
  have hGpost : (fun u : ℝ≥0=>G (v+u))=Z := by
    funext u
    have he : s+((v+u:ℝ≥0):ℝ)=T+u := by rw [NNReal.coe_add,←add_assoc,hv]
    by_cases hu:u=0
    · subst u
      simp [G,extendedGap,hv,hz0]
    have hpos : 0<(u:ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hu)
    unfold G extendedGap
    rw [he,if_neg (by linarith : ¬T+(u:ℝ)≤T)]
    simp
  have hBpost : (fun u : ℝ≥0=>B (v+u)-B v)=fun u : ℝ≥0=>-(β (T+u)-β T) := by
    funext u
    have he : s+((v+u:ℝ≥0):ℝ)=T+u := by rw [NNReal.coe_add,←add_assoc,hv]
    dsimp [B,L]
    rw [←NNReal.coe_add,he,hv]
    simp [extendedCenter,min_eq_right (by linarith [u.2] : T≤T+(u:ℝ))]
    ring
  have hPost : GapEq p.q p.ρ p.μ (fun u=>B (v+u)-B v) (fun u=>G (v+u)) := by
    rw [hBpost,hGpost]
    exact OneRad.gapEq_of_goodGap hZ (by simp)
  have hFull := gapEq_append_prefix hGc hB0 (hG0.symm ▸ hRange s hs) hpre hPost
  have hFinal := goodGap_of_gapEq hFull
  simpa only [B,G,L,hG0] using hFinal

end IGBlueprint.Lib.N22_1
