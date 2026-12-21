import IGBlueprint.Lib.N22_1TruncatedTraceUnique
import IGBlueprint.Lib.N22_1FiniteGapContract
import IGBlueprint.Lib.N22_1PassiveUnique
import IGBlueprint.Lib.N22_1ExtendAngles
import IGBlueprint.Lib.N20_0GapAllCuts

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology
open scoped NNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 OneRad

/-- An initial absolute record and the real center innovation through
a deterministic horizon identify the entire marked truncated record.
This is the pathwise input for the Borel innovation reader. -/
theorem truncated_innovation_unique {p : Seed} (hp : p.good) {a b : PlaneRay} {V : Window}
    {s : ℝ} (haS : s≤a.exitTime V) (hbS : s≤b.exitTime V) (H : ℝ≥0)
    (ha : a.stoppedAt V) (hb : b.stoppedAt V)
    (hga : a.geometricTo (a.exitTime V)) (hgb : b.geometricTo (b.exitTime V))
    (hac : a∈planeCont) (hbc : b∈planeCont)
    (hpassa : p.ρ=0→a.passiveTo (a.exitTime V)) (hpassb : p.ρ=0→b.passiveTo (b.exitTime V))
    (hInit : a.absolute s=b.absolute s)
    {C D X Y : ℝ→ℝ} (hC₀ : C s=centerValue a p s) (hD₀ : D s=centerValue b p s)
    (hNoise : ∀ u : ℝ≥0,u≤H→C (s+u)-C s=D (s+u)-D s)
    (hPreA : ∀ t : ℝ,t≤a.exitTime V→extendedDriver p C X t=a.U t ∧
      (p.ρ≠0→X t=a.X t))
    (hPreB : ∀ t : ℝ,t≤b.exitTime V→extendedDriver p D Y t=b.U t ∧
      (p.ρ≠0→Y t=b.X t))
    (hGoodA : p.ρ≠0→GoodGap p.q p.ρ p.μ (a.X s) (fun u=>C (s+u)-C s) (fun u=>X (s+u)))
    (hGoodB : p.ρ≠0→GoodGap p.q p.ρ p.μ (b.X s) (fun u=>D (s+u)-D s) (fun u=>Y (s+u))) :
    (min (s+H) (a.exitTime V),a.absolute (min (s+H) (a.exitTime V)))=
      (min (s+H) (b.exitTime V),b.absolute (min (s+H) (b.exitTime V))) := by
  have hUinit (t : ℝ) (ht : t ≤ s) : a.U t=b.U t := by
    have h := congrArg (fun e : PlaneRay=>e.U t) hInit
    simpa only [PlaneRay.absolute,Function.comp_apply,min_eq_right ht] using h
  have hXinit (t : ℝ) (ht : t ≤ s) : a.X t=b.X t := by
    have h := congrArg (fun e : PlaneRay=>e.X t) hInit
    simpa only [PlaneRay.absolute,Function.comp_apply,min_eq_right ht] using h
  have hCinit : C s=D s := by
    rw [hC₀,hD₀,centerValue_explicit,centerValue_explicit,hUinit s le_rfl]
    simp only [PlaneRay.V,hUinit s le_rfl,hXinit s le_rfl]
  have hCenter (t : ℝ) (ht₀ : s≤t) (ht₁ : t ≤ s+H) : C t=D t := by
    let u := (t-s).toNNReal
    have hsu : s+(u:ℝ)=t := by
      change s+((t-s).toNNReal:ℝ)=t
      rw [Real.coe_toNNReal _ (sub_nonneg.2 ht₀)]
      ring
    have hu : u≤H := Real.toNNReal_le_iff_le_coe.2 (by linarith)
    have h := hNoise u hu
    rw [hsu,hCinit] at h
    linarith
  let T := min (min (s+H) (a.exitTime V)) (min (s+H) (b.exitTime V))
  have htA : T≤a.exitTime V := (min_le_left _ _).trans (min_le_right _ _)
  have htB : T≤b.exitTime V := (min_le_right _ _).trans (min_le_right _ _)
  have htH : T ≤ s+H := (min_le_left _ _).trans (min_le_left _ _)
  have hXfuture (hρ : p.ρ≠0) (t : ℝ) (ht₀ : s≤t) (ht₁ : t ≤ s+H) : X t=Y t := by
    have hx := hGoodA hρ
    have hy := hGoodB hρ
    let u := (t-s).toNNReal
    have hu : u≤H := Real.toNNReal_le_iff_le_coe.2 (by linarith)
    have hsu : s+(u:ℝ)=t := by
      change s+((t-s).toNNReal:ℝ)=t
      rw [Real.coe_toNNReal _ (sub_nonneg.2 ht₀)]
      ring
    let B₀ (v : ℝ≥0) := -(C (s+v)-C s)
    have hx₀ : X (s+0)=a.X s := by simpa [cotInt_zero] using hx.2.2.2 0
    have hy₀ : Y (s+0)=b.X s := by simpa [cotInt_zero] using hy.2.2.2 0
    have hB (v : ℝ≥0) (hv : v≤u) : B₀ v=-(D (s+v)-D s) := by
      exact congrArg Neg.neg (hNoise v (hv.trans hu))
    have hX (v : ℝ≥0) (hv : v≤u) :
        noCollisionTime (fun w=>X (s+w)) v ∧
        X (s+v)=X (s+0)+Real.sqrt p.q*B₀ v-p.q*p.μ*v+
          (p.ρ+2)/2*cotInt (fun w=>X (s+w)) v := by
      refine ⟨hx.2.2.1 v,?_⟩
      have he := hx.2.2.2 v
      change X (s+(v:ℝ))=_ at he
      rw [hx₀,he]
      unfold B₀
      ring
    have hY (v : ℝ≥0) (hv : v≤u) :
        noCollisionTime (fun w=>Y (s+w)) v ∧
        Y (s+v)=Y (s+0)+Real.sqrt p.q*B₀ v-p.q*p.μ*v+
          (p.ρ+2)/2*cotInt (fun w=>Y (s+w)) v := by
      refine ⟨hy.2.2.1 v,?_⟩
      have he := hy.2.2.2 v
      change Y (s+(v:ℝ))=_ at he
      rw [hy₀,he,hB v hv]
      ring
    have hh := finite_gap_contract p.q p.ρ p.μ hp.2.le (s:=0) (t:=u) bot_le hx.1 hy.1 hX hY
    rw [NNReal.coe_zero,add_zero,hsu,←add_zero s,hx₀,hy₀,hXinit s le_rfl,sub_self,abs_zero,mul_zero] at hh
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hh (abs_nonneg _)))
  have hU : EqOn a.U b.U (Iic T) := by
    intro t ht
    by_cases hts:t ≤ s
    · exact hUinit t hts
    have hc := hCenter t (le_of_not_ge hts) (ht.trans htH)
    rw [←(hPreA t (ht.trans htA)).1,←(hPreB t (ht.trans htB)).1]
    by_cases hρ:p.ρ=0
    · simp [extendedDriver,uu,hρ,hc]
    · simp [extendedDriver,hc,hXfuture hρ t (le_of_not_ge hts) (ht.trans htH)]
  have hXeq : EqOn a.X b.X (Iic T) := by
    by_cases hρ:p.ρ=0
    · have hPa := hpassa hρ
      have hPb := hpassb hρ
      apply passive_separator_unique_to
        ⟨fun u v huv hv=>hPa.1 u v huv (hv.trans htA),
          fun u v huv hv=>hPa.2 u v huv (hv.trans htA)⟩
        ⟨fun u v huv hv=>hPb.1 u v huv (hv.trans htB),
          fun u v huv hv=>hPb.2 u v huv (hv.trans htB)⟩
        hU hac.1.1 hbc.1.1 hac.2 hbc.2
      · exact fun u hu=>(hga.2.2.2 u (hu.trans htA)).1
      · exact fun u hu=>(hgb.2.2.2 u (hu.trans htB)).1
    · intro t ht
      by_cases hts:t ≤ s
      · exact hXinit t hts
      rw [←(hPreA t (ht.trans htA)).2 hρ,←(hPreB t (ht.trans htB)).2 hρ]
      exact hXfuture hρ t (le_of_not_ge hts) (ht.trans htH)
  exact truncated_trace_unique (s+H) ha hb hga hgb hU hXeq

end IGBlueprint.Lib.N22_1
