import IGBlueprint.Lib.N28_1_StationaryWindows
import IGBlueprint.Lib.N28_1WindowEnd

/-! A repeated physical point lies in the old hull of any intervening
cut. A sufficiently short actual window with a separated terminal
force has interior disk tip, so every physical repeat ends at one of
the two collision gaps. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1CloseGap
open N23_1 N28_1StationaryWindows N28_1WindowEnd

theorem closing_gap_of_windows {a : PlaneRay} (ha : a.generated) (hU : Continuous a.U)
    (hwin : ∀ s : ℚ,LocalWindowFull (a.inward s).W (fun r=>2*π-a.X ((s:ℝ)+r)))
    {u t : ℝ} (hut : u<t) (he : a.η u=a.η t) : a.X t=0∨a.X t=fullTurn := by
  have hgap := ((ha t).2.2.2 t le_rfl).1
  by_contra hn
  have hX : a.X t∈Ioo (0:ℝ) (2*π) := by
    push_neg at hn
    exact ⟨lt_of_le_of_ne hgap.1 (Ne.symm hn.1),lt_of_le_of_ne hgap.2 hn.2⟩
  obtain ⟨δ,hδ,hδU⟩ := Metric.continuousAt_iff.1 (hU.continuousAt (x:=t)) (1/200) (by norm_num)
  let C := max 1 |Real.cot (1/8)|
  have hC : 0<C := one_pos.trans_le (le_max_left ..)
  let d := min (δ/2) (min ((1/100:ℝ)^2) (1/(8*C)))
  have hd : 0<d := by dsimp [d];positivity
  obtain ⟨s,hslo,hst⟩ := exists_rat_btwn (show max u (t-d)<t from max_lt_iff.2 ⟨hut,sub_lt_self _ hd⟩)
  have hus : u<(s:ℝ) := (le_max_left _ _).trans_lt hslo
  let τ : ℝ≥0 := ⟨t-s,sub_nonneg.2 hst.le⟩
  have hτ : 0<τ := sub_pos.2 hst
  have hτt : (s:ℝ)+(τ:ℝ)=t := by change (s:ℝ)+(t-(s:ℝ))=t;ring
  have hτd : (τ:ℝ)<d := by change t-(s:ℝ)<d;linarith [(le_max_right u (t-d)).trans_lt hslo]
  have hτδ : (τ:ℝ)<δ := hτd.trans_le ((min_le_left _ _).trans (by linarith))
  have hτs : (τ:ℝ)≤(1/100:ℝ)^2 := hτd.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTc : Real.cot (1/8)*(2*(τ:ℝ))≤1/4 := by
    have hb : (τ:ℝ)≤1/(8*C) := hτd.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc
      _ ≤ C*(2*(τ:ℝ)) := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_right ..)) (by positivity)
      _ ≤ C*(2*(1/(8*C))) := mul_le_mul_of_nonneg_left (by linarith) hC.le
      _ = 1/4 := by field_simp;ring
  let W := (a.inward (s:ℝ)).W
  let g : Angle := fun r=>2*π-a.X ((s:ℝ)+r)
  have hW : Continuous W := continuous_const.sub ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have hosc (r : ℝ≥0) (hr : r≤2*τ) : |W r-W 0|≤1/100 := by
    have hsN : dist (s:ℝ) t<δ := by rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.2 hst.le)]; linarith [hτt,hτδ]
    have hrN : dist ((s:ℝ)+r) t<δ := by
      have hr' : (r:ℝ)≤2*(τ:ℝ) := by exact_mod_cast hr
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith [hτt,r.coe_nonneg,hτδ]
    have h₁ := hδU hsN
    have h₂ := hδU hrN
    rw [Real.dist_eq] at h₁ h₂
    have hread : W r-W 0=a.U s-a.U ((s:ℝ)+r) := by dsimp [W,PlaneRay.inward];ring
    rw [hread,show a.U (s:ℝ)-a.U ((s:ℝ)+r)=(a.U s-a.U t)-(a.U ((s:ℝ)+r)-a.U t) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hg0 : g 0∈Icc (0:ℝ) (2*π) := by
    have hs : a.X (s:ℝ)∈Icc 0 (2*π) := ((ha t).2.2.2 s hst.le).1
    change 2*π-a.X ((s:ℝ)+0)∈Icc _ _
    rw [add_zero]
    exact ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have hgτ : g τ∈Ioo (0:ℝ) (2*π) := by
    dsimp [g];rw [hτt];exact ⟨by linarith [hX.2],by linarith [hX.1]⟩
  have hI : (a.inward (s:ℝ)).tip τ∈D := local_end_interior hW (hwin s) hτ hτs hTc hosc hg0 hgτ
  have hmem := N24_5Ray.mem_of_mem_D (N24_5Ray.atTip_of_generated ha (s:ℝ)).1 hI
  have hstep := ((ha t).2.2.2 (s:ℝ) hst.le).2.2.2 τ hτt.le
  rw [hstep.2.1,hτt,←he] at hmem
  have htrace : a.η u∈a.trace (s:ℝ) := mem_insert_of_mem _ ⟨u,hus.le,rfl⟩
  exact (connectedComponentIn_subset _ _ hmem) ⟨a.η u,htrace,rfl⟩

theorem ae_closing_gap {p : Seed} (hp : p.good) (hk : p.q<4) :
    ∀ᵐ a∂p.rayLaw,∀ u t,u<t→a.η u=a.η t→a.X t=0∨a.X t=fullTurn := by
  filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1,ae_actual_windows hp hk] with a ha hw
  intro u t hut he
  exact closing_gap_of_windows ha.1 (N24_5.continuous_U_of_generated ha.1) (fun s=>(hw s).1) hut he

end IGBlueprint.Lib.N28_1CloseGap

#print axioms IGBlueprint.Lib.N28_1CloseGap.closing_gap_of_windows
#print axioms IGBlueprint.Lib.N28_1CloseGap.ae_closing_gap
