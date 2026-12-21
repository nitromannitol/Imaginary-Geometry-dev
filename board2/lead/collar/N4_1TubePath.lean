import IGBlueprint.Lib.N4_1LocalTrades
import IGBlueprint.Lib.N4_1TubeOscillation
import IGBlueprint.Lib.N4_1TubeCell
import IGBlueprint.Lib.N4_1TubePrimitive
import IGBlueprint.Lib.N4_1TubeVariation

/-! Local chart geometry on a compact tube, together with the live
integral equations, gives the pathwise stopped Taylor estimates.
The path may move beyond any single common real chart interval. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type*} {ω : Ω} {M Q D H G : ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 500000 in
theorem tube_path_trades {T : ℝ≥0} {X B J : ℝ≥0 → ℝ} {f d h j : ℝ≥0 → ℝ → ℝ} {V : ℝ≥0 × ℝ → ℝ}
    {P : Set (ℝ≥0 × ℝ)} (hP : IsCompact P)
    (hV : ContinuousOn V P) (hf : ContinuousOn (fun p => f p.1 p.2) P)
    (hj : ContinuousOn (fun p => j p.1 p.2) P)
    (hder : ∀ p ∈ P, HasDerivAt (f p.1) (d p.1 p.2) p.2 ∧
      HasDerivAt (d p.1) (2*h p.1 p.2) p.2 ∧ HasDerivAt (h p.1) (j p.1 p.2) p.2)
    (hgraph : ∀ t ≤ T, (t,X t)∈P) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hcell : ∀ u v : ℝ≥0, u≤v → v≤T → (v:ℝ)-u≤δ₀ → ∀ t∈Icc u v, ∀ x∈uIcc (X u) (X v), (t,x)∈P)
    (hderV : ∀ r : ℝ, 0<r → r<T → ∀ x, (r.toNNReal,x)∈P →
      HasDerivAt (fun t : ℝ => f t.toNNReal x) (V (r.toNNReal,x)) r)
    (hx : Continuous X) (hm : Continuous (M · ω)) (hB : Continuous B)
    (hd : Continuous (D · ω)) (hh : Continuous (H · ω))
    (hX : ∀ t, X t = M t ω+B t) (hQ : ∀ t, Q t ω=M t ω^2-↑(min t T))
    (hG : ∀ t, G t ω=f t (X t)-J t)
    (hD : ∀ t, D t ω=d t (X t)) (hH : ∀ t, H t ω=h t (X t))
    (hfX : ∀ t, X (min t T)=X t) (hfB : ∀ t, B (min t T)=B t)
    (hfJ : ∀ t, J (min t T)=J t)
    (hfM : ∀ t, M (min t T) ω=M t ω) (hfD : ∀ t, D (min t T) ω=D t ω)
    (hfH : ∀ t, H (min t T) ω=H t ω) (hff : ∀ t, f (min t T)=f t)
    {b : ℝ → ℝ} (hb : IntervalIntegrable b volume 0 T)
    (eB : ∀ t≤T, B t-B 0=∫ r in (0:ℝ)..t, b r)
    (eJ : ∀ t≤T, J t-J 0=∫ r in (0:ℝ)..t, V (r.toNNReal,X r.toNNReal)+D r.toNNReal ω*b r+H r.toNNReal ω)
    {K E : ℝ} (hK : 0≤K) (hE : 0≤E) (hhK : ∀ t, |H t ω|≤K)
    (hbound : ∀ u v, u≤v → |tradeError M Q (fun t x => D t x-2*H t x*M t x) H G ω u v|≤E) :
    ∃ C B, 0≤C ∧ 0≤B ∧ ControlledTrades M Q (fun t x => D t x-2*H t x*M t x) H G C B ω := by
  let A := fun t : ℝ≥0 => ((min t T:ℝ≥0):ℝ)
  let L := fun t : ℝ≥0 => ∫ r in (0:ℝ)..(min t T:ℝ≥0), 2+|b r|
  let Z := fun u v => f u (X v)
  let L₀ := ∫ r in (0:ℝ)..T, 2+|b r|
  have hL₀ : 0 ≤ L₀ := intervalIntegral.integral_nonneg T.coe_nonneg fun r _ => by positivity
  have hL := stopped_variation_nonneg hb
  have hfL (t) : L (min t T)=L t := by simp [L,min_assoc]
  have hfQ (t) : Q (min t T) ω=Q t ω := by rw [hQ,hQ t,hfM];simp [min_assoc]
  have hfG (t) : G (min t T) ω=G t ω := by rw [hG,hG t,hff,hfX,hfJ]
  have hfZ (u v) : Z (min u T) (min v T)=Z u v := by simp only [Z,hff,hfX]
  have hA (t) : A (min t T)=A t := by simp [A,min_assoc]
  have hLlive (t : ℝ≥0) (ht : t≤T) : L t=∫ r in (0:ℝ)..t, 2+|b r| := by
    dsimp only [L]
    rw [min_eq_left ht]
  have hLinc (u v) (huv : u≤v) (hv : v≤T) : L v-L u=∫ r in (u:ℝ)..v, 2+|b r| := by
    rw [hLlive v hv,hLlive u (huv.trans hv)]
    exact tube_integral_increment huv hv ((intervalIntegrable_const (c := (2:ℝ))).add hb.abs)
  have hBinc (u v) (huv : u≤v) (hv : v≤T) : B v-B u=∫ r in (u:ℝ)..v,b r := by
    rw [← sub_sub_sub_cancel_right (B v) (B u) (B 0),eB v hv,eB u (huv.trans hv)]
    exact tube_integral_increment huv hv hb
  have hiJ := tube_compensator_integrable hV hx hd hh hgraph hb
  have hJinc (u v) (huv : u≤v) (hv : v≤T) :
      J v-J u=∫ r in (u:ℝ)..v,V (r.toNNReal,X r.toNNReal)+D r.toNNReal ω*b r+H r.toNNReal ω := by
    rw [← sub_sub_sub_cancel_right (J v) (J u) (J 0),eJ v hv,eJ u (huv.trans hv)]
    exact tube_integral_increment huv hv hiJ
  have hsub (u v : ℝ≥0) (huv : u≤v) (hv : v≤T) : uIcc (u:ℝ) v ⊆ uIcc (0:ℝ) T := by
    rw [uIcc_of_le (NNReal.coe_le_coe.2 huv),uIcc_of_le T.coe_nonneg]
    exact fun r hr => ⟨u.coe_nonneg.trans hr.1,hr.2.trans (NNReal.coe_le_coe.2 hv)⟩
  have hdrift (u v : ℝ≥0) (huv : u≤v) : |B v-B u|≤L v-L u := by
    let p := min u T
    let r := min v T
    have hpr : p≤r := min_le_min_right _ huv
    have hrT : r≤T := min_le_right _ _
    have hB' := hBinc p r hpr hrT
    have hL' := hLinc p r hpr hrT
    rw [show B p=B u from hfB u,show B r=B v from hfB v] at hB'
    rw [show L p=L u from hfL u,show L r=L v from hfL v] at hL'
    rw [hB',hL']
    have h := drift_control (ρ := fun _ => 1) (a := fun _ => 1) (NNReal.coe_le_coe.2 hpr)
      intervalIntegrable_const (hb.mono_set (hsub p r hpr hrT)) intervalIntegrable_const
    convert h using 2
    simp only [abs_one]
    congr 1
    funext r
    ring
  have hcut (u v : ℝ≥0) (huv : u≤v) : ((min v T:ℝ≥0):ℝ)-(min u T:ℝ≥0)≤(v:ℝ)-u := by
    rw [NNReal.coe_min,NNReal.coe_min]
    by_cases h : v≤T
    · rw [min_eq_left (NNReal.coe_le_coe.2 h),min_eq_left (NNReal.coe_le_coe.2 (huv.trans h))]
    · rw [min_eq_right (NNReal.coe_le_coe.2 (le_of_not_ge h))]
      rcases le_total u T with he|he
      · rw [min_eq_left (NNReal.coe_le_coe.2 he)]
        linarith [NNReal.coe_le_coe.2 (le_of_not_ge h)]
      · rw [min_eq_right (NNReal.coe_le_coe.2 he),sub_self]
        exact sub_nonneg.2 (NNReal.coe_le_coe.2 huv)
  obtain ⟨C,hC,hsp⟩ := tube_spatial_step hP hj hder (X := X)
  have hR (u v : ℝ≥0) (huv : u≤v) (hδ : (v:ℝ)-u≤δ₀) :
      |Z u v-Z u u-D u ω*(X v-X u)-H u ω*(X v-X u)^2|≤C*|X v-X u|^3 := by
    let p := min u T
    let r := min v T
    have hpr : p≤r := min_le_min_right _ huv
    have hrT : r≤T := min_le_right _ _
    have hh := hsp p r (fun x hx => hcell p r hpr hrT ((hcut u v huv).trans hδ) p ⟨le_rfl,hpr⟩ x hx)
    rw [← hD,← hH,hff,hfX,hfX,hfD,hfH] at hh
    exact hh
  have he : ∀ e : ℝ, 0<e → ∃ δ>0, ∀ u v : ℝ≥0, u≤v → (v:ℝ)-u≤δ →
      VariationEstimate X (M · ω) B A (D · ω) (H · ω) J L Z e u v := by
    intro e he
    obtain ⟨δ,hδ,he'⟩ := cell_bounds_of_compact_tube hP hV
      (uniform_of_frozen hx hfX) (uniform_of_frozen hm hfM) (uniform_of_frozen hB hfB)
      (uniform_of_frozen hd hfD) (uniform_of_frozen hh hfH) hδ₀ hcell hgraph he
    refine ⟨min δ δ₀,lt_min hδ hδ₀,?_⟩
    intro u v huv hδ'
    let p := min u T
    let r := min v T
    have hpr : p≤r := min_le_min_right _ huv
    have hrT : r≤T := min_le_right _ _
    have hsmall := hcut u v huv |>.trans hδ'
    have hP' (t : ℝ≥0) (ht : t∈Icc p r) : (t,X r)∈P :=
      hcell p r hpr hrT (hsmall.trans (min_le_right _ _)) t ht _ right_mem_uIcc
    obtain ⟨hiZ,eZ⟩ := tube_temporal_step hf hV hpr hP' (fun x hx => hderV x
      (p.coe_nonneg.trans_lt hx.1) (hx.2.trans_le (NNReal.coe_le_coe.2 hrT)) _ (hP' _
        (by rw [mem_Icc,← NNReal.coe_le_coe,← NNReal.coe_le_coe,Real.coe_toNNReal _ (p.coe_nonneg.trans hx.1.le)]
            exact ⟨hx.1.le,hx.2.le⟩)))
    have ht := variation_of_live_cell hpr (hb.mono_set (hsub p r hpr hrT)) hiZ
      (hiJ.mono_set (hsub p r hpr hrT)) (hBinc p r hpr hrT) eZ (hJinc p r hpr hrT)
      (hLinc p r hpr hrT) (he' p r hpr hrT (hsmall.trans (min_le_left _ _)))
    unfold VariationEstimate at ht ⊢
    change |X r-X p|≤e ∧ |M r ω-M p ω|≤e ∧ |B r-B p|≤e ∧
      |Z r r-Z p r+D p ω*(B r-B p)+H p ω*((r:ℝ)-p)-(J r-J p)|≤e*(L r-L p) at ht
    simpa only [p,r,hfX,hfM,hfB,hfD,hfH,hfJ,hfZ,hfL,A] using ht
  have hs : ∀ e : ℝ, 0<e → ∃ δ>0, ∀ u v : ℝ≥0, u≤v → (v:ℝ)-u≤δ →
      |tradeError M Q (fun t x => D t x-2*H t x*M t x) H G ω u v|≤
      4*C*|M v ω-M u ω|^3+e*(L v-L u) := by
    exact chart_short_cells (M := M) (Q := Q) (D := D) (H := H) (G := G) (ω := ω) (X := X) (B := B) (A := A) (J := J) (L := L) (Z := Z)
      hK hC hX hQ hG hhK hdrift hδ₀ hR he
  obtain ⟨B',hB',ht⟩ := controlled_of_short_cells (M := M) (Q := Q) (D := fun t x => D t x-2*H t x*M t x) (H := H) (G := G) (ω := ω) (T := T) (L := L) (C := 4*C)
    (by positivity) hL₀ hE hL hfL hfM hfQ (fun t => by simp only [hfD,hfH,hfM])
    hfH hfG hbound hs
  exact ⟨4*C,B',by positivity,hB',ht⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.tube_path_trades
