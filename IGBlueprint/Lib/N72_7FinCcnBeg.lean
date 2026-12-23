import IGBlueprint.Lib.N72_7FinCcnMap
import IGBlueprint.Lib.N72_7FinAcnNear

/-!
# Node 72.7, `CcpNear`: one curve which begins both walks

`Beg`: the curve which `G` reads from the field of the chord, taken to the chord by `kc`, begins the walk from the target. `wide_begin`: this set is `Wide`. `Start`: the same
curve begins the walk from the corner and leaves the half disc of radius `1`. `follow`, `near_of`: with one such `G` the two walks agree near `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Ccn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N6_3Nest (cdisk isCompact_cdisk)
open IGBlueprint.Lib.N72_7Fin.Acn
open IGBlueprint.Lib.N40_1Fin (fk)
open IGBlueprint.Lib.N47_2Fin.Wal (Tri)

variable {ρ τ k : ℝ}

/-- The curve which `G` reads, after the turn `c₀`, in the coordinate of the corner. -/
def zc (K c₀ ρ : ℝ) (G : Fld mw → Curve) (q : (Word × ℝ) × HField) : Curve := G (shift (rc (dual K) ρ q.1.2 (centeredOut (dual K) q.2)) c₀)

theorem zc_meas {K : ℝ} (c₀ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) {G : Fld mw → Curve} (hG : Measurable G) : Measurable (zc K c₀ ρ G) := by
  have a1 : Measurable fun q : (Word × ℝ) × HField => (centeredOut (dual K) q.2, q.1.2) :=
    ((N56_9Fin.meas_out (dual K)).comp measurable_snd).prodMk measurable_fst.snd
  have a2 := (rc_meas h0 h1 (dual K)).comp a1
  exact hG.comp ((shift_meas c₀).comp a2)

/-- The curve which is read begins the walk from the target. -/
def Beg (K c₀ ρ : ℝ) (G : Fld mw → Curve) : Set ((Word × ℝ) × HField) :=
  {q | Gt ρ q.1.2 → (zc K c₀ ρ G q).trace ⊆ closure half ∧ ((zc K c₀ ρ G q).map (kc ρ q.1.2)).Prefix (twk K .left q)}

theorem beg_eq (K c₀ ρ : ℝ) (G : Fld mw → Curve) : Beg K c₀ ρ G = {q : (Word × ℝ) × HField | Gt ρ q.1.2}ᶜ ∪
    ({q | (zc K c₀ ρ G q).trace ⊆ closure half} ∩ {q | ((zz (zc K c₀ ρ G q)).map (kc ρ (ct ρ q.1.2))).Prefix (twk K .left q)}) := by
  ext q
  show (Gt ρ q.1.2 → _ ∧ _) ↔ (¬ Gt ρ q.1.2 ∨ (_ ∧ ((zz (zc K c₀ ρ G q)).map (kc ρ (ct ρ q.1.2))).Prefix _))
  by_cases h : Gt ρ q.1.2
  · by_cases h2 : (zc K c₀ ρ G q).trace ⊆ closure half
    · have h3 : zz (zc K c₀ ρ G q) = zc K c₀ ρ G q := ite_eq_left h2
      rw [h3, ct_eq h]
      exact ⟨fun h4 => Or.inr (h4 h), fun h4 _ => h4.resolve_left (not_not.2 h)⟩
    · exact ⟨fun h4 => absurd (h4 h).1 h2, fun h4 => absurd (h4.resolve_left (not_not.2 h)).1 h2⟩
  · exact ⟨fun _ => Or.inl h, fun _ h4 => absurd h4 h⟩

theorem map_aem (h0 : 0 < ρ) (h1 : ρ < 1) {M : Measure ((Word × ℝ) × HField)} {Z : (Word × ℝ) × HField → Curve} (hZ : Measurable Z) :
    AEMeasurable (fun q => (zz (Z q)).map (kc ρ (ct ρ q.1.2))) M :=
  N42_1Fin.aemeasurable_mapCurve (F := fun q : (Word × ℝ) × HField => kc ρ (ct ρ q.1.2)) (ae_of_all _ fun q => kc_cont h0 h1 (ct_good ρ q.1.2))
    (fun z _ => ((kh_meas ρ (Ccg.jb z)).comp measurable_fst.snd).aemeasurable) (zz_meas.comp hZ).aemeasurable (ae_of_all _ fun q => zz_sub _)

theorem wide_begin {K : ℝ} (hK : 4 < K) (c₀ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) {G : Fld mw → Curve} (hG : Measurable G) : Wide K (Beg K c₀ ρ G) := by
  intro μ _ hμ
  have m1 := zc_meas (K := K) c₀ h0 h1 hG
  have m5 := map_aem (M := μ ⊗ₘ fk K Prod.fst measurable_fst) h0 h1 m1
  have m6 := (m5.prodMk (wide_walk hK .left hμ)).nullMeasurableSet_preimage N64_3Fin.measurableSet_prefix
  have m7 : MeasurableSet {q : (Word × ℝ) × HField | Gt ρ q.1.2} := measurable_fst.snd (gt_meas ρ)
  rw [beg_eq]
  exact m7.compl.nullMeasurableSet.union ((m1 half_meas).nullMeasurableSet.inter m6)

/-- The curve `Z` begins the walk `W` from `0`, stays in the closed half disc of radius `1`, and reaches its arc. -/
structure Start (Z W : Curve) : Prop where
  sub : Z.trace ⊆ pt '' cdisk 1
  pre : Z.Prefix W
  out : ¬ Z.trace ⊆ pt '' ball 0 1
  zero : W.run 0 = pt 0

/-- **Two curves which begin with the same curve in two coordinates.** (After `Acn.follow`; here the times are inside `(0, 1)`.) -/
theorem follow (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) {Z W X : Curve} (hS : Start Z W) (hZX : (Z.map (kc ρ τ)).Prefix X) (hX : X.Simple) {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1)
    (hXc : (X.part 0 c).trace ⊆ kc ρ τ '' (pt '' ball 0 1 ∩ closure half)) :
    ∃ σ ∈ Ioo (0 : ℝ) 1, (W.part 0 σ).trace ⊆ pt '' ball 0 2 ∩ closure half ∧ (W.part 0 σ).map (kc ρ τ) = X.part 0 c := by
  obtain ⟨hZ, hZW, hn, hW0⟩ := hS
  have hcl : pt '' cdisk 1 ⊆ closure half := by rintro _ ⟨z, hz, rfl⟩; exact N4_5.pt_mem_closure_half hz.1
  have hK : IsCompact (pt '' cdisk 1) := (isCompact_cdisk _).image OnePoint.continuous_coe
  have hk : ContinuousOn (kc ρ τ) (pt '' cdisk 1) := (kc_cont h0 h1 hτ).mono hcl
  have hi := kc_inj h0 h1 hτ (r := 1) (by norm_num)
  have hZ0 : pt 0 ∈ Z.trace := by
    obtain ⟨t, ht, rfl⟩ := hZW
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [N17_1Fin.part_run W ht ⟨le_rfl, zero_le_one⟩, mul_zero, hW0]⟩
  have hns : ¬ Z.trace.Subsingleton := fun hs => hn fun x hx => ⟨0, mem_ball_self (by norm_num), hs hZ0 hx⟩
  -- the image of `Z` is not in the image of the open disc
  have hbad : ¬ (Z.map (kc ρ τ)).trace ⊆ (X.part 0 c).trace := fun h2 => hn fun x hx => by
    have h3 : kc ρ τ x ∈ (Z.map (kc ρ τ)).trace := by rw [tr_map hZ hk]; exact ⟨x, hx, rfl⟩
    obtain ⟨y, ⟨⟨z, hz, rfl⟩, hy⟩, e⟩ := hXc (h2 h3)
    have hz2 : z ∈ cdisk 1 := ⟨by
      rcases N5_3Fin.closed_half_cases hy with h | ⟨w, hw, h⟩
      · exact absurd h (OnePoint.coe_ne_infty _)
      · rw [OnePoint.coe_injective h]; exact hw, (mem_ball_zero_iff.1 hz).le⟩
    rw [← hi ⟨z, hz2, rfl⟩ (hZ hx) e]
    exact ⟨z, hz, rfl⟩
  have hcI : c ∈ unitInterval := ⟨hc.1.le, hc.2.le⟩
  rcases N69_4Fin.pre_total ⟨c, hcI, rfl⟩ hZX with h2 | h2
  · obtain ⟨u, hu, e⟩ := h2
    obtain ⟨v, hv, e2, -⟩ := N63_6Fin.img_part hK hZ hk hi hk hi hns hu
    obtain ⟨t, ht, rfl⟩ := hZW
    rw [e] at e2
    have hv1 : v ≠ 1 := fun h => hbad (by rw [← e2, h, N60_4Fin.part_all])
    have e3 := N1_1.part_part W ht hv
    rw [e3] at e2
    have hvt : t * v ∈ unitInterval := unitInterval.mul_mem ht hv
    refine ⟨t * v, ⟨lt_of_le_of_ne hvt.1 fun h3 => ?_, ?_⟩, ?_, e2⟩
    · have h4 := N69_4Fin.nontriv_part hX ⟨le_rfl, zero_le_one⟩ hcI hc.1
      have h5 : (X.part 0 c).trace.Subsingleton := by
        rw [← e2, ← h3]
        have h7 : (W.part 0 0).trace ⊆ {pt 0} := by
          rintro _ ⟨s, hs, rfl⟩
          rw [N17_1Fin.part_run W ⟨le_rfl, zero_le_one⟩ hs, zero_mul]; exact hW0
        rw [tr_map (S := pt '' cdisk 1) (h7.trans (singleton_subset_iff.2 (hZ hZ0))) hk]
        exact (subsingleton_singleton.anti h7).image _
      exact (not_subsingleton_iff.2 h4) h5
    · exact (mul_le_of_le_one_left hv.1 ht.2).trans_lt (lt_of_le_of_ne hv.2 hv1)
    · rw [← e3]
      have h6 := (N72_2Fin.Leg.trace_mono ⟨v, hv, rfl⟩ : (((W.part 0 t).part 0 v).trace ⊆ _)).trans hZ
      exact fun x hx => ⟨image_mono (fun z hz => mem_ball_zero_iff.2 (hz.2.trans_lt (by norm_num))) (h6 hx), hcl (h6 hx)⟩
  · exact absurd (N72_2Fin.Leg.trace_mono h2) hbad

/-- **`CcpNear` for one height and one radius**, from one map `G`. -/
theorem near_of {K h c₀ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {G : Fld mw → Curve} {w : Word} {g : HField} (hτ : Gt ρ τ) (hq : ((w, τ), g) ∈ Beg K c₀ ρ G)
    (hT : Tri (twk K .left ((w, τ), g)) (twk K .right ((w, τ), g)) (crd K w g)) {g' : HField} (hS : Start (G (shift (restrictField mw g') c₀)) (cornerWalk (dual K) h g'))
    (hR : CorReads (dual K) ρ τ (restrictField capWin g') g) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (hX : ((twk K .left ((w, τ), g)).part 0 c).trace ⊆ kc ρ τ '' (pt '' ball 0 1 ∩ closure half)) :
    ∃ σ ∈ Ioo (0 : ℝ) 1, ((cornerWalk (dual K) h g').part 0 σ).trace ⊆ pt '' ball 0 2 ∩ closure half ∧
      ((cornerWalk (dual K) h g').part 0 σ).map (kc ρ τ) = (twk K .left ((w, τ), g)).part 0 c := by
  obtain ⟨-, q2⟩ := hq hτ
  have e : zc K c₀ ρ G ((w, τ), g) = G (shift (restrictField mw g') c₀) := by
    have := reads_eq h0 h1 hτ hR
    rw [N21_2Fin.restrict_restrict mw_cw cw_hw] at this
    rw [this]; rfl
  rw [e] at q2
  exact follow h0 h1 hτ hS q2 hT.sL hc hX

end IGBlueprint.Lib.N72_7Fin.Ccn
