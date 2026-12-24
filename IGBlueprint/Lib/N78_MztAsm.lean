import IGBlueprint.Lib.N78_MztLaw

/-!
# Node 78.1, `cx_cond`: `ReadEqStep` from its parts

`readJoinO : ReadJoinStepO`: `ReadEqStep` from `SeenStep`, `BackStepO`, `EdgeStepJ`, `HeadStepJ`, `ChamberStepJ`, the word step for `joinedH`, `LandStepJ`. The level is `cutLevel` of the
observation, the edge is `edgeOf` of it, the landing event is `Arrives` on the records of `BackStepO`. `cxCond_ofO`: `cx_cond` from the open parts, with the corrected text.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzt
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Mzf
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology
attribute [local irreducible] edgeOf Curve.through Curve.firstTime Arrives

/-- One pair. -/
theorem read_pairO {p : PairParameters} {u : ℝ} {δ : Decor} {e : Exp} {D : ℝ} {j : Bool} {x : DirectedPair}
    {G₁ G₂ G₃ G₄ G₅ G₆ G₇ : Set (DirectedPair × (Ray × Ray))} (hp : p.good) (hx : orderedLifts (liftA x) (liftB x) x)
    (hs : SameLens e j (pr x j)) (a₁ : BackClaimO p u δ e D j G₁ x) (a₂ : N78_Myu.EdgeClaimJ p u δ e D j G₂ x) (a₃ : N78_Myu.HeadClaimJ p u δ e D j G₃ x)
    (a₄ : N78_Myu.ChamberClaimJ p u δ e D j G₄ x) (a₅ : N78_Myz.WordClaimC N78_Mzd.joinedH p u δ e D j G₅ x) (a₆ : N78_Myu.LandClaimJ p u δ e D j G₆ x)
    (a₇ : SeenClaim p u δ e D j G₇ x) :
    ReadEqClaim p u δ e D j (G₁ ∩ (G₂ ∩ (G₃ ∩ (G₄ ∩ (G₅ ∩ (G₆ ∩ G₇)))))) x := by
  intro Cn hCn
  have hl : ContinuousOn (look (lensM e j x)) (closure half) := lens_cont hx hs.1
  obtain ⟨O, hOm, b₁, hR⟩ := a₁ Cn hCn
  have b₂ := a₂ Cn hCn
  choose St hSt b₃ using a₃
  choose R hRm bR using fun k => hR (St k) (hSt k) k
  choose V Tr hV hTr b₇ using fun k => a₇ Cn hCn (St k) (hSt k)
  have hEm := edge_meas hl hOm
  have hLn : ∀ k, MeasurableSet {z : (Three × Curve) × Curve | z.1 ∈ R k ∧ Arrives (O z.1.1) (lensM e j x) (!j) z.2} := fun k =>
    (measurable_fst (hRm k)).inter (((hOm.comp measurable_fst.fst).prodMk measurable_snd) (arrives_meas hl (!j)))
  refine ⟨fun k => cutLevel u D (O k), fun k => edgeOf (lensM e j x) (O k), St, (level_meas u D).comp hOm, hEm, hSt, fun g hg => ?_⟩
  refine ⟨fun k => {z | z.1 ∈ R k ∧ Arrives (O z.1.1) (lensM e j x) (!j) z.2}, V, Tr, hLn, hV, hTr, ?_⟩
  have b₄ := fun k => a₄ Cn hCn (St k) (hSt k)
  have b₅ := fun k => a₅ Cn hCn (St k) (hSt k) (g k) (hg k)
  have b₆ := fun k => a₆ (St k) (hSt k)
  filter_upwards [b₁, b₂, ae_all_iff.2 b₃, ae_all_iff.2 b₄, ae_all_iff.2 b₅, ae_all_iff.2 b₆, ae_all_iff.2 b₇, ae_all_iff.2 bR] with h e₁ e₂ e₃ e₄ e₅ e₆ e₇ eR
  refine ⟨fun hb x' γ hwit hT => ?_, fun hal hin => ?_⟩
  · have hJ := hb.1
    have w₁ := witness_mono (fun _ h => h.1) hwit
    have hobs : obs e δ x' γ = O (threeAt p e j x Cn h) := e₁ hb x' γ w₁
    have hk : cutLevel u D (obs e δ x' γ) = cutLevel u D (O (threeAt p e j x Cn h)) := by rw [hobs]
    obtain ⟨f₃, f₄⟩ := e₂ hJ x' γ (witness_mono (fun _ h => h.2.1) hwit)
    obtain ⟨f₁, f₂⟩ := e₃ _ hJ x' γ (witness_mono (fun _ h => h.2.2.1) hwit) hk
    obtain ⟨f₅, f₆⟩ := e₆ _ hJ x' γ (witness_mono (fun _ h => h.2.2.2.2.2.1) hwit) f₁ f₂
    obtain ⟨f₇, f₈⟩ := e₇ _ hb x' γ (witness_mono (fun _ h => h.2.2.2.2.2.2) hwit) f₁ f₂ hT
    have hr := (eR _).1 hb x' γ w₁ hk f₂
    have hc₄ := e₄ _ hJ x' γ (witness_mono (fun _ h => h.2.2.2.1) hwit) f₁ f₂
    have hc₅ := e₅ _ hb x' γ (witness_mono (fun _ h => h.2.2.2.2.1) hwit) f₁ f₂
    have hlaw := wit_law hp.1 (hobs ▸ hEm.1 _) (measurable_prodMk_left (x := recAt p e j x Cn (St (cutLevel u D (O (threeAt p e j x Cn h)))) h) (hLn (cutLevel u D (O (threeAt p e j x Cn h)))))
      ((hTr (cutLevel u D (O (threeAt p e j x Cn h)))).comp (measurable_prodMk_left (x := recAt p e j x Cn (St (cutLevel u D (O (threeAt p e j x Cn h)))) h)))
      (fun c => ⟨fun h => hobs ▸ h.2, fun h => ⟨hr, hobs ▸ h⟩⟩) hwit.2.1 hT hc₄ hc₅ f₆ f₈
    rw [hobs] at f₁ f₄ f₅ f₇ hlaw
    exact ⟨f₁, f₃, f₄, ⟨hr, f₅⟩, f₇, hlaw⟩
  · obtain ⟨c₁, c₂, c₃⟩ := (eR _).2 hin.1 hal hin.2
    exact ⟨c₁, c₂, fun x' γ hG hF hZ => (c₃ x' γ hG.1 hF hZ).1⟩

/-- **`ReadEqStep` from its parts.** -/
theorem readJoinO : ReadJoinStepO := by
  intro hS hB hE hH hC hW hL p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₁, c₁, o₁⟩ := hB p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₂, c₂, o₂⟩ := hE p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₃, c₃, o₃⟩ := hH p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₄, c₄, o₄⟩ := hC p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₅, c₅, o₅⟩ := hW p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₆, c₆, o₆⟩ := hL p P hp hP u hu δ hm hf ht e D j
  obtain ⟨G₇, c₇, o₇⟩ := hS p P hp hP u hu δ hm hf ht e D j
  refine ⟨G₁ ∩ (G₂ ∩ (G₃ ∩ (G₄ ∩ (G₅ ∩ (G₆ ∩ G₇))))),
    conull_inter c₁ (conull_inter c₂ (conull_inter c₃ (conull_inter c₄ (conull_inter c₅ (conull_inter c₆ c₇))))), ?_⟩
  filter_upwards [o₁, o₂, o₃, o₄, o₅, o₆, o₇, N77_1Fin.lifts_ordered p P hP] with x a₁ a₂ a₃ a₄ a₅ a₆ a₇ hx hs
  exact read_pairO hp hx hs (a₁ hs) (a₂ hs) (a₃ hs) (a₄ hs) (a₅ hs) (a₆ hs) (a₇ hs)

/-- The same from `BackStepH` (`BackClaim` for all smaller sets) and `ObsStepJ`. -/
theorem readEq_ofH (hS : SeenStep) (hB : BackStepH) (hO : N78_Myu.ObsStepJ) (hE : N78_Myu.EdgeStepJ) (hH : N78_Myu.HeadStepJ) (hC : N78_Myu.ChamberStepJ)
    (hW : ForPairs (N78_Myz.WordClaimC N78_Mzd.joinedH)) (hL : N78_Myu.LandStepJ) : ReadEqStep :=
  readJoinO hS (backO_of hB hO) hE hH hC hW hL

/-- **`cx_cond` from the open parts**, with the join of the geometry done. `hJ` is the join of the law side for `CoverStepS`; see `cxCond_ofE` for any other form. -/
theorem cxCond_ofO (hJ : CxJoinStepS) (hW : WorldEqStep) (hC : CoverStepS) (hS : SeenStep) (hB : BackStepO)
    (hSt : StopStep) (hCh : N78_Mxw.ChordStepB) (hE : N78_Myu.EdgeStepJ) (hH : N78_Myu.HeadStepJ) (hCm : N78_Myu.ChamberStepJ)
    (hWd : ForPairs (N78_Myz.WordClaimC N78_Mzd.joinedH)) (hL : N78_Myu.LandStepJ) : CxCond :=
  hJ hW hC hSt hCh (readJoinO hS hB hE hH hCm hWd hL)

/-- The same for a join of the law side in any form: it is enough that it takes `ReadEqStep`. -/
theorem cxCond_ofE (hJ : ReadEqStep → CxCond) (hS : SeenStep) (hB : BackStepO) (hE : N78_Myu.EdgeStepJ) (hH : N78_Myu.HeadStepJ) (hCm : N78_Myu.ChamberStepJ)
    (hWd : ForPairs (N78_Myz.WordClaimC N78_Mzd.joinedH)) (hL : N78_Myu.LandStepJ) : CxCond :=
  hJ (readJoinO hS hB hE hH hCm hWd hL)

end IGBlueprint.Lib.N78_Mzt
