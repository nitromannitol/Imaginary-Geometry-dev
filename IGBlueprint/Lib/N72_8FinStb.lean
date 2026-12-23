import IGBlueprint.Lib.N72_8FinSta
import IGBlueprint.Lib.N72_0Fin

/-!
# Node 72.8: the starts of the banks, for `avoid K ≤ c`

`wide_starts`: each bank begins with an arc of its source ray. This is the germ step of 72.0 without the chart `packedLog`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole pre_of_ordered)
open IGBlueprint.Lib.N57_2Fin (liftC Is wp wp_zero lift_end)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N22_1Fin (RayPath rayDecode)
open IGBlueprint.Lib.N72_2Fin (Stm72_2 marked_legal marked_total first last)
open IGBlueprint.Lib.N72_0FinSrc (sourceSeed)
open IGBlueprint.Lib.N72_0Fin.Vis (OneMark sB sO)

/-- **From the germ of 72.0 to the starts** (not random). -/
theorem starts_of_germ {p : ConeProfile} {x : DiskPair} (hw : Whole x.1) (hA : AllGen x.1.W) (h0 : x.1.W 0 = 0) {Z : BankPair} (hZ : Is Z (liftC x.1))
    {c : (n : ℕ) → Side → Fld (sO n) → RayPath} (hl : Fair c) (hx : Read p c x) {n : ℕ} (hG : N72_0Fin.Vis.Germ (sB n) (sO n) (c n) x.1 (-x.2)) : Starts p x Z := by
  intro s
  have hP := pre_of_ordered hZ.ord
  obtain ⟨R, hR⟩ := hG Z hZ s
  have h1 := starts_of (hP.walk s).1 ((hP.walk s).2.1.trans (lift_end hA hw)) ?_ (hl n s (restrictField (sO n) (-x.2))) (R := R) fun v hv hv' => ?_
  · filter_upwards [h1, Iic_mem_atBot ((rayDecode (c n s (restrictField (sO n) (-x.2)))).exitTime (sB n))] with S ⟨v, hv, e⟩ hS
    exact ⟨v, hv, e.trans (rayArc_congr fun t ht => ((hx n s t (ht.trans hS)).2).symm)⟩
  · obtain ⟨κ, k⟩ := N57_2Fin.exists_kap hw hA
    refine (hP.walk s).2.2.trans ?_
    show (liftC x.1).run 0 = pole
    rw [← k.zero, k.run, N57_2Fin.lc_zero hA, wp_zero]
  · have h1 := (hR v hv).2 hv'
    unfold N72_0Fin.Vis.bk at h1
    rw [mem_ofPred_eq, h0, Complex.ofReal_zero, sub_zero] at h1
    exact h1

/-- **Each bank begins with an arc of its source ray**, for `avoid K ≤ c`. -/
theorem wide_starts (h72 : Stm72_2) (H : ∀ (K : ℝ) (q : Seed), q.sector K → OneMark K q) {p : ConeProfile} (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : avoid p.K ≤ p.c) : ∀ᵐ x ∂markedLaw p, Starts p x (banks p x) := by
  have hs := N72_0Fin.seed_sector hp hr
  have hc' := N72_0Fin.Bas.avoid_low hp hc
  obtain ⟨c, h1, h2, h3⟩ := N72_0Fin.Ltc.germ_ae hs (H _ _ hs) h72 (by rw [N72_0Fin.seed_ρ hp]; exact hc)
  have h4 := h3 (N72_2Fin.markedWord p) p.C (marked_legal hp hc') (by rw [marked_total, N72_0Fin.seed_ρ hp]) (N72_0Fin.kap_eq hp)
  obtain ⟨n, hn, -⟩ := N65_3Fin.exists_list
  filter_upwards [h72 p hp hc' (fun _ => univ) (fun _ _ => Eventually.of_forall fun _ => mem_univ _) _ hn, N72_0Fin.baseStep h72 p hp hc,
    N72_0Fin.germStep h72 H p hp hr hc, h4, read_of hp hr h1] with x x1 hB x2 x4 x5
  obtain ⟨Z, hZ⟩ := hB.banks
  obtain ⟨-, hN⟩ := x2 hB Z hZ
  rw [N72_0Fin.banks_eq (N72_0Fin.shapeStep p _ _ x Z x1 hB hZ hN)]
  obtain ⟨m, hm⟩ := x4 hB.whole hB.gen hB.late ⟨first p, last p, hB.span⟩
  exact starts_of_germ hB.whole hB.gen hB.start hZ (fun n s φ => (h2 n s φ).lin) x5 hm

end IGBlueprint.Lib.N72_8Fin
