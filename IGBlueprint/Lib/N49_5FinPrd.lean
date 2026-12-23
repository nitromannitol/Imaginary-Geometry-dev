import IGBlueprint.Lib.N49_5FinPrR
import IGBlueprint.Lib.N47_2FinLawDis

/-!
# Node 49.5: the step `ProdStep`

The conditional law of the field given the band of the fixed target is the product over its disks. `test_ae`: for almost every field all tests have the right
probability. `prod_at`: then the product follows. `prodStep`: the step.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N56_9Fin (fullLift properShape geometricBanks liftedGeometry)

attribute [-instance] curveTopology

variable {K : ℝ} {w : Word} {u : ℂ} {v : ℕ → ℂ} {κn : ℕ → BankPair → Measure HField} {κ : BankPair → Measure HField}

theorem meas_ev {l : List (Bx × ℕ)} (h : Adm hWin l) : MeasurableSet (evA l) := meas_evA h

theorem null_tx (hZ : AEMeasurable (geometricBanks K w u) (w.field K)) (hX : AEMeasurable (fullLift K w u) (w.field K)) (t : Tst)
    (ha : ∀ i, Adm hWin (t.2.2.1 i)) : NullMeasurableSet (Tx K w u t) (w.field K) := by
  have e : Tx K w u t = ⋂ i : t.1, (fun g => pcs (planeList i) (geometricBanks K w u g, fullLift K w u g)) ⁻¹' evB (t.2.1 i) ∩ evA (t.2.2.1 i) := by
    ext g; simp only [mem_iInter]; rfl
  rw [e]
  exact NullMeasurableSet.iInter fun i => (((measurable_pcs _).comp_aemeasurable (hZ.prodMk hX)).nullMeasurableSet_preimage (meas_evB _)).inter
    (meas_ev (ha i)).nullMeasurableSet

theorem null_tn {v : ℂ} (hv : v ∈ H) (hZ : AEMeasurable (geometricBanks K w v) (w.field K)) (hX : AEMeasurable (fullLift K w v) (w.field K)) (t : Tst)
    (hN : Near v u (et t / 2)) (ha : ∀ i, Adm hWin (t.2.2.1 i)) : NullMeasurableSet (Tn K w u v t) (w.field K) := by
  have e : Tn K w u v t = ⋂ i : t.1, (fun g => ypc v u (et t / 2) (gm u v (planeList i)) (geometricBanks K w v g, fullLift K w v g)) ⁻¹' evB (t.2.1 i) ∩
      evA (t.2.2.1 i) := by
    ext g; simp only [mem_iInter]; rfl
  rw [e]
  exact NullMeasurableSet.iInter fun i => ((aem_ypc hv hN _ (hZ.prodMk hX)).nullMeasurableSet_preimage (meas_evB _)).inter
    (meas_ev (ha i)).nullMeasurableSet

section Fib
variable {F : HField → BankPair} {Q : BankPair → Measure HField} {P : Measure HField} [IsProbabilityMeasure P]

/-- Null-measurable events stay null-measurable in the fibres. -/
theorem null_fib (h : Given P F id Q) {A : Set HField} (hA : NullMeasurableSet A P) : ∀ᵐ g ∂P, NullMeasurableSet A (Q (F g)) := by
  obtain ⟨B, hB, e⟩ := hA
  filter_upwards [N27_1Fin.fibre_ae h (q := fun x => (x ∈ A) = (x ∈ B)) e] with g hg
  exact ⟨B, hB, hg⟩

theorem aem_fib (h : Given P F id Q) {X : HField → Curve} (hX : AEMeasurable X P) : ∀ᵐ g ∂P, AEMeasurable X (Q (F g)) := by
  filter_upwards [N27_1Fin.fibre_ae h hX.ae_eq_mk] with g hg
  exact ⟨_, hX.measurable_mk, hg⟩

end Fib

/-- **All tests have the right probability.** -/
theorem test_ae (hK : 4 < K) (hu : u ∈ H) (hvH : ∀ n, v n ∈ H) (hv : Tendsto v atTop (𝓝 u)) (hZ : AEMeasurable (geometricBanks K w u) (w.field K))
    (hX : AEMeasurable (fullLift K w u) (w.field K)) (hL : ∀ n, liftedGeometry K w (v n)) (hκ : Given (w.field K) (geometricBanks K w u) id κ)
    (hκn : ∀ n, Given (w.field K) (geometricBanks K w (v n)) id (κn n)) (hF : ∀ᵐ g ∂w.field K, Fg K w u v κn g)
    (hl : ∀ᵐ g ∂w.field K, ∀ s, Tendsto (fun n => (geometricBanks K w (v n) g s).fd (geometricBanks K w u g s)) atTop (𝓝 0)) (t : Tst)
    (ha : ∀ i, Adm hWin (t.2.2.1 i)) : ∀ᵐ g ∂w.field K, Gt u t (geometricBanks K w u g) →
      ∫ x, (Tx K w u t).indicator (fun _ => (1 : ℝ)) x ∂κ (geometricBanks K w u g) = th K w u t (geometricBanks K w u g) := by
  have := N7_1F.isProb_word K w
  obtain ⟨N, hN⟩ := eventually_atTop.1 (near_ev hu hv (half_pos (et_pos t)) (by linarith [et_lt t, et_pos t]))
  have hb : ∀ (A : Set HField) (g : HField), |A.indicator (fun _ => (1 : ℝ)) g| ≤ 1 := fun A g => by
    by_cases h : g ∈ A
    · rw [indicator_of_mem h]; simp
    · rw [indicator_of_notMem h]; simp
  refine cond_lim (Zn := fun n => geometricBanks K w (v (n + N))) (κn := fun n => κn (n + N)) (ξ := (Tx K w u t).indicator fun _ => 1)
    (ξn := fun n => (Tn K w u (v (n + N)) t).indicator fun _ => 1) (G := {Z | Gt u t Z}) (θ := th K w u t) hκ (fun n => hκn _) ?_ ?_ (fun n => ?_) (hb _)
    (fun n => hb _) ?_
  · filter_upwards [hl] with g hg
    refine tendsto_pi_nhds.2 fun s => ?_
    have h1 : Tendsto (fun n => dist (geometricBanks K w (v n) g s) (geometricBanks K w u g s)) atTop (𝓝 0) := hg s
    exact (tendsto_iff_dist_tendsto_zero.2 h1).comp (tendsto_add_atTop_nat N)
  · exact aemeasurable_const.indicator₀ (null_tx hZ hX t ha)
  · exact aemeasurable_const.indicator₀ (null_tn (hvH _) (hL _).1 (hL _).2.1 t (hN _ (Nat.le_add_left _ _)).2 ha)
  · filter_upwards [hF] with g hg hG
    obtain ⟨h1, h2⟩ := hg.lims hu hvH hv hK t ha hG
    exact ⟨h1.comp (tendsto_add_atTop_nat N), h2.comp (tendsto_add_atTop_nat N)⟩

/-- **From the tests to the product**, for one field. -/
theorem prod_at (hK : 4 < K) (hu : u ∈ H) (hvH : ∀ n, v n ∈ H) (hv : Tendsto v atTop (𝓝 u)) {g : HField} (hg : Fg K w u v κn g) {μ : Measure HField}
    [IsProbabilityMeasure μ] (hs : ∀ᵐ x ∂μ, geometricBanks K w u x = geometricBanks K w u g) (hX : AEMeasurable (fullLift K w u) μ)
    (hn : ∀ t : Tst, (∀ i, Adm hWin (t.2.2.1 i)) → NullMeasurableSet (Tx K w u t) μ)
    (ht : ∀ t : Tst, (∀ i, Adm hWin (t.2.2.1 i)) → Gt u t (geometricBanks K w u g) →
      ∫ x, (Tx K w u t).indicator (fun _ => (1 : ℝ)) x ∂μ = th K w u t (geometricBanks K w u g)) :
    N57_2Fin.coverGraphs K w u (geometricBanks K w u g) (Dc K w u (geometricBanks K w u g)) μ := by
  have hK0 : 0 < K := by linarith
  have b := bg_of hg.shape
  set Z := geometricBanks K w u g with hZ
  have hD : ∀ C ∈ Z.disks, (Dc K w u Z C).coverValid K w u Z C := fun C hC => hg.valid hu hvH hv hK0 hC
  refine graphs_lab hK b hD fun s h1 h2 h3 => ?_
  have hsh : ∀ i : s, Sh u (Dc K w u Z (cof Z i)) (cof Z i).U := fun i => sh_of b hu (h1 i i.2) (hD _ (h1 i i.2))
  have hpr : ∀ i : s, IsProbabilityMeasure (Jd K (Dc K w u Z (cof Z i))) := fun i => N7_1F.isProb_word K _
  -- one distance for all labels
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ i : s, closure (cof Z i).U ⊆ Reg (2 * (1 / ((k : ℝ) + 2))) := by
    have h4 : ∀ i : s, ∀ᶠ k : ℕ in atTop, closure (cof Z i).U ⊆ Reg (2 * (1 / ((k : ℝ) + 2))) := fun i => by
      obtain ⟨n, hn⟩ := (hg.link _ (h1 i i.2)).exists
      obtain ⟨η, h5, h6⟩ := hn.far
      have h7 : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 2))) atTop (𝓝 0) := by
        have h8 : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        simpa using (h8.inv_tendsto_atTop.const_mul 2)
      filter_upwards [h7.eventually (gt_mem_nhds h5.1)] with k hk
      exact h6.trans (reg_mono hk.le)
    exact (eventually_all.2 h4).exists
  refine tests_law (ι := s) (μ := μ) (P := fun i x => (cof Z i).piece (fullLift K w u x)) (F := fun i => (Dc K w u Z (cof Z i)).coverField K u)
    (J := fun i => Jd K (Dc K w u Z (cof Z i))) (Ψ := fun i => Psi K (Dc K w u Z (cof Z i))) (𝒜 := fun i => Ev (On u (cof Z i).U)) (fun i => ?_)
    (fun i => (hsh i).meas) (fun i => aem_draw hK (hD _ (h1 i i.2)).1.1.1.1.2 (hD _ (h1 i i.2)).2.2.2.1.2.1) (fun i => ev_pi _) (fun i => ev_univ _)
    (fun i => ev_empty _) (fun i => by rw [(hsh i).sig, gen_ev (on_le (hsh i))]) fun B E hE => ?_
  · have h4 : ∀ x, (cof Z i).piece (fullLift K w u x) = pcs (planeList i) (Z, fullLift K w u x) := fun x =>
      (pcs_eq b.ord (h1 i i.2) (b.half _ (h1 i i.2)) (h2 i i.2) _).symm
    simp only [h4]
    exact (measurable_pcs _).comp_aemeasurable (aemeasurable_const.prodMk hX)
  · choose hE1 l hl hE2 using hE
    let t : Tst := ⟨s, B, l, k⟩
    have ha : ∀ i, Adm hWin (t.2.2.1 i) := fun i p hp => (hl i p hp).trans (on_le (hsh i))
    have hG : Gt u t Z := ⟨fun i j e => Subtype.ext (h3 i.2 j.2 e), fun i => h1 i i.2, fun i => h2 i i.2, hk, hl⟩
    have h4 := ht t ha hG
    rw [hg.th_eq hu hvH hv hK t hG E fun i => ⟨hE1 i, hE2 i⟩, integral_indicator₀ (hn t ha), setIntegral_const, smul_eq_mul, mul_one] at h4
    have h5 : Tx K w u t =ᵐ[μ] ⋂ i : s, (fun x => (cof Z i).piece (fullLift K w u x)) ⁻¹' evB (B i) ∩ (Dc K w u Z (cof Z i)).coverField K u ⁻¹' E i := by
      filter_upwards [hs] with x hx
      refine propext ?_
      show (∀ i : s, _) ↔ x ∈ ⋂ i : s, _
      rw [mem_iInter]
      refine forall_congr' fun i => ?_
      show (pcs (planeList i) (geometricBanks K w u x, fullLift K w u x) ∈ evB (B i) ∧ x ∈ evA (l i)) ↔ _
      rw [hx, pcs_eq b.ord (h1 i i.2) (b.half _ (h1 i i.2)) (h2 i i.2), ← hE2 i]; rfl
    rw [← measure_congr h5]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun i _ => measure_ne_top _ _)).1 h4

/-- **The step `ProdStep`.** -/
theorem prodStep : ProdStep := by
  intro K w u v hK _ hu hvn hv hb hZ hX hae
  have := N7_1F.isProb_word K w
  have hK4 : 4 < K := hK.1
  have hvH : ∀ n, v n ∈ H := fun n => (hvn n).1
  choose κn hκn hq using fun n => (hb n).2
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : Nonempty HField := ⟨0⟩
  have hκ := N22_1Fin.given_condDistrib (P := w.field K) (F := geometricBanks K w u) (G := id) hZ aemeasurable_id
  set κ : BankPair → Measure HField := fun Z => condDistrib id (geometricBanks K w u) (w.field K) Z with hκd
  have hF : ∀ᵐ g ∂w.field K, Fg K w u v κn g := by
    have a1 := ae_all_iff.2 fun n => ae_of_ae_map (hκn n).1 (hq n)
    have a2 := ae_all_iff.2 fun n => (hb n).1.2.2
    have a3 := ae_all_iff.2 fun n => fibre_eq (hκn n)
    have a4 := ae_all_iff.2 fun n => N27_1Fin.fibre_ae (hκn n) (hb n).1.2.2
    have a5 : ∀ᵐ g ∂w.field K, ∀ n t, Near (v n) u (et t / 2) → (∀ i, Adm hWin (t.2.2.1 i)) →
        NullMeasurableSet (Tn K w u (v n) t) (κn n (geometricBanks K w (v n) g)) := by
      refine ae_all_iff.2 fun n => ae_all_iff.2 fun t => ?_
      by_cases h1 : Near (v n) u (et t / 2)
      · by_cases h2 : ∀ i, Adm hWin (t.2.2.1 i)
        · exact (null_fib (hκn n) (null_tn (hvH n) (hb n).1.1 (hb n).1.2.1 t h1 h2)).mono fun g hg _ _ => hg
        · exact ae_of_all _ fun g _ h => absurd h h2
      · exact ae_of_all _ fun g h => absurd h h1
    filter_upwards [hae, a1, a2, a3, a4, a5] with g b1 b2 b3 b4 b5 b6
    exact ⟨b1.1, b1.2.2, b2, fun n => (b3 n).1, b4, fun n => (b5 n).mono fun x hx => hx.1, b6⟩
  have ht : ∀ᵐ g ∂w.field K, ∀ t : Tst, (∀ i, Adm hWin (t.2.2.1 i)) → Gt u t (geometricBanks K w u g) →
      ∫ x, (Tx K w u t).indicator (fun _ => (1 : ℝ)) x ∂κ (geometricBanks K w u g) = th K w u t (geometricBanks K w u g) := by
    refine ae_all_iff.2 fun t => ?_
    by_cases h2 : ∀ i, Adm hWin (t.2.2.1 i)
    · exact (test_ae hK4 hu hvH hv hZ hX (fun n => (hb n).1) hκ hκn hF (hae.mono fun g hg => hg.2.1) t h2).mono fun g hg _ => hg
    · exact ae_of_all _ fun g h => absurd h h2
  have hn : ∀ᵐ g ∂w.field K, ∀ t : Tst, (∀ i, Adm hWin (t.2.2.1 i)) → NullMeasurableSet (Tx K w u t) (κ (geometricBanks K w u g)) := by
    refine ae_all_iff.2 fun t => ?_
    by_cases h2 : ∀ i, Adm hWin (t.2.2.1 i)
    · exact (null_fib hκ (null_tx hZ hX t h2)).mono fun g hg _ => hg
    · exact ae_of_all _ fun g h => absurd h h2
  refine ⟨κ, hκ, N47_2FinLaw.ae_map_of_ae' hZ ?_⟩
  filter_upwards [hF, ht, hn, fibre_eq hκ, aem_fib hκ hX, ae_of_ae_map hκ.1 hκ.2.2.2.1] with g c1 c2 c3 c4 c5 c6
  exact ⟨_, prod_at hK4 hu hvH hv c1 c4 c5 c3 c2⟩

end IGBlueprint.Lib.N49_5Fin
