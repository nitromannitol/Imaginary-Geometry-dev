import IGBlueprint.Lib.Stm34_4
import IGBlueprint.Lib.N48_3FinCelEnd
import IGBlueprint.Lib.N48_3FinAsm
import IGBlueprint.Lib.N48_3FinStg
import IGBlueprint.Lib.N48_2FinTop

/-!
# Node 48.3: the assembly in one disk

`exists_later`: a mark is visited before one of the targets with positive probability. `cells_ae`: in almost every slice the last clause holds at all
labels of the disk. `closing`: the node for each filling, from 34.4 and the projection test in the slices.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin hiding rec_ac
open IGBlueprint.Lib.N31_2Fin (dy)
open IGBlueprint.Lib.N36_2Fin.Fie (bas)
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_2Fin

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- **A mark is visited before one of the targets with positive probability.** -/
theorem exists_later (E : Env K G F q L R) (hdy : dy ⊆ range q) (i : ℕ) : ∃ b, ¬ ∀ᵐ h ∂plaw (sd (dual K)), h ∉ act (dual K) (q b) q i := by
  have := E.prob
  by_contra hc
  push Not at hc
  obtain ⟨h, h1, -, h7⟩ := ((ae_all_iff.2 hc).and (N32_3Fin.good_ctr E.flow E.ver 0)).exists
  obtain ⟨_, h2, v, hv, rfl⟩ := h7.thru.dense.inter_open_nonempty _ isOpen_Ioi ⟨_, lt_add_one ((ctr (dual K) h).through (q i))⟩
  have hv' : v ∈ dy := by
    rcases hv with rfl | hv
    · exact N32_2Fin.zero_mem_dy
    · exact hv
  obtain ⟨b, rfl⟩ := hdy hv'
  exact h1 b h2

/-- **The last clause at all labels of the disk, in almost every slice.** -/
theorem cells_ae (E : Env K G F q L R) (hP : Proj K G) {i : ℕ} (hi : q i = 0) (hq : ∀ a, q a ∈ dyadicSeeds ⊤) (hdy : dy ⊆ range q) (hqd : DenseRange q)
    (hb : ∀ᵐ g ∂JJ K, (pairG K G g).blocks half) (hm : ∀ ℓ ∈ H, ∀ᵐ g ∂JJ K, (pairG K G g).firstTime {pt ℓ} < (pairG K G g).firstTime {pole}) (b : ℕ) :
    ∀ᵐ h ∂plaw (sd (dual K)), ∀ m, h ∈ EE K b q L R i m → ∀ w, cellG K G (lm K b q i m (bas (dual K) (q b) q L R i h)) w := by
  refine ae_all_iff.2 fun m => E.pe_ae.1 ?_
  filter_upwards [ae_all_iff.2 fun a => chd_ae E hP (b := b) hi hq m a, E.fct_ae b i m, ae_restrict_mem₀ (E.ee_null b i m)] with h h1 h2 h3 w
  have S := h2.tw
  have hin : InjOn (lE K b q L R i h).project H := fun w hw v hv e => S.prj_inj hw hv (congrArg (· + q i) e)
  obtain ⟨zs, hz, -, hl⟩ := exists_labels S.val hin S.ext hqd hdy
  have hℓ := (lb_spec S.ext h3.2).1
  refine cell_of E.fill hb (hm _ hℓ) (pick E.fill.meas (W := zs) hz.1.2 fun n => ?_)
  obtain ⟨a, ha, hna⟩ := hl n
  rw [hna]
  exact h1 a ha

/-- **48.3 for each filling**, from 34.4 and the projection test in the slices. -/
theorem closing (h14 : PrjStep) (h4 : Open34_4) (hK : narrow K) (hG : Fill K G) : closingG K G := by
  obtain ⟨z₀, hz₀⟩ := labels_of (markStep h14) labelStep visitStep hitStep h4 hK hG
  have hS := pair_ae hK hG
  have hE := endStep K G hK hG
  have hP : Proj K G := by
    filter_upwards [hS, hE, chordStep K G z₀ hK hG hz₀ hE] with g h1 h2 h3
    have hx : pole ∈ (pairG K G g).trace := by rw [h1.2.2.1]; exact N1_1.pole_mem_closure_half
    have h0 : pole ≠ (pairG K G g).start := by rw [h1.1]; exact OnePoint.infty_ne_coe _
    refine ⟨hx, ?_⟩
    rw [ite_eq_right h0]
    obtain ⟨T, hT⟩ := h3
    refine ⟨T, ?_⟩
    have e : (pairG K G g).through {pole} = pairG K G g := by
      unfold Curve.through
      rw [N36_2Fin.first_eq h2]
      exact N1_1.part_zero_one _
    rwa [e]
  have hU := uniStep h4 K G hK hG hP
  have hB : ∀ᵐ g ∂JJ K, (pairG K G g).blocks half := by
    filter_upwards [hS, hU] with g h3 h4 using N36_2Fin.blocks_of_cvx h3.2.2.1 h4
  have hm : ∀ ℓ ∈ H, ∀ᵐ g ∂JJ K, (pairG K G g).firstTime {pt ℓ} < (pairG K G g).firstTime {pole} := fun ℓ hℓ => by
    filter_upwards [hS, hE] with g h1 h2
    have hx : pt ℓ ∈ (pairG K G g).trace := by rw [h1.2.2.1]; exact subset_closure ⟨ℓ, hℓ, rfl⟩
    obtain ⟨t, ht, e⟩ := hx
    rw [N36_2Fin.first_eq h2]
    refine lt_of_le_of_lt (csInf_le ⟨0, ?_⟩ (Or.inr ⟨ht, e⟩)) (lt_of_le_of_ne ht.2 fun h5 => ?_)
    · rintro s (rfl | h6)
      · exact zero_le_one
      · exact h6.1.1
    · have h6 : (1 : ℝ) ∈ (pairG K G g).times pole := by rw [h2]; rfl
      rw [h5, h6.2] at e
      exact OnePoint.infty_ne_coe _ e
  obtain ⟨q, hqi, hqr⟩ := N31_7Fin.exists_enum_inj
  have hdy : dy ⊆ range q := hqr.ge
  have hq : ∀ a, q a ∈ dyadicSeeds ⊤ := fun a => hqr.le (mem_range_self a)
  have hqd : DenseRange q := by
    show Dense (range q)
    rw [hqr]; exact fun x => N31_3Fin.dyadic_dense ⊤ trivial
  obtain ⟨F, L, R, E⟩ := exists_env hK h4 hG ⟨hqd, hqi⟩ hdy
  obtain ⟨i, hi⟩ := hdy N32_2Fin.zero_mem_dy
  obtain ⟨b, hb⟩ := exists_later E hdy i
  have h1 : ∀ᵐ h ∂plaw (sd (dual K)), ∀ m, h ∈ EE K b q L R i m → Fct K G F b q L R i m h ∧
      ∀ zs, Labs (lE K b q L R i h) (q i) zs → (∀ᵐ g ∂JJ K, (pairG K G g).denseVisits zs) →
        ∀ j, zs j = lm K b q i m (bas (dual K) (q b) q L R i h) → markedG K G zs (zs j) :=
    ae_all_iff.2 fun m => E.pe_ae.1 ((E.fct_ae b i m).and (markStep h14 K G F q L R E hq hdy b i m))
  obtain ⟨h, hh, h2, h3, h5⟩ : ∃ h, h ∈ act (dual K) (q b) q i ∧ h ∈ EE K b q L R i b ∧ (∀ m, h ∈ EE K b q L R i m → Fct K G F b q L R i m h ∧
      ∀ zs, Labs (lE K b q L R i h) (q i) zs → (∀ᵐ g ∂JJ K, (pairG K G g).denseVisits zs) →
        ∀ j, zs j = lm K b q i m (bas (dual K) (q b) q L R i h) → markedG K G zs (zs j)) ∧
      ∀ m, h ∈ EE K b q L R i m → ∀ w, cellG K G (lm K b q i m (bas (dual K) (q b) q L R i h)) w := by
    by_contra hc
    refine hb ?_
    filter_upwards [h1, E.tgt_ae b i, cells_ae E hP hi hq hdy hqd hB hm b] with h g1 g2 g4 g3
    exact hc ⟨h, g3, g2 g3, g1, g4⟩
  have S := (h3 b h2).1.tw
  have hin : InjOn (lE K b q L R i h).project H := fun w hw v hv e => S.prj_inj hw hv (congrArg (· + q i) e)
  obtain ⟨zs, hz, hl, hlm⟩ := exists_labels S.val hin S.ext hqd hdy
  have hv := pair_dense hK hG hz
  refine ⟨?_, N15_6.fieldGraph_graphPath (by linarith [hK.1]) (N3_2.ordered_adj _ _), zs, ⟨hz, hv, fun j => ?_⟩, fun j w _ => ?_⟩
  · filter_upwards [hP, hE, hS, hU, hB] with g h1 h2 h3 h4 h5
    exact ⟨h1, h2, h5, N36_2Fin.fills_of h3.2.2.1 h4 h3.2.1 h2 h3.2.2.2⟩
  · obtain ⟨m, hmw, hmj⟩ := hlm j
    exact (h3 m ⟨hh, hmw⟩).2 zs hl hv j hmj
  · obtain ⟨m, hmw, hmj⟩ := hlm j
    rw [hmj]
    exact h5 m ⟨hh, hmw⟩ w

/-- **48.3** from the projection test, 34.4 and 36.2. -/
theorem dev48_3_prj (h14 : PrjStep) (h34 : IGBlueprint.Lib.Stm.n34_4) (h36 : N36_2Fin.Repaired36_2) : Dev48_3 :=
  fun _ hK => closing h14 h34 hK (fill_dev hK.1 h36)

end IGBlueprint.Lib.N48_3Fin
