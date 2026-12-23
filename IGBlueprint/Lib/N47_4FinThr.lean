import IGBlueprint.Lib.N47_4FinEvn

/-!
# Node 47.4: the starts agree almost surely

`thr_ae`: for a good candidate with a nearby cell, the piece of the whole path and the image of the graph agree up to the arc, almost surely under the conditional
law given the two limiting walks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N6_3Nest (semiNest)
open IGBlueprint (jointGraph)

attribute [-instance] curveTopology
attribute [local instance] sideFin borel_pair

variable {K : ℝ} {w : Word} {u : ℂ} {Z : HField → BankPair} {B : Set Candidate} {d : Candidate}

/-- The conditional law lives on the fibre. -/
theorem self_fib {Ω : Type} [MeasurableSpace Ω] [Nonempty Ω] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → BankPair} {κ : BankPair → Measure Ω}
    (h : Given P F id κ) : ∀ᵐ x ∂P.map F, ∀ᵐ y ∂κ x, F y = x := by
  have h1 := N64_6Fin.fib_pair h (S := {q | h.1.mk F q.2 = q.1}) (measurableSet_eq_fun (h.1.measurable_mk.comp measurable_snd) measurable_fst)
    (h.1.ae_eq_mk.mono fun g hg => hg.symm)
  filter_upwards [h1, N61_2Fin.ae_fib h h.1.ae_eq_mk] with x a b
  filter_upwards [a, b] with y a b
  exact b.trans a

/-- The conditional law of the sample under a finite measure. -/
theorem given_fin {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace X] {J : Measure Ω} [IsFiniteMeasure J] {F : Ω → X}
    (hF : AEMeasurable F J) : Given J F id (condDistrib id F J) := by
  refine ⟨hF, aemeasurable_id, (condDistrib id F J).measurable.aemeasurable, ae_of_all _ fun _ => inferInstance, fun A B hA hB => ?_⟩
  have h1 := compProd_map_condDistrib (μ := J) (X := F) (Y := id) hF aemeasurable_id
  have h2 : J {ω | F ω ∈ A ∧ id ω ∈ B} = (J.map fun ω => (F ω, id ω)) (A ×ˢ B) :=
    (Measure.map_apply_of_aemeasurable (hF.prodMk aemeasurable_id) (hA.prod hB)).symm
  rw [h2, ← h1, Measure.compProd_apply_prod hA hB, Measure.restrict_map_of_aemeasurable hF hA,
    lintegral_map' ((condDistrib id F J).measurable_coe hB).aemeasurable hF.restrict]

/-- The nearby cells which are good enough for the radius `n + 1`. -/
def NearAt (K : ℝ) (w : Word) (u : ℂ) (R : RoundCell) (n : ℕ) (y : BankPair) : Prop :=
  ∃ t T' Q r m, Near K w u y t R T' Q r m ∧ 3 * ((n : ℝ) + 1) < m⁻¹

/-- **The starts agree almost surely.** -/
theorem thr_ae (hM : MeetStep) (h35 : Open35_3) (h42 : Open42_2) (S : Setup K w u Z B) (hd : d ∈ B) {κ : BankPair → Measure HField} (hκ : Given (w.field K) Z id κ) :
    ∀ᵐ z ∂(w.field K).map Z, ∀ T ∈ z.disks, T.leave = pt 0 → ∀ R : RoundCell, R.valid K w u z T → ∀ n : ℕ,
      ∀ᵐ g ∂κ z, Good d K w u g → NearAt K w u R n (d.banks K w u g) →
        (T.piece (radialPath K w u g)).through (Arc R (n + 1)) =
          ((jointGraph ((K, R.b.innerWord K), R.field K u g)).map (R.f ∘ exchange)).through (Arc R (n + 1)) := by
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i2 : Nonempty HField := ⟨0⟩
  have i3 : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hK : 0 < K := by linarith [S.hK]
  have hG := gut_ae hM h35 h42 S
  have hv := S.cmp.2.1 d hd
  obtain ⟨N, r, hr⟩ := exists_rec S hd
  have hX := aem_path h35 (by linarith [S.hK]) S.hw S.hu (hG.mono fun g G => G.whole)
  have hcell := cells_ae hM h35 h42 S.hK S.hw S.hu hv (S.dis d hd) (av_null S hd)
  filter_upwards [pair_gau hM h42 S hG hd hr hκ, lim_gau hM h35 h42 S hκ, N61_2Fin.ae_fib hκ (hG.and (hr.same.and hcell)), self_fib hκ, hκ.2.2.2.1, aem_fib hκ hX]
    with z a1 a2 a3 a4 a5 a6 T hT hTl R hR n
  obtain ⟨⟨X0, hRnd⟩, hm, hgau⟩ := a2
  have hlaw := field_of_gau hRnd hK hm hgau hT hR
  have hleg : (R.b.innerWord K).legal := hR.2.2.2.2.1
  have hρ : (0 : ℝ) < n + 1 := by positivity
  have hRc : ContinuousOn R.f (closure half) := hR.1.1.1.1.2
  have hRi : InjOn R.f (closure half) := hR.1.1.2
  obtain ⟨G, hGm, hGa⟩ := exists_gr hK hleg hρ
  have b1 := gph_ae hK hleg hlaw
  have b2 := agree_ae hK (A := N37_3.idLaunch (R.b.innerWord K)) hleg hGa hlaw
  have hE := thr_null (arc_closed hRc hρ) a6 hRc hlaw.1 b1 T
  set E := {g | (T.piece (radialPath K w u g)).through (Arc R (n + 1)) = ((jointGraph ((K, R.b.innerWord K), R.field K u g)).map (R.f ∘ exchange)).through (Arc R (n + 1))} with eE
  set ν := (κ z).restrict N with eν
  have hy : AEMeasurable (fun g => (r g).2) ν := (measurable_snd.comp hr.mr).aemeasurable
  have hκ' : Given ν (fun g => (r g).2) id (condDistrib id (fun g => (r g).2) ν) := given_fin hy
  set κ' := condDistrib id (fun g => (r g).2) ν with eκ'
  have hall : ∀ᵐ g ∂ν, g ∈ N ∧ Gut K w u z B g ∧ Good d K w u g ∧ (r g).2 = d.banks K w u g ∧
      (∀ C ∈ (d.banks K w u g).disks, ∃ R : RoundCell, R.valid K w u (d.banks K w u g) C ∧ N47_2Fin.drawn R K u C (cut d K w u g) g) ∧
      Gph (jointGraph ((K, R.b.innerWord K), R.field K u g)) ∧
      G ((N37_3.idLaunch (R.b.innerWord K)).localField (semiNest (n + 1)) K (R.field K u g)) =
        (jointGraph ((K, R.b.innerWord K), R.field K u g)).through (arcS (n + 1)) := by
    refine (ae_restrict_iff' hr.mN).2 ?_
    filter_upwards [a3, a4, b1, b2] with g c1 c2 c3 c4 hN
    rw [c2] at c1
    have hGd := c1.2.1.1.1 hN
    refine ⟨hN, c1.1, hGd, congrArg Prod.snd (c1.2.1.2 hN), c1.2.2 hGd.1, c3, c4.trans ?_⟩
    exact N37_3.segment_id (N6_3Nest.semiNest_valid hρ) _ c3.start c3.half
  have key : ∀ᵐ y ∂ν.map fun g => (r g).2, NearAt K w u R n y → ∀ᵐ g ∂κ' y, g ∈ E := by
    filter_upwards [a1 κ' hκ', N61_2Fin.ae_fib hκ' hall, self_fib hκ', hκ'.2.2.2.1] with y c1 c2 c3 c4 hnear
    obtain ⟨t, T', Q, r', m, N', h3⟩ := hnear
    -- the band of the nearby cell
    obtain ⟨X', t', e1, e2⟩ : ∃ X' t', Rnd K u y X' t' ∧ MeanOf K w u y (mZ K w u y) := by
      obtain ⟨g, ⟨f1, f2, f3, f4, -⟩, f5⟩ := (c2.and c3).exists
      have f6 : d.banks K w u g = y := f4.symm.trans f5
      have hc := f2.cnd d hd f3.1
      rw [← f6]
      exact ⟨_, _, hc.rnd, Classical.epsilon_spec (exists_mean hc.rnd hc.good)⟩
    have hlQ := field_of_gau e1 hK e2 c1 N'.mem N'.valid
    have hread := N'.read hK (hRnd.crt hT hR) (e1.crt N'.mem N'.valid) (hRnd.uni hT hR.1) (e1.uni N'.mem N'.valid.1) hR.2.2.2 N'.valid.2.2.2 hρ h3 hGm hGa hlQ
    filter_upwards [c2, c3, hread] with g f1 f8 f9
    obtain ⟨-, f2, f3, f4, f5, f6, f7⟩ := f1
    have f10 : d.banks K w u g = y := f4.symm.trans f8
    subst f10
    have h5 := start_fix f2 hd hv f3 hT hTl hR c1 N' hρ h3 (f5 T' N'.mem) f9
    rw [f7] at h5
    show _ = _
    rw [h5]
    have hAc : IsClosed (arcS ((n : ℝ) + 1)) := (N37_3.isCompact_trace _).isClosed
    refine (through_img hAc ((fx_cont hRc).mono f6.half) (fun v hv' ⟨x, hx, hxe⟩ => ?_) (arc_closed hRc hρ)).symm
    have hxh : x ∈ closure half := by
      obtain ⟨p, rfl, -, hp⟩ := arcS_norm hρ hx
      exact N47_2FinLaw.pt_cl (clH.2 hp)
    exact (fx_inj hRi hxh (f6.half hv') hxe) ▸ hx
  have hac : ν ≪ κ z := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have h6 := N64_6Fin.fam_fib hκ' (ι := Unit) (T := fun _ => E) fun _ => hE.mono_ac hac
  have h7 : ∀ᵐ g ∂ν, NearAt K w u R n (d.banks K w u g) → g ∈ E := by
    filter_upwards [h6, ae_of_ae_map hy key, hall] with g f1 f2 f3 hn
    exact f1 () (f2 (by rw [f3.2.2.2.1]; exact hn))
  have h8 := (ae_restrict_iff' hr.mN).1 h7
  filter_upwards [h8, a3] with g f1 f2 hg hn
  exact f1 (f2.2.1.1.2 hg) hn

end IGBlueprint.Lib.N47_4Fin
