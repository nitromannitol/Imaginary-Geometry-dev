import IGBlueprint.Lib.N47_4FinThr

/-!
# Node 47.4: the step `DrawStep`

`drawStep_of`: under the conditional law given the two limiting walks, every valid cell draws the piece of the radial path. For the cell which ends at the target the
starts agree up to every arc (`thr_ae`); the other cells are cells of a good candidate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint (jointGraph)

attribute [-instance] curveTopology
attribute [local instance] sideFin borel_pair

variable {K : ℝ} {w : Word} {u : ℂ} {B : Set Candidate}

/-- Good candidates give late bands. -/
theorem Gut.seq {z : BankPair} {g : HField} (G : Gut K w u z B g) : ∃ d : ℕ → Candidate, (∀ n, d n ∈ B ∧ Good (d n) K w u g) ∧ ∃ V,
    Lat K w u z (radialPath K w u g) (fun n => (d n).banks K w u g) (fun n => cut (d n) K w u g) (fun n => (d n).tip K w u g) V := by
  let V' : ℕ → Set Sph := fun k => pt '' Metric.ball (0 : ℂ) (1 / ((k : ℝ) + 1))
  have hV' : ∀ k, V' k ∈ 𝓝 (pt 0) := fun k => OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
  choose d hd using fun k => G.late (V' k) (hV' k)
  have ht : Tendsto (fun n => (d n).tip K w u g) atTop (𝓝 (pt 0)) := by
    refine tendsto_def.2 fun W hW => ?_
    have h1 : (fun z : ℂ => pt z) ⁻¹' W ∈ 𝓝 (0 : ℂ) := OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hW
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop k] with n hn
    obtain ⟨z, hz, e⟩ := (hd n).2.2
    show (d n).tip K w u g ∈ W
    rw [← e]
    exact h2 (Metric.ball_subset_ball ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans hk.le) hz)
  obtain ⟨n₀, V, L⟩ := G.lat (fun n => (hd n).1) (Eventually.of_forall fun n => (hd n).2.1) ht
  exact ⟨fun n => d (n + n₀), fun n => ⟨(hd _).1, (hd _).2.1⟩, V, L⟩

/-- The piece of a beginning which contains the cell. -/
theorem piece_same {X : Curve} {C : Chamber} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hC : C.covered (X.part 0 s)) : C.piece (X.part 0 s) = C.piece X := by
  obtain ⟨-, h1⟩ := N47_2Fin.prefix_first hs hC.1
  obtain ⟨-, h2⟩ := N47_2Fin.prefix_first hs hC.2.1
  have a1 := N4_1.firstTime_mem (X.part 0 s) {C.enter}
  have b1 := N4_1.firstTime_mem (X.part 0 s) {C.leave}
  have hab : (X.part 0 s).firstTime {C.enter} ≤ (X.part 0 s).firstTime {C.leave} := hC.2.2.1.le
  show Curve.ofFun (fun x => (X.part 0 s).run ((X.part 0 s).firstTime {C.enter} + ((X.part 0 s).firstTime {C.leave} - (X.part 0 s).firstTime {C.enter}) * x)) =
    Curve.ofFun (fun x => X.run (X.firstTime {C.enter} + (X.firstTime {C.leave} - X.firstTime {C.enter}) * x))
  refine N1_2.ofFun_congr fun x hx => ?_
  rw [h1, h2]
  set a' := (X.part 0 s).firstTime {C.enter}
  set b' := (X.part 0 s).firstTime {C.leave}
  have h3 : a' + (b' - a') * x ∈ Icc (0 : ℝ) 1 := by
    have h3 := mul_nonneg (sub_nonneg.2 hab) hx.1
    have h4 := mul_le_of_le_one_right (sub_nonneg.2 hab) hx.2
    exact ⟨by linarith [a1.1], by linarith [b1.2]⟩
  rw [N17_1Fin.part_run X hs h3]
  congr 1; ring

/-- **The step `DrawStep`.** -/
theorem drawStep_of (hM : MeetStep) : DrawStep := by
  intro h35 h42 K w u Z B S κ hκ
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i2 : Nonempty HField := ⟨0⟩
  have i3 : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hK : 0 < K := by linarith [S.hK]
  have hG := gut_ae hM h35 h42 S
  have hcell := (ae_ball_iff S.cmp.1).2 fun d hd => cells_ae hM h35 h42 S.hK S.hw S.hu (S.cmp.2.1 d hd) (S.dis d hd) (av_null S hd)
  have hthr := (ae_ball_iff S.cmp.1).2 fun d hd => thr_ae hM h35 h42 S hd hκ
  filter_upwards [hthr, lim_gau hM h35 h42 S hκ, N61_2Fin.ae_fib hκ (hG.and hcell), self_fib hκ, hκ.2.2.2.1] with z a1 a2 a3 a4 a5 C hC c hc
  obtain ⟨⟨X0, hRnd⟩, hm, hgau⟩ := a2
  have hlaw := field_of_gau hRnd hK hm hgau hC hc
  have b1 := gph_ae hK hc.2.2.2.2.1 hlaw
  have hcc : ContinuousOn c.f (closure half) := hc.1.1.1.1.2
  have hci : InjOn c.f (closure half) := hc.1.1.2
  by_cases hl : C.leave = pt 0
  · have b2 : ∀ᵐ g ∂κ z, ∀ d ∈ B, ∀ n : ℕ, Good d K w u g → NearAt K w u c n (d.banks K w u g) →
        (C.piece (radialPath K w u g)).through (Arc c (n + 1)) =
          ((jointGraph ((K, c.b.innerWord K), c.field K u g)).map (c.f ∘ exchange)).through (Arc c (n + 1)) :=
      (ae_ball_iff S.cmp.1).2 fun d hd => ae_all_iff.2 fun n => a1 d hd C hC hl c hc n
    filter_upwards [a3, a4, b1, b2] with g c1 c2 c3 c4
    rw [c2] at c1
    have G := c1.1
    obtain ⟨d, hd, V, L⟩ := G.seq
    have hS := G.rnd.strong_of hC (L.cells C hC) hc
    have h0 : c.f (pt 0) = C.leave := hc.1.1.1.2.1
    have hall : ∀ n : ℕ, (C.piece (radialPath K w u g)).through (Arc c (n + 1)) =
        ((jointGraph ((K, c.b.innerWord K), c.field K u g)).map (c.f ∘ exchange)).through (Arc c (n + 1)) := fun n => by
      have hn : (0 : ℝ) < n + 1 := by positivity
      obtain ⟨k, T', Q, r, hN⟩ := (L.nearby hC hl hc hS (m := (4 * ((n : ℝ) + 1))⁻¹) (by positivity)).exists
      exact c4 (d k) (hd k).1 n (hd k).2 ⟨_, T', Q, r, _, hN, by rw [inv_inv]; linarith⟩
    refine ⟨?_, fun _ => piece_full G.rnd S.hK hC⟩
    refine eq_of_thr (p := C.leave) (A := fun n : ℕ => Arc c (n + 1)) (fun n => arc_closed hcc (by positivity)) (fun V hV => ?_) (once_piece (G.rnd.cov hC))
      (fun t ht e => once_map c3 hcc hci t ht (e.trans h0.symm)) (Eventually.of_forall hall)
    exact arc_small hcc V (by rw [h0]; exact hV)
  · filter_upwards [a3, a4, b1] with g c1 c2 c3
    rw [c2] at c1
    have G := c1.1
    obtain ⟨d, hd, V, L⟩ := G.seq
    obtain ⟨h1, h2⟩ := L.other hC hl 0
    obtain ⟨R, h3, h4⟩ := c1.2 (d 0) (hd 0).1 (hd 0).2.1 C h2
    have hJ : ∀ s, Joined (V 0) ((d 0).banks K w u g s) (z s) := fun s => (L.join 0 s).symm
    have h5 : R.valid K w u z C := (L.band 0).valid_move L.lim (L.inn 0) hJ h2 h1 h3
    have hS := G.rnd.strong_of hC (L.cells C hC) h5
    have hsame : SameCell c R := valid_uniq (fun hp => G.rnd.no_pole hC hp) hc h5 hS
    obtain ⟨s, hs, hcut⟩ := G.pre (d 0) (hd 0).1 (hd 0).2
    have h6 : C.piece (cut (d 0) K w u g) = C.piece (radialPath K w u g) := by
      have h7 := (L.band 0).cov h2
      show C.piece (cut (d 0) K w u g) = _
      rw [hcut]
      rw [show cut (d 0) K w u g = _ from hcut] at h7
      exact piece_same hs h7
    exact drawn_same hsame (word_same hK hRnd hm hgau hC hc h5 hsame) c3.half ⟨h6.symm.trans h4.1, fun _ => piece_full G.rnd S.hK hC⟩

end IGBlueprint.Lib.N47_4Fin
