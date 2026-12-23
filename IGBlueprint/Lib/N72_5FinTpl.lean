import IGBlueprint.Lib.N72_5FinTpk
import IGBlueprint.Lib.N72_5FinLap
import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N72_3FinNulPic
import IGBlueprint.Lib.N60_1FinScrLaw

/-!
# Node 72.5, `TipStep`: the opening is screened at once

For `p.c ≤ crit K` the sums at the opening are below `avoid K` on both sides. Hence the opening is not in the closure of the domain at a positive time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N72_2Fin.Fo
open IGBlueprint.Lib.N47_2Fin (Whole exists_seen)
open IGBlueprint.Lib.N72_3Fin (Fit T rad hK0 comp_back markedWord)

/-! ### The sums at the opening -/

theorem cum_start_near (w : Word) (s : Side) : ∀ᶠ r in 𝓝[>] (0 : ℝ), w.cum s r = w.cum s 0 := by
  have h : ∀ i : Fin (w.atSide s).length, ∀ᶠ r in 𝓝[>] (0 : ℝ), (|((w.atSide s).get i).1| ≤ r ↔ |((w.atSide s).get i).1| ≤ 0) := fun i => by
    by_cases h0 : |((w.atSide s).get i).1| ≤ 0
    · filter_upwards [self_mem_nhdsWithin] with r hr using iff_of_true (h0.trans (le_of_lt hr)) h0
    · filter_upwards [Ioo_mem_nhdsGT (not_le.1 h0)] with r hr using iff_of_false (not_le.2 hr.2) h0
  filter_upwards [eventually_all.2 h] with r hr
  unfold Word.cum
  exact Finset.sum_congr rfl fun i _ => if_congr (hr i) rfl rfl

theorem tail_gt {b : CircleWord} (hb : b.legal) (s : Side) (y : ℝ) : -2 < ∑ i, if s.sign * b.gap i ≤ y then 0 else b.ρ i := by
  by_cases hne : (Finset.univ.filter fun i : b.Idx => ¬ s.sign * b.gap i ≤ y).Nonempty
  · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ (fun i => s.sign * b.gap i) hne
    have hj' := (Finset.mem_filter.1 hj).2
    have hiff : ∀ i, s.sign * b.gap i ≤ y ↔ ¬ s.sign * b.gap j ≤ s.sign * b.gap i := fun i => by
      constructor
      · intro h1 h2; exact hj' (h2.trans h1)
      · intro h1; by_contra h2; exact h1 (hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩))
    have hs : (∑ i, if s.sign * b.gap i ≤ y then 0 else b.ρ i) = ∑ i, if s.sign * b.gap j ≤ s.sign * b.gap i then b.ρ i else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases h : s.sign * b.gap i ≤ y
        · rw [ite_eq_left h, ite_eq_right ((hiff i).1 h)]
        · rw [ite_eq_right h, ite_eq_left (by by_contra h2; exact h ((hiff i).2 h2))]
    rw [hs]
    have hl := hb.2 (b.gap j) (hb.1.2 j)
    cases s <;> simp only [Side.sign, neg_mul, one_mul, neg_le_neg_iff]
    · exact hl.1
    · exact hl.2
  · rw [Finset.sum_eq_zero fun i _ => ite_eq_left (by
      by_contra h; exact hne ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)]
    norm_num

theorem cum_open {b : CircleWord} (hb : b.legal) {e : ℝ} {φ : ℝ → ℝ} {s : Side} (hS : SPar b e s φ) : (opb b e).word.cum s 0 < b.total + 2 := by
  obtain ⟨r, h1, h2⟩ := ((cum_start_near (opb b e).word s).and self_mem_nhdsWithin).exists
  have h2' : 0 < r := h2
  have hx : 0 < s.sign * (s.sign * r) := by cases s <;> simpa [Side.sign] using h2'
  have ha : |s.sign * r| = r := by cases s <;> simp [Side.sign, abs_of_pos h2']
  have h3 := hS.cum _ hx
  rw [ha, h1] at h3
  have h4 := tail_gt hb s (s.sign * φ (s.sign * r))
  have h5 : b.total = (∑ i, if s.sign * b.gap i ≤ s.sign * φ (s.sign * r) then b.ρ i else 0) +
      ∑ i, if s.sign * b.gap i ≤ s.sign * φ (s.sign * r) then 0 else b.ρ i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [h3]; linarith

theorem cis_off {b : CircleWord} (hb : b.ordered) (hw : b.w = 0) {e : ℝ} (he0 : e ∈ Ioo 0 (2 * π)) (he : ∀ i, b.gap i ≠ e) (i : b.Idx) : cis (b.v i) ≠ cis e := by
  intro h
  rw [cis_gap hw] at h
  have h5 := hb.2 i
  unfold cis at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have h6 : b.gap i = e + n * (2 * π) := by
    have h7 : ((b.gap i : ℝ) : ℂ) * Complex.I = ((e + n * (2 * π) : ℝ) : ℂ) * Complex.I := by rw [hn]; push_cast; ring
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h7)
  have hpi := Real.pi_pos
  have h8 : n = 0 := by
    have a1 : (n : ℝ) < 1 := by by_contra h9; nlinarith [h5.2, he0.1, not_lt.1 h9]
    have a2 : (-1 : ℝ) < n := by by_contra h9; nlinarith [h5.1, he0.2, not_lt.1 h9]
    have a3 : n < 1 := by exact_mod_cast a1
    have a4 : -1 < n := by exact_mod_cast a2
    omega
  rw [h8, Int.cast_zero, zero_mul, add_zero] at h6
  exact he i h6

/-! ### The picture -/

/-- **A screened opening is not in the closure of the domain.** (Pattern of `N72_3Fin.not_bad`.) -/
theorem one_out {r : Radial} (hw : Whole r) (hT : N51_1Fin.Tame r) {t : ℝ≥0} (ht : 0 < t) {φ : SphereMap} {e : ℝ}
    (hc : ChordChart φ disc (pt 1) (cpt e)) (hi : InjOn φ (closure half)) {X : Curve} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hX : X.trace ⊆ closure half)
    (ha : r.arc t = (X.part 0 τ).map φ) (he : cis e ∈ closure (r.dom t) \ r.trace t) (hs : EndScreen X) : (1 : ℂ) ∉ closure (r.dom t) := by
  intro h1c
  set P := X.part 0 τ with hP
  have hPt : P.trace = X.run '' Icc 0 τ := N15_1.trace_part X le_rfl hτ.1 hτ.2
  have hPs : P.trace ⊆ closure half := by
    rw [hPt]; rintro _ ⟨s, hs, rfl⟩; exact hX ⟨s, ⟨hs.1, hs.2.trans hτ.2⟩, rfl⟩
  have hpc : pole ∈ closure half := frontier_subset_closure N17_2Far.pole_mem_frontier
  have h0c : pt 0 ∈ closure half := by
    have := frontier_subset_closure (N17_2Far.pt_real_mem 0)
    simpa [realPt] using this
  obtain ⟨σ, hσ⟩ := exists_seen (c := P) (Φ := φ) (hc.1.2.mono hPs) (hi.mono hPs)
  have htr : pt '' r.trace t = φ '' P.trace := by rw [← hw.arc_trace, ha, hσ.trace]
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτ.1 fun h => ?_
    obtain ⟨x, hx, hne⟩ := hw.moves ht
    have hsub : (pt '' r.trace t).Subsingleton := by
      rw [htr, hPt, ← h, Icc_self, image_singleton, image_singleton]; exact subsingleton_singleton
    exact hne (OnePoint.coe_injective (hsub ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨_, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩, rfl⟩))
  have hC : IsComp (disc \ φ '' P.trace) (pt '' r.dom t) := by
    rw [← htr]; exact N23_1.isComp_image_disk (N51_1Fin.zero_dom hT t) (hT.dom_eq t)
  obtain ⟨hV, hcl⟩ := comp_back hc.1 hi hPs hC
  have h1 : pole ∈ closure (half ∩ φ ⁻¹' (pt '' r.dom t)) := by
    refine hcl _ hpc ?_
    rw [hc.2.2]
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, he.1, rfl⟩
  have h2 : pt 0 ∈ closure (half ∩ φ ⁻¹' (pt '' r.dom t)) := by
    refine hcl _ h0c ?_
    rw [hc.2.1]
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h1c, rfl⟩
  obtain ⟨ε, hε, -, h3⟩ := hs τ ⟨hτ0, hτ.2⟩
  have h4 := h3 _ hV h1
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 h2 _ (N60_1Fin.sBall_nhds hε)
  exact disjoint_left.1 h4 hz2 hz1

/-! ### The law -/

/-- **The opening is screened at each positive time before the collision.** -/
theorem open_out {p : ConeProfile} (hp : Fit p) (hc : p.c = crit p.K) : ∀ᵐ r ∂rad p, ∀ t, 0 < t → t < T p r → (1 : ℂ) ∉ closure (r.dom t) := by
  have hK : 4 < p.K := hp.1.1
  have hb : (markedWord p).legal := N72_2Fin.marked_legal hp.1 (N72_3Fin.low hp)
  have hw : (markedWord p).w = 0 := rfl
  have htot : (markedWord p).total = p.c := N72_2Fin.marked_total p
  obtain ⟨Q, hQ, hQd, hQn⟩ := N61_2Fin.poles (markedWord p).gap
  have hall : ∀ᵐ r ∂rad p, ∀ e ∈ Q, e ∈ Ioo 0 (2 * π) → (Whole r → ∀ t, cis e ∈ closure (r.dom t) \ r.trace t → ∃ C : Curve, ∃ τ ∈ Icc (0 : ℝ) 1,
      C.start = pt 0 ∧ C.finish = pole ∧ C.trace ⊆ closure half ∧ EndScreen C ∧ r.arc t = (C.part 0 τ).map (chS (opb (markedWord p) e))) := by
    refine (ae_ball_iff hQ).2 fun e he => ?_
    by_cases h : e ∈ Ioo 0 (2 * π)
    · have hm := cis_off hb.1 hw h (hQn e he)
      have hle : (opb (markedWord p) e).word.legal := word_legal (show 0 < (opb (markedWord p) e).z.im from ze_im h) (by rw [opb_pole hw]; exact hm) hb
      obtain ⟨φ, -, hS⟩ := spar hb hw h hm
      have hcum : ∀ s, (opb (markedWord p) e).word.cum s 0 ∈ Ioo (-2) (avoid p.K) := fun s => by
        refine ⟨hle.2 s 0 le_rfl, (cum_open hb (hS s)).trans_le ?_⟩
        rw [htot, hc]; unfold crit avoid; linarith
      have hrd : (opb (markedWord p) e).word.ready := N61_1.ready_of hle.1 fun s => (hcum s).1
      filter_upwards [(chord_of (μ := -p.b / Real.sqrt p.K) (hK0 hp) hb hw h hm
        ((N15_1.chord_clauses_gt4 p.K hK _ hrd).mono fun c h1 => (h1.2 hcum).2.1)).2] with r hr _ using hr
    · exact ae_of_all _ fun r h' => absurd h' h
  filter_upwards [hall, ae_usd hp 0] with r h1 h2 t ht htT
  have hW := h2.pth.whole
  have hu := untouched_lt h2 htT
  obtain ⟨x, hx⟩ := hu.1
  obtain ⟨⟨hz1, hz2⟩, -⟩ := hu.2.2.2 x hx
  have hz3 : r.inv t (cis x) ∈ closure (r.dom t) := by
    have := hW.inv_mem_closure t (N47_2Fin.cis_mem x)
    rw [← hW.dom_eq, show r.inv t '' D = radialInv r.W t '' D from rfl, (hW.gen t).2.2.1.image_eq] at this
    exact this
  obtain ⟨θ, hθ⟩ := N49_3Fin.exists_cis (mem_sphere_zero_iff_norm.1 hz1)
  rw [← hθ] at hz2 hz3
  -- the open set of free angles
  set O : Set ℝ := {b | cis b ∈ closure (r.dom t) \ r.trace t} with hO
  have hOn : ∀ b ∈ O, O ∈ 𝓝 b := fun b hb => w_arc hW hb
  have hOo : IsOpen O := isOpen_iff_mem_nhds.2 hOn
  have h0 : r.tip 0 = 1 := by
    have h3 := N38_3Fin.tip_zero h2.pth.gen
    rw [show r.tip 0 = radialTip r.W 0 from rfl, h3, h2.snd.seed]; simp [cis]
  set n := toIcoDiv Real.two_pi_pos 0 θ with hn
  set θ' := toIcoMod Real.two_pi_pos 0 θ with hθ'
  have e1 : cis θ' = cis θ := by
    have h3 : θ' = θ - n • (2 * π) := rfl
    unfold cis
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-n, ?_⟩
    rw [h3]; push_cast [zsmul_eq_mul]; ring
  have hm : θ' ∈ Ico 0 (0 + 2 * π) := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
  rw [zero_add] at hm
  have hθO : θ' ∈ O := by show cis θ' ∈ closure (r.dom t) \ r.trace t; rw [e1]; exact ⟨hz3, hz2⟩
  have hθ0 : θ' ≠ 0 := fun h => by
    refine hθO.2 ?_
    rw [h, show cis 0 = 1 by simp [cis], ← h0]
    exact ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩
  obtain ⟨e, ⟨heO, he0⟩, heQ⟩ := hQd.inter_open_nonempty (O ∩ Ioo 0 (2 * π)) (hOo.inter isOpen_Ioo) ⟨θ', hθO, lt_of_le_of_ne hm.1 (Ne.symm hθ0), hm.2⟩
  obtain ⟨C, τ, hτ, -, -, c1, c2, c3⟩ := h1 e heQ he0 hW t heO
  have hst := opb_strip hw he0
  rw [zero_add, show cpt 0 = pt 1 by unfold cpt cis; simp] at hst
  exact one_out hW h2.pth.tame ht hst.1 hst.2 hτ c1 c3 heO c2

/-- **`TipStep`.** -/
theorem tipStep : TipStep := by
  intro p hp
  have h1 : ∀ᵐ r ∂rad p, p.c = crit p.K → ∀ t, 0 < t → t < T p r → (1 : ℂ) ∉ closure (r.dom t) := by
    by_cases hc : p.c = crit p.K
    · filter_upwards [open_out hp hc] with r h _ using h
    · exact ae_of_all _ fun r h => absurd h hc
  filter_upwards [tip_main hp, h1, ae_usd hp 0] with r h2 h3 h4 hf
  obtain ⟨h5, h6⟩ := h2 hf
  refine ⟨fun hc => ⟨_, mem_ball_zero_iff.2 (h5 hc), rfl⟩, fun hc => ⟨?_, fun h => ?_⟩⟩
  · rw [frontier_disc_eq]; exact ⟨_, mem_sphere_zero_iff_norm.2 (h6 hc), rfl⟩
  · have hT0 := h4.snd.pos
    have e : r.tip (T p r) = 1 := OnePoint.coe_injective h
    have hW := h4.pth.whole
    have h7 : r.tip (T p r) ∈ closure (r.dom (T p r)) := by
      have := hW.inv_mem_closure (T p r) (N47_2Fin.cis_mem (r.W (T p r)))
      rw [← hW.dom_eq, show r.inv (T p r) '' D = radialInv r.W (T p r) '' D from rfl, (hW.gen _).2.2.1.image_eq] at this
      exact this
    have h8 : T p r / 2 < T p r := NNReal.half_lt_self hT0.ne'
    refine h3 hc (T p r / 2) (half_pos hT0) h8 ?_
    rw [← e]
    exact closure_mono (N72_3Fin.dom_anti h4.pth.tame h8.le) h7

end IGBlueprint.Lib.N72_5Fin
