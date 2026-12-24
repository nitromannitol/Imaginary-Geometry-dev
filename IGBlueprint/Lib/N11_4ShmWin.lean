import IGBlueprint.Lib.N11_4ShmEnv
import IGBlueprint.Lib.N72_7FinAsiWal
import IGBlueprint.Lib.N11_4ShbHst

/-! # Node 11.4, `KeepStep`: the end of the path

`bank_free`: near an end without a box the wall of the pass is not positive. `stop_fin`: **a stroke never starts in the window of an end.** -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N11_4Sdm (wnd rdg wal ded)
open IGBlueprint.Lib.N11_4Sch (fp Stop wal_mem)
open IGBlueprint.Lib.N11_4Shb (Spot)
open IGBlueprint.Lib.N12_2Fin (bp)
open IGBlueprint.Lib.N11_4Sdp (Lane eta)
open IGBlueprint.Lib.N9_3Fin (Rim)

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {w : Wall} {φ : SphereMap} {Dm : ℝ} {n : ℕ} {B : ℝ} {r₀ r₁ : ℝ}

theorem ray_pt {s : Side} {q : Sph} (hq : q ∈ Rim s) (h0 : q ≠ pt 0) (h1 : q ≠ pole) : ∃ t : ℝ, 0 < t ∧ q = bp s t ∧ ‖value q‖ = t := by
  obtain ⟨v, hv, rfl⟩ := (hq.resolve_left h0).resolve_left h1
  refine ⟨s.sign * v, hv, ?_, ?_⟩
  · show realPt v = realPt (s.sign * (s.sign * v))
    rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  · show ‖((v : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, ← N10_7Fin.abs_sgn s v, abs_of_pos hv]

theorem fp_cont (K : Lane Φ.a Φ.s (eta Φ.i Φ.s y) x (sd Φ) φ (φ '' half)) : Continuous (fp (sd Φ) φ) :=
  K.chart.2.comp_continuous (N12_2Fin.bp_cont _) fun _ => realPt_mem _

theorem fp_inj (K : Lane Φ.a Φ.s (eta Φ.i Φ.s y) x (sd Φ) φ (φ '' half)) : Function.Injective (fp (sd Φ) φ) := fun _ _ h =>
  mul_left_cancel₀ (N7_3Fin.sign_ne _) (realPt_inj (K.inj (realPt_mem _) (realPt_mem _) h))

theorem fp_ne (K : Lane Φ.a Φ.s (eta Φ.i Φ.s y) x (sd Φ) φ (φ '' half)) {z : ℝ} (hz : 0 < z) : fp (sd Φ) φ z ≠ pt 0 ∧ fp (sd Φ) φ z ≠ pole := by
  have h0 : fp (sd Φ) φ z ≠ Φ.a.turn (pt 0) := by
    rw [← K.launch]
    intro h
    have h1 := K.inj (realPt_mem _) (by rw [← realPt_zero]; exact realPt_mem _) h
    rw [← realPt_zero] at h1
    exact hz.ne' ((mul_eq_zero.1 (realPt_inj h1)).resolve_left (N7_3Fin.sign_ne _))
  have h1 : fp (sd Φ) φ z ≠ Φ.a.turn pole := by
    rw [← K.goal]
    intro h
    exact OnePoint.coe_ne_infty _ (K.inj (realPt_mem _) N17_2Chart.pole_mem h)
  cases ha : Φ.a
  · rw [ha] at h0 h1; exact ⟨h0, h1⟩
  · rw [ha] at h0 h1
    exact ⟨fun h => h1 (h.trans N6_3.exchange_pole.symm), fun h => h0 (h.trans N17_2Ends.exchange_pt_zero.symm)⟩

/-- **Near an end without a box the wall of the pass is not positive.** -/
theorem bank_free (S : N11_4Sch.Site Φ Dm) (P : Spot Φ n B x y w φ) {e : End} (hd : Φ.p.clearEnds (Φ.h e - 40 * Φ.L)) (hb : ¬Boxed Φ.i e Φ.u) {r : ℝ} (hr : 0 < r)
    (hn : fp (sd Φ) φ r ∈ wnd Φ e) : w.val r ≤ 0 := by
  have K := lane P.bef P.mid.1 P.bd.bed
  have e1 : ∀ᶠ z in 𝓝[>] r, fp (sd Φ) φ z ∈ wnd Φ e := nhdsWithin_le_nhds ((fp_cont K).continuousAt.eventually ((N12_2Fin.near_open _ _).mem_nhds hn))
  have e2 : ∀ᶠ z in 𝓝[>] r, ∀ i, z ≠ w.pos i := by
    refine eventually_all.2 fun i => ?_
    by_cases h : w.pos i = r
    · filter_upwards [self_mem_nhdsWithin] with z hz h1
      exact (show r < z from hz).ne' (h1.trans h)
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds (Ne.symm h))
  obtain ⟨z, h1, h2, h3, h4⟩ := ((N7_3Fin.val_right w r).and (e1.and (e2.and self_mem_nhdsWithin))).exists
  have z0 : 0 < z := hr.trans h4
  obtain ⟨n0, n1⟩ := fp_ne K z0
  rw [← h1, P.bd.read z z0 h3]
  -- on the wall
  have key : fp (sd Φ) φ z ∈ closure Φ.s.physicalRay → Φ.u.val ‖value (fp (sd Φ) φ z)‖ = e.wallValue Φ.u := fun h => by
    rw [N10_7Fin.closure_ray] at h
    obtain ⟨t, ht, e3, e4⟩ := ray_pt h n0 n1
    rw [e4]
    rw [e3] at h2
    exact N11_4Sdj.val_near S.hp hd ht h2
  unfold rdg
  cases hi : Φ.i
  · have hv : 0 ≤ e.wallValue Φ.u := by unfold N11_4Sde.Boxed at hb; rw [hi] at hb; exact not_lt.1 hb
    rw [ite_eq_right Bool.false_ne_true]
    split_ifs with h
    · rw [key h, max_eq_left (by linarith)]; norm_num
    · norm_num
  · have hv : e.wallValue Φ.u ≤ 0 := by unfold N11_4Sde.Boxed at hb; rw [hi] at hb; exact not_lt.1 hb
    have h : fp (sd Φ) φ z ∈ closure Φ.s.physicalRay := by
      have := wal_mem P.mid.1 P.bd.bed z0.le
      unfold wal flk at this
      rw [ite_eq_left rfl, hi, ite_eq_left rfl] at this
      exact N11_4.ray_sub_closure _ this
    rw [ite_eq_left rfl, key h]; linarith

/-- **A stroke never starts in the window of an end.** -/
theorem stop_fin (S : N11_4Sch.Site Φ Dm) (P : Spot Φ n B x y w φ) (h0 : 0 ≤ r₀) (T : Stop Φ w φ r₀ r₁) (hV : fp (sd Φ) φ r₁ ∉ Φ.V Φ.b)
    (H : ¬Boxed Φ.i Φ.a Φ.u ∧ fp (sd Φ) φ r₀ ∈ Φ.W Φ.a ∨ fp (sd Φ) φ r₀ ∈ ded Φ y ∧ fp (sd Φ) φ r₀ ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b) :
    0 < r₁ ∧ 0 < w.val r₁ ∧ fp (sd Φ) φ r₁ ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b := by
  have K := lane P.bef P.mid.1 P.bd.bed
  have hw : 0 < w.val r₁ := T.mem.resolve_right hV
  have hz : fp (sd Φ) φ 0 = Φ.a.turn (pt 0) := N11_4Shb.fp_zero P.bd.bed _
  have r0 : 0 < r₀ := by
    refine lt_of_le_of_ne h0 fun e => ?_
    rw [← e, hz] at H
    rcases H with ⟨-, h⟩ | ⟨-, h⟩
    · exact tip_W S.geo h
    · exact h (Or.inl (N11_4Shb.start_near _ _))
  have r1 : 0 < r₁ := r0.trans_le T.le
  -- the two kinds of windows
  have key : ∀ e : End, Φ.p.clearEnds (Φ.h e - 40 * Φ.L) → (Boxed Φ.i e Φ.u → fp (sd Φ) φ r₀ ∉ wnd Φ e) → fp (sd Φ) φ r₁ ∉ wnd Φ e := fun e hd h1 h2 => by
    by_cases hb : Boxed Φ.i e Φ.u
    · rcases T.le.eq_or_lt with h3 | h3
      · exact h1 hb (h3 ▸ h2)
      · have h4 : ∀ᶠ z in 𝓝[<] r₁, fp (sd Φ) φ z ∈ wnd Φ e := nhdsWithin_le_nhds ((fp_cont K).continuousAt.eventually ((N12_2Fin.near_open _ _).mem_nhds h2))
        obtain ⟨z, h5, h6, h7⟩ := (h4.and (Ioo_mem_nhdsLT h3)).exists
        have h8 := (bank_box S.hp hd P.mid.1 P.bef P.bd.bed hb (r0.trans h6) h5).2
        exact absurd (T.first z h6.le h7).1 (not_le.2 h8)
    · exact absurd (bank_free S P hd hb r1 h2) (not_le.2 hw)
  refine ⟨r1, hw, ?_⟩
  rintro (h | h)
  · refine key _ (clear_a S).1 (fun hb => ?_) h
    rcases H with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact absurd hb h1
    · exact fun h2 => h1 (Or.inl h2)
  · refine key _ (clear_a S).2 (fun hb => ?_) h
    rcases H with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact fun h2 => disjoint_left.1 (N11_4Shb.wnd_dj S.geo) ((N11_4Shb.gate_wnd S.geo _).2 h1) h2
    · exact fun h2 => h1 (Or.inr h2)

end IGBlueprint.Lib.N11_4Shm

end
