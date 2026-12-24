import IGBlueprint.Lib.N46_3FinGdXMov
import IGBlueprint.Lib.N46_2FinSiC

/-!
# Node 46.3, `GoodStep`: the record of a visit after a change of the field

`inv_ae`: a test function in the domain of zero at the visit to `z i` changes neither the event nor the record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N46_2Fin
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)

attribute [-instance] curveTopology

variable {K : ℝ} {p : Seed} {z : ℕ → ℂ} {i j : ℕ} {g g' : WPField p.r}

theorem sec_lab {m : ℤ} (h : (strp K p g).liftAt (tm K p z j g) = lab z j m) : sec K p z j g = -m := by
  unfold sec
  rw [h]
  have h1 : (Complex.log (z j) - lab z j m).im = -m * fullTurn := by
    unfold lab; rw [deck_eq]
    have : Complex.log (z j) - (Complex.log (z j) + (m : ℂ) * fullTurn * Complex.I) = ((-m * fullTurn : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have h2 : fullTurn ≠ 0 := by unfold fullTurn; positivity
  rw [h1, mul_div_cancel_right₀ _ h2, Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-- The arms in the section of a visit. -/
theorem arms_sec (hr : 0 < p.r) (g : WPField p.r) (m : ℤ) (v : ℝ) :
    (regularStart p (shift g.rep ((-m : ℤ) * p.r)) (Complex.log (z j)) v).pos = (regularStart p g.rep (lab z j m) v).pos := by
  rw [start_shift hr, translated_pos, neg_neg, start_rep hr]; rfl

/-- The lifts agree up to the visit, if they agree at the earlier visits. -/
theorem lift_all (h : Geo K p z g) (h' : Geo K p z g') {k : ℤ}
    (H : ∀ j, g ∈ act K p z j → tm K p z j g ≤ tm K p z i g → (strp K p g').liftAt (tm K p z j g) = deck k ((strp K p g).liftAt (tm K p z j g)))
    (ha : g ∈ act K p z i) {s : ℝ} (hs : s ≤ tm K p z i g) : (strp K p g').liftAt s = deck k ((strp K p g).liftAt s) := by
  rcases hs.eq_or_lt with rfl | hlt
  · exact H i ha le_rfl
  have hc : IsClosed {s | (strp K p g').liftAt s = deck k ((strp K p g).liftAt s)} :=
    isClosed_eq h'.lift_cont (Continuous.add h.lift_cont continuous_const)
  refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨j, hj, h1, h2⟩ := h.between (s := s) (t := min (s + ε) (tm K p z i g)) (lt_min (by linarith) hlt)
  refine ⟨tm K p z j g, H j hj (h2.le.trans (min_le_right _ _)), ?_⟩
  rw [dist_comm, Real.dist_eq, abs_of_pos (by linarith)]
  linarith [h2.trans_le (min_le_left _ _)]

/-- **The field in the domain of zero is not seen.** -/
theorem inv_ae (H : Open46_1) (hK : 8 ≤ K) (hp : p.sector K) (hz : Labels z) (hg : ∀ᵐ g ∂wpField p.r, Geo K p z g) (i : ℕ) (ψ : PlaneTest) :
    ∀ᵐ g ∂wpField p.r, g ∈ act K p z i → tsupport ψ ⊆ points (dom K p z i g) →
      add ψ g ∈ act K p z i ∧ rcd K p z i (add ψ g) = rcd K p z i g := by
  have hG := hp.2.2.1
  have hq := sector_q_lt hp
  have hr := N21_2.seed_r_pos hG
  have a1 := ae_all_iff.2 fun j => ae_all_iff.2 fun n => locStep p hG hq (Complex.log (z j)) n ψ
  filter_upwards [move_ae H hK hp hz hg ψ, hg, ae_add hr ψ hg, a1] with g M g1 g2 L ha hψ
  obtain ⟨k, hk⟩ := rep_add hr ψ g
  have M' := M k hk
  obtain ⟨m, S, S', D, T⟩ := M' i ha hψ
  have hsub : ∀ j, tm K p z j g ≤ tm K p z i g → tsupport ψ ⊆ points (dom K p z j g) := fun j hj => hψ.trans (g1.dom_le hj)
  have hl := fun s hs => lift_all g1 g2 (k := k) (s := s) (fun j hj hji => by
    obtain ⟨n, R, R', -, T'⟩ := M' j hj (hsub j hji)
    rw [R.lift, ← T', R'.lift]) ha hs
  have hpin : pin K p z i (add ψ g) + k = pin K p z i g := by
    show exteriorIndex (add ψ g) (out (dom K p z i (add ψ g))) + k = _
    rw [D]; exact index_add hr S.site hψ hk
  have hpath : (rcd K p z i (add ψ g)).2.1 = (rcd K p z i g).2.1 := by
    funext t
    show pt (deck (pin K p z i (add ψ g)) ((strp K p (add ψ g)).liftAt (min t (tm K p z i (add ψ g))))) =
      pt (deck (pin K p z i g) ((strp K p g).liftAt (min t (tm K p z i g))))
    rw [T, hl _ (min_le_right _ _), deck_add', hpin]
  have W : Tw K p z i g (add ψ g) := tw_of g1 g2 T.symm fun q => (congrFun hpath q).symm
  have hout : (rcd K p z i (add ψ g)).2.2.2 = (rcd K p z i g).2.2.2 := by
    show outer (add ψ g) (out (dom K p z i (add ψ g))) = outer g (out (dom K p z i g))
    rw [D]; exact outer_add hr S.site hψ
  have hkept : kept K p z i (add ψ g) = kept K p z i g := by
    funext j
    have hiff := (W.past (j := j) g1 g2).1
    unfold kept
    by_cases hj : g ∈ act K p z j ∧ tm K p z j g ≤ tm K p z i g
    · rw [ite_eq_left hj, ite_eq_left (hiff.1 hj)]
      congr 1
      obtain ⟨n, R, R', -, T'⟩ := M' j hj.1 (hsub j hj.2)
      have e1 := sec_lab R.lift
      have e2 : sec K p z j (add ψ g) = -(k + n) := sec_lab (by rw [R'.lift]; unfold lab; rw [deck_add'])
      unfold pr
      rw [e1, e2]
      have e3 : shift (add ψ g).rep ((-(k + n) : ℤ) * p.r) = shift g.rep ((-n : ℤ) * p.r) + regular ⊤ ψ := by
        rw [hk, N25_2Pin.shift_shift, ← shift_add_reg]; congr 1; push_cast; ring
      rw [e3]
      refine L j (-n) ?_
      have e4 := arms_sec (z := z) (j := j) hr g n (period p.q / 4)
      have e5 := arms_sec (z := z) (j := j) hr g n (3 * period p.q / 4)
      show Disjoint (closure (range (regularStart p _ _ (period p.q / 4)).pos ∪ range (regularStart p _ _ (3 * period p.q / 4)).pos)) _
      rw [e4, e5]
      exact (((pas_off g1 j).mono_left (union_subset R.sub1 R.sub2)).closure_left (dom K p z j g).isOpen).mono_right (hsub j hj.2)
    · rw [ite_eq_right hj, ite_eq_right fun h => hj (hiff.2 h)]
  exact ⟨S'.act, Prod.ext T (Prod.ext hpath (Prod.ext hkept hout))⟩

end IGBlueprint.Lib.N46_3Fin
