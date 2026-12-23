import IGBlueprint.Lib.N63_3FinSkp
import IGBlueprint.Lib.N63_3FinKps
import IGBlueprint.Lib.N63_6FinJnt
import IGBlueprint.Lib.N60_3FinJoi

/-!
# Node 63.3: the completion as a function

`Rep a`: the ends of the copies. `zr_joint`: between two copies the completion is at the landing point. `zr_cont`: the completion is continuous.
`joined_zr`: the joined curves are parametrized by the completion.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit width_pos Clk ofFun_reparam)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N63_6Fin (joined joined_succ joined_zero cpy slt chd)

theorem fun_run (c : Curve) : Curve.ofFun c.run = c := by
  rw [N1_2.ofFun_eq_ofRaw (q := c.rep) fun u => (N1_2.run_eq_rep c u).symm, N17_2Chart.ofRaw_rep]

/-- The path of a good stage ends at infinity. -/
theorem str_fin {k : ℝ} {S : Set Sample} {w : Word} {g : HField} {c : Curve} {X : Stage} (H : Str k S w g c X) : c.run 1 = pole := by
  obtain ⟨φ, hm, hsurj, h0, h1, hrun, -⟩ := N5_2Fin.path_clock H.good.gen H.good.simple H.good.life
  have h2 := hrun 1
  rw [← H.path]
  have h3 : ((φ 1 : unitInterval) : ℝ) = 1 := by rw [h1]; rfl
  rw [h3] at h2
  rw [h2]
  show (if ((1 : unitInterval) : ℝ) < 1 then _ else X.endPoint) = pole
  rw [ite_eq_right (by simp)]
  unfold Stage.endPoint; rw [ite_eq_left H.life]

/-- The ends of the copies. -/
structure Rep (a : Arrival) : Prop where
  slit : Slit a.stem a.z a.x a.port a.seam
  zero : ∀ j ≤ a.turns, (nrun a j).run 0 = realPt 0
  one : ∀ j ≤ a.turns, (nrun a j).run 1 = pole
  sub : ∀ j ≤ a.turns, (nrun a j).trace ⊆ closure half

theorem rep_of {S : Set Sample} {s : Side} {a : Arrival} (h : Lan S s a) : Rep a := by
  refine ⟨h.facts.slit, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩ <;> obtain ⟨X, H⟩ := h.str j hj
  · have h1 := H.good.start; rw [H.path] at h1
    show (nrun a j).start = _
    rw [h1]; simp [realPt]
  · exact str_fin H
  · rw [← H.path]; exact H.good.upper

/-- A copy as an image of its path. -/
theorem cpy_eq {a : Arrival} {j : ℕ} (S : Slit a.stem a.z a.x a.port a.seam) (h : (nrun a j).trace ⊆ closure half) : cpy a j = (nrun a j).map (nmap a j) := by
  have hc : IsCompact (closure half) := isClosed_closure.isCompact
  have hT : ∀ t : Side, ContinuousOn t.toRight (closure half) := fun t => (N1_1.iso_toRight t).continuous.continuousOn
  have hTm : ∀ t : Side, MapsTo t.toRight (closure half) (closure half) := fun t q hq => N63_6Fin.toRight_cl t hq
  have h1 : (chd a j).trace ⊆ closure half := by
    rintro _ ⟨r, hr, rfl⟩
    have h2 := hTm a.chosen (h ⟨r, hr, rfl⟩)
    rwa [show (nrun a j).run r = a.chosen.toRight ((chd a j).run r) from N64_4Fin.run_toRight _ _ _, N1_1.toRight_invol] at h2
  have hp := (N62_7Fin.place_facts S a.chosen).1
  have e1 : (nrun a j).map (nmap a j) = (chd a j).map (nmap a j ∘ a.chosen.toRight) :=
    N17_2Chart.map_map hc hc h1 (hT _) (hTm _) (nmap_cont S j)
  have e2 : nmap a j ∘ a.chosen.toRight = a.place a.chosen ∘ (if j < a.turns then targetMap (-a.width) else id) := by
    funext p
    show nmap a j (a.chosen.toRight p) = _
    rw [nmap_place, N1_1.toRight_invol]; rfl
  rw [e1, e2]
  show (slt a j).map (a.place a.chosen) = _
  unfold slt N62_7Fin.inSlit
  split_ifs with hj
  · have hW := N47_2Fin.turn_target (neg_ne_zero.2 (width_pos S).ne')
    exact N17_2Chart.map_map hc hc h1 hW.cont.continuousOn hW.maps' hp
  · rfl

namespace Rep

variable {a : Arrival} (R : Rep a)
include R

theorem stem1 : zr a 1 = realPt a.x := by unfold zr; rw [ite_eq_left le_rfl]; exact R.slit.finish

/-- The end of a copy which is not the last one. -/
theorem end_mid {j : ℕ} (hj : j < a.turns) : nmap a j ((nrun a j).run 1) = realPt a.x := by
  rw [R.one j hj.le, nmap_pole R.slit, ite_eq_left hj]

/-- **Between two copies** the completion is at the landing point. -/
theorem joint {j : ℕ} (hj : j ≤ a.turns) : zr a (j + 1) = realPt a.x := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · rw [Nat.cast_zero, zero_add]; exact R.stem1
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h1 := zr_cop a i (r := 1) ⟨one_pos, le_rfl⟩
    rw [R.end_mid (by omega)] at h1
    rw [← h1]; congr 1; push_cast; ring

theorem start (j : ℕ) (hj : j ≤ a.turns) : nmap a j ((nrun a j).run 0) = realPt a.x := by
  have hO : Oki a j 0 := fun _ => by rw [mul_zero]; exact (width_pos R.slit).ne
  rw [R.zero j hj, nmap_vv hO]
  refine (R.slit.corner _).2 ?_
  have h1 : vv a j 0 = a.port a.chosen := by unfold vv; simp
  rw [h1]; cases a.chosen <;> simp

/-- The completion on the closed time of a copy. -/
theorem on_cop {j : ℕ} (hj : j ≤ a.turns) {t : ℝ} (ht : t ∈ Icc (j + 1 : ℝ) (j + 2)) : zr a t = nmap a j ((nrun a j).run (t - (j + 1))) := by
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, sub_self, R.start j hj]; exact R.joint hj
  · have h1 := zr_cop a j (r := t - (j + 1)) ⟨by linarith, by linarith [ht.2]⟩
    rw [add_sub_cancel] at h1; exact h1

theorem last : zr a (ze a) = pole := by
  have h1 := R.on_cop le_rfl (t := ze a) ⟨by unfold ze; linarith, le_rfl⟩
  rw [h1, show ze a - (a.turns + 1) = 1 by unfold ze; ring, R.one _ le_rfl, nmap_pole R.slit, ite_eq_right (lt_irrefl _)]

theorem run_cl {j : ℕ} (hj : j ≤ a.turns) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : (nrun a j).run r ∈ closure half := R.sub j hj ⟨r, hr, rfl⟩

theorem cop_cont {j : ℕ} (hj : j ≤ a.turns) : ContinuousOn (fun r => nmap a j ((nrun a j).run r)) (Icc 0 1) :=
  (nmap_cont R.slit j).comp (N17_2Window.continuous_run _).continuousOn fun _ hr => R.run_cl hj hr

/-- **The completion is continuous.** -/
theorem cont_to {j : ℕ} (hj : j ≤ a.turns + 1) : ContinuousOn (zr a) (Icc 0 (j + 1)) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_add]
    exact (N17_2Window.continuous_run a.stem).continuousOn.congr fun t ht => ite_eq_left ht.2
  | succ j ih =>
    have hj' : j ≤ a.turns := by omega
    have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have h1 := ih (by omega)
    have h2 : ContinuousOn (zr a) (Icc (j + 1 : ℝ) (j + 2)) := by
      refine ContinuousOn.congr (f := fun t : ℝ => nmap a j ((nrun a j).run (t - (j + 1)))) ?_ fun t ht => R.on_cop hj' ht
      exact (R.cop_cont hj').comp (f := fun t : ℝ => t - (j + 1)) (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h3 := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by linarith) (by linarith), show (j : ℝ) + 2 = ((j + 1 : ℕ) : ℝ) + 1 by push_cast; ring] at h3

theorem cont : ContinuousOn (zr a) (Icc 0 (ze a)) := by
  have h := R.cont_to (j := a.turns + 1) le_rfl
  rwa [show ((a.turns + 1 : ℕ) : ℝ) + 1 = ze a by unfold ze; push_cast; ring] at h

theorem joined_zr {j : ℕ} (hj : j ≤ a.turns + 1) : joined a j = Curve.ofFun fun x => zr a ((j + 1) * x) := by
  induction j with
  | zero =>
    rw [joined_zero]
    refine (fun_run a.stem).symm.trans (N1_2.ofFun_congr fun t ht => ?_)
    show _ = zr a (((0 : ℕ) + 1 : ℝ) * t)
    rw [Nat.cast_zero, zero_add, one_mul]
    exact (ite_eq_left ht.2).symm
  | succ j ih =>
    have hj' : j ≤ a.turns := by omega
    have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hF : ContinuousOn (fun x : ℝ => zr a ((j + 1) * x)) (Icc 0 1) :=
      (R.cont_to (by omega : j ≤ a.turns + 1)).comp (by fun_prop) fun x hx => ⟨mul_nonneg (by linarith) hx.1, by nlinarith [hx.2]⟩
    have hG := R.cop_cont hj'
    have e1 : cpy a j = Curve.ofFun fun r => nmap a j ((nrun a j).run r) := cpy_eq R.slit (R.sub j hj')
    rw [joined_succ, ih (by omega), e1, N60_3Fin.join_fun hF hG (by simp only [mul_one]; rw [R.joint hj', R.start j hj'])]
    set φ : ℝ → ℝ := fun t => (if t ≤ 1/2 then (j + 1) * (2 * t) else (j + 1) + (2 * t - 1)) / (j + 2) with hφ
    have hd : (0 : ℝ) < j + 2 := by linarith
    have hφ1 : ∀ t ≤ (1/2 : ℝ), φ t = (j + 1) * (2 * t) / (j + 2) := fun t ht => by simp only [hφ]; rw [ite_eq_left ht]
    have hφ2 : ∀ t : ℝ, 1/2 < t → φ t = ((j + 1) + (2 * t - 1)) / (j + 2) := fun t ht => by simp only [hφ]; rw [ite_eq_right (not_le.2 ht)]
    refine ofFun_reparam (g := fun x => zr a (((j + 1 : ℕ) + 1) * x)) (φ := φ) ?_ ⟨?_, ?_, ?_⟩ ?_
    · exact (R.cont_to hj).comp (by fun_prop) fun x hx => ⟨mul_nonneg (by positivity) hx.1, by
        have : (0:ℝ) < ((j + 1 : ℕ) : ℝ) + 1 := by positivity
        nlinarith [hx.2]⟩
    · intro t ht t' ht' h
      rcases le_or_gt t (1/2) with h1 | h1 <;> rcases le_or_gt t' (1/2) with h2 | h2
      · rw [hφ1 t h1, hφ1 t' h2]; gcongr
      · rw [hφ1 t h1, hφ2 t' h2]; gcongr; nlinarith
      · linarith
      · rw [hφ2 t h1, hφ2 t' h2]; gcongr
    · intro t ht
      rcases le_or_gt t (1/2) with h1 | h1
      · rw [hφ1 t h1]
        exact ⟨div_nonneg (mul_nonneg (by linarith) (by linarith [ht.1])) hd.le, (div_le_one hd).2 (by nlinarith)⟩
      · rw [hφ2 t h1]
        exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩
    · intro v hv
      rcases le_or_gt (v * (j + 2)) (j + 1) with h1 | h1
      · have h3 : v * (j + 2) / (j + 1) / 2 ≤ 1/2 := by
          rw [div_le_div_iff_of_pos_right two_pos, div_le_one (by linarith)]; exact h1
        refine ⟨v * (j + 2) / (j + 1) / 2, ⟨by have := hv.1; positivity, by linarith⟩, ?_⟩
        rw [hφ1 _ h3]; field_simp
      · have h3 : (1/2 : ℝ) < (v * (j + 2) - j) / 2 := by linarith
        refine ⟨(v * (j + 2) - j) / 2, ⟨by linarith, by nlinarith [hv.2]⟩, ?_⟩
        rw [hφ2 _ h3]; field_simp; ring
    · intro t ht
      have e2 : ∀ y : ℝ, (((j + 1 : ℕ) : ℝ) + 1) * (y / (j + 2)) = y := fun y => by push_cast; field_simp; ring
      rcases le_or_gt t (1/2) with h1 | h1
      · rw [hφ1 t h1, e2, N60_3Fin.cat_l _ _ h1]
      · rw [hφ2 t h1, e2, N60_3Fin.cat_r _ _ h1]
        exact zr_cop a j ⟨by linarith, by linarith [ht.2]⟩

end Rep

end IGBlueprint.Lib.N63_3Fin
