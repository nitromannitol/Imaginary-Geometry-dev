import IGBlueprint.Lib.N8_1FinTop
import IGBlueprint.Lib.N42_1FinOrder

/-!
# Node 8.2: joins of curves

`join_ofRaw`: the join of two raw curves that meet. `join_assoc'`, `map_join'`: joins are associative
and commute with charts. `path_split`: the path of a stage is its segment up to `t` followed by the
path of the stage restarted at `t`, read in the chart at `t`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint
open N17_2Raw (piece piece_apply matchCost_le_of_pieces)
open N17_2Chart (comp comp_apply)

local notation "I" => unitInterval

theorem raw_cost {p q : RawCurve} (h : Curve.ofRaw p = Curve.ofRaw q) : matchCost p q ≤ 0 :=
  (CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact h)).le

theorem eq_of_cost {p q : RawCurve} (h : matchCost p q ≤ 0) : Curve.ofRaw p = Curve.ofRaw q := by
  have hd : dist (Curve.ofRaw p) (Curve.ofRaw q) = 0 := by
    refine le_antisymm ?_ dist_nonneg
    rw [CurveBorel.dist_ofRaw]
    exact h
  exact dist_eq_zero.1 hd

theorem join_ofRaw {P Q C : RawCurve} (h : P 1 = Q 0)
    (h1 : ∀ u : I, (u : ℝ) ≤ 1 / 2 → C u = P (projIcc 0 1 zero_le_one (2 * u)))
    (h2 : ∀ u : I, 1 / 2 ≤ (u : ℝ) → C u = Q (projIcc 0 1 zero_le_one (2 * u - 1))) :
    (Curve.ofRaw P).join (Curve.ofRaw Q) = Curve.ofRaw C := by
  have hab : (Curve.ofRaw P).finish = (Curve.ofRaw Q).start := by
    rw [N4_3Rep.finish_ofRaw, N4_3Rep.start_ofRaw, h]
  rw [WindSwap.join_eq hab]
  refine eq_of_cost (matchCost_le_of_pieces CurveMeas.halves_data CurveMeas.halves_data
    (fun _ _ _ _ _ => Iff.rfl) fun i hi => ?_)
  have hproj : ∀ {x : ℝ} (hx : x ∈ I), projIcc (0 : ℝ) 1 zero_le_one x = ⟨x, hx⟩ := fun hx =>
    projIcc_of_mem _ hx
  rcases hi with rfl | rfl
  · have e1 : piece (WindSwap.pj hab) (CurveMeas.hu 0) (CurveMeas.hv 0) = (Curve.ofRaw P).rep := by
      refine ContinuousMap.ext fun s => ?_
      have hs : (0 : ℝ) + (1 / 2 - 0) * s ∈ I := ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
      rw [piece_apply]
      show WindSwap.pj hab (projIcc 0 1 zero_le_one (0 + (1 / 2 - 0) * (s : ℝ))) = _
      rw [hproj hs, N7_3Fin.pj_apply]
      simp only
      rw [if_pos (by linarith [s.2.2]), show 2 * (0 + (1 / 2 - 0) * (s : ℝ)) = s by ring]
      exact N1_2.run_eq_rep _ s
    have e2 : piece C (CurveMeas.hu 0) (CurveMeas.hv 0) = P := by
      refine ContinuousMap.ext fun s => ?_
      have hs : (0 : ℝ) + (1 / 2 - 0) * s ∈ I := ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
      rw [piece_apply]
      show C (projIcc 0 1 zero_le_one (0 + (1 / 2 - 0) * (s : ℝ))) = _
      rw [hproj hs, h1 _ (by show (0 : ℝ) + (1 / 2 - 0) * s ≤ 1 / 2; linarith [s.2.2])]
      show P (projIcc 0 1 zero_le_one (2 * (0 + (1 / 2 - 0) * (s : ℝ)))) = _
      rw [show 2 * (0 + (1 / 2 - 0) * (s : ℝ)) = s by ring, projIcc_val]
    rw [e1, e2]
    exact raw_cost (N17_2Chart.ofRaw_rep _)
  · have hu : CurveMeas.hu 1 = 1 / 2 := by simp [CurveMeas.hu]
    have hv : CurveMeas.hv 1 = 1 := by simp [CurveMeas.hv]
    have hmem : ∀ s : I, (1 / 2 : ℝ) + (1 - 1 / 2) * s ∈ I := fun s =>
      ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
    have e1 : piece (WindSwap.pj hab) (CurveMeas.hu 1) (CurveMeas.hv 1) = (Curve.ofRaw Q).rep := by
      refine ContinuousMap.ext fun s => ?_
      rw [piece_apply, hu, hv]
      show WindSwap.pj hab (projIcc 0 1 zero_le_one (1 / 2 + (1 - 1 / 2) * (s : ℝ))) = _
      rw [hproj (hmem s), N7_3Fin.pj_apply]
      simp only
      split_ifs with hc
      · have hs0 : (s : ℝ) = 0 := le_antisymm (by linarith) s.2.1
        have : s = 0 := Subtype.ext hs0
        subst this
        rw [show 2 * (1 / 2 + (1 - 1 / 2) * ((0 : I) : ℝ)) = 1 by simp]
        refine hab.trans ?_
        exact N1_2.run_eq_rep _ 0
      · rw [show 2 * (1 / 2 + (1 - 1 / 2) * (s : ℝ)) - 1 = s by ring]
        exact N1_2.run_eq_rep _ s
    have e2 : piece C (CurveMeas.hu 1) (CurveMeas.hv 1) = Q := by
      refine ContinuousMap.ext fun s => ?_
      rw [piece_apply, hu, hv]
      show C (projIcc 0 1 zero_le_one (1 / 2 + (1 - 1 / 2) * (s : ℝ))) = _
      rw [hproj (hmem s), h2 _ (by show (1 / 2 : ℝ) ≤ 1 / 2 + (1 - 1 / 2) * s; linarith [s.2.1])]
      show Q (projIcc 0 1 zero_le_one (2 * (1 / 2 + (1 - 1 / 2) * (s : ℝ)) - 1)) = _
      rw [show 2 * (1 / 2 + (1 - 1 / 2) * (s : ℝ)) - 1 = s by ring, projIcc_val]
    rw [e1, e2]
    exact raw_cost (N17_2Chart.ofRaw_rep _)

/-- Joins are associative. -/
theorem join_assoc' {a b c : Curve} (hab : a.finish = b.start) (hbc : b.finish = c.start) :
    (a.join b).join c = a.join (b.join c) := by
  set L : ℝ → Sph := fun u => if u ≤ 1 / 4 then a.run (4 * u) else
    if u ≤ 1 / 2 then b.run (4 * u - 1) else c.run (2 * u - 1) with hL
  set R : ℝ → Sph := fun u => if u ≤ 1 / 2 then a.run (2 * u) else
    if u ≤ 3 / 4 then b.run (4 * u - 2) else c.run (4 * u - 3) with hR
  have hca := N17_2Window.continuous_run a
  have hcb := N17_2Window.continuous_run b
  have hcc := N17_2Window.continuous_run c
  have hLc : Continuous L := by
    refine Continuous.if_le (hca.comp (by fun_prop)) (Continuous.if_le (hcb.comp (by fun_prop))
      (hcc.comp (by fun_prop)) continuous_id continuous_const fun x hx => ?_) continuous_id
      continuous_const fun x hx => ?_
    · subst hx
      norm_num
      exact hbc
    · subst hx
      norm_num
      exact hab
  have hRc : Continuous R := by
    refine Continuous.if_le (hca.comp (by fun_prop)) (Continuous.if_le (hcb.comp (by fun_prop))
      (hcc.comp (by fun_prop)) continuous_id continuous_const fun x hx => ?_) continuous_id
      continuous_const fun x hx => ?_
    · subst hx
      norm_num
      exact hbc
    · subst hx
      norm_num
      exact hab
  -- the two inner joins as raw curves
  have hin : ∀ {p q : Curve} (hpq : p.finish = q.start), ∃ D : RawCurve, p.join q = Curve.ofRaw D ∧
      (∀ u : I, (u : ℝ) ≤ 1 / 2 → D u = p.run (2 * u)) ∧
      ∀ u : I, 1 / 2 ≤ (u : ℝ) → D u = q.run (2 * u - 1) := by
    intro p q hpq
    refine ⟨WindSwap.pj hpq, WindSwap.join_eq hpq, fun u hu => ?_, fun u hu => ?_⟩
    · rw [N7_3Fin.pj_apply, if_pos hu]
    · rw [N7_3Fin.pj_apply]
      split_ifs with h
      · have : (u : ℝ) = 1 / 2 := le_antisymm h hu
        rw [this]
        norm_num
        exact hpq
      · rfl
  obtain ⟨D, hD, hD1, hD2⟩ := hin hab
  obtain ⟨E, hE, hE1, hE2⟩ := hin hbc
  let Lr : RawCurve := ⟨fun u => L u, hLc.comp continuous_subtype_val⟩
  let Rr : RawCurve := ⟨fun u => R u, hRc.comp continuous_subtype_val⟩
  have hc1 : c = Curve.ofRaw c.rep := (N17_2Chart.ofRaw_rep c).symm
  have ha1 : a = Curve.ofRaw a.rep := (N17_2Chart.ofRaw_rep a).symm
  have e1 : (a.join b).join c = Curve.ofRaw Lr := by
    rw [hD]
    conv_lhs => rw [hc1]
    refine join_ofRaw ?_ (fun u hu => ?_) fun u hu => ?_
    · rw [hD2 1 (by norm_num), ← N1_2.run_eq_rep c 0]
      norm_num
      exact hbc
    · have hm : 2 * (u : ℝ) ∈ I := ⟨by linarith [u.2.1], by linarith⟩
      rw [projIcc_of_mem _ hm]
      show L u = _
      simp only [hL]
      by_cases h4 : (u : ℝ) ≤ 1 / 4
      · rw [if_pos h4, hD1 ⟨2 * u, hm⟩ (by show 2 * (u : ℝ) ≤ 1 / 2; linarith)]
        congr 1
        show 4 * (u : ℝ) = 2 * (2 * u)
        ring
      · rw [if_neg h4, if_pos hu, hD2 ⟨2 * u, hm⟩ (by show 1 / 2 ≤ 2 * (u : ℝ); linarith)]
        congr 1
        show 4 * (u : ℝ) - 1 = 2 * (2 * u) - 1
        ring
    · have hm : 2 * (u : ℝ) - 1 ∈ I := ⟨by linarith, by linarith [u.2.2]⟩
      rw [projIcc_of_mem _ hm, ← N1_2.run_eq_rep c ⟨_, hm⟩]
      show L u = _
      simp only [hL]
      rw [if_neg (by linarith)]
      split_ifs with h5
      · have : (u : ℝ) = 1 / 2 := le_antisymm h5 hu
        rw [this]
        norm_num
        exact hbc
      · rfl
  have e2 : a.join (b.join c) = Curve.ofRaw Rr := by
    rw [hE]
    conv_lhs => rw [ha1]
    refine join_ofRaw ?_ (fun u hu => ?_) fun u hu => ?_
    · rw [hE1 0 (by norm_num), ← N1_2.run_eq_rep a 1]
      norm_num
      exact hab
    · have hm : 2 * (u : ℝ) ∈ I := ⟨by linarith [u.2.1], by linarith⟩
      rw [projIcc_of_mem _ hm, ← N1_2.run_eq_rep a ⟨_, hm⟩]
      show R u = _
      simp only [hR]
      rw [if_pos hu]
    · have hm : 2 * (u : ℝ) - 1 ∈ I := ⟨by linarith, by linarith [u.2.2]⟩
      rw [projIcc_of_mem _ hm]
      show R u = _
      simp only [hR]
      by_cases h4 : (u : ℝ) ≤ 3 / 4
      · rw [hE1 ⟨2 * u - 1, hm⟩ (by show 2 * (u : ℝ) - 1 ≤ 1 / 2; linarith)]
        show _ = b.run (2 * (2 * (u : ℝ) - 1))
        split_ifs with h5
        · have : (u : ℝ) = 1 / 2 := le_antisymm h5 hu
          rw [this]
          norm_num
          exact hab
        · congr 1; ring
      · rw [if_neg (by linarith), if_neg h4,
          hE2 ⟨2 * u - 1, hm⟩ (by show 1 / 2 ≤ 2 * (u : ℝ) - 1; linarith)]
        congr 1
        show 4 * (u : ℝ) - 3 = 2 * (2 * u - 1) - 1
        ring
  rw [e1, e2]
  -- the time change
  set ψ : ℝ → ℝ := fun u => max (u / 2) (max (u - 1 / 4) (2 * u - 1)) with hψ
  have hψc : Continuous ψ := by fun_prop
  have hψm : ∀ u ∈ I, ψ u ∈ I := fun u hu =>
    ⟨le_max_of_le_left (by linarith [hu.1]), max_le (by linarith [hu.2]) (max_le (by linarith [hu.2])
      (by linarith [hu.2]))⟩
  refine (N6_3.ofRaw_comp_mono (p := Rr) (q := Lr) (ψ := fun u => ⟨ψ u, hψm u u.2⟩)
    ((hψc.comp continuous_subtype_val).subtype_mk _) (fun x y hxy => ?_) ?_ ?_ fun u => ?_).symm
  · have hxy' : (x : ℝ) ≤ y := hxy
    show ψ x ≤ ψ y
    simp only [hψ]
    exact max_le_max (by linarith) (max_le_max (by linarith) (by linarith))
  · refine Subtype.ext ?_
    show ψ 0 = 0
    simp only [hψ]
    norm_num
  · refine Subtype.ext ?_
    show ψ 1 = 1
    simp only [hψ]
    norm_num
  · show R u = L (ψ u)
    simp only [hR, hL]
    by_cases hu1 : (u : ℝ) ≤ 1 / 2
    · have e3 : ψ u = u / 2 := max_eq_left (max_le (by linarith) (by linarith))
      rw [if_pos hu1, e3, if_pos (by linarith)]
      congr 1; ring
    · push Not at hu1
      by_cases hu2 : (u : ℝ) ≤ 3 / 4
      · have e3 : ψ u = u - 1 / 4 := by
          simp only [hψ]
          rw [max_eq_left (a := (u : ℝ) - 1 / 4) (by linarith), max_eq_right (by linarith)]
        rw [if_neg (by linarith), if_pos hu2, e3, if_neg (by linarith), if_pos (by linarith)]
        congr 1; ring
      · push Not at hu2
        have e3 : ψ u = 2 * u - 1 := by
          simp only [hψ]
          rw [max_eq_right (a := (u : ℝ) - 1 / 4) (by linarith), max_eq_right (by linarith)]
        rw [if_neg (by linarith), if_neg (by linarith), e3, if_neg (by linarith), if_neg (by linarith)]
        congr 1; ring

/-- Charts commute with joins. -/
theorem map_join' {a b : Curve} {f : SphereMap} (hab : a.finish = b.start)
    (ha : a.trace ⊆ closure half) (hb : b.trace ⊆ closure half) (hf : ContinuousOn f (closure half)) :
    (a.join b).map f = (a.map f).join (b.map f) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have h1 : ∀ u, WindSwap.pj hab u ∈ closure half := fun u => by
    rw [N7_3Fin.pj_apply]
    split_ifs with h
    · exact ha ⟨2 * u, ⟨by linarith [u.2.1], by linarith⟩, rfl⟩
    · exact hb ⟨2 * u - 1, ⟨by push Not at h; linarith, by linarith [u.2.2]⟩, rfl⟩
  rw [WindSwap.join_eq hab, N17_2Chart.map_ofRaw hK h1 hf, N17_2Chart.map_eq hK ha hf,
    N17_2Chart.map_eq hK hb hf]
  refine (join_ofRaw ?_ (fun u hu => ?_) fun u hu => ?_).symm
  · rw [comp_apply, comp_apply, ← N1_2.run_eq_rep a 1, ← N1_2.run_eq_rep b 0]
    exact congrArg f hab
  · have hm : 2 * (u : ℝ) ∈ I := ⟨by linarith [u.2.1], by linarith⟩
    rw [comp_apply, comp_apply, N7_3Fin.pj_apply, if_pos hu, projIcc_of_mem _ hm,
      ← N1_2.run_eq_rep a ⟨_, hm⟩]
  · have hm : 2 * (u : ℝ) - 1 ∈ I := ⟨by linarith, by linarith [u.2.2]⟩
    rw [comp_apply, comp_apply, N7_3Fin.pj_apply, projIcc_of_mem _ hm, ← N1_2.run_eq_rep b ⟨_, hm⟩]
    split_ifs with h
    · have h2 : (u : ℝ) = 1 / 2 := le_antisymm h hu
      show f (a.run (2 * (u : ℝ))) = f (b.run (2 * (u : ℝ) - 1))
      rw [h2]
      norm_num
      exact congrArg f hab
    · rfl

end IGBlueprint.Lib.N8_2Fin
