import IGBlueprint.Lib.N63_6FinWin
import IGBlueprint.Lib.N7_4FinLMA
import IGBlueprint.Lib.N8_2FinJn

/-!
# Node 63.6: the stop of a joined curve

`stop_join_in`, `stop_join_out`: the part of a joined curve before its exit from the window. `AgreeStop.join`: agreement up to the
exit passes to joined curves.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N63_6Fin

local notation "I" => unitInterval

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_2Chart (comp comp_apply)

/-- The image of a joined curve, for a map which is continuous on a compact set. -/
theorem map_joinK {K : Set Sph} (hK : IsCompact K) {a b : Curve} {f : SphereMap} (hab : a.finish = b.start)
    (ha : a.trace ⊆ K) (hb : b.trace ⊆ K) (hf : ContinuousOn f K) : (a.join b).map f = (a.map f).join (b.map f) := by
  have h1 : ∀ u, WindSwap.pj hab u ∈ K := fun u => by
    rw [N7_3Fin.pj_apply]
    split_ifs with h
    · exact ha ⟨2 * u, ⟨by linarith [u.2.1], by linarith⟩, rfl⟩
    · exact hb ⟨2 * u - 1, ⟨by push Not at h; linarith, by linarith [u.2.2]⟩, rfl⟩
  rw [WindSwap.join_eq hab, N17_2Chart.map_ofRaw hK h1 hf, N17_2Chart.map_eq hK ha hf,
    N17_2Chart.map_eq hK hb hf]
  refine (N8_2Fin.join_ofRaw ?_ (fun u hu => ?_) fun u hu => ?_).symm
  · rw [comp_apply, comp_apply, ← N1_2.run_eq_rep a 1, ← N1_2.run_eq_rep b 0]
    exact congrArg f hab
  · have hm : 2 * (u : ℝ) ∈ I := ⟨by linarith [u.2.1], by linarith⟩
    rw [comp_apply, comp_apply, N7_3Fin.pj_apply, ite_eq_left hu, projIcc_of_mem _ hm,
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

theorem run_rep (c : Curve) {t : ℝ} (ht : t ∈ I) : c.run t = c.rep ⟨t, ht⟩ := N1_2.run_eq_rep c ⟨t, ht⟩

/-- A joined curve whose first piece misses `F`, cut at `F`. -/
theorem join_through_in {A B : Curve} (hab : A.finish = B.start) {F : Set Sph} (hF : IsClosed F)
    (hA : Disjoint A.trace F) : (A.join B).through F = A.join (B.through F) := by
  obtain ⟨τ, h1, h2⟩ := N7_4Fin.raw_first B.rep hF
  have e1 : B.through F = Curve.ofRaw (N6_1C.cut.curry (B.rep, τ)) := by
    have := N6_1.through_ofRaw B.rep h1 h2
    rwa [N17_2Chart.ofRaw_rep] at this
  have t0 := τ.2.1
  have t1 := τ.2.2
  let σ : I := ⟨(1 + τ) / 2, by linarith, by linarith⟩
  have hσ : (σ : ℝ) = (1 + τ) / 2 := rfl
  rw [WindSwap.join_eq hab, N6_1.through_ofRaw (WindSwap.pj hab) (τ := σ) ?_ ?_, e1]
  · have hA' : A = Curve.ofRaw A.rep := (N17_2Chart.ofRaw_rep A).symm
    have hpos : (0 : ℝ) < 1 + τ := by linarith
    let f : ℝ → ℝ := fun u => (min (2 * u) 1 + τ * max (2 * u - 1) 0) / (1 + τ)
    have hf : Continuous f := by fun_prop
    have hm : Monotone f := fun x y h => by
      refine (div_le_div_iff_of_pos_right hpos).2 (add_le_add (min_le_min_right _ (by linarith)) (mul_le_mul_of_nonneg_left
        (max_le_max_right _ (by linarith)) t0))
    have hf0 : f 0 = 0 := by simp [f]
    have hf1 : f 1 = 1 := by
      show (min (2 * 1) 1 + (τ : ℝ) * max (2 * 1 - 1) 0) / (1 + τ) = 1
      rw [show min (2 * 1 : ℝ) 1 + (τ : ℝ) * max (2 * 1 - 1) 0 = 1 + τ by norm_num]; exact div_self hpos.ne'
    let ψ : I → I := fun u => ⟨f u, by rw [← hf0]; exact hm u.2.1, by rw [← hf1]; exact hm u.2.2⟩
    have hψ : Continuous ψ := (hf.comp continuous_subtype_val).subtype_mk _
    let C : RawCurve := (N6_1C.cut.curry (WindSwap.pj hab, σ)).comp ⟨ψ, hψ⟩
    have hC : ∀ u : I, C u = WindSwap.pj hab (N6_1C.tmul σ (ψ u)) := fun u => rfl
    have hv : ∀ u : I, ((N6_1C.tmul σ (ψ u) : I) : ℝ) = (min (2 * (u:ℝ)) 1 + τ * max (2 * (u:ℝ) - 1) 0) / 2 := fun u => by
      show (1 + (τ : ℝ)) / 2 * ((min (2 * (u:ℝ)) 1 + τ * max (2 * (u:ℝ) - 1) 0) / (1 + τ)) = _
      field_simp
    have h3 : Curve.ofRaw C = Curve.ofRaw (N6_1C.cut.curry (WindSwap.pj hab, σ)) :=
      N6_3.ofRaw_comp_mono hψ (fun u v h => hm h) (Subtype.ext hf0) (Subtype.ext hf1) fun u => rfl
    have hB0 : A.rep 1 = N6_1C.cut.curry (B.rep, τ) 0 := by
      show _ = B.rep (N6_1C.tmul τ 0)
      have : N6_1C.tmul τ 0 = 0 := Subtype.ext (by show (τ : ℝ) * 0 = 0; ring)
      rw [this, ← N1_2.run_eq_rep A 1, ← N1_2.run_eq_rep B 0]; exact hab
    rw [← h3]
    conv_rhs => rw [hA']
    refine (N8_2Fin.join_ofRaw hB0 (fun u hu => ?_) fun u hu => ?_).symm
    · have hm' : 2 * (u : ℝ) ∈ I := ⟨by linarith [u.2.1], by linarith⟩
      have h4 : ((N6_1C.tmul σ (ψ u) : I) : ℝ) = u := by
        rw [hv, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
      rw [hC, N7_3Fin.pj_apply, h4, ite_eq_left hu, projIcc_of_mem _ hm', run_rep A hm']
    · have hm' : 2 * (u : ℝ) - 1 ∈ I := ⟨by linarith, by linarith [u.2.2]⟩
      have h4 : ((N6_1C.tmul σ (ψ u) : I) : ℝ) = (1 + τ * (2 * u - 1)) / 2 := by
        rw [hv, min_eq_right (by linarith), max_eq_left (by linarith)]
      have h5 : (τ : ℝ) * (2 * u - 1) ∈ I := unitInterval.mul_mem τ.2 hm'
      rw [hC, N7_3Fin.pj_apply, h4, projIcc_of_mem _ hm']
      have h6 : N6_1C.cut.curry (B.rep, τ) ⟨2 * (u : ℝ) - 1, hm'⟩ = B.rep ⟨_, h5⟩ := rfl
      rw [h6, ← run_rep B h5]
      split_ifs with h
      · have h7 : (τ : ℝ) * (2 * u - 1) = 0 := le_antisymm (by linarith) h5.1
        rw [h7, show 2 * ((1 + (0:ℝ)) / 2) = 1 by norm_num]; exact hab
      · congr 1; ring
  · intro u hu
    have hu' : (u : ℝ) < (1 + τ) / 2 := hu
    rw [N7_3Fin.pj_apply]
    split_ifs with h
    · exact disjoint_left.1 hA ⟨2 * u, ⟨by linarith [u.2.1], by linarith⟩, rfl⟩
    · push Not at h
      have hm' : 2 * (u : ℝ) - 1 ∈ I := ⟨by linarith, by linarith [u.2.2]⟩
      rw [run_rep B hm']
      exact h1 _ (show 2 * (u : ℝ) - 1 < τ by linarith)
  · rcases h2 with h2 | h2
    · left
      rw [N7_3Fin.pj_apply, hσ]
      split_ifs with h
      · have h7 : (τ : ℝ) = 0 := le_antisymm (by linarith) t0
        have h8 : τ = 0 := Subtype.ext h7
        rw [h7, show 2 * ((1 + (0:ℝ)) / 2) = 1 by norm_num]
        have : A.run 1 = B.rep τ := by rw [h8, ← N1_2.run_eq_rep B 0]; exact hab
        rw [this]; exact h2
      · rw [show 2 * ((1 + (τ:ℝ)) / 2) - 1 = τ by ring, N1_2.run_eq_rep]; exact h2
    · right; exact Subtype.ext (by rw [hσ, h2]; norm_num)

/-- A joined curve whose first piece visits `F`, cut at `F`. -/
theorem join_through_out {A B : Curve} (hab : A.finish = B.start) {F : Set Sph} (hF : IsClosed F)
    (hA : ¬ Disjoint A.trace F) : (A.join B).through F = A.through F := by
  obtain ⟨p, ⟨t, ht, rfl⟩, hp⟩ := not_disjoint_iff.1 hA
  obtain ⟨σ, h1, h2⟩ := N7_4Fin.raw_first (WindSwap.pj hab) hF
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let t' : I := ⟨t / 2, by linarith [ht.1], by linarith [ht.2]⟩
  have ht' : (t' : ℝ) = t / 2 := rfl
  have hm : WindSwap.pj hab t' ∈ F := by
    rw [N7_3Fin.pj_apply, ht', ite_eq_left (by linarith [ht.2]), show 2 * (t / 2) = t by ring]; exact hp
  have hσt : σ ≤ t' := not_lt.1 fun h => h1 t' h hm
  have hσ : σ ≤ m := hσt.trans (show t / 2 ≤ 1 / 2 by linarith [ht.2])
  have hq : WindSwap.pj hab σ ∈ F := h2.elim id fun h => by
    have h3 : (σ : ℝ) ≤ 1 / 2 := hσ
    rw [h, Icc.coe_one] at h3
    norm_num at h3
  rw [WindSwap.join_eq hab, ← N7_4Fin.raw_through _ hσ h1 hq]
  congr 1
  refine Eq.trans (congrArg Curve.ofRaw (ContinuousMap.ext fun u => ?_)) (N17_2Chart.ofRaw_rep A)
  show WindSwap.pj hab (N6_1C.tmul m u) = A.rep u
  have h3 : ((N6_1C.tmul m u : I) : ℝ) = 1 / 2 * u := rfl
  rw [N7_3Fin.pj_apply, h3, ite_eq_left (by linarith [u.2.2]), ← N1_2.run_eq_rep]
  congr 1
  ring

/-! ### The stop -/

namespace Rm

variable {E : SharedEnd} {O : Region} (h : Rm E O) {X Y : Curve}
include h

omit h in
theorem through_eq (hX : X.trace ⊆ closure half) : X.through (E.room O)ᶜ = X.through (closure half \ E.room O) := by
  unfold Curve.through
  congr 1
  unfold Curve.firstTime
  congr 2
  ext t
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, hX ⟨t, h1, rfl⟩, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2.2⟩

omit h in
theorem stop_eq (hX : X.trace ⊆ closure half) : E.stop O X = (X.through (closure half \ E.room O)).map E.inv := by
  unfold SharedEnd.stop; rw [through_eq hX]

omit h in
theorem disj_iff (hX : X.trace ⊆ closure half) : Disjoint X.trace (closure half \ E.room O) ↔ X.trace ⊆ E.room O := by
  rw [disjoint_left]
  exact ⟨fun h1 x hx => by_contra fun h2 => h1 hx ⟨hX hx, h2⟩, fun h1 x hx h2 => h2.2 (h1 hx)⟩

theorem stop_in (hX : X.trace ⊆ E.room O) : E.stop O X = X.map E.inv := by
  have h1 := hX.trans h.sub
  rw [stop_eq h1, N12_1Fin.through_eq_self ((disj_iff h1).2 hX)]

/-- The part before the exit stays in the image of the closed window. -/
theorem through_sub (hX : X.trace ⊆ closure half) (hs : X.start ∈ E.room O) :
    (X.through (closure half \ E.room O)).trace ⊆ E.place '' EndChart.base 2 := by
  set F := closure half \ E.room O
  set τ := X.firstTime F
  have hτ := N15_3G1Cut.firstTime_mem X F
  rw [N6_3Fin.trace_through]
  have h1 : ∀ s ∈ Ico 0 τ, X.run s ∈ E.place '' EndChart.base 2 := fun s hs => by
    refine sub_img (O := O) (by_contra fun hn => ?_)
    have hsI : s ∈ unitInterval := ⟨hs.1, hs.2.le.trans hτ.2⟩
    have h2 : X.run s ∈ F := ⟨hX ⟨s, hsI, rfl⟩, hn⟩
    exact absurd (N15_3G1Cut.firstTime_le hsI h2) (not_le.2 hs.2)
  rintro _ ⟨s, hs', rfl⟩
  rcases hs'.2.lt_or_eq with h2 | h2
  · exact h1 s ⟨hs'.1, h2⟩
  · rcases hτ.1.eq_or_lt with h3 | h3
    · rw [h2, show X.firstTime F = 0 from h3.symm]; exact sub_img hs
    · have h4 : s ∈ closure (Ico 0 τ) := by rw [closure_Ico h3.ne]; exact hs'
      exact h.img_compact.isClosed.closure_subset_iff.2 (image_subset_iff.2 h1)
        (image_closure_subset_closure_image (N17_2Window.continuous_run X) ⟨s, h4, rfl⟩)

theorem stop_join_in (hab : X.finish = Y.start) (hX : X.trace ⊆ E.room O) (hY : Y.trace ⊆ closure half) :
    E.stop O (X.join Y) = (E.stop O X).join (E.stop O Y) := by
  have h1 := hX.trans h.sub
  have h2 : (X.join Y).trace ⊆ closure half := by rw [N7_3Fin.trace_join hab]; exact union_subset h1 hY
  have h3 : Y.start ∈ E.room O := hab ▸ hX ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have h4 : (Y.through (closure half \ E.room O)).start = Y.start := by
    show (Y.part 0 _).start = _
    exact N31_6.start_part _ _ _
  rw [stop_eq h2, join_through_in hab h.closed ((disj_iff h1).2 hX), h.stop_in hX, stop_eq hY]
  exact map_joinK h.img_compact (hab.trans h4.symm) (hX.trans sub_img) (h.through_sub hY h3) h.inv_cont

theorem stop_join_out (hab : X.finish = Y.start) (hX : X.trace ⊆ closure half) (hX' : ¬ X.trace ⊆ E.room O)
    (hY : Y.trace ⊆ closure half) : E.stop O (X.join Y) = E.stop O X := by
  have h2 : (X.join Y).trace ⊆ closure half := by rw [N7_3Fin.trace_join hab]; exact union_subset hX hY
  rw [stop_eq h2, stop_eq hX, join_through_out hab h.closed (fun h3 => hX' ((disj_iff hX).1 h3))]

end Rm

/-- **Agreement up to the exit passes to joined curves.** -/
theorem AgreeStop.join {E E' : SharedEnd} {O : Region} {X Y X' Y' : Curve} (r : Rm E O) (r' : Rm E' O)
    (h1 : AgreeStop E E' O X X') (h2 : AgreeStop E E' O Y Y') (hj : X.finish = Y.start) (hj' : X'.finish = Y'.start)
    (hX : X.trace ⊆ closure half) (hY : Y.trace ⊆ closure half) (hX' : X'.trace ⊆ closure half)
    (hY' : Y'.trace ⊆ closure half) : AgreeStop E E' O (X.join Y) (X'.join Y') := by
  refine ⟨?_, ?_⟩
  · by_cases h : X.trace ⊆ E.room O
    · rw [r.stop_join_in hj h hY, r'.stop_join_in hj' (h1.2.1 h) hY', h1.1, h2.1]
    · rw [r.stop_join_out hj hX h hY, r'.stop_join_out hj' hX' (fun h3 => h (h1.2.2 h3)) hY', h1.1]
  · rw [N7_3Fin.trace_join hj, N7_3Fin.trace_join hj', union_subset_iff, union_subset_iff, h1.2, h2.2]

end IGBlueprint.Lib.N63_6Fin
