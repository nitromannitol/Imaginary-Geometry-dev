import IGBlueprint.Lib.N80_3FinGrwPce
import IGBlueprint.Lib.N80_3FinGrwClk
import IGBlueprint.Lib.N80_3FinGrwCom
import IGBlueprint.Lib.N8_2FinJn
import IGBlueprint.Lib.N7_3FinJoin

/-!
# Node 79.1, `GrowGrow`: the curves

`no_rest`: a simple curve on the left side of the strip is read as a point on no interval.
`time_lt`: a stub joined with the reading of such a curve has a larger capacity.
`cut_match`: a cut grown from `I` after `J` has the stub of `J` joined with the reading of an initial piece of the line of `J`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N79_1Gwg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N80_3Fin IGBlueprint.Lib.N80_3Fin.Grw
open IGBlueprint.Lib.N80_3Fin.Clk IGBlueprint.Lib.N80_3Fin.Edg
open IGBlueprint.Lib.N62_7Fin (exists_clocked)
open IGBlueprint.Lib.N47_2Fin (part_of)

variable {I J : AnnularCut} {e : PlaneRay}

/-! ### Parts of the image of a curve -/

/-- The image of a part is a part of the image, with one clock for all parts. -/
theorem map_parts {A : Curve} {Φ : Sph → Sph} (hc : ContinuousOn Φ A.trace) : ∃ κ : ℝ → ℝ, κ 0 = 0 ∧ κ 1 = 1 ∧ MonotoneOn κ (Icc 0 1) ∧
    MapsTo κ (Icc 0 1) (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, (A.map Φ).run (κ s) = Φ (A.run s)) ∧
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (A.map Φ).part (κ a) (κ b) = (A.part a b).map Φ := by
  have hF : ContinuousOn (fun s => Φ (A.run s)) (Icc 0 1) :=
    hc.comp (N60_4Fin.run_cont A).continuousOn fun s hs => ⟨s, hs, rfl⟩
  obtain ⟨κ, hκ⟩ := exists_clocked hF
  refine ⟨κ, hκ.zero, hκ.one, hκ.mono, hκ.maps, hκ.run, fun a b ha hab hb => ?_⟩
  have h1 : (A.map Φ).part (κ a) (κ b) = Curve.ofFun fun s => Φ (A.run (a + (b - a) * s)) :=
    part_of (d := A.map Φ) hab (hκ.cont.mono (Icc_subset_Icc ha hb))
      (hκ.mono.mono (Icc_subset_Icc ha hb)) fun s hs => hκ.run s (Icc_subset_Icc ha hb hs)
  rw [h1, N60_4Fin.part_map ha hab hb hc]

theorem map_adj {A : Curve} {Φ : Sph → Sph} (hc : ContinuousOn Φ A.trace) {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (h1 : c ≤ 1) :
    ((A.part a b).map Φ).join ((A.part b c).map Φ) = (A.part a c).map Φ := by
  obtain ⟨κ, -, -, hm, -, -, h⟩ := map_parts hc
  have ia : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.trans (hbc.trans h1)⟩
  have ib : b ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab, hbc.trans h1⟩
  have ic : c ∈ Icc (0 : ℝ) 1 := ⟨ha.trans (hab.trans hbc), h1⟩
  rw [← h a b ha hab (hbc.trans h1), ← h b c (ha.trans hab) hbc h1, ← h a c ha (hab.trans hbc) h1,
    N60_4Fin.join_adj _ (hm ia ib hab) (hm ib ic hbc)]

/-! ### No rest -/

section
variable {C : Curve} (hm : 0 < I.modulus) (hC : C.Simple) (hs : C.trace ⊆ I.strip ∪ I.base)
include hm hs

theorem run_left {s : ℝ} (h : s ∈ Icc (0 : ℝ) 1) : (value (C.run s)).re ∈ Ico 0 I.modulus ∧ pt (value (C.run s)) = C.run s :=
  left_point hm (hs ⟨s, h, rfl⟩)

theorem run_contOn : ContinuousOn (fun s => value (C.run s)) (Icc 0 1) := fun s h => by
  have h1 : ContinuousAt value (C.run s) := by rw [← (run_left hm hs h).2]; exact N74_1Full.continuousAt_value' _
  exact ContinuousAt.comp_continuousWithinAt (g := value) (f := C.run) h1 (N60_4Fin.run_cont C).continuousWithinAt

include hC in
theorem run_inj {s t : ℝ} (h : s ∈ Icc (0 : ℝ) 1) (h' : t ∈ Icc (0 : ℝ) 1) (he : value (C.run s) = value (C.run t)) : s = t :=
  hC h h' (by rw [← (run_left hm hs h).2, ← (run_left hm hs h').2, he])

end

/-- **No rest.** -/
theorem no_rest (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) {C : Curve} (hC : C.Simple)
    (hs : C.trace ⊆ I.strip ∪ I.base) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ c ∈ Icc a b, I.logPoint (value (C.run c)) ≠ I.logPoint (value (C.run a)) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨Θ, θ, S⟩ := strip_chart hI he hst
  have hm := hI.2.2.2.1
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  have mem := fun s (h : s ∈ Icc a b) => (run_left hm hs (hsub h)).1
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hΘc : ContinuousOn (fun s => Θ (value (C.run s))) (Icc a b) := S.cont.comp ((run_contOn hm hs).mono hsub) mem
  have hne : Θ (value (C.run a)) ≠ Θ (value (C.run b)) := fun h =>
    hab.ne (run_inj hm hC hs (hsub haI) (hsub hbI) (S.inj (mem a haI) (mem b hbI) h))
  have hself : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, Same I e (E Θ (value (C.run s))) (value (C.run s')) := fun s h s' h' =>
    ⟨E_closure S (mem s h), mem s' h', (S.read _ (mem s h)).trans ((hcon s h).trans (hcon s' h').symm)⟩
  by_cases hin : ∃ s ∈ Icc a b, 0 < (value (C.run s)).re
  · obtain ⟨s, h, hs0⟩ := hin
    have h1 : E Θ (value (C.run s)) ∈ D := (E_mem S (mem s h)).2 hs0
    have h2 : ∀ s' ∈ Icc a b, E Θ (value (C.run s)) = E Θ (value (C.run s')) := fun s' hs' => (key hI he hst S (hself s h s' hs')).2 h1
    have hcast : ∀ n : ℤ, ((n : ℂ) * (2 * π)) = ((n * (2 * π) : ℝ) : ℂ) := fun n => by push_cast; ring
    have h3 : ∀ s' ∈ Icc a b, ∃ n : ℤ, Θ (value (C.run s')) = Θ (value (C.run a)) + n * (2 * π) := fun s' hs' => by
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((h2 s' hs').symm.trans (h2 a haI))
      refine ⟨n, mul_left_cancel₀ Complex.I_ne_zero ?_⟩
      rw [hn]; ring
    have h5 := N79_Arms.const_turns (f := fun s => (Θ (value (C.run s)) - Θ (value (C.run a))).re) isPreconnected_Icc
      (Complex.continuous_re.comp_continuousOn (hΘc.sub continuousOn_const)) (fun s' hs' => by
        obtain ⟨n, hn⟩ := h3 s' hs'
        exact ⟨n, by rw [hn, add_sub_cancel_left, hcast, Complex.ofReal_re]⟩)
      (a := a) (b := b) haI hbI
    obtain ⟨n, hn⟩ := h3 b hbI
    apply hne
    simp only [sub_self, Complex.zero_re] at h5
    rw [hn, add_sub_cancel_left, hcast, Complex.ofReal_re] at h5
    rw [hn, hcast, ← h5]; simp
  · push Not at hin
    have him : ∀ s ∈ Icc a b, Θ (value (C.run s)) = ((Θ (value (C.run s))).re : ℂ) := fun s h => by
      have h0 : (value (C.run s)).re = 0 := le_antisymm (hin s h) (mem s h).1
      have h1 : value (C.run s) = ((value (C.run s)).im : ℂ) * Complex.I := by apply Complex.ext <;> simp [h0]
      rw [h1, S.edge, Complex.ofReal_re]
    have hre : (Θ (value (C.run a))).re ≠ (Θ (value (C.run b))).re := fun h => hne (by rw [him a haI, him b hbI, h])
    refine ArcNonconstancy.not_const_on_arc (rec_disk he I.time).1 (min_lt_max.2 hre) (I.logPoint (value (C.run a))) fun β hβ => ?_
    have hiv := intermediate_value_uIcc (a := a) (b := b) (f := fun s => (Θ (value (C.run s))).re)
      (by rw [uIcc_of_le hab.le]; exact Complex.continuous_re.comp_continuousOn hΘc)
    obtain ⟨s, h, hsβ⟩ := hiv (Ioo_subset_Icc_self hβ)
    rw [uIcc_of_le hab.le] at h
    have h1 := (S.read _ (mem s h)).trans (hcon s h)
    rw [him s h, show (Θ (value (C.run s))).re = β from hsβ] at h1
    rw [← h1]; unfold cpt cis; rw [mul_comm]

/-! ### The capacity grows -/

theorem run_const (z : Sph) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (Curve.const z).run s = z := by
  obtain ⟨φ, hφ⟩ := exists_clocked (F := fun _ : ℝ => z) continuousOn_const
  obtain ⟨u, hu, rfl⟩ := hφ.surj hs
  exact hφ.run u hu

/-- Only a constant curve can be added to the prefix of a ray without a change. -/
theorem self_join (hg : e.generated) {T : ℝ} {X : Curve} (hX : (e.prefixTo T).finish = X.start) (h : (e.prefixTo T).join X = e.prefixTo T) :
    ∃ z, X = Curve.const z := by
  obtain ⟨θ, hθ, j1, j2⟩ := N60_4Fin.join_split hX
  rw [h] at j1 j2
  obtain ⟨κ, hκ⟩ := exists_clocked (N79_1Driven.continuousOn_prefix hg T)
  obtain ⟨w, hw, rfl⟩ := hκ.surj hθ
  have hpart : (e.prefixTo T).part 0 (κ w) = Curve.ofFun fun s =>
      if 0 + (w - 0) * s ≤ 0 then pt 0 else pt (e.η (T + Real.log (0 + (w - 0) * s))) := by
    have h1 : (e.prefixTo T).part (κ 0) (κ w) = Curve.ofFun fun s =>
        (fun r : ℝ => if r ≤ 0 then pt 0 else pt (e.η (T + Real.log r))) (0 + (w - 0) * s) :=
      part_of (d := e.prefixTo T) hw.1 (hκ.cont.mono (Icc_subset_Icc le_rfl hw.2))
        (hκ.mono.mono (Icc_subset_Icc le_rfl hw.2)) fun s hs => hκ.run s (Icc_subset_Icc le_rfl hw.2 hs)
    rwa [hκ.zero] at h1
  rw [j1] at hpart
  have hw0 : 0 < w := by
    refine lt_of_le_of_ne hw.1 fun h0 => prefix_ne_const hg T (hpart.trans (N1_2.ofFun_congr fun s _ => ?_))
    rw [← h0]; simp
  have h2 : e.prefixTo T = e.prefixTo (T + Real.log w) := by
    refine hpart.trans (N1_2.ofFun_congr fun s hs => ?_)
    have e1 : 0 + (w - 0) * s = w * s := by ring
    show _ = (if _ then _ else _)
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [e1, ite_eq_right (not_le.2 (mul_pos hw0 h)), ite_eq_right (not_le.2 h), Real.log_mul hw0.ne' h.ne', add_assoc]
  have h3 : Real.log w = 0 := by linarith [(ray_eq hg hg h2).1]
  have h4 : w = 1 := Real.eq_one_of_pos_of_log_eq_zero hw0 h3
  rw [h4, hκ.one, N7_3Fin.part_same] at j2
  exact ⟨_, j2.symm⟩

/-- The stub meets the reading of a curve from the driver. -/
theorem stub_meet (hI : I.marked) {C : Curve} (hs : C.trace ⊆ I.strip ∪ I.base) (h0 : C.start = I.start false) :
    I.stub.finish = (C.map (I.logPoint ∘ value)).start := by
  refine Eq.trans ?_ (N7_4Fin.map_facts' (cont_read hI hs)).1.symm
  rw [← hI.2.2.2.2.2.1, show C.run 0 = I.start false from h0]; rfl

/-- **The capacity grows.** -/
theorem time_lt (hI : I.marked) (he : e.generated) {T : ℝ} (hst : I.stub = e.prefixTo I.time) {C : Curve} (hC : C.Simple)
    (hs : C.trace ⊆ I.strip ∪ I.base) (h0 : C.start = I.start false)
    (h : I.stub.join (C.map (I.logPoint ∘ value)) = e.prefixTo T) : I.time < T := by
  have hj := stub_meet hI hs h0
  obtain ⟨θ, hθ, j1, -⟩ := N60_4Fin.join_split hj
  rw [h, hst] at j1
  refine lt_of_le_of_ne (sub_ray he he ⟨θ, hθ, j1⟩).1 fun hT => ?_
  rw [← hT, hst] at h
  rw [hst] at hj
  obtain ⟨z, hz⟩ := self_join he hj h
  obtain ⟨κ, -, -, -, hκ, hr, -⟩ := map_parts (cont_read hI hs)
  have hv : ∀ s ∈ Icc (0 : ℝ) 1, I.logPoint (value (C.run s)) = z := fun s h => by
    have h1 := hr s h
    rw [hz, run_const z (hκ h)] at h1
    exact h1.symm
  obtain ⟨c, hc, h1⟩ := no_rest hI he hst hC hs le_rfl zero_lt_one le_rfl
  exact h1 ((hv c hc).trans (hv 0 ⟨le_rfl, zero_le_one⟩).symm)

/-! ### The piece of the second line -/

/-- **The later stub from the earlier one.** -/
theorem cut_match (hI : I.marked) (hJ : J.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (hst' : J.stub = e.prefixTo J.time)
    {A B : Curve} {T T' T₂ : ℝ} (h0 : 0 < T) (h1 : T < T') (h2 : T' < T₂) (h3 : T₂ < 1) (hA : A.Simple) (hAs : A.start = I.start false)
    (hAt : A.trace ⊆ I.strip ∪ I.base) (hB : B.Simple) (hBt : B.trace ⊆ J.strip ∪ J.base)
    (hJs : J.stub = I.stub.join ((A.part 0 T).map (I.logPoint ∘ value)))
    (hAB : B.map (J.logPoint ∘ value) = (A.part T T₂).map (I.logPoint ∘ value)) :
    ∃ v ∈ Ioo (0 : ℝ) 1, I.stub.join ((A.part 0 T').map (I.logPoint ∘ value)) = J.stub.join ((B.part 0 v).map (J.logPoint ∘ value)) := by
  have cA := cont_read hI hAt
  have cB := cont_read hJ hBt
  have h02 : 0 < T₂ - T := by linarith
  set u := (T' - T) / (T₂ - T) with hu
  have hu0 : 0 < u := div_pos (by linarith) h02
  have hu1 : u < 1 := (div_lt_one h02).2 (by linarith)
  have hum : u * (T₂ - T) = T' - T := div_mul_cancel₀ _ h02.ne'
  set F : ℝ → Sph := fun s => (I.logPoint ∘ value) (A.run (T + (T₂ - T) * s)) with hF
  set G : ℝ → Sph := fun s => (J.logPoint ∘ value) (B.run s) with hG
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, T + (T₂ - T) * s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by nlinarith [mul_nonneg h02.le hs.1], by nlinarith [mul_le_mul_of_nonneg_left hs.2 h02.le]⟩
  have cF : ContinuousOn F (Icc 0 1) :=
    cA.comp ((N60_4Fin.run_cont A).comp (by fun_prop)).continuousOn fun s hs => ⟨_, hmem s hs, rfl⟩
  have cG : ContinuousOn G (Icc 0 1) := cB.comp (N60_4Fin.run_cont B).continuousOn fun s hs => ⟨s, hs, rfl⟩
  have hFG : Curve.ofFun F = Curve.ofFun G := by
    rw [N60_4Fin.part_map h0.le (by linarith) h3.le cA] at hAB
    exact hAB.symm
  obtain ⟨σ, hσ, hσr⟩ := clk_between cF cG hFG fun a b ha hab hb => no_rest hJ he hst' hB hBt ha hab hb
  have rF : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, F c ≠ F a := fun a b ha hab hb => by
    have ma := hmem a ⟨ha, hab.le.trans hb⟩
    have mb := hmem b ⟨ha.trans hab.le, hb⟩
    obtain ⟨c, hc, hne⟩ := no_rest hI he hst hA hAt ma.1 (show T + (T₂ - T) * a < T + (T₂ - T) * b by nlinarith) mb.2
    have e1 : T + (T₂ - T) * ((c - T) / (T₂ - T)) = c := by field_simp; ring
    refine ⟨(c - T) / (T₂ - T), ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ h02]; linarith [hc.1]
    · rw [div_le_iff₀ h02]; linarith [hc.2]
    · simp only [hF, e1]; exact hne
  have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu0.le, hu1.le⟩
  have hv0 : 0 < σ u := by
    refine lt_of_le_of_ne (hσ.maps huI).1 fun h => ?_
    obtain ⟨c, hc, hne⟩ := rF 0 u le_rfl hu0 hu1.le
    have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1, hc.2.trans hu1.le⟩
    have h5 : σ c = 0 := le_antisymm ((hσ.mono hcI huI hc.2).trans h.symm.le) (hσ.maps hcI).1
    exact hne (by rw [← hσr c hcI, ← hσr 0 ⟨le_rfl, zero_le_one⟩, h5, hσ.zero])
  have hv1 : σ u < 1 := by
    refine lt_of_le_of_ne (hσ.maps huI).2 fun h => ?_
    obtain ⟨c, hc, hne⟩ := rF u 1 hu0.le hu1 le_rfl
    have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨hu0.le.trans hc.1, hc.2⟩
    have h5 : σ c = 1 := le_antisymm (hσ.maps hcI).2 (h.symm.le.trans (hσ.mono huI hcI hc.1))
    exact hne (by rw [← hσr c hcI, ← hσr u huI, h5, h])
  refine ⟨σ u, ⟨hv0, hv1⟩, ?_⟩
  -- one clock for the two readings
  obtain ⟨κ, hκ⟩ := exists_clocked cG
  have hsub : Icc 0 u ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hu1.le
  have p1 : (Curve.ofFun G).part (κ (σ 0)) (κ (σ u)) = Curve.ofFun fun s => F (0 + (u - 0) * s) :=
    part_of (σ := fun s => κ (σ s)) hu0.le (hκ.cont.comp (hσ.cont.mono hsub) fun s hs => hσ.maps (hsub hs))
      (fun a ha b hb hab => hκ.mono (hσ.maps (hsub ha)) (hσ.maps (hsub hb)) (hσ.mono (hsub ha) (hsub hb) hab))
      fun s hs => (hκ.run _ (hσ.maps (hsub hs))).trans (hσr s (hsub hs))
  have hsub' : Icc 0 (σ u) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hv1.le
  have p2 : (Curve.ofFun G).part (κ 0) (κ (σ u)) = Curve.ofFun fun s => G (0 + (σ u - 0) * s) :=
    part_of hv0.le (hκ.cont.mono hsub') (hκ.mono.mono hsub') fun s hs => hκ.run s (hsub' hs)
  rw [hσ.zero] at p1
  have p3 : (A.part T T').map (I.logPoint ∘ value) = (B.part 0 (σ u)).map (J.logPoint ∘ value) := by
    rw [N60_4Fin.part_map h0.le h1.le (by linarith) cA, N60_4Fin.part_map le_rfl hv0.le hv1.le cB]
    refine Eq.trans (N1_2.ofFun_congr fun s _ => ?_) (p1.symm.trans p2)
    simp only [hF]
    congr 2
    linear_combination -s * hum
  have m1 : (A.part 0 T).trace ⊆ I.strip ∪ I.base := by
    rw [N60_4Fin.part_tr A le_rfl h0.le (by linarith)]
    rintro _ ⟨s, hs, rfl⟩; exact hAt ⟨s, ⟨hs.1, by linarith [hs.2]⟩, rfl⟩
  have m2 : (A.part T T').trace ⊆ A.trace := by
    rw [N60_4Fin.part_tr A h0.le h1.le (by linarith)]
    rintro _ ⟨s, hs, rfl⟩; exact ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
  have j1 := stub_meet hI m1 ((N60_4Fin.part_start A 0 T).trans hAs)
  have j2 : ((A.part 0 T).map (I.logPoint ∘ value)).finish = ((A.part T T').map (I.logPoint ∘ value)).start := by
    have h5 := (N7_4Fin.map_facts' (cont_read hI m1)).2.1
    have h6 := (N7_4Fin.map_facts' (cA.mono m2)).1
    exact (h5.trans (congrArg (I.logPoint ∘ value) ((N60_4Fin.part_finish A 0 T).trans (N60_4Fin.part_start A T T').symm))).trans h6.symm
  rw [← map_adj cA le_rfl h0.le h1.le (by linarith), ← N8_2Fin.join_assoc' j1 j2, ← hJs, p3]

end IGBlueprint.Lib.N79_1Gwg
