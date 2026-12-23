import IGBlueprint.Lib.N63_3FinRun
import IGBlueprint.Lib.N63_1FinClk
import IGBlueprint.Lib.N49_5FinLog
import IGBlueprint.Lib.N50_2FinEjn

/-!
# Node 63.3, assembly: curves as functions on intervals

`arc f a b`: the curve of `f` on `[a, b]`. `Mov f a b`: `f` rests on no interval. `agr_of_arc`, `arc_of_agr`: two such curves are equal if and only if the
functions agree up to a clock. `ext_eq`: if the stem `A` joins the stem `B` of the curve `Y`, and every agreement of the two functions up to the end of
the stems goes on to their ends, then the curve `X` with the stem `A` and the tail of `Y` is the curve of `g`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)
open IGBlueprint.Lib.N60_4Fin (run_cont part_start part_finish part_tr join_adj part_all)

/-- The curve of `f` on `[a, b]`. -/
def arc (f : ℝ → Sph) (a b : ℝ) : Curve := Curve.ofFun fun s => f (a + (b - a) * s)

/-- `f` rests on no interval in `[a, b]`. -/
def Mov (f : ℝ → Sph) (a b : ℝ) : Prop := ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → ∃ r ∈ Icc x y, f r ≠ f x

variable {f g : ℝ → Sph} {a b c d : ℝ} {φ : ℝ → ℝ}

theorem Mov.part (h : Mov f a b) {x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) : Mov f x y :=
  fun r hr s hs => h r ⟨hx.trans hr.1, hr.2.trans hy⟩ s ⟨hx.trans hs.1, hs.2.trans hy⟩

theorem aff_in (hab : a ≤ b) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : a + (b - a) * s ∈ Icc a b :=
  ⟨by nlinarith [mul_nonneg (sub_nonneg.2 hab) hs.1], by nlinarith [mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.2 hab)]⟩

theorem inv_in (hab : a < b) {s : ℝ} (hs : s ∈ Icc a b) : (s - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (by linarith [hs.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hs.2])⟩

theorem aff_inv (hab : a < b) (s : ℝ) : a + (b - a) * ((s - a) / (b - a)) = s := by
  rw [mul_div_cancel₀ _ (by linarith : b - a ≠ 0)]; ring

theorem arc_cont (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) : ContinuousOn (fun s => f (a + (b - a) * s)) (Icc 0 1) :=
  hf.comp (by fun_prop) fun _ hs => aff_in hab hs

/-- The clock of an arc. -/
theorem arc_clock (hab : a < b) (hf : ContinuousOn f (Icc a b)) : ∃ κ : ℝ → ℝ, ContinuousOn κ (Icc a b) ∧ MonotoneOn κ (Icc a b) ∧ κ a = 0 ∧ κ b = 1 ∧
    MapsTo κ (Icc a b) (Icc 0 1) ∧ (∀ r ∈ Icc a b, (arc f a b).run (κ r) = f r) ∧ (Mov f a b → StrictMonoOn κ (Icc a b)) := by
  obtain ⟨φ, h⟩ := exists_clocked (arc_cont hab.le hf)
  have hd : 0 < b - a := by linarith
  refine ⟨fun r => φ ((r - a) / (b - a)), h.cont.comp (by fun_prop) fun r hr => inv_in hab hr, fun r hr s hs hrs => ?_, ?_, ?_,
    fun r hr => h.maps (inv_in hab hr), fun r hr => ?_, fun hm r hr s hs hrs => ?_⟩
  · exact h.mono (inv_in hab hr) (inv_in hab hs) (div_le_div_of_nonneg_right (by linarith) hd.le)
  · show φ _ = _; rw [sub_self, zero_div]; exact h.zero
  · show φ _ = _; rw [div_self hd.ne']; exact h.one
  · have := h.run _ (inv_in hab hr)
    rw [aff_inv hab] at this; exact this
  · refine h.strict (fun x y hx hxy hy => ?_) (inv_in hab hr) (inv_in hab hs) (div_lt_div_of_pos_right (by linarith) hd)
    obtain ⟨u, hu, hne⟩ := hm _ (aff_in hab.le ⟨hx, hxy.le.trans hy⟩) _ (aff_in hab.le ⟨hx.trans hxy.le, hy⟩) (by nlinarith)
    refine ⟨(u - a) / (b - a), ⟨(le_div_iff₀ hd).2 (by linarith [hu.1]), (div_le_iff₀ hd).2 (by linarith [hu.2])⟩, ?_⟩
    rw [aff_inv hab]; exact hne

/-- An arc without rest is followed by its curve. -/
theorem run_agr (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hm : Mov f a b) : ∃ φ, Agr f (arc f a b).run a b 0 1 φ := by
  obtain ⟨κ, h1, -, h3, h4, -, h6, h7⟩ := arc_clock hab hf
  exact ⟨κ, h1, h7 hm, h3, h4, fun r hr => (h6 r hr).symm⟩

/-- A part of a curve which is followed. -/
theorem arc_part {C : Curve} (hab : a ≤ b) (H : Agr f C.run a b c d φ) : C.part c d = arc f a b := by
  rw [← H.lo, ← H.hi]
  exact N47_2Fin.part_of hab H.cont H.mono.monotoneOn fun t ht => (H.eq t ht).symm

/-- **Equal arcs agree up to a clock.** -/
theorem agr_of_arc (hab : a < b) (hcd : c < d) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc c d)) (mf : Mov f a b) (mg : Mov g c d)
    (h : arc f a b = arc g c d) : ∃ φ, Agr f g a b c d φ := by
  obtain ⟨φ, h1⟩ := run_agr hab hf mf
  obtain ⟨ψ, h2⟩ := run_agr hcd hg mg
  obtain ⟨χ, h3, -⟩ := h2.symm hcd.le
  rw [h] at h1
  exact ⟨_, h1.trans hab.le h3⟩

/-- **Functions which agree up to a clock have the same arc.** -/
theorem arc_of_agr (hab : a < b) (hg : ContinuousOn g (Icc c d)) (H : Agr f g a b c d φ) : arc f a b = arc g c d := by
  obtain ⟨κ, h1, h2, h3, h4, h5, h6, -⟩ := arc_clock (H.lt hab) hg
  have h7 := N47_2Fin.part_of (d := arc g c d) (σ := κ ∘ φ) (G := f) hab.le (h1.comp H.cont (H.maps hab.le))
    (h2.comp H.mono.monotoneOn (H.maps hab.le)) fun t ht => by rw [Function.comp, h6 _ (H.maps hab.le ht), H.eq t ht]
  rw [Function.comp, Function.comp, H.lo, H.hi, h3, h4, part_all] at h7
  exact h7.symm

/-- The two parts of an arc. -/
theorem arc_cut (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hc : c ∈ Icc a b) :
    ∃ t ∈ Icc (0 : ℝ) 1, (arc f a b).part 0 t = arc f a c ∧ (arc f a b).part t 1 = arc f c b := by
  obtain ⟨κ, h1, h2, h3, h4, h5, h6, -⟩ := arc_clock hab hf
  have s1 : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hc.2
  have s2 : Icc c b ⊆ Icc a b := Icc_subset_Icc hc.1 le_rfl
  have e1 := N47_2Fin.part_of (d := arc f a b) (G := f) hc.1 (h1.mono s1) (h2.mono s1) fun t ht => h6 t (s1 ht)
  have e2 := N47_2Fin.part_of (d := arc f a b) (G := f) hc.2 (h1.mono s2) (h2.mono s2) fun t ht => h6 t (s2 ht)
  rw [h3] at e1; rw [h4] at e2
  exact ⟨κ c, h5 hc, e1, e2⟩

/-- A beginning of a curve in a set which its first part leaves is a beginning of the first part. -/
theorem pre_of {Z B : Curve} {F G : Set Sph} {q : ℝ} (hB : Z.through F = B) (hf : B.finish ∉ G) (hq : q ∈ Ioo (0 : ℝ) 1) (hG : (Z.part 0 q).trace ⊆ G) :
    ∃ r ∈ Ioo (0 : ℝ) 1, Z.part 0 q = B.part 0 r := by
  have hτ := N64_4Fin.firstTime_mem Z F
  change Z.part 0 (Z.firstTime F) = B at hB
  set τ := Z.firstTime F
  have h1 : B.finish = Z.run τ := by rw [← hB, part_finish]
  have h2 : q < τ := by
    by_contra h
    refine hf (hG ?_)
    rw [h1, part_tr Z le_rfl hq.1.le hq.2.le]
    exact ⟨τ, ⟨hτ.1, not_lt.1 h⟩, rfl⟩
  have h3 : 0 < τ := hq.1.trans h2
  have h4 : q / τ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hq.1 h3, (div_lt_one h3).2 h2⟩
  refine ⟨q / τ, h4, ?_⟩
  rw [← hB, N50_2Fin.TailE.part_part Z hτ ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self h4), mul_zero, mul_div_cancel₀ _ h3.ne']

theorem part_time {Z : Curve} (hL : 0 < N1_1.Lc Z) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (h : Z.part 0 s = Z.part 0 t) : s = t := by
  have := congrArg N1_1.Lc h
  rw [N1_1.Lc_part _ hs, N1_1.Lc_part _ ht] at this
  exact mul_right_cancel₀ hL.ne' this

/-- **A curve with the stem `A` and the tail of `Y`.** -/
theorem ext_eq {R S T₀ p q : ℝ} {A B X Y : Curve} {F G : Set Sph} (hf : ContinuousOn f (Icc 0 R)) (hg : ContinuousOn g (Icc 0 S)) (h0 : 0 < T₀) (h1 : T₀ ≤ R)
    (hS : 1 ≤ S) (hA : ∀ t ∈ Icc (0 : ℝ) 1, g t = A.run t) (hB : B = arc f 0 T₀) (mf : Mov f 0 T₀) (hY : Y = arc f 0 R)
    (hXA : X.through F = A) (hYB : Y.through F = B) (hAf : A.finish ∉ G) (hBf : B.finish ∉ G) (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hXp : (X.part 0 p).trace ⊆ G) (hYq : (Y.part 0 q).trace ⊆ G) (haf : A.after (X.part 0 p) = B.after (Y.part 0 q)) (htl : X.part p 1 = Y.part q 1)
    (H : ∀ p₁ ∈ Ico (0 : ℝ) 1, ∀ T₁ ∈ Ico 0 T₀, ∀ φ, Agr f g T₁ T₀ p₁ 1 φ → ∃ ψ, Agr f g T₁ R p₁ S ψ) : X = arc g 0 S := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨p₁, hp₁, ep⟩ := pre_of hXA hAf hp hXp
  obtain ⟨q₁, hq₁, eq₁⟩ := pre_of hYB hBf hq hYq
  have st : ∀ {Z C : Curve} {r t : ℝ}, r ∈ Ioo (0 : ℝ) 1 → C.finish ∉ G → (Z.part 0 r).trace ⊆ G → Z.part 0 r = C.part 0 t → C.start ≠ C.finish := by
    intro Z C r t hr hC hG e he
    refine hC (he ▸ ?_)
    have h2 := congrArg Curve.start e
    rw [part_start, part_start] at h2
    show C.run 0 ∈ G
    rw [← h2]
    exact hG (by rw [part_tr Z le_rfl hr.1.le hr.2.le]; exact ⟨0, ⟨le_rfl, hr.1.le⟩, rfl⟩)
  have nA := st hp hAf hXp ep
  have nB := st hq hBf hYq eq₁
  rw [ep, eq₁, StrongMarkov.after_part (N1_1.Lc_pos_of_ne nA) (Ioo_subset_Icc_self hp₁),
    StrongMarkov.after_part (N1_1.Lc_pos_of_ne nB) (Ioo_subset_Icc_self hq₁)] at haf
  -- the stem of `Y`
  obtain ⟨κ, hκ⟩ := run_agr h0 (hf.mono (Icc_subset_Icc le_rfl h1)) mf
  rw [← hB] at hκ
  obtain ⟨T₁, hT₁, e1⟩ := hκ.onto h0.le (Ioo_subset_Icc_self hq₁)
  have hT : T₁ < T₀ := lt_of_le_of_ne hT₁.2 fun e => by rw [e, hκ.hi] at e1; exact hq₁.2.ne e1.symm
  have k1 := hκ.part le_rfl hT₁.2
  have k2 := hκ.part hT₁.1 le_rfl
  rw [hκ.lo, e1] at k1
  rw [hκ.hi, e1] at k2
  have e2 := arc_part hT₁.1 k1
  have e3 := arc_part hT₁.2 k2
  -- the agreement of the stems
  have mA : Mov A.run 0 1 := fun x hx y hy hxy => N49_5Fin.run_moves nA hx.1 hxy hy.2
  obtain ⟨φ, hφ⟩ := agr_of_arc (g := A.run) hT hp₁.2 (hf.mono (Icc_subset_Icc hT₁.1 h1)) (run_cont A).continuousOn (mf.part hT₁.1 le_rfl)
    (mA.part hp₁.1.le le_rfl) (e3.symm.trans haf.symm)
  have hφ' : Agr f g T₁ T₀ p₁ 1 φ := ⟨hφ.cont, hφ.mono, hφ.lo, hφ.hi, fun r hr => by
    have h2 := hφ.maps hT.le hr
    rw [hφ.eq r hr, hA _ ⟨hp₁.1.le.trans h2.1, h2.2⟩]⟩
  obtain ⟨ψ, hψ⟩ := H p₁ ⟨hp₁.1.le, hp₁.2⟩ T₁ ⟨hT₁.1, hT⟩ φ hφ'
  have hS0 : (0 : ℝ) < S := by linarith
  have hp₁S : p₁ ∈ Icc 0 S := ⟨hp₁.1.le, hp₁.2.le.trans hS⟩
  have e4 := arc_of_agr (hT.trans_le h1) (hg.mono (Icc_subset_Icc hp₁.1.le le_rfl)) hψ
  -- the two parts of `Y`
  obtain ⟨t, ht, t1, t2⟩ := arc_cut (h0.trans_le h1) hf ⟨hT₁.1, hT₁.2.trans h1⟩
  rw [← hY] at t1 t2
  have hLY : 0 < N1_1.Lc Y := by
    refine lt_of_le_of_ne (N1_1.Lc_nonneg Y) fun e => ?_
    have h2 : N1_1.Lc B = 0 := by
      rw [← hYB]; show N1_1.Lc (Y.part 0 _) = 0
      rw [N1_1.Lc_part _ (N64_4Fin.firstTime_mem Y F), ← e, mul_zero]
    exact (N1_1.Lc_pos_of_ne nB).ne' h2
  obtain rfl : t = q := part_time hLY ht (Ioo_subset_Icc_self hq) (by rw [t1, ← e2, ← eq₁])
  -- the two parts of the arc of `g`
  obtain ⟨t', ht', t3, t4⟩ := arc_cut hS0 hg hp₁S
  have e5 : X.part 0 p = arc g 0 p₁ := by
    rw [ep]
    refine N1_2.ofFun_congr fun s hs => ?_
    have h2 := aff_in hp₁.1.le hs
    exact (hA _ ⟨h2.1, h2.2.trans hp₁.2.le⟩).symm
  rw [← part_all X, ← join_adj X hp.1.le hp.2.le, e5, htl, t2, e4, ← t3, ← t4, join_adj _ ht'.1 ht'.2, part_all]

end IGBlueprint.Lib.N63_3Fin
