import IGBlueprint.Lib.N68_1FinPul
import IGBlueprint.Lib.N49_5FinLog
import IGBlueprint.Lib.N62_7FinStm
import IGBlueprint.Lib.N1_1Join

/-!
# Node 68.1: the lifted path is cut at the entrance of the cell

`lift_same`: a lift of a path which ends at the target is unique. `exists_cut`: if the projection of the lifted path is a join `A.join B`, then there is a time
`a` of the lift at which `A` ends and `B` begins.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (cov_zero cov_ne wp wp_wc cover_wp)
open IGBlueprint.Lib.N59_2Fin (wc continuousAt_wc wc_pole)
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked ofFun_reparam ofFun_run map_ofFun)

local notation "I" => unitInterval

variable {v u : ℂ} {L X Y A B R : Curve}

theorem run_ne (hL : L.liftsFrom v A) {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : L.run s ≠ pt 0 := fun e => by
  obtain ⟨-, hst, -, hop, -, -⟩ := hL
  rcases hs.1.eq_or_lt with h1 | h1
  · rw [← h1] at e
    exact OnePoint.coe_ne_infty _ ((show L.start = pt 0 from e).symm.trans hst)
  · exact hop ⟨s, ⟨h1, hs.2⟩, e⟩

theorem cov_exp {x : Sph} (hx : x ≠ pt 0) : coverDisk v x = pt (cis (2 * v.arg) * Complex.exp (Complex.I * wc x)) := by
  conv_lhs => rw [← wp_wc hx]
  exact cover_wp v _

theorem cis_nz (x : ℝ) : cis x ≠ 0 := N60_2Fin.cis_ne _

/-- The projection of a lift is constant on no interval. -/
theorem cov_moves (hL : L.liftsFrom v A) (hf : L.finish = pt 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ r ∈ Icc a b, coverDisk v (L.run r) ≠ coverDisk v (L.run a) := by
  by_contra hn
  push Not at hn
  have hne : L.start ≠ L.finish := by rw [hL.2.1, hf]; exact fun e => OnePoint.coe_ne_infty _ e.symm
  obtain ⟨r, hr, hr'⟩ := N49_5Fin.run_moves hne ha (show a < (a + b) / 2 by linarith) (by linarith)
  refine hr' ?_
  have hm : ∀ t ∈ Icc (0:ℝ) (r - a), a + t ∈ Ico (0:ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, hr.2]⟩
  have hrun := N59_2Fin.continuous_run L
  have hc : ContinuousOn (fun t => Complex.I * wc (L.run (a + t))) (Icc 0 (r - a)) := continuousOn_const.mul fun t ht =>
    ContinuousAt.comp_continuousWithinAt (g := wc) (continuousAt_wc (run_ne hL (hm t ht))) (hrun.comp (by fun_prop : Continuous fun t => a + t)).continuousWithinAt
  have h2 := N49_3Fin.lift_const (θ' := fun _ => Complex.I * wc (L.run a)) (s := r - a) (by linarith [hr.1]) hc continuousOn_const (fun t ht => by
    have h3 := hn (a + t) ⟨by linarith [ht.1], by linarith [ht.2, hr.2]⟩
    rw [cov_exp (run_ne hL (hm t ht)), cov_exp (run_ne hL ⟨ha, by linarith⟩)] at h3
    exact mul_left_cancel₀ (cis_nz _) (OnePoint.coe_injective h3)) (t := r - a) ⟨by linarith [hr.1], le_rfl⟩
  simp only [add_zero, sub_self, add_sub_cancel] at h2
  have h3 := mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.1 h2)
  rw [← wp_wc (run_ne hL ⟨ha.trans hr.1, by linarith [hr.2]⟩), ← h3, wp_wc (run_ne hL ⟨ha, by linarith⟩)]

theorem cov_run_cont (hL : L.liftsFrom v A) : ContinuousOn (fun s => coverDisk v (L.run s)) (Icc 0 1) :=
  hL.2.2.2.2.1.comp (N59_2Fin.continuous_run L).continuousOn fun s hs => ⟨s, hs, rfl⟩

/-- **The lift is unique.** -/
theorem lift_same (hX : X.liftsFrom v A) (hX1 : X.finish = pt 0) (hY : Y.liftsFrom v A) : Y = X := by
  obtain ⟨ψ, hψ⟩ := exists_clocked (cov_run_cont hX)
  obtain ⟨φ, hφ⟩ := exists_clocked (cov_run_cont hY)
  have hs := hψ.strict fun a b ha hab hb => cov_moves hX hX1 ha hab hb
  obtain ⟨hι, hi⟩ := hψ.toClk.inv hs
  set ι := Function.invFunOn ψ (Icc 0 1)
  have hη : Clk (ι ∘ φ) := ⟨fun a ha b hb hab => hι.mono (hφ.maps ha) (hφ.maps hb) (hφ.mono ha hb hab), fun s hs => hι.maps (hφ.maps hs), hι.surj.comp hφ.surj⟩
  have eX : Curve.ofFun (fun s => coverDisk v (X.run s)) = A := hX.2.2.2.2.2
  have eY : Curve.ofFun (fun s => coverDisk v (Y.run s)) = A := hY.2.2.2.2.2
  have hkey : ∀ s ∈ Icc (0:ℝ) 1, coverDisk v (Y.run s) = coverDisk v (X.run (ι (φ s))) := fun s hs => by
    have h1 := hφ.run s hs
    have h2 := hψ.run _ (hη.maps hs)
    rw [eY] at h1
    rw [eX] at h2
    rw [← h1]; exact (congrArg A.run (hi _ (hφ.maps hs))).symm.trans h2
  have hη1 : ∀ s ∈ Ico (0:ℝ) 1, ι (φ s) ∈ Ico (0:ℝ) 1 := fun s hs => by
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, hs.2.le⟩
    refine ⟨(hη.maps hs').1, lt_of_le_of_ne (hη.maps hs').2 fun e => ?_⟩
    have h1 := hkey s hs'
    rw [show ι (φ s) = 1 from e, show X.run 1 = pt 0 from hX1, cov_zero] at h1
    exact cov_ne v (run_ne hY hs) h1
  have hYr := N59_2Fin.continuous_run Y
  have hXr := N59_2Fin.continuous_run X
  have hrun : ∀ s ∈ Icc (0:ℝ) 1, X.run (ι (φ s)) = Y.run s := fun s hs => by
    rcases hs.2.lt_or_eq with h1 | h1
    · have hsub : ∀ t ∈ Icc (0:ℝ) s, t ∈ Ico (0:ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans_lt h1⟩
      have hE : ContinuousOn (fun t => wc (X.run (ι (φ t)))) (Icc 0 s) := fun t ht =>
        ContinuousAt.comp_continuousWithinAt (g := wc) (continuousAt_wc (run_ne hX (hη1 t (hsub t ht))))
          (hXr.continuousAt.comp_continuousWithinAt ((hη.cont.mono fun r hr => ⟨(hsub r hr).1, (hsub r hr).2.le⟩) t ht))
      have hW : ContinuousOn (fun t => wc (Y.run t)) (Icc 0 s) := fun t ht =>
        ContinuousAt.comp_continuousWithinAt (g := wc) (continuousAt_wc (run_ne hY (hsub t ht))) hYr.continuousWithinAt
      have h2 := N49_3Fin.lift_const (θ := fun t => Complex.I * wc (Y.run t)) (θ' := fun t => Complex.I * wc (X.run (ι (φ t)))) (t := s) hs.1
        (continuousOn_const.mul hW) (continuousOn_const.mul hE) (fun t ht => by
          have h3 := hkey t ⟨ht.1, ht.2.trans hs.2⟩
          rw [cov_exp (run_ne hY (hsub t ht)), cov_exp (run_ne hX (hη1 t (hsub t ht)))] at h3
          exact mul_left_cancel₀ (cis_nz _) (OnePoint.coe_injective h3)) ⟨hs.1, le_rfl⟩
      have e0 : ι (φ 0) = 0 := hη.zero
      have e1 : wc (Y.run 0) = 0 := by rw [show Y.run 0 = pole from hY.2.1, wc_pole]
      have e2 : wc (X.run 0) = 0 := by rw [show X.run 0 = pole from hX.2.1, wc_pole]
      rw [e0, e1, e2, sub_self] at h2
      have h3 := mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.1 h2)
      rw [← wp_wc (run_ne hX (hη1 s ⟨hs.1, h1⟩)), h3, wp_wc (run_ne hY ⟨hs.1, h1⟩)]
    · subst h1
      have e0 : ι (φ 1) = 1 := hη.one
      have h1 := hkey 1 hs
      rw [e0, show X.run 1 = pt 0 from hX1, cov_zero] at h1
      rw [e0, show X.run 1 = pt 0 from hX1]
      by_contra hne; exact cov_ne v (fun h => hne h.symm) h1
  exact (ofFun_run Y).symm.trans ((ofFun_reparam hXr.continuousOn hη hrun).trans (ofFun_run X))

/-! ### The cut -/

theorem const_join (hA : ∀ t ∈ I, A.run t = B.start) : A.join B = B := by
  have hc : Continuous fun t : ℝ => max 0 (2 * t - 1) := by fun_prop
  have hk : Clk fun t : ℝ => max 0 (2 * t - 1) := by
    refine ⟨fun a _ b _ hab => max_le_max le_rfl (by linarith), fun t ht => ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht.2])⟩, ?_⟩
    have h := intermediate_value_Icc (zero_le_one (α := ℝ)) hc.continuousOn
    have e0 : max (0:ℝ) (2 * 0 - 1) = 0 := max_eq_left (by norm_num)
    have e1 : max (0:ℝ) (2 * 1 - 1) = 1 := by norm_num
    rwa [e0, e1] at h
  conv_rhs => rw [← ofFun_run B]
  refine ofFun_reparam (N59_2Fin.continuous_run B).continuousOn hk fun t ht => ?_
  show B.run (max 0 (2 * t - 1)) = if t ≤ 1 / 2 then A.run (2 * t) else B.run (2 * t - 1)
  split_ifs with h
  · rw [max_eq_left (by linarith), hA _ ⟨by linarith [ht.1], by linarith⟩]; rfl
  · rw [max_eq_right (by linarith [not_le.1 h])]

/-- `a` is the time of the lift at which `A` ends and `B` begins. -/
structure At (u : ℂ) (L A B : Curve) (a : ℝ) : Prop where
  mem : a ∈ Ico (0 : ℝ) 1
  at' : coverIn u (L.run a) = A.finish
  before : ∀ s ∈ Ico (0 : ℝ) a, coverIn u (L.run s) ≠ A.finish
  tail : (L.part a 1).map (coverIn u) = B
  head : 0 < a → (L.part 0 a).map (coverIn u) = A
  pre : ∀ s ∈ Icc 0 a, coverIn u (L.run s) ∈ A.trace
  suf : ∀ s ∈ Icc a 1, coverIn u (L.run s) ∈ B.trace

theorem cin_run_cont (hu : u ∈ H) (hL : L.liftsFrom u R) : ContinuousOn (fun s => coverIn u (L.run s)) (Icc 0 1) :=
  (N59_2Fin.continuous_diskToHalf u hu).comp_continuousOn (cov_run_cont hL)

theorem exists_cut (hu : u ∈ H) (hL : L.liftsFrom u R) (hf : L.finish = pt 0) (heq : L.map (coverIn u) = A.join B) (hAB : A.finish = B.start)
    (hB : B.start ≠ B.finish) (h0 : A.start = A.finish → ∀ t ∈ I, A.run t = A.finish) (h1 : A.start ≠ A.finish → ∀ t ∈ I, A.run t = A.finish → t = 1) :
    ∃ a, At u L A B a := by
  have hc := cin_run_cont hu hL
  have hLr := N59_2Fin.continuous_run L
  obtain ⟨φ, hφ⟩ := exists_clocked hc
  have e : Curve.ofFun (fun s => coverIn u (L.run s)) = A.join B := heq
  have hr : ∀ s ∈ I, (A.join B).run (φ s) = coverIn u (L.run s) := fun s hs => by rw [← hφ.run s hs, e]
  have hp : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → (L.part a b).map (coverIn u) = (A.join B).part (φ a) (φ b) := fun {a b} ha hab hb => by
    have hsub : Icc a b ⊆ I := Icc_subset_Icc ha hb
    rw [N47_2Fin.part_of hab (hφ.toClk.cont.mono hsub) (hφ.mono.mono hsub) fun t ht => hr t (hsub ht)]
    exact map_ofFun (hLr.comp (by fun_prop)).continuousOn (hc.comp (by fun_prop) fun s hs => hsub (N47_2Fin.aff_mem hab hs))
  have hinj : ∀ x ∈ closure half, ∀ y ∈ closure half, coverIn u x = coverIn u y → coverDisk u x = coverDisk u y := fun x hx y hy h => by
    rw [disc_of hu hx, disc_of hu hy, h]
  have hmem : ∀ s ∈ I, L.run s ∈ closure half := fun s hs => hL.2.2.1 ⟨s, hs, rfl⟩
  have hst := hφ.strict fun a b ha hab hb => by
    obtain ⟨r, hr, hne⟩ := cov_moves hL hf ha hab hb
    exact ⟨r, hr, fun h => hne (hinj _ (hmem r ⟨ha.trans hr.1, hr.2.trans hb⟩) _ (hmem a ⟨ha, hab.le.trans hb⟩) h)⟩
  have h01 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h11 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have e0 : φ 0 = 0 := hφ.toClk.zero
  have e1 : φ 1 = 1 := hφ.toClk.one
  by_cases hA : A.start = A.finish
  · have hAc := h0 hA
    have hj : A.join B = B := const_join fun t ht => (hAc t ht).trans hAB
    have ha : coverIn u (L.run 0) = A.finish := by rw [← hr 0 h01, e0, hj]; exact hAB.symm
    refine ⟨0, ⟨le_rfl, one_pos⟩, ha, fun s hs => absurd hs.2 (not_lt.2 hs.1), ?_, fun h => absurd h (lt_irrefl _), fun s hs => ?_, fun s hs => ?_⟩
    · rw [hp le_rfl zero_le_one le_rfl, e0, e1, hj, N1_1.part_zero_one]
    · rw [le_antisymm hs.2 hs.1, ha]; exact ⟨1, h11, rfl⟩
    · rw [← hr s hs, hj]; exact ⟨_, hφ.maps hs, rfl⟩
  · have hA1 := h1 hA
    obtain ⟨θ, t0, t1, p1, p2⟩ := N1_1J.join_parts hAB ⟨1, h11, fun h => hA h.symm⟩ hB
    obtain ⟨a, ha, rfl⟩ := hφ.surj ⟨t0.le, t1.le⟩
    have ha0 : 0 < a := ha.1.lt_of_ne fun h => by rw [← h, e0] at t0; exact lt_irrefl _ t0
    have ha1 : a < 1 := ha.2.lt_of_ne fun h => by rw [h, e1] at t1; exact lt_irrefl _ t1
    have hle : ∀ s ∈ Icc 0 a, ∃ r ∈ I, A.run r = coverIn u (L.run s) ∧ φ s = φ a * r := fun s hs => by
      have hsI : s ∈ I := ⟨hs.1, hs.2.trans ha1.le⟩
      refine ⟨φ s / φ a, ⟨div_nonneg (hφ.maps hsI).1 t0.le, (div_le_one t0).2 (hφ.mono hsI ha hs.2)⟩, ?_, (mul_div_cancel₀ _ t0.ne').symm⟩
      rw [← hr s hsI]
      conv_lhs => rw [← p1]
      rw [N17_1Fin.part_run _ (hφ.maps ha) ⟨div_nonneg (hφ.maps hsI).1 t0.le, (div_le_one t0).2 (hφ.mono hsI ha hs.2)⟩, mul_div_cancel₀ _ t0.ne']
    have hat : coverIn u (L.run a) = A.finish := by
      rw [← hr a ha, ← p1, N31_6.finish_part, p1]
    refine ⟨a, ⟨ha.1, ha1⟩, hat, fun s hs h => ?_, ?_, fun _ => ?_, fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨r, hr1, hr2, hr3⟩ := hle s ⟨hs.1, hs.2.le⟩
      rw [hA1 r hr1 (hr2.trans h), mul_one] at hr3
      exact hs.2.ne (hst.injOn ⟨hs.1, hs.2.le.trans ha1.le⟩ ha hr3)
    · rw [hp ha.1 ha.2 le_rfl, e1, p2]
    · rw [hp le_rfl ha.1 ha.2, e0, p1]
    · obtain ⟨r, hr1, hr2, -⟩ := hle s hs; exact ⟨r, hr1, hr2⟩
    · have hsI : s ∈ I := ⟨ha.1.trans hs.1, hs.2⟩
      rw [← p2, N15_1.trace_part _ t0.le t1.le le_rfl, ← hr s hsI]
      exact ⟨_, ⟨hφ.mono ha hsI hs.1, (hφ.maps hsI).2⟩, rfl⟩

end IGBlueprint.Lib.N68_1Fin
