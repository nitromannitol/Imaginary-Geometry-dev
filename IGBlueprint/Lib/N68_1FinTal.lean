import IGBlueprint.Lib.N68_1FinShr
import IGBlueprint.Lib.N68_1FinOut

/-!
# Node 68.1: the tail of the bank

From the time at which the bank `s` is over the last visited point `v` of the shore of the cell on, it is the lift of the walk `d.ambient s`, traversed once.
`tail`: the place on the walk increases, and the visits of the shore which are not separated from `0` by `e` are principal.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (wp)
open IGBlueprint.Lib.N59_2Fin (wc)

local notation "I" => unitInterval

variable {d : TargetFrame} {u : ℂ} {C : Chamber} {D₀ : RoundCell} {a : ℝ} {P : SphereMap}

/-- A lift of the walk from its end. -/
structure Wlk (d : TargetFrame) (u : ℂ) (s : Side) (l : ℝ → Sph) : Prop where
  cont : ContinuousOn l I
  one : l 1 = pole
  mem : ∀ t ∈ I, l t ∈ closure half
  ne : ∀ t ∈ I, l t ≠ pt 0
  over' : ∀ t ∈ I, coverIn u (l t) = (d.ambient s).run t

theorem lift_eqv (hu : u ∈ H) {c l : ℝ → Sph} {t₀ t₁ : ℝ} (hc : ContinuousOn c (Icc t₀ t₁)) (hl : ContinuousOn l (Icc t₀ t₁)) (e1 : c t₁ = l t₁)
    (mc : ∀ r ∈ Icc t₀ t₁, c r ∈ closure half ∧ c r ≠ pt 0) (ml : ∀ r ∈ Icc t₀ t₁, l r ∈ closure half ∧ l r ≠ pt 0)
    (e : ∀ r ∈ Icc t₀ t₁, coverIn u (c r) = coverIn u (l r)) : ∀ r ∈ Icc t₀ t₁, c r = l r := by
  intro r hr
  have hm : MapsTo (fun x : ℝ => t₁ - x) (Icc 0 (t₁ - r)) (Icc t₀ t₁) := fun x hx => ⟨by linarith [hx.2, hr.1], by linarith [hx.1]⟩
  have key : ∀ {k : ℝ → Sph}, ContinuousOn k (Icc t₀ t₁) → (∀ r ∈ Icc t₀ t₁, k r ∈ closure half ∧ k r ≠ pt 0) →
      ContinuousOn (fun x => Complex.I * wc (k (t₁ - x))) (Icc 0 (t₁ - r)) := fun {k} hk mk => continuousOn_const.mul fun x hx =>
    ContinuousAt.comp_continuousWithinAt (g := wc) (N59_2Fin.continuousAt_wc (mk _ (hm hx)).2) ((hk.comp (by fun_prop) hm) x hx)
  have h1 := N49_3Fin.lift_const (t := t₁ - r) (by linarith [hr.2]) (key hc mc) (key hl ml) (fun x hx => by
    have h2 := mc _ (hm hx)
    have h3 := ml _ (hm hx)
    have h4 : coverDisk u (c (t₁ - x)) = coverDisk u (l (t₁ - x)) := by rw [disc_of hu h2.1, disc_of hu h3.1, e _ (hm hx)]
    rw [cov_exp h2.2, cov_exp h3.2] at h4
    exact mul_left_cancel₀ (cis_nz _) (OnePoint.coe_injective h4)) ⟨by linarith [hr.2], le_rfl⟩
  simp only [sub_sub_cancel, sub_zero, e1, sub_self] at h1
  have h2 := mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.1 h1)
  rw [← N57_2Fin.wp_wc (mc r hr).2, ← h2, N57_2Fin.wp_wc (ml r hr).2]

namespace Sit

variable (S : Sit d u C D₀)
include S

theorem target_in : pt u ∈ d.toParent '' C.U := S.sur.2

theorem exists_wlk (s : Side) : ∃ l, Wlk d u s l := by
  have hu := S.hu
  have hh := S.amb_half s
  have hrun := N59_2Fin.continuous_run (d.ambient s)
  have hm : ∀ t ∈ I, (d.ambient s).run t ∈ closure half := fun t ht => hh ⟨t, ht, rfl⟩
  have hr : ∀ t ∈ I, roundIn u ((d.ambient s).run t) ∈ closure disc := fun t ht => (N47_2Fin.dth_roundIn hu (hm t ht)).1
  have hb : ∀ t ∈ I, diskToHalf u (roundIn u ((d.ambient s).run t)) = (d.ambient s).run t := fun t ht => (N47_2Fin.dth_roundIn hu (hm t ht)).2
  have hp : ∀ t ∈ I, pt (value (roundIn u ((d.ambient s).run t))) = roundIn u ((d.ambient s).run t) := fun t ht =>
    N47_2Fin.pt_value fun e => N47_2Fin.pole_cdisc (e ▸ hr t ht)
  set γ : ℝ → ℂ := fun t => value (roundIn u ((d.ambient s).run t)) with hγ
  have hγc : ContinuousOn γ I := (val_cont (A := closure disc) N47_2Fin.pole_cdisc).comp ((N47_2Fin.continuousOn_roundIn hu).comp hrun.continuousOn hm) hr
  have hγ0 : ∀ t ∈ I, γ t ≠ 0 := fun t ht h => by
    have h1 := hp t ht
    rw [show value (roundIn u ((d.ambient s).run t)) = 0 from h] at h1
    have h2 := hb t ht
    rw [← h1] at h2
    have h3 : diskToHalf u (pt 0) = pt u := by
      have := N56_9Fin.coverIn_zero u
      unfold coverIn at this
      rwa [Function.comp_apply, N57_2Fin.cov_zero] at this
    exact S.amb_cell s ⟨t, ht, rfl⟩ (h2 ▸ h3.symm ▸ S.target_in)
  have m1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hγ1 : γ 1 = cis (2 * u.arg) := by
    have h1 := hp 1 m1
    rw [show (d.ambient s).run 1 = pt 0 from (S.amb_ends s).2, N47_2Fin.roundIn_zero hu] at h1
    show value (roundIn u ((d.ambient s).run 1)) = _
    rw [show (d.ambient s).run 1 = pt 0 from (S.amb_ends s).2, N47_2Fin.roundIn_zero hu]; rfl
  obtain ⟨θ, hθ, hθ'⟩ := N49_3Fin.exists_lift hγc hγ0
  have hcv : ∀ t ∈ I, coverDisk u (wp (-Complex.I * (θ t - θ 1))) = pt (γ t) := fun t ht => by
    rw [N57_2Fin.cover_wp, show Complex.I * (-Complex.I * (θ t - θ 1)) = θ t - θ 1 by rw [← mul_assoc]; simp, Complex.exp_sub, hθ' t ht, hθ' 1 m1, hγ1,
      mul_div_cancel₀ _ (cis_nz _)]
  refine ⟨fun t => wp (-Complex.I * (θ t - θ 1)), (N57_2Fin.wp_cont.comp (continuous_const.mul (hθ.sub continuous_const))).continuousOn, ?_, fun t ht => ?_,
    fun t _ => N57_2Fin.wp_ne _, fun t ht => ?_⟩
  · show wp _ = _
    rw [sub_self, mul_zero, N57_2Fin.wp_zero]
  · refine N57_2Fin.wp_closure ?_
    have h1 : ‖γ t‖ ≤ 1 := N47_2Fin.mem_cdisc.1 (by show pt (value _) ∈ _; rw [hp t ht]; exact hr t ht)
    have h2 : ‖Complex.exp (θ t - θ 1)‖ ≤ 1 := by
      rw [Complex.exp_sub, hθ' t ht, hθ' 1 m1, hγ1, norm_div, show ‖cis (2 * u.arg)‖ = 1 from Complex.norm_exp_ofReal_mul_I _, div_one]; exact h1
    rw [Complex.norm_exp, Real.exp_le_one_iff] at h2
    simpa using h2
  · show diskToHalf u (coverDisk u _) = _
    rw [hcv t ht]
    show diskToHalf u (pt (value _)) = _
    rw [hp t ht, hb t ht]

/-- **Principal places on the walk.** A visit of the shore after the exit of the cell, not separated from `0` by `e`, is principal in the lift from the end. -/
theorem wlk_princ {s : Side} {l : ℝ → Sph} (hl : Wlk d u s l) {t cL : ℝ} (hL : cL ∈ I) (eL : (d.ambient s).run cL = d.toCell D₀ pole) (ht : t ∈ Ioc cL 1)
    (hpole : ∀ q ∈ Icc t 1, (d.ambient s).run q ≠ pole) {y : ℝ} (e : (d.ambient s).run t = realPt y) (hW : Win d.e y) : l t = wp (ps u y) := by
  have htI : t ∈ I := ⟨hL.1.trans ht.1.le, ht.2⟩
  have h := S.frm
  have h1 : l t = wp ((wc (l t)).re : ℝ) := by
    have h2 := N57_2Fin.real_of (hl.mem t htI) (fun h3 => N59_1Fin.real_not_half y (by rw [← e, ← hl.over' t htI]; exact cin_half S.hu h3)) (hl.ne t htI)
    rw [show (((wc (l t)).re : ℝ) : ℂ) = wc (l t) from Complex.ext (by simp) (by simp [h2]), N57_2Fin.wp_wc (hl.ne t htI)]
  set β := (wc (l t)).re with hβ
  have hm : ∀ q ∈ I, 1 - (1 - t) * q ∈ Icc t 1 := fun q hq => ⟨by nlinarith [hq.2, ht.2], by nlinarith [hq.1, ht.2]⟩
  have hm' : ∀ q ∈ I, 1 - (1 - t) * q ∈ I := fun q hq => ⟨htI.1.trans (hm q hq).1, (hm q hq).2⟩
  have m0 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have hP : Pth u (fun q => l (1 - (1 - t) * q)) β y := by
    refine ⟨S.hu, hl.cont.comp (by fun_prop) hm', ?_, ?_, fun q hq => hl.mem _ (hm' q hq), fun q hq => hl.ne _ (hm' q hq), fun q hq => ?_, ?_⟩
    · show l (1 - (1 - t) * 0) = _
      rw [mul_zero, sub_zero]; exact hl.one
    · show l (1 - (1 - t) * 1) = _
      rw [mul_one, sub_sub_cancel]; exact h1
    · show coverIn u (l _) ≠ _
      rw [hl.over' _ (hm' q hq)]; exact hpole _ (hm q hq)
    · rw [← h1, hl.over' t htI]; exact e
  -- the target is joined to `e` through the cell and the walk before the exit
  set U := d.toParent '' C.U with hU
  have hUh : U ⊆ half := by rw [← N64_2Fin.par_open S.he S.he0]; exact image_mono h.sub_disc
  have hUp : IsPreconnected U := S.cht.strip.1.1.1.2.1.2.isPreconnected
  have hEx : (d.ambient s).run cL ∈ closure U := by
    rw [eL, (N38_1Fin.frontier_strip h.cell_strip).2.1]
    exact ⟨pole, N17_2Chart.pole_mem, rfl⟩
  have hA : IsPreconnected ((d.ambient s).run '' Icc 0 cL) := isPreconnected_Icc.image _ (N59_2Fin.continuous_run _).continuousOn
  have hΓ : IsPreconnected (insert ((d.ambient s).run cL) U ∪ (d.ambient s).run '' Icc 0 cL) :=
    (hUp.subset_closure (subset_insert _ _) (insert_subset hEx subset_closure)).union ((d.ambient s).run cL) (Or.inl rfl) ⟨cL, ⟨hL.1, le_rfl⟩, rfl⟩ hA
  have hsub : (d.ambient s).run '' Icc 0 cL ⊆ (d.ambient s).trace := image_mono (Icc_subset_Icc le_rfl hL.2)
  have hΓh : insert ((d.ambient s).run cL) U ∪ (d.ambient s).run '' Icc 0 cL ⊆ closure half :=
    union_subset (insert_subset (S.amb_half s ⟨cL, hL, rfl⟩) (hUh.trans subset_closure)) (hsub.trans (S.amb_half s))
  have hoff : ∀ q ∈ I, coverIn u (l (1 - (1 - t) * q)) ∉ insert ((d.ambient s).run cL) U ∪ (d.ambient s).run '' Icc 0 cL := fun q hq => by
    rw [hl.over' _ (hm' q hq)]
    have h3 : ∀ r ∈ Icc 0 cL, (d.ambient s).run (1 - (1 - t) * q) ≠ (d.ambient s).run r := fun r hr h4 => by
      have h5 := S.amb_simple s (hm' q hq) ⟨hr.1, hr.2.trans hL.2⟩ h4
      exact absurd (h5 ▸ (hm q hq).1 : t ≤ r) (not_le.2 (hr.2.trans_lt ht.1))
    rintro ((h4 | h4) | ⟨r, hr, h4⟩)
    · exact h3 cL ⟨hL.1, le_rfl⟩ h4
    · exact S.amb_cell s ⟨_, hm' q hq, rfl⟩ h4
    · exact h3 r hr h4.symm
  rw [h1, hP.princ hΓ hΓh hoff (Or.inl (Or.inr S.target_in)) (q := d.e) (Or.inr ⟨0, ⟨le_rfl, hL.1⟩, (S.amb_ends s).1⟩) hW]

/-- The entrance is the first time of the lifted path over it. -/
theorem lf_first (h : Lf d u C D₀ a P) : a = (fullLift d.K d.w u d.g).firstTime {x | coverIn u x = d.toCell D₀ (pt 0)} := by
  have hA : (N64_2Fin.entered d C).finish = d.toCell D₀ (pt 0) := S.frm.lead_finish.trans S.frm.cell_zero.symm
  have haI : a ∈ I := ⟨h.cut.mem.1, h.cut.mem.2.le⟩
  refine le_antisymm (le_csInf (insert_nonempty _ _) ?_) (N4_1.firstTime_le haI (h.cut.at'.trans hA))
  rintro t (rfl | ⟨ht, h1⟩)
  · exact haI.2
  · by_contra hn
    exact h.cut.before t ⟨ht.1, not_le.1 hn⟩ (h1.trans hA.symm)

/-- The bank `s` from the time `tv` on, where it is over the point `v` of the shore of the cell: `pos` is the place on the walk. -/
structure Tail (d : TargetFrame) (u : ℂ) (D₀ : RoundCell) (a : ℝ) (s : Side) (v tv : ℝ) (pos : ℝ → ℝ) : Prop where
  ray : v ∈ s.opp.ray
  brk : v ∉ (D₀.b.innerWord d.K).breaks
  far : ∀ x ∈ s.opp.ray, realPt x ∈ (interiorTarget d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀)).trace → |x| ≤ |v|
  le : tv ≤ bt (geometricBanks d.K d.w u d.g) (fullLift d.K d.w u d.g) a s
  mem : tv ∈ Ioo (0:ℝ) 1
  mono : StrictMonoOn pos (Icc tv 1)
  cont : ContinuousOn pos (Icc tv 1)
  maps : ∀ r ∈ Icc tv 1, pos r ∈ I ∧ (d.ambient s).run (pos r) = coverIn u ((geometricBanks d.K d.w u d.g s).run r)
  one : pos 1 = 1
  at' : coverIn u ((geometricBanks d.K d.w u d.g s).run tv) = d.toCell D₀ (realPt v)
  shr : ∀ r ∈ Icc tv (bt (geometricBanks d.K d.w u d.g) (fullLift d.K d.w u d.g) a s), coverIn u ((geometricBanks d.K d.w u d.g s).run r) ∈
    d.toCell D₀ '' closure s.opp.physicalRay ∧ coverIn u ((geometricBanks d.K d.w u d.g s).run r) ≠ d.toCell D₀ pole
  pos' : pos tv = plc d s (d.toCell D₀ (realPt v))
  prin : ∀ r ∈ Icc tv 1, ∀ y : ℝ, coverIn u ((geometricBanks d.K d.w u d.g s).run r) = realPt y → Win d.e y → (geometricBanks d.K d.w u d.g s).run r = wp (ps u y)

/-- **The tail of the bank.** -/
theorem tail (h : Lf d u C D₀ a P) (s : Side) : ∃ v tv pos, Tail d u D₀ a s v tv pos := by
  obtain ⟨v, hv, hvb, hfar, tv, htv, ev, hr⟩ := S.cel.ride s
  rw [← S.lf_first h] at htv hr
  obtain ⟨l, hl⟩ := S.exists_wlk s
  obtain ⟨c₁, hc₁, e₁, himg, -⟩ := S.head h s
  obtain ⟨cL, hL, cE, hE, hlt, eL, eE, hsh⟩ := S.shore s
  set c := geometricBanks d.K d.w u d.g s with hcd
  have hI := S.banks_is
  have hB := S.ban (s := s)
  have hh := S.bank_half (s := s)
  have hsm := (hI.ord.1 s).1
  have hrun := N59_2Fin.continuous_run c
  have m1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  change tv ∈ Icc 0 (bt (geometricBanks d.K d.w u d.g) (fullLift d.K d.w u d.g) a s) at htv
  change ∀ r ∈ Icc tv (bt (geometricBanks d.K d.w u d.g) (fullLift d.K d.w u d.g) a s), _ at hr
  have hβ : bt (geometricBanks d.K d.w u d.g) (fullLift d.K d.w u d.g) a s ∈ I := N4_1.firstTime_mem _ _
  set β := bt (geometricBanks d.K d.w u d.g) (fullLift d.K d.w u d.g) a s with hβd
  have htv1 : tv ≤ 1 := htv.2.trans hβ.2
  have hsubI : Icc tv 1 ⊆ I := Icc_subset_Icc htv.1 le_rfl
  have htr : ∀ r ∈ Icc tv 1, coverIn u (c.run r) ∈ (d.ambient s).trace := fun r hr' => by
    rcases le_total r β with h1 | h1
    · exact S.shore_sub s (hr r ⟨hr'.1, h1⟩)
    · have h2 : coverIn u (c.run r) ∈ (d.ambient s).run '' Icc c₁ 1 := himg ▸ ⟨_, ⟨r, ⟨h1, hr'.2⟩, rfl⟩, rfl⟩
      exact image_mono (Icc_subset_Icc hc₁.1 le_rfl) h2
  have hcc : ContinuousOn (fun r => coverIn u (c.run r)) (Icc tv 1) := hB.cont.comp hrun.continuousOn fun r hr' => ⟨r, hsubI hr', rfl⟩
  set pos : ℝ → ℝ := fun r => plc d s (coverIn u (c.run r)) with hpos
  have hpc : ContinuousOn pos (Icc tv 1) := (S.plc_cont s).comp hcc htr
  have hpr : ∀ r ∈ Icc tv 1, pos r ∈ I ∧ (d.ambient s).run (pos r) = coverIn u (c.run r) := fun r hr' => ⟨plc_mem s _, run_plc (htr r hr')⟩
  have hp1 : pos 1 = 1 := by
    show plc d s (coverIn u (c.run 1)) = 1
    rw [show c.run 1 = pole from hB.finish, N56_9Fin.coverIn_pole S.hu, ← (S.amb_ends s).2]; exact S.plc_run s m1
  have hne : ∀ r ∈ Icc tv 1, c.run r ≠ pt 0 := fun r hr' h1 => by
    have h2 := htr r hr'
    rw [h1, N56_9Fin.coverIn_zero] at h2
    exact S.amb_cell s h2 S.target_in
  have hlc : ∀ r ∈ Icc tv 1, c.run r = l (pos r) := lift_eqv (l := fun r => l (pos r)) S.hu hrun.continuousOn (hl.cont.comp hpc fun r hr' => (hpr r hr').1)
    (by show c.run 1 = l (pos 1); rw [hp1, hl.one]; exact hB.finish) (fun r hr' => ⟨hh ⟨r, hsubI hr', rfl⟩, hne r hr'⟩)
    (fun r hr' => ⟨hl.mem _ (hpr r hr').1, hl.ne _ (hpr r hr').1⟩) (fun r hr' => by rw [hl.over' _ (hpr r hr').1, (hpr r hr').2])
  have hpi : InjOn pos (Icc tv 1) := fun r hr' q hq e => hsm (hsubI hr') (hsubI hq) (by rw [hlc r hr', hlc q hq, e])
  have hpm : StrictMonoOn pos (Icc tv 1) := ContinuousOn.strictMonoOn_of_injOn_Icc htv1 ((hpr tv ⟨le_rfl, htv1⟩).1.2.trans_eq hp1.symm) hpc hpi
  have hvs : d.toCell D₀ (realPt v) ∈ (d.ambient s).run '' Ioo cL cE := hsh ▸ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  have hpv : pos tv ∈ Ioo cL cE := by
    obtain ⟨q, hq, h1⟩ := hvs
    show plc d s (coverIn u (c.run tv)) ∈ _
    rw [ev, ← h1, S.plc_run s ⟨hL.1.trans hq.1.le, hq.2.le.trans hE.2⟩]; exact hq
  refine ⟨v, tv, pos, hv, hvb, hfar, htv.2, ⟨lt_of_le_of_ne htv.1 fun h1 => ?_, lt_of_le_of_ne htv1 fun h1 => ?_⟩, hpm, hpc, hpr, hp1, ev,
    fun r hr' => ⟨hr r hr', fun h1 => ?_⟩, ?_, fun r hr' y e hW => ?_⟩
  · exact hne tv ⟨le_rfl, htv1⟩ (by rw [← h1]; exact hB.start)
  · rw [h1, hp1] at hpv; exact absurd hpv.2 (not_lt.2 hE.2)
  · have h2 : r ∈ Icc tv 1 := ⟨hr'.1, hr'.2.trans hβ.2⟩
    have h3 : pos r = cL := by show plc d s (coverIn u (c.run r)) = _; rw [h1, ← eL]; exact S.plc_run s hL
    exact absurd (h3 ▸ hpm.monotoneOn ⟨le_rfl, htv1⟩ h2 hr'.1 : pos tv ≤ cL) (not_le.2 hpv.1)
  · show plc d s (coverIn u (c.run tv)) = _
    rw [ev]
  · rw [hlc r hr']
    have h1 : pos tv ≤ pos r := hpm.monotoneOn ⟨le_rfl, htv1⟩ hr' hr'.1
    refine S.wlk_princ hl hL eL ⟨hpv.1.trans_le h1, (hpr r hr').1.2⟩ (fun q hq => ?_) ((hpr r hr').2.trans e) hW
    obtain ⟨q', hq', rfl⟩ := intermediate_value_Icc hr'.2 (hpc.mono (Icc_subset_Icc hr'.1 le_rfl)) (show q ∈ Icc (pos r) (pos 1) by rw [hp1]; exact hq)
    have h2 : q' ∈ Icc tv 1 := ⟨hr'.1.trans hq'.1, hq'.2⟩
    rw [(hpr q' h2).2]; exact S.bank_miss (s := s) ⟨q', hsubI h2, rfl⟩

end Sit

end IGBlueprint.Lib.N68_1Fin
