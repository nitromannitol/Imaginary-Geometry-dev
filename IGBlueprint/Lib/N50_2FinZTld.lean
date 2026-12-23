import IGBlueprint.Lib.N50_2FinZPre
import IGBlueprint.Lib.N50_2FinOvd

/-!
# Node 50.2, step `LastStep`: a host with a clock

`Rzc d α Γ`: the realization of a host with the clock `α` and the path `Γ`, which is the lifted tip after the level of the first label. The lemmas are those of
`N50_2FinTld` and `N50_2FinOvd` for the inverted ray, with the same proofs.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N57_2Fin IGBlueprint.Lib.N60_2Fin
open IGBlueprint.Lib.N47_2Fin (Whole pathF)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)
open IGBlueprint.Lib.N29_5Fin (lt pk)
open IGBlueprint.Lib.N49_1Fin (RT)
open IGBlueprint.Lib.N59_2Fin (wc continuousAt_wc)
open IGBlueprint.Lib.N36_2Fin (usr)

local notation "I" => unitInterval

/-- **The realization of a host with a clock.** -/
structure Rzc (d : Host) (α : ℝ → ℝ) (Γ : ℝ → ℂ) : Prop where
  rcu : ∃ E E' D, Rcu d.k E E' D d.c d.u (wA d) (wP d) α Γ
  tail : ∀ t : ℝ≥0, Complex.exp (Γ (α (d.c.through d.z) + t)) = Mh d (Complex.exp (Complex.I * lc (RT d.K d.q d.g) t))

/-- The path on another sheet. -/
def dk (Γ : ℝ → ℂ) (n : ℤ) (s : ℝ) : ℂ := deck n (Γ s)

variable {d : Host} {α : ℝ → ℝ} {Γ : ℝ → ℂ} {n : ℤ} {F : SphereMap} {C : Chamber}

theorem tail_exp' (_hc : d.clean) (_S : Site d) (R : Rzc d α Γ) (_Rr : Rgd d.q (RT d.K d.q d.g)) (t : ℝ≥0) :
    Complex.exp (dk Γ n (α (d.c.through d.z) + t)) = Mh d (Complex.exp (Complex.I * lc (RT d.K d.q d.g) t)) := by
  rw [← R.tail t]
  exact Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by unfold dk deck fullTurn; push_cast; ring⟩

/-- **The end of the common disk on the strip path.** -/
theorem end_det' (hc : d.clean) (S : Site d) (R₀ : resolved d) (hF : Fra d F C) (Rr : Rgd d.q (RT d.K d.q d.g)) (R : Rzc d α Γ) {Q₀ : ℝ → ℝ}
    {θ₀ : I → ℝ} {s : I} (_B : Blo d Q₀ θ₀) (Cg : Cfg d Q₀ θ₀ s) {T₀ : ℝ≥0} (W : Swi d Q₀ T₀) {φV : ℝ → ℝ} (m1 : StrictMonoOn φV (Icc 0 1))
    (m2 : ContinuousOn φV (Icc 0 1)) (hb : (chdL d d.V).trace ⊆ closure half)
    (m3 : ∀ v ∈ Icc (0:ℝ) 1, Complex.exp (dk Γ n (φV v)) = Complex.exp (N48_4Fin.lp (chdL d) d.V v))
    (m4 : ∀ r (hr : r ∈ Icc (0:ℝ) 1), φV (Q₀ r) = α (θ₀ ⟨r, hr⟩)) {χ : ℝ → ℝ} (X : Clocked (liftF (RT d.K d.q d.g)) χ) :
    α (d.c.through d.z) < φV 1 ∧ liftF (RT d.K d.q d.g) (frc (φV 1 - α (d.c.through d.z))) = C.leave ∧
      C.last (pth d) = χ (frc (φV 1 - α (d.c.through d.z))) := by
  obtain ⟨f, ψ, f1, f2, f3, f4, f5, f6, P1, P2⟩ := fut_run W.good W.pos
  obtain ⟨φ, Y, eY⟩ := W.clk
  obtain ⟨⟨hE, e1, e2⟩, hi⟩ := hF.strip
  have m0 : pt 0 ∈ closure half := StrongMarkov.pt_mem_closure_half' le_rfl
  have cF : ContinuousOn F (closure half) := hE.2
  have h1I : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have h0I : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  set s₀ := α (d.c.through d.z) with hs₀
  set q₀ := Q₀ ((pairedFill d.K d.v).firstTime {pt d.qV}) with hq₀
  have X0 : Mon φ 0 1 0 1 := ⟨Y.mono, Y.maps, fun y hy => Y.surj hy⟩
  have hu0 : usr T₀ ∈ Icc (0:ℝ) 1 := by have := P1.maps 0 h0I; have h := P1.left zero_le_one; rw [← h]; exact ⟨by rw [h]; unfold usr; positivity, this.2⟩
  have X1 : Mon φ (usr T₀) 1 q₀ 1 := by
    have := Mon.of_cont (X0.mono.mono (Icc_subset_Icc_left hu0.1)) (X0.cont.mono (Icc_subset_Icc_left hu0.1)) hu0.2
    rwa [eY, X0.right zero_le_one] at this
  have M1 := P1.comp X1
  have hq0 : q₀ ∈ Icc (0:ℝ) 1 := by rw [← eY]; exact X0.maps _ hu0
  have e0 : φV q₀ = s₀ := by
    rw [hq₀, ← Cg.eq, m4 s s.2]
    exact congrArg α Cg.th
  have V1 : Mon φV q₀ 1 s₀ (φV 1) := by
    have := Mon.of_cont (m1.monotoneOn.mono (Icc_subset_Icc_left hq0.1)) (m2.mono (Icc_subset_Icc_left hq0.1)) hq0.2
    rwa [e0] at this
  have hle : s₀ ≤ φV 1 := (V1.maps 1 ⟨hq0.2, le_rfl⟩).1
  have L := (M1.comp V1).comp (frc_mon hle)
  have hv1 : frc (φV 1 - s₀) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have cG : ContinuousOn (fun u => F (f u)) I := cF.comp f1 f6
  have el : C.leave = F (f 1) := by rw [f4]; exact e2.symm
  have key : ∀ u ∈ I, coverDisk d.q (F (f u)) = pathF (RT d.K d.q d.g) (((fun y => frc (y - s₀)) ∘ φV ∘ φ ∘ ψ) u) := fun u hu => by
    have hp := M1.maps u hu
    set p := φ (ψ u) with hpd
    have hpI : p ∈ Icc (0:ℝ) 1 := ⟨hq0.1.trans hp.1, hp.2⟩
    have hψ : ψ u ∈ Icc (0:ℝ) 1 := ⟨hu0.1.trans (P1.maps u hu).1, (P1.maps u hu).2⟩
    have ht : 0 ≤ φV p - s₀ := sub_nonneg.2 (V1.maps p hp).1
    -- the point in the plane
    have h1 : d.inC (coverIn d.q (F (f u))) = d.inV (toV d (f u)) := hF.eq (f6 u hu)
    rw [W.chart (f6 u hu), ← P2 u hu, ← Y.run (ψ u) hψ] at h1
    have h2 : d.inV ((chdL d d.V).run p) = pt (Complex.exp (N48_4Fin.lp (chdL d) d.V p) + d.u) :=
      chart_cl S.walls.1.1 S.cpt d.u (N48_4Fin.exch_closure (hb ⟨p, hpI, rfl⟩))
    have h3 := tail_exp' (n := n) hc S R Rr ⟨_, ht⟩
    have e3 : s₀ + ((⟨φV p - s₀, ht⟩ : ℝ≥0) : ℝ) = φV p := by show s₀ + (φV p - s₀) = _; ring
    have h3 := (congrArg (fun y => Complex.exp (dk Γ n y)) e3).symm.trans h3
    set w := Complex.exp (Complex.I * lc (RT d.K d.q d.g) ⟨φV p - s₀, ht⟩) with hw
    have h4 : w ∈ closedBall (0:ℂ) 1 := by
      rw [mem_closedBall_zero_iff, hw, Complex.norm_exp]
      exact Real.exp_le_one_iff.2 (by have := lc_im Rr.gen ⟨φV p - s₀, ht⟩; simpa using this)
    have h5 : d.inC (coverIn d.q (F (f u))) = d.inC (diskToHalf d.q (pt (trn d * w))) := by
      rw [Mh_eq hc S h4, ← h3]
      show _ = pt (Complex.exp (dk Γ n (φV p)) + d.u)
      rw [m3 p hpI, ← h2]; exact h1
    have h6 := N36_2Fin.inj_toHalf S.q_mem (hc.2.2.2.1 (lift_cl hc S R₀ hF (f6 u hu)) (toHalf_cl S.q_mem h4) h5)
    refine h6.trans ?_
    have h7 : trn d * w = (RT d.K d.q d.g).tip ⟨φV p - s₀, ht⟩ := lc_exp Rr.gen d.q Rr.start _
    rw [h7]
    show _ = pathF _ ((φV p - s₀) / (1 + (φV p - s₀)))
    have h8 : 0 < 1 + (φV p - s₀) := by linarith
    unfold pathF
    rw [ite_eq_left ((div_lt_one h8).2 (by linarith))]
    congr 2
    refine NNReal.eq ?_
    have e4 : (φV p - s₀) / (1 + (φV p - s₀)) / (1 - (φV p - s₀) / (1 + (φV p - s₀))) = φV p - s₀ := by field_simp; ring
    rw [e4, Real.coe_toNNReal _ ht]; rfl
  obtain ⟨a1, a2⟩ := lift_end Rr cG (fun u hu => lift_ne hc S R₀ hF (f6 u hu)) (by show F (f 0) = pole; rw [f3, e1, hF.enter])
    (fun u hu h e => f5 u hu h (hi (f6 u hu) N1_1.pole_mem_closure_half (by show F (f u) = F pole; rw [← f4]; exact e))) L hv1 key X
  have ep : pth d = liftC (RT d.K d.q d.g) := trace_eq Rr.whole Rr.gen _ Rr.start
  refine ⟨hle.lt_of_ne fun h => ?_, a1.trans el.symm, ?_⟩
  · rw [← h, sub_self, show frc 0 = 0 from zero_div _, liftF_zero Rr.gen, f4] at a1
    exact OnePoint.coe_ne_infty _ (hi N1_1.pole_mem_closure_half m0 (a1.symm.trans (e1.trans hF.enter).symm)).symm
  · show (pth d).firstTime {C.leave} = _
    rw [ep, el]; exact a2

section Ovd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lt pk Icc_cases)
open IGBlueprint.Lib.N49_1Fin (RT)
open IGBlueprint.Lib.N36_2Fin (rm)
open IGBlueprint.Lib.N48_4Fin (stp stp_mid stp_one)


variable {T : Set Lens} {θ : Lens → I → ℝ} {Q : Lens → ℝ → ℝ} {φ : Lens → ℝ → ℝ} {l : Lens}

/-- After the level of `z` the strip path is over the closed upper disk. -/
theorem path_over' (hc : d.clean) (S : Site d) (R : Rzc d α Γ) (Rr : Rgd d.q (RT d.K d.q d.g)) {y : ℝ} (hy : α (d.c.through d.z) ≤ y) :
    Complex.exp (dk Γ n y) ∈ Mh d '' closedBall 0 1 := by
  have h := tail_exp' (n := n) hc S R Rr ⟨_, sub_nonneg.2 hy⟩
  have e3 : α (d.c.through d.z) + ((⟨y - α (d.c.through d.z), sub_nonneg.2 hy⟩ : ℝ≥0) : ℝ) = y := by
    show α (d.c.through d.z) + (y - α (d.c.through d.z)) = _; ring
  have h := (congrArg (fun y => Complex.exp (dk Γ n y)) e3).symm.trans h
  refine ⟨_, ?_, h.symm⟩
  rw [mem_closedBall_zero_iff, Complex.norm_exp]
  exact Real.exp_le_one_iff.2 (by have := N57_2Fin.lc_im Rr.gen ⟨_, sub_nonneg.2 hy⟩; simpa using this)

/-- **A late lens is over the upper disk.** -/
theorem late_in' (hc : d.clean) (S : Site d) (R : Rzc d α Γ) (Rr : Rgd d.q (RT d.K d.q d.g)) (L : Lns d T θ Q) {Q₀ : ℝ → ℝ} {θ₀ : I → ℝ} {s : I}
    (Cg : Cfg d Q₀ θ₀ s) (H : N48_4Fin.Run (wA d) (wP d) T (chdL d) φ (dk Γ n)) (h0 : ∀ l ∈ T, φ l 0 = α (θ l 0))
    (hl : l ∈ T) (hs : α (d.c.through d.z) < φ l 0) {w : ℂ} (hw : w ∈ points l.dom) : Complex.exp w ∈ Mh d '' ball 0 1 := by
  obtain ⟨E, E', D, U⟩ := R.rcu
  have Bk := L.lnu.blk l hl
  have hv := (L.lnu.inc l hl).1
  have hcl := (L.lnu.cpt l hl)
  have eT := trc_through d.c d.u
  -- the past of `z` is before the lens
  have ht : d.c.through d.z ≤ θ l 0 := by
    by_contra hn
    push Not at hn
    have h1 := U.lvl.mono (mem_Iio.2 (Bk.lt 0)) (mem_Iio.2 (by rw [eT]; exact hc.1)) hn.le
    rw [← h0 l hl] at h1
    exact absurd hs (not_lt.2 h1)
  have hoff : ∀ v ∈ points l.dom, Complex.exp v + d.u ∈ (d.c.η '' Iic (d.c.through d.z))ᶜ := fun v hv ⟨t, ht', e⟩ =>
    Bk.past_off ⟨v, hv, rfl⟩ ⟨t, (mem_Iic.1 ht').trans ht, by show d.c.η t - d.u = _; rw [e, add_sub_cancel_right]⟩
  -- a point of the path in the lens
  obtain ⟨v, hv1, hv2⟩ := (L.lnu.chd l hl).hit
  have hvI := Ioo_subset_Icc_self hv1
  have e1 := H.path l hl v hvI
  have hm := exch_half hv2
  obtain ⟨p, hp, ep⟩ : l.chart (exchange ((chdL d l).run v)) ∈ l.room := hv.2.1 hm
  have hp1 : dk Γ n (φ l v) = p := by
    rw [e1]; unfold N48_4Fin.lp; rw [← ep, N29_5Fin.packed_eq, N29_5Fin.unpack_pk]
  have hlt : φ l 0 < φ l v := H.mono l hl ⟨le_rfl, zero_le_one⟩ hvI hv1.1
  obtain ⟨m, hm1, hm2⟩ := path_over' (n := n) hc S R Rr (hs.le.trans hlt.le)
  rw [hp1] at hm2
  obtain ⟨m', hm', hm3⟩ : ∃ m' ∈ ball (0:ℂ) 1, Mh d m' ∈ Complex.exp '' points l.dom := by
    have hO : IsOpen (Complex.exp '' points l.dom) := Bk.opn
    have h1 : m ∈ closure (ball (0:ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact hm1
    have h2 := (Mh_cont hc S m hm1).mono ball_subset_closedBall
    have := mem_closure_iff_nhdsWithin_neBot.1 h1
    have h5 : ∀ᶠ m' in 𝓝[ball (0:ℂ) 1] m, Mh d m' ∈ Complex.exp '' points l.dom := h2.eventually (hO.mem_nhds (by rw [hm2]; exact ⟨p, hp, rfl⟩))
    obtain ⟨m', h3, h4⟩ := (h5.and self_mem_nhdsWithin).exists
    exact ⟨m', h4, h3⟩
  obtain ⟨w₁, hw₁, ew⟩ := hm3
  have h1 : Complex.exp w₁ + d.u ∈ rm d.c d.u (d.c.through d.z) := by
    rw [← Cg.win]
    have : Mh d m' ∈ {w | w + d.u ∈ points (d.C.window d.z)} := Mh_img hc S ▸ mem_image_of_mem _ hm'
    rw [ew]; exact this
  have hpre : IsPreconnected ((fun v => Complex.exp v + d.u) '' points l.dom) := by
    obtain ⟨z, -, e⟩ := (L.lnu.inc l hl).2.1
    rw [e]
    exact isPreconnected_connectedComponentIn.image _ (Complex.continuous_exp.add continuous_const).continuousOn
  have h2 : Complex.exp w + d.u ∈ rm d.c d.u (d.c.through d.z) := by
    have h3 := hpre.subset_connectedComponentIn ⟨w₁, hw₁, rfl⟩ (F := (d.c.η '' Iic (d.c.through d.z))ᶜ) (by rintro _ ⟨v, hv, rfl⟩; exact hoff v hv)
    show _ ∈ connectedComponentIn _ _
    rw [connectedComponentIn_eq h1]
    exact h3 ⟨w, hw, rfl⟩
  rw [Mh_img hc S]
  show Complex.exp w + d.u ∈ points (d.C.window d.z)
  rw [Cg.win]; exact h2

variable {Z : Side → Set ℝ} {u w : Side → Lens → ℝ} {P : Side → ℝ → ℝ}

/-- **The late band is over the closed upper disk.** -/
theorem late_over' (hc : d.clean) (S : Site d) (R : Rzc d α Γ) (Rr : Rgd d.q (RT d.K d.q d.g)) (H : Wls (wA d) (wP d) T (chdL d) φ (dk Γ n) Z u w P)
    (hV : d.V ∈ T) (hs : α (d.c.through d.z) < φ d.V 1) (hin : ∀ l ∈ lateT T φ d.V, ∀ w ∈ points l.dom, Complex.exp w ∈ Mh d '' ball 0 1) :
    OverD (Mh d) (H.lateK d.V) := by
  rintro p (hp | hp)
  · obtain ⟨s, y, hy, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨r, hr, e⟩ := H.cov_late hV hy
    rcases hr.2.lt_or_eq with h1 | rfl
    · right
      have h2 : r ∈ Ioo (0:ℝ) 1 := ⟨(N48_4Fin.sig_mem _).1.trans_le hr.1, h1⟩
      refine ⟨dk Γ n (lt r), ?_, path_over' hc S R Rr (hs.le.trans (Real.sigmoid_le_iff.1 ?_))⟩
      · show pt _ = _; rw [← e, stp_mid _ h2]
      · rw [N48_4Fin.sig_lt h2]; exact hr.1
    · left; show pt _ = _; rw [← e, stp_one]
  · obtain ⟨l, hl, v, hv, rfl⟩ := mem_iUnion₂.1 hp
    exact .inr ⟨v, N29_5Fin.packed_eq v, image_mono ball_subset_closedBall (hin l hl v hv)⟩

end Ovd

end IGBlueprint.Lib.N50_2Fin.LastZ
