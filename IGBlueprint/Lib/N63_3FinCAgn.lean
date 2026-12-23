import IGBlueprint.Lib.N63_3FinKon

/-!
# Node 63.3: a contact of the last copy against the wall

`cmr_stage`: a stage which comes to the line, as an arc for `mrg_gen`. `onw_of`: a ray which goes on with the wall runs along the line.
**`Hos.agn_last`**: when the last copy comes to the line against its direction, the plane ray which arrives with it runs along the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit width_pos)
open IGBlueprint.Lib.N62_8Fin (Sample StageGood stand stand_pt stand_cont stand_inj stand_up stand_zero stand_secants stand_local)
open IGBlueprint.Lib.N63_1Fin (Pw Pw_facts)
open IGBlueprint.Lib.N28_2Fin (Co)

variable {k t x₀ : ℝ} {S : Set Sample} {w : Word} {X : Stage} {g : HField} {e : Side}

/-- **A stage which comes to the line on the side `e`** has the turn `-e.sign π`. -/
theorem cmr_stage (hG : StageGood k S w X g) (ht : t ∈ Ioo (0 : ℝ) 1) (hx : X.path.run t = realPt x₀) (he : x₀ ∈ e.ray) :
    Cmr k g (boundaryPassage k 0 X.path) 0 t x₀ (e.select π (-π)) := by
  have hs : Icc 0 t ⊆ Ico (0 : ℝ) 1 := fun r hr => ⟨hr.1, hr.2.trans_lt ht.2⟩
  have hat : stand X t = x₀ := by rw [stand, hx]; rfl
  have hup : ∀ {r : ℝ}, r ∈ Ico (0 : ℝ) 1 → X.path.run r ∈ half → stand X r ∈ H := fun {r} hr h => by
    rw [stand_pt hG hr] at h
    obtain ⟨z, hz, e⟩ := h
    exact OnePoint.coe_injective e ▸ hz
  refine ⟨ht.1, (stand_cont hG).mono hs, (stand_inj hG).mono hs, fun r hr => stand_up hG (hs hr), hat, fun a b h1 h2 h3 => ?_,
    fun r hr => stand_local hG ⟨hr.1, hr.2.trans ht.2⟩, ?_, fun r hr h => hG.banked r ⟨hr.1, hr.2.trans ht.2⟩ ?_, by simp [boundaryPassage], fun r hr => ?_⟩
  · obtain ⟨r, hr, h⟩ := hG.leaves a b h1 h2 (h3.trans_lt ht.2)
    exact ⟨r, hr, hup ⟨h1.trans hr.1.le, (hr.2.trans_le h3).trans ht.2⟩ h⟩
  · have hs' : Ico 0 t ⊆ Ico (0 : ℝ) 1 := Ico_subset_Icc_self.trans hs
    exact ⟨(stand_secants hG).1.1.mono fun p hp => ⟨hs' hp.1, hs' hp.2.1, hp.2.2⟩, fun p hp => (stand_secants hG).1.2 p ⟨hs' hp.1, hs' hp.2.1, hp.2.2⟩⟩
  · have hr' : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans ht.2⟩
    rw [stand_pt hG hr']; exact ⟨_, h, rfl⟩
  · have h1 := N62_8Fin.arrive (stand_secants hG).1 (fun r hr => by have := (stand_secants hG).2 r hr; exact this) (stand_zero hG)
      (fun r hr => stand_up hG hr) ht hat he hr
    have h2 : ContinuousWithinAt (fun q : ℝ => (boundaryPassage k 0 X.path).arg r q) (Iio t ∩ Ioi r) t := by
      have h3 := (stand_secants hG).1.1 (r, t) ⟨hs ⟨hr.1, hr.2.le⟩, ⟨ht.1.le, ht.2⟩, hr.2⟩
      refine h3.comp (f := fun q : ℝ => (r, q)) (by fun_prop) fun q hq => ⟨hs ⟨hr.1, hr.2.le⟩, ⟨hr.1.trans (le_of_lt hq.2), (show q < t from hq.1).trans ht.2⟩, hq.2⟩
    have h4 : 𝓝[Iio t ∩ Ioi r] t = 𝓝[<] t := by rw [inter_comm]; exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr.2))
    rw [ContinuousWithinAt, h4] at h2
    rwa [show (boundaryPassage k 0 X.path).arg r t = _ from h1] at h2

variable {d : Host} {a b : Passage} {F : SphereMap} {y₀ δ v : ℝ} {ρ : ℝ → ℝ}

/-- **A ray which goes on with the wall runs along the line.** -/
theorem onw_of (hN : Nwl F y₀ e a ρ δ) (hr : ∀ᶠ y in 𝓝 y₀, ∃ p : ℝ, F (realPt y) = d.outC (realPt p)) (hc : Co b.pos a.pos v (ρ y₀)) : Onw d b v := by
  obtain ⟨v', hv', σ, h0, hf⟩ := hc
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 hr
  have hδ := hN.pos
  set η := min (δ / 2) (ε / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have e1 : η ≤ δ / 2 := min_le_left _ _
  have e2 : η ≤ ε / 2 := min_le_right _ _
  have hs : Icc (y₀ - η) (y₀ + η) ⊆ Ioo (y₀ - δ) (y₀ + δ) := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have m0 : y₀ ∈ Icc (y₀ - η) (y₀ + η) := ⟨by linarith, by linarith⟩
  have m1 : y₀ - η ∈ Icc (y₀ - η) (y₀ + η) := ⟨le_rfl, by linarith⟩
  have m2 : y₀ + η ∈ Icc (y₀ - η) (y₀ + η) := ⟨by linarith, le_rfl⟩
  have g1 := hN.mono (hs m1) (hs m0) (by linarith)
  have g2 := hN.mono (hs m0) (hs m2) (by linarith)
  have hiv := intermediate_value_uIcc (a := y₀ - η) (b := y₀ + η) (f := ρ) (by rw [uIcc_of_le (by linarith)]; exact hN.cont.mono hs)
  rw [uIcc_of_le (show y₀ - η ≤ y₀ + η by linarith)] at hiv
  have hI : uIcc (ρ (y₀ - η)) (ρ (y₀ + η)) ∈ 𝓝 (ρ y₀) := by
    cases e <;> simp only [Side.sign] at g1 g2
    · rw [uIcc_of_ge (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith)
    · rw [uIcc_of_le (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith)
  have hcw : ContinuousWithinAt σ (Icc v v') v := hf.cont v ⟨le_rfl, le_of_lt hv'⟩
  rw [← h0] at hI
  obtain ⟨ζ, hζ, h2⟩ := Metric.mem_nhdsWithin_iff.1 (hcw hI)
  refine ⟨min v' (v + ζ / 2), lt_min hv' (by linarith), fun r hr => ?_⟩
  have hr' : r ∈ Icc v v' := ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
  have h3 := h2 ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2.trans (min_le_right _ _)], hr'⟩
  obtain ⟨y, hy, h4⟩ := hiv h3
  obtain ⟨p, hp⟩ := h1 y (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  refine ⟨p, ?_⟩
  rw [← hp, hN.wall y (hs hy), h4]
  exact congrArg pt (hf.pos r hr').symm

/-- The offset of a ray of the host. -/
theorem Pw_off (d : Host) (l : ℕ) (s : Side) : (Pw d l s).offset = -(s.opp.θ * chi (dual d.K)) := by
  show -(s.opp.θ) * chi (dual d.K) - ((0 : ℤ) : ℝ) * _ = _
  push_cast; ring

namespace Hos

variable {u : ℂ} {s : Side} (h : Hos S d u s)
include h

/-- Near a genuine point the line of a copy is the line. -/
theorem gen_real {j : ℕ} {x : ℝ} {t : Side} (hx : Oki (arr d u s) j x) (ht : t.sign*(arr d u s).port t < t.sign*vv (arr d u s) j x) :
    ∀ᶠ y in 𝓝 x, ∃ p : ℝ, (d.outC ∘ nmap (arr d u s) j) (realPt y) = d.outC (realPt p) := by
  filter_upwards [oki_near hx, (vv_cont hx).tendsto.eventually (out_open _ t ht)] with y h1 h2
  exact ⟨_, congrArg d.outC (by rw [nmap_vv h1.1, h.slit.f_real, (h.slit.out_real (out_not t h2)).2]; rfl)⟩

/-- **A contact of the last copy against the wall.** -/
theorem agn_last {r x p : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hx : (nrun (arr d u s) (arr d u s).turns).run r = realPt x)
    (hp : nmap (arr d u s) (arr d u s).turns (realPt x) = realPt p) (hxp : 0 < x * p) {l : ℕ} {v : ℝ}
    (hA : Inc (d.outC ∘ zr (arr d u s)) (Ps (Pw d l s)) ((arr d u s).turns + 1 + r) v) : Onw d (Pw d l s) v := by
  have S0 := h.slit
  obtain ⟨X, hX⟩ := h.lan.str _ le_rfl
  have hok : Oki (arr d u s) (arr d u s).turns x := fun h => absurd h (lt_irrefl _)
  have hK := h.ctx.hK
  have hl0 := lam_pos hK
  have hP0 := per_pos hK
  have hPe := per_eq hK
  have hvv : vv (arr d u s) (arr d u s).turns x = (arr d u s).port (arr d u s).chosen + x := by unfold vv; rw [ite_eq_right (lt_irrefl _)]
  have hx0 : x ≠ 0 := fun h => by rw [h, zero_mul] at hxp; exact lt_irrefl _ hxp
  have h1 := hp
  rw [nmap_vv hok] at h1
  -- the point is not the landing point
  have hpx : p ≠ (arr d u s).x := fun he => by
    have h2 := (S0.corner _).1 (h1.trans (congrArg realPt he))
    rw [hvv] at h2
    have h3 : ∃ e : Side, x = e.sign * (arr d u s).width := by
      have e1 : (arr d u s).width = (arr d u s).port .right - (arr d u s).port .left := rfl
      generalize (arr d u s).chosen = c at h2
      rw [e1]
      cases c <;> rcases h2 with h2 | h2
      · exact absurd (by linarith) hx0
      · exact ⟨.right, by simp only [Side.sign]; linarith⟩
      · exact ⟨.left, by simp only [Side.sign]; linarith⟩
      · exact absurd (by linarith) hx0
    obtain ⟨e, h3⟩ := h3
    exact h.skp.far _ le_rfl e ⟨r, ⟨hr.1.le, hr.2.le⟩, by rw [hx, h3]⟩
  obtain ⟨y, hy, -, -, hout⟩ := real_of S0 (N7_3Fin.realPt_mem x) hp hpx
  rw [← N7_3Fin.realPt_inj hy] at hout
  obtain ⟨t, ht⟩ := out_side hout
  have hp0 : p ≠ 0 := fun h => by rw [h, mul_zero] at hxp; exact lt_irrefl _ hxp
  obtain ⟨e, he⟩ : ∃ e : Side, 0 < e.sign * p := by
    rcases lt_or_gt_of_ne hp0 with h1 | h1
    · exact ⟨.left, by simp only [Side.sign]; linarith⟩
    · exact ⟨.right, by simp only [Side.sign]; linarith⟩
  have hxe : 0 < e.sign * x := by
    have h2 : (e.sign * x) * (e.sign * p) = x * p := by linear_combination (x * p) * sgn_mul e
    by_contra hn
    linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) he.le]
  -- the weight
  have hval := gen_val hK s d.g S0 t e ht h1 he
  have hw := wgt (a := arr d u s) h.flow (N47_2Fin.outerSteps_valid d.K .bare) S0 e hok hxe hval
  have hlft : lft (arr d u s) (arr d u s).turns x = 0 := by unfold lft; simp
  rw [hlft] at hw
  have hav := str_miss hX e hr hx hw
  have hes : e = s := by
    by_contra hne
    have h2 : e.sign * s.sign = -1 := by cases e <;> cases s <;> simp [Side.sign] at hne ⊢
    have h3 := sgn_mul e
    refine absurd hav (not_lt.2 (le_of_eq ?_))
    show avoid (dual d.K) = _ / lam (dual d.K) - 1
    unfold avoid
    rw [eq_sub_iff_add_eq, eq_div_iff hl0.ne']
    linear_combination (1/2 : ℝ) * hPe - (lam (dual d.K) - 3 * period (dual d.K) / 4) * h3 + (period (dual d.K) / 4) * h2
  subst hes
  -- the height
  obtain ⟨ε, hε, hW⟩ := Metric.eventually_nhds_iff_ball.1 hw
  have hW' := hX.good.reads e (ball x ε) _ ⟨isOpen_ball, (convex_ball x ε).isConnected ⟨x, mem_ball_self hε⟩, fun y hy => (hW y hy).1, fun y hy => (hW y hy).2⟩
  -- the receiver
  obtain ⟨ρ, δ, hN⟩ := h.gen_nwl hok ht h1 he
  obtain ⟨E, hE, -⟩ := h.rys
  obtain ⟨nE, n, hn⟩ := hE d.i e
  obtain ⟨p1, p2, -⟩ := Pw_facts nE hn
  obtain ⟨nE', n', hn'⟩ := hE l e
  obtain ⟨-, p2', -⟩ := Pw_facts nE' hn'
  obtain ⟨D, e1, e2, hR, hWl, hrim⟩ := rcv (h.rdg _) (h.cont _) (h.inj _) (h.fin _) p2 (fun t => by rw [p1]; exact (nE.ridge _).arc t) hN (ball_mem_nhds x hε) hW'
  have hG := (cmr_stage hX.good.toStageGood hr (by rw [hX.path]; exact hx) (show x ∈ e.ray from hxe)).cut (t₁ := r / 2) ⟨by linarith [hr.1], by linarith [hr.1]⟩
  obtain ⟨t₁, ht₁, σ, hσ, hC⟩ := cry_of (Y := Pw d l e) (b := (arr d u e).turns + 1) (c := zr (arr d u e)) (w := v) e2 hrim hG (fun q hq => by
      have hq1 : q ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq.1, hr.1], hq.2.trans_lt hr.2⟩
      rw [add_comm, zr_last _ hq1]
      have h3 : X.path.run q = pt (stand X q) := stand_pt hX.good.toStageGood ⟨hq1.1.le, hq1.2⟩
      rw [hX.path] at h3
      rw [h3]; rfl) p2' (by rw [add_comm]; exact hA)
  have hM := mrg_gen h.flow (h.pair d.i l e e) (Pw_off d l e) hR hWl (hG.cut ht₁) hC (by
    rw [e1]
    have h0 : ∀ L c P : ℝ, L ≠ 0 → e.sign * L * (1 + ((e.sign * (e.sign * (L - 3 * P / 4) - e.sign * (P / 4)) + c * 0 * P) / L - 1)) = e.sign * (L - P) := fun L c P hL => by
      have h2 : ∀ A : ℝ, e.sign * L * (1 + (A / L - 1)) = e.sign * A := fun A => by rw [add_sub_cancel, mul_assoc, mul_div_cancel₀ _ hL]
      rw [h2]
      linear_combination e.sign * (L - P) * sgn_mul e
    have hPχ : period (dual d.K) = 2 * π * chi (dual d.K) := rfl
    have h2 : e.sign * lam (arr d u e).k * (1 + ((e.sign * (e.sign * (lam (dual d.K) - 3 * period (dual d.K) / 4) - e.sign * (period (dual d.K) / 4)) +
        e.sign * (arr d u e).chosen.sign * 0 * period (arr d u e).k) / lam (arr d u e).k - 1)) = e.sign * (lam (dual d.K) - period (dual d.K)) := h0 _ _ _ hl0.ne'
    rw [h2, hPχ]
    cases e <;> simp only [Side.sign, Side.opp, Side.select, reduceCtorEq, ite_true, ite_false] <;> ring)
  rw [hσ] at hM
  exact onw_of hN (h.gen_real hok ht) hM

end Hos

end IGBlueprint.Lib.N63_3Fin
