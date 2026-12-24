import IGBlueprint.Lib.N72_7FinCwaWal
import IGBlueprint.Lib.N72_8FinHelCur
import IGBlueprint.Lib.N65_3FinRul

/-!
# Node 72.8, B3: the copy of the lap (not random)

At the critical weight, before the start of the lap, the left bank runs from the copy of the foot on over the old right side. `clk_line`: the clock of a piece of a curve which is the
image of a segment. `copy_clock`: the clock from the left bank to the old right side; it is increasing, so both run in the same direction. `before_copy`: shortly before the copy of
the foot the left bank is over the collision disk. `turn_up`: the copy lies one sheet HIGHER than the lap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Cpr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Good real_cl)
open IGBlueprint.Lib.N72_3Fin.Lap (cu dn em)
open IGBlueprint.Lib.N72_5Fin (WalkTests)
open IGBlueprint.Lib.N72_7Fin (Cur)

/-- **The clock of a piece of a simple curve which is the image of a segment.** -/
theorem clk_line {A : Curve} (hA : A.Simple) {f : SphereMap} (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) {a b α β : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hne : α ≠ β) (e : A.part a b = (linePiece α β).map f) : ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ StrictMonoOn φ (Icc 0 1) ∧ φ 0 = a ∧ φ 1 = b ∧
      ∀ s ∈ Icc (0 : ℝ) 1, A.run (φ s) = f (realPt (α + s * (β - α))) := by
  have hd : 0 < b - a := sub_pos.2 hab
  have hd' : β - α ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have c0 : ContinuousOn (fun u : ℝ => realPt (α + u * (β - α))) (Icc 0 1) :=
    (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn
  have c1 : ContinuousOn (fun u : ℝ => f (realPt (α + u * (β - α)))) (Icc 0 1) := hf.comp c0 fun u _ => real_cl _
  have hm : ∀ u ∈ Icc (0 : ℝ) 1, a + (b - a) * u ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  obtain ⟨κ, k⟩ := N62_7Fin.exists_clocked (F := fun s => A.run (a + (b - a) * s)) ((N17_2Window.continuous_run A).comp (by fun_prop)).continuousOn
  obtain ⟨μ, m⟩ := N62_7Fin.exists_clocked c1
  have ks : StrictMonoOn κ (Icc 0 1) := k.strict fun u v hu huv hv => ⟨v, ⟨huv.le, le_rfl⟩, fun h => huv.ne' (by
    have h1 := hA (hm v ⟨hu.trans huv.le, hv⟩) (hm u ⟨hu, huv.le.trans hv⟩) h
    exact mul_left_cancel₀ hd.ne' (add_left_cancel h1))⟩
  have ms : StrictMonoOn μ (Icc 0 1) := m.strict fun u v hu huv hv => ⟨v, ⟨huv.le, le_rfl⟩, fun h => huv.ne' (by
    have h1 := N72_3Fin.real_inj (hi (real_cl _) (real_cl _) h)
    exact mul_right_cancel₀ hd' (add_left_cancel h1))⟩
  obtain ⟨ι, i1, i2, i3, i4, i5⟩ := N65_3Fin.inv_clock zero_le_one k.cont ks
  rw [k.zero, k.one] at i1 i2 i5
  rw [k.zero] at i3
  rw [k.one] at i4
  have e' : A.part a b = Curve.ofFun fun u => f (realPt (α + u * (β - α))) := e.trans (N62_7Fin.map_ofFun c0 c1)
  refine ⟨fun s => a + (b - a) * ι (μ s), continuousOn_const.add (continuousOn_const.mul (i1.comp m.cont m.maps)), fun u hu v hv h => ?_, ?_, ?_, fun s hs => ?_⟩
  · have := i2 (m.maps hu) (m.maps hv) (ms hu hv h)
    show a + (b - a) * _ < a + (b - a) * _
    nlinarith
  · show a + (b - a) * ι (μ 0) = a; rw [m.zero, i3]; ring
  · show a + (b - a) * ι (μ 1) = b; rw [m.one, i4]; ring
  · obtain ⟨h1, h2⟩ := i5 _ (m.maps hs)
    have h3 : (A.part a b).run (κ (ι (μ s))) = A.run (a + (b - a) * ι (μ s)) := k.run _ h1
    rw [h2, e'] at h3
    exact h3.symm.trans (m.run s hs)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} {c : ℝ}

/-- **The clock from the copy of the lap to the lap.** Here `v` is the time of the left bank at the copy of the foot. -/
theorem copy_clock (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (hc : p.c = crit p.K) (hcI : c ∈ Ioo (0 : ℝ) 1)
    (e : (banks p x .left).run c = d.lap.start) : ∃ v ∈ Ioo (0 : ℝ) c, (banks p x .left).run v = d.embed (realPt (1 + d.foot)) ∧
      (∀ y ∈ Icc 0 (1 + d.foot), ∃ r ∈ Icc v c, (banks p x .left).run r = d.embed (realPt y)) ∧
      ∃ κ : ℝ → ℝ, ContinuousOn κ (Icc v c) ∧ StrictMonoOn κ (Icc v c) ∧ MapsTo κ (Ico v c) (Ioo 0 1) ∧
        (∀ r ∈ Icc 0 (κ v), ∃ y ∈ Icc (-1 : ℝ) 0, (d.old .right).run r = d.embed (realPt y)) ∧
        ∀ r ∈ Icc v c, ∃ y ∈ Icc 0 (1 + d.foot), (banks p x .left).run r = d.embed (realPt y) ∧ (d.old .right).run (κ r) = d.embed (realPt (y - 1)) := by
  obtain ⟨hb, -⟩ := bank_half hs .left
  obtain ⟨c', hc', e1, h0⟩ := wall_part hg hp hs hd .left
  obtain rfl : c' = c := hb (Ioo_subset_Icc_self hc') (Ioo_subset_Icc_self hcI) (e1.trans e.symm)
  have hr : p.r = p.a₀ := by rw [← N72_3Fin.crit_iff hp]; exact hc
  obtain ⟨⟨f1, f2⟩, -, a2, -, -, -, -, -, -, -, -, -, a5, -⟩ := hd.rcd.2.1
  obtain ⟨b, hbI', b1, -⟩ := a5 hr
  have hE := N72_7Fin.emb_cont hd.rcd
  have hEi := (N72_7Fin.emb_em hg hd.rcd).1
  have hW : (d.walls .left).trace ⊆ closure half := (hd.root.walls .left).2.2.1.trans hd.root.sub
  have hF : ContinuousOn (fun u => d.embed ((d.walls .left).run u)) (Icc 0 1) :=
    hE.comp (N17_2Window.continuous_run _).continuousOn fun u hu => hW ⟨u, hu, rfl⟩
  obtain ⟨τ, hτ⟩ := N62_7Fin.exists_clocked hF
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hbI'.1.le, hbI'.2.le⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hrun : ∀ w ∈ Icc (0 : ℝ) 1, (banks p x .left).run (c' * τ w) = d.embed ((d.walls .left).run w) := fun w hw => by
    rw [← hτ.run w hw, ← N17_1Fin.part_run _ ⟨hcI.1.le, hcI.2.le⟩ (hτ.maps hw), h0]; rfl
  have e2 : (d.walls .left).run 1 = realPt 0 := a2
  have e3 : (d.walls .left).run b = realPt (1 + d.foot) := by
    rw [← N60_4Fin.part_start _ b 1, b1]
    exact (N59_1Fin.line_simple (by linarith : (1 + d.foot) ≠ 0)).2
  have hv := (hrun b hbI).trans (congrArg d.embed e3)
  have hτb := hτ.maps hbI
  have k1 : 0 < τ b := hτb.1.lt_of_ne fun h => by
    rw [← h, mul_zero] at hv
    exact N72_3Fin.Lap.dn_ne _ (((N72_7Fin.emb_em hg hd.rcd).2 _).symm.trans (hv.symm.trans (N72_7Fin.bank_ends hs .left).1))
  have k2 : τ b < 1 := hτb.2.lt_of_ne fun h => by
    have h3 := hrun 1 h1I
    rw [hτ.one] at h3
    have h2 : d.embed (realPt (1 + d.foot)) = d.embed (realPt 0) := by rw [← hv, h, h3, e2]
    have := N72_3Fin.real_inj (hEi (real_cl _) (real_cl _) h2)
    linarith
  have hvI : c' * τ b ∈ Ioo 0 c' := ⟨mul_pos hcI.1 k1, mul_lt_of_lt_one_right hcI.1 k2⟩
  have hsub : Icc b 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hbI.1 le_rfl
  have hZ : (banks p x .left).part (c' * τ b) c' = (linePiece (1 + d.foot) 0).map d.embed := by
    have q1 := N47_2Fin.part_of (d := (d.walls .left).map d.embed) hbI.2 (hτ.cont.mono hsub) (hτ.mono.mono hsub) fun u hu => hτ.run u (hsub hu)
    rw [← b1, N60_4Fin.part_map hbI.1 hbI.2 le_rfl (hE.mono hW), ← q1, ← h0, N50_2Fin.TailE.part_part _ ⟨hcI.1.le, hcI.2.le⟩ hτb (hτ.maps h1I), hτ.one, mul_one]
  obtain ⟨φ, p1, p2, p3, p4, p5⟩ := clk_line hb hE hEi hvI.1.le hvI.2 hcI.2.le (by linarith : (1 + d.foot) ≠ 0) hZ
  -- the lap
  have hrec := hd.rcd.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, l1, l2, l3, l4, -⟩ := hrec
  obtain ⟨θ, hθ, j1, -⟩ := N60_4Fin.join_split l4.symm
  rw [← l3, l1] at j1
  have ho : (d.old .right).Simple := hd.lap.2.1
  have hθ0 : 0 < θ := hθ.1.lt_of_ne fun h => l2 (by
    have h2 : ((d.old .right).part 0 θ).start = ((d.old .right).part 0 θ).finish := by rw [N60_4Fin.part_start, N60_4Fin.part_finish, h]
    rw [j1, ← l1] at h2; exact h2)
  obtain ⟨ψ, r1, r2, r3, r4, r5⟩ := clk_line ho hE hEi le_rfl hθ0 hθ.2 (by norm_num : (0 : ℝ) ≠ -1) j1
  obtain ⟨ι, i1, i2, i3, i4, i5⟩ := N65_3Fin.inv_clock zero_le_one p1 p2
  rw [p3, p4] at i1 i2 i5
  rw [p4] at i4
  have hl : ∀ s ∈ Icc (0 : ℝ) 1, -d.foot + s * (1 + d.foot) ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  refine ⟨c' * τ b, hvI, hv, fun y hy => ?_, fun r => ψ (-d.foot + ι r * (1 + d.foot)), ?_, fun r hr r' hr' h => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · have h1 : 1 - y / (1 + d.foot) ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 ((div_le_one (by linarith)).2 hy.2), by linarith [div_nonneg hy.1 (by linarith : 0 ≤ 1 + d.foot)]⟩
    refine ⟨φ (1 - y / (1 + d.foot)), ⟨?_, ?_⟩, ?_⟩
    · rw [← p3]; exact p2.monotoneOn h0I h1 h1.1
    · conv_rhs => rw [← p4]
      exact p2.monotoneOn h1 h1I h1.2
    · rw [p5 _ h1]
      congr 2; field_simp [show 1 + d.foot ≠ 0 by linarith]; ring
  · exact r1.comp (continuousOn_const.add (i1.mul continuousOn_const)) fun r hr => hl _ (i5 r hr).1
  · exact r2 (hl _ (i5 r hr).1) (hl _ (i5 r' hr').1) (by nlinarith [i2 hr hr' h])
  · have hr' : r ∈ Icc (c' * τ b) c' := ⟨hr.1, hr.2.le⟩
    have h1 : ι r < 1 := by rw [← i4]; exact i2 hr' ⟨hvI.2.le, le_rfl⟩ hr.2
    have h2 := (i5 r hr').1
    constructor
    · show 0 < ψ _
      rw [← r3]; exact r2 h0I (hl _ h2) (by nlinarith [h2.1])
    · show ψ _ < 1
      refine lt_of_lt_of_le ?_ hθ.2
      rw [← r4]; exact r2 (hl _ h2) h1I (by nlinarith)
  · have h1 : ψ (-d.foot + ι (c' * τ b) * (1 + d.foot)) ≤ ψ 1 := r2.monotoneOn (hl _ (i5 _ ⟨le_rfl, hvI.2.le⟩).1) h1I (hl _ (i5 _ ⟨le_rfl, hvI.2.le⟩).1).2
    obtain ⟨u, hu, h2⟩ := intermediate_value_Icc zero_le_one r1 (show r ∈ Icc (ψ 0) (ψ 1) from ⟨r3.symm ▸ hr.1, hr.2.trans h1⟩)
    exact ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by rw [← h2, r5 u hu]; congr 2; ring⟩
  · obtain ⟨h1, h2⟩ := i5 r hr
    refine ⟨(1 + d.foot) * (1 - ι r), ⟨mul_nonneg (by linarith) (by linarith [h1.2]), by nlinarith [h1.1]⟩, ?_, ?_⟩
    · conv_lhs => rw [← h2]
      rw [p5 _ h1]; congr 2; ring
    · rw [r5 _ (hl _ h1)]; congr 2; ring

/-- **Shortly before the copy of the foot the left bank is over the collision disk.** -/
theorem before_copy (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (hc : p.c = crit p.K) (hcI : c ∈ Ioo (0 : ℝ) 1)
    (e : (banks p x .left).run c = d.lap.start) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) c) (h : (banks p x .left).run t = d.embed (realPt (1 + d.foot))) :
    ∃ r₀ < t, 0 < r₀ ∧ ∀ v ∈ Ioo r₀ t, (banks p x .left).run v ∈ d.embed '' half := by
  have hE := N72_7Fin.emb_cont hd.rcd
  obtain ⟨hb, -⟩ := bank_half hs .left
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, (ht.2.trans hcI.2).le⟩
  obtain ⟨t', ht', e', hsur, -⟩ := copy_clock hg hp hs hd hc hcI e
  obtain rfl : t' = t := hb ⟨ht'.1.le, (ht'.2.trans hcI.2).le⟩ ht1 (e'.trans h.symm)
  have hf : d.foot < 0 := hd.rcd.2.1.1.2
  set Q : Set Sph := closure (realPt '' Ici 1) with hQ
  have Qs : Q ⊆ closure half := closure_minimal (by rintro _ ⟨y, -, rfl⟩; exact real_cl y) isClosed_closure
  have n0 : realPt (1 + d.foot) ∉ Q := fun h1 => by
    have o : IsOpen (pt '' {z : ℂ | z.re < 1}) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_re continuous_const)
    obtain ⟨_, ⟨z, hz, rfl⟩, y, hy, h2⟩ := mem_closure_iff.1 h1 _ o ⟨((1 + d.foot : ℝ) : ℂ), by
      show (((1 + d.foot : ℝ) : ℂ)).re < 1; rw [Complex.ofReal_re]; linarith, rfl⟩
    have h3 : (y : ℂ) = z := OnePoint.coe_injective h2
    rw [← h3] at hz
    have hz' : y < 1 := hz
    exact absurd hz' (not_lt.2 hy)
  have n1 : d.embed (realPt (1 + d.foot)) ∉ d.embed '' Q := by
    rintro ⟨q, hq, h1⟩
    exact n0 ((N72_7Fin.emb_em hg hd.rcd).1 (Qs hq) (real_cl _) h1 ▸ hq)
  have n2 : ∀ᶠ v in 𝓝 t', (banks p x .left).run v ∈ (d.embed '' Q)ᶜ := (N17_2Window.continuous_run _).continuousAt.eventually
    ((isClosed_closure.isCompact.image_of_continuousOn (hE.mono Qs)).isClosed.isOpen_compl.mem_nhds (by rw [h]; exact n1))
  obtain ⟨η, hη, n3⟩ := Metric.eventually_nhds_iff_ball.1 n2
  refine ⟨max (t' / 2) (t' - η), max_lt (by linarith [ht.1]) (by linarith), lt_max_of_lt_left (by linarith [ht.1]), fun v hv => ?_⟩
  have v0 : 0 < v := (by linarith [ht.1] : 0 < t' / 2).trans ((le_max_left _ _).trans_lt hv.1)
  have v1 := n3 v (by rw [Real.ball_eq_Ioo]; exact ⟨(le_max_right _ _).trans_lt hv.1, by linarith [hv.2]⟩)
  have vc : v < c := hv.2.trans ht.2
  rcases before_cases hg hp hs hd (s := .left) hcI e ⟨v0, vc⟩ with h1 | ⟨y, h1⟩
  · exact h1
  exfalso
  have ny : y ∉ Icc 0 (1 + d.foot) := fun hy => by
    obtain ⟨r, hr, h2⟩ := hsur y hy
    have h3 := hb ⟨ht.1.le.trans hr.1, hr.2.trans hcI.2.le⟩ ⟨v0.le, (vc.trans hcI.2).le⟩ (h2.trans h1.symm)
    linarith [hr.1, hv.2]
  obtain ⟨θ, hθ, e1, e2⟩ := wall_part hg hp hs hd .left
  obtain rfl : θ = c := hb (Ioo_subset_Icc_self hθ) (Ioo_subset_Icc_self hcI) (e1.trans e.symm)
  have hW : (d.walls .left).trace ⊆ closure half := (hd.root.walls .left).2.2.1.trans hd.root.sub
  have h3 : (banks p x .left).run v ∈ d.embed '' (d.walls .left).trace := by
    rw [← N72_7Fin.map_tr (hE.mono hW), ← e2, N15_1.trace_part _ le_rfl hθ.1.le hθ.2.le]
    exact ⟨v, ⟨v0.le, vc.le⟩, rfl⟩
  obtain ⟨_, ⟨s, hs', rfl⟩, h4⟩ := h3
  have h5 : (d.walls .left).run s = realPt y := (N72_7Fin.emb_em hg hd.rcd).1 (hW ⟨s, hs', rfl⟩) (real_cl y) (h4.trans h1)
  obtain ⟨-, -, r1, r2, -, -, -, -, -, -, -, -, -, -, r3⟩ := hd.rcd.2.1
  have s0 : s ≠ 0 := fun h0 => by
    rw [h0] at h5
    exact OnePoint.infty_ne_coe _ ((r2 .left).1.symm.trans h5)
  have s1 : s ≠ 1 := fun h0 => by
    have h6 : (d.walls .left).run 1 = realPt 0 := r1
    rw [h0, h6] at h5
    exact ny (N72_3Fin.real_inj h5 ▸ ⟨le_rfl, by linarith [hd.rcd.2.1.1.1]⟩)
  rcases r3 .left s ⟨lt_of_le_of_ne hs'.1 (Ne.symm s0), lt_of_le_of_ne hs'.2 s1⟩ ⟨y, h5.symm⟩ with ⟨j, hj, -, y', hy', h6⟩ | ⟨-, -, h6⟩
  · have h7 : y' = y := N7_3Fin.realPt_inj (h6.trans h5)
    subst h7
    refine v1 ⟨realPt y', subset_closure ⟨y', ?_, rfl⟩, h1.symm⟩
    show (1 : ℝ) ≤ y'
    rcases hj.eq_or_lt with rfl | hj2
    · exact absurd ⟨by simpa using hy'.1.le, by simpa using hy'.2.le⟩ ny
    · have h8 : (2 : ℝ) ≤ j := by exact_mod_cast hj2
      linarith [hy'.1]
  · refine ny ?_
    have h7 : IGBlueprint.ConeCollision.reading d .left s = y := by
      show (value ((d.walls .left).run s)).re = y
      rw [h5]; exact Complex.ofReal_re y
    rwa [h7] at h6

/-- **The copy lies one sheet higher.** -/
theorem turn_up (hg : Good p x.1) (hd : d.record p x) {y : ℝ} {P P' : ℂ} (hP : d.embed (realPt y) = pt P) (hP' : d.embed (realPt (y - 1)) = pt P') :
    (coverTurn P).im = (coverTurn P').im + 2 * π := by
  have key : ∀ {y : ℝ} {P : ℂ}, d.embed (realPt y) = pt P → coverTurn P = Complex.I * em x.1.W (N72_3Fin.T p x.1) y := fun {y P} h => by
    have h1 := h.symm.trans ((N72_7Fin.emb_em hg hd).2 y)
    have h2 : P ≠ 0 := fun h0 => N72_3Fin.Lap.dn_ne _ (by rw [← h1, h0])
    have h3 := congrArg cu h1
    rw [N72_3Fin.Lap.cu_dn] at h3
    rw [← h3]
    show -Complex.I / P = Complex.I * value (exchange (pt P))
    rw [N33_1Fin.exchange_pt h2]
    show _ = Complex.I * -P⁻¹
    rw [div_eq_mul_inv]; ring
  rw [key hP, key hP', N72_7Fin.em_down hg]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, zero_mul, one_mul, zero_add]
  norm_num

/-- The copy has the same projection. -/
theorem proj_down (hd : d.record p x) (y : ℝ) : coneProjection (d.embed (realPt (y - 1))) = coneProjection (d.embed (realPt y)) := by
  rw [← N72_7Fin.cone_turn hd, sub_add_cancel]

/-- **The collision disk and the lap do not meet after the projection.** -/
theorem proj_ne (hd : Cur p S x d) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 0) {q : Sph} (hq : q ∈ d.embed '' half) : coneProjection (d.embed (realPt y)) ≠ coneProjection q := by
  obtain ⟨-, -, -, -, -, h5, -, -, -, -, h6, -, -, -, h7, -, -, -, h8, -⟩ := hd.rcd.1
  have ho : IsOpen (d.chart '' disc) := by rw [h5.1.2.2.1.image_eq]; exact h5.1.2.1.1
  obtain ⟨w, hw, rfl⟩ := hq
  have h1 : coneProjection (d.embed w) ∈ d.chart '' disc := by
    have h2 : coneProjection (d.embed w) = d.projection w := h7 (subset_closure hw)
    rw [h2, h6]; exact ⟨_, N72_3Fin.Pair.raw_disc hw, rfl⟩
  have h2 : coneProjection (d.embed (realPt y)) ∈ frontier (d.chart '' disc) := by
    obtain ⟨-, -, -, -, -, -, h3, -⟩ := hd.lap
    rw [← h3, h8, N72_7Fin.map_tr ((N72_7Fin.emb_cont hd.rcd).mono (N72_7Fin.line_sub _ _)), N62_7Fin.Slit.line_trace, uIcc_of_ge (by norm_num)]
    exact ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
  exact fun h => disjoint_left.1 (disjoint_frontier_iff_isOpen.2 ho) h2 (h ▸ h1)

end IGBlueprint.Lib.N72_8Fin.Cpr
