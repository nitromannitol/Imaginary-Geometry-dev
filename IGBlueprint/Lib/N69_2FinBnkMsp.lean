import IGBlueprint.Lib.N69_2FinBnkMgo
import IGBlueprint.Lib.N67_1FinSpg

/-!
# Node 69.2, `BankStep`: two walks in two planes at a common real point

`mov_flow`: two flow lines go on together (`mov_go` with the choice of a small disc). `landsF`, `accF`: the way of arrival is the same in both planes.
**`mov_spot`**: a walk `A` of 65.4 and a walk `B` of 59.1 which arrive together at a real point, on the same side of their roots, with the same readings after this point, go on together.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N65_4Fin (Spot)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Reads)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)

variable {M : ℂ → ℂ} {η : ℂ → ℝ} {Ψ : SphereMap} {y ρ ρ' k : ℝ} {A B : Curve} {t v : ℝ} {gA gB : HField}

theorem Mov.small (h : Mov M η y ρ) (hρ : ρ' ≤ ρ) : Mov M η y ρ' := by
  have hs : ball (y : ℂ) ρ' ⊆ ball (y : ℂ) ρ := ball_subset_ball hρ
  exact ⟨h.diff.mono hs, h.inj.mono hs, fun z hz => h.up z (hs hz), fun v hv => h.real v (hs hv), fun v w hv hw => h.mono v w (hs hv) (hs hw),
    ⟨h.lift.1.mono (inter_subset_inter_left _ hs), fun z hz => h.lift.2 z ⟨hs hz.1, hz.2⟩⟩, fun v hv => h.flat v (hs hv)⟩

theorem Glo.small (h : Glo M Ψ y ρ) (hρ : ρ' ≤ ρ) : Glo M Ψ y ρ' := ⟨h.cont, h.inj, fun z hz => h.back z (ball_subset_ball hρ hz)⟩

/-- `gA` is `gB` seen through `M`, near `y`. -/
def Seen (k : ℝ) (M : ℂ → ℂ) (η : ℂ → ℝ) (y ρ : ℝ) (gA gB : HField) : Prop :=
  restrictField (upWin (isOpen_ball (x := (y : ℂ)) (ε := ρ))) gA = coordField (upWin isOpen_ball) M η (chi k) gB

theorem Seen.small (h : Seen k M η y ρ gA gB) (hM : Mov M η y ρ) (hρ : ρ' ≤ ρ) : Seen k M η y ρ' gA gB := by
  have hs : ball (y : ℂ) ρ' ⊆ ball (y : ℂ) ρ := ball_subset_ball hρ
  have hle : upWin (isOpen_ball (x := (y : ℂ)) (ε := ρ')) ≤ upWin (isOpen_ball (x := (y : ℂ)) (ε := ρ)) := fun z hz => ⟨hs hz.1, hz.2⟩
  have hle' : upWin (isOpen_ball (x := (y : ℂ)) (ε := ρ)) ≤ hWin := fun z hz => hz.2
  have h1 := congrArg (restrictField (upWin (isOpen_ball (x := (y : ℂ)) (ε := ρ')))) h
  rw [N21_2.restrictField_trans hle hle'] at h1
  refine Eq.trans h1 ?_
  exact N21_2.restrictField_pullAdd (U := hWin) hle (hM.diff.mono fun z hz => hz.1) (hM.inj.mono fun z hz => hz.1) (fun z hz => hM.up z hz.1 hz.2)
    (continuousOn_const.mul hM.lift.1) gB

theorem Mov.cont (hM : Mov M η y ρ) (hρ : 0 < ρ) : ContinuousAt M (y : ℂ) := hM.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ))

theorem runF (h : MeetF Ψ A B t v) (gc : Continuous Ψ) : A.run t = Ψ (B.run v) := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  have h1 := congrArg Curve.finish h
  rw [N47_3Fin.run_part_one] at h1
  exact h1.trans ((N67_1Fin.map_ends gc.continuousOn).2.trans (by rw [show (B.part b v).run 1 = B.run v from N47_3Fin.run_part_one ..]))

theorem Glo.real (gl : Glo M Ψ y ρ) (hM : Mov M η y ρ) {x : ℝ} (hx : (x : ℂ) ∈ ball (y : ℂ) ρ) {p : Sph} (h : Ψ p = realPt x) : p = realPt (M x).re := by
  have h1 : p = pt (M x) := gl.inj (h.trans (gl.back x hx).symm)
  rw [h1, hM.eq hx]; rfl

/-- Near the time `v` the second curve is seen through `M`. -/
theorem near_seen (gl : Glo M Ψ y ρ) (hρ : 0 < ρ) (h : Ψ (B.run v) = realPt y) : ∀ᶠ r in 𝓝 v, ∃ z ∈ ball (y : ℂ) ρ, Ψ (B.run r) = pt z ∧ B.run r = pt (M z) := by
  have h1 : ContinuousAt (fun r => Ψ (B.run r)) v := (gl.cont.comp (N17_2Window.continuous_run B)).continuousAt
  have h2 : ∀ᶠ r in 𝓝 v, Ψ (B.run r) ∈ (fun z : ℂ => pt z) '' ball (y : ℂ) ρ := by
    refine h1.eventually ?_
    show _ ∈ 𝓝 (Ψ (B.run v))
    rw [h]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem _ (mem_ball_self hρ))
  filter_upwards [h2] with r hr
  obtain ⟨z, hz, h3⟩ := hr
  exact ⟨z, hz, h3.symm, gl.inj (h3.symm.trans (gl.back z hz).symm)⟩

variable {C : Set Sample} {G : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
  {Q : ∀ i : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}
  {S S' : Curve} {r r' φ φ' : ℝ} {σ : Side} {bA bB : Steps}

/-- Two flow lines go on together. -/
theorem mov_flow (hk : 0 < k) (hC : Loaded k C G Q E) (hA : A.Simple) (hB : B.Simple) (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (hρ : 0 < ρ)
    (hM : Mov M η y ρ) (gl : Glo M Ψ y ρ) (hm : MeetF Ψ A B t v) (hy : A.run t = realPt y) (hS : realPt y ∉ S.trace) (hS' : realPt (M y).re ∉ S'.trace)
    (hr : 0 < σ.sign * (y - r)) (hr' : 0 < σ.sign * ((M y).re - r')) (hg : Seen k M η y ρ gA gB) (hch : y ∈ bA.changes ↔ (M y).re ∈ bB.changes)
    {q p : ℝ} (hq : q ∈ Ioc t 1) (hp : p ∈ Ioc v 1)
    (h : ∀ a < t, ∃ u ∈ Ioc a t, ∃ e ∈ Ioc (0 : ℝ) v, ∃ x : ℝ, A.part u t = (B.part e v).map Ψ ∧ (u = t ∧ e = v ∨ y ∉ bA.changes) ∧
      Restart C k bA gA r S A σ u x q ∧ Restart C k bB gB r' S' B σ e (M x).re p) : AheadF Ψ A B t v := by
  have hrun := runF hm gl.cont
  obtain ⟨a₀, ha₀, b₀, hb₀, hm⟩ := hm
  have hyb : (y : ℂ) ∈ ball (y : ℂ) ρ := mem_ball_self hρ
  have hy' : B.run v = realPt (M y).re := gl.real hM hyb (hrun.symm.trans hy)
  have hMy := hM.eq hyb
  have hMc := hM.cont hρ
  have hcl : ∀ (X : Curve) (w : ℝ), IsClosed (X.run '' Icc 0 w) := fun X w => (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
  have n1 : realPt y ∉ A.run '' Icc 0 a₀ := by
    rintro ⟨s, hs, h1⟩
    have := hA ⟨hs.1, hs.2.trans (ha₀.2.le.trans ht.2.le)⟩ ⟨ht.1.le, ht.2.le⟩ (h1.trans hy.symm)
    linarith [hs.2, ha₀.2]
  have n2 : realPt (M y).re ∉ B.run '' Icc 0 b₀ := by
    rintro ⟨s, hs, h1⟩
    have := hB ⟨hs.1, hs.2.trans (hb₀.2.le.trans hv.2.le)⟩ ⟨hv.1.le, hv.2.le⟩ (h1.trans hy'.symm)
    linarith [hs.2, hb₀.2]
  have farM : ∀ {X : Set Sph}, IsClosed X → realPt (M y).re ∉ X → ∀ᶠ z : ℂ in 𝓝 (y : ℂ), pt (M z) ∉ X := fun {X} hX hn => by
    have h1 := far_of hX hn
    rw [← hMy] at h1
    exact hMc.eventually h1
  have e1 := far_of (N4_1.isCompact_trace S).isClosed hS
  have e2 := farM (N4_1.isCompact_trace S').isClosed hS'
  have e3 := far_of (hcl A a₀) n1
  have e4 := farM (hcl B b₀) n2
  have cre : ContinuousAt (fun z : ℂ => (M z).re) (y : ℂ) := Complex.continuous_re.continuousAt.comp hMc
  have e5 : ∀ᶠ z : ℂ in 𝓝 (y : ℂ), 0 < σ.sign * (z.re - r) ∧ 0 < σ.sign * ((M z).re - r') := by
    have c1 : ContinuousAt (fun z : ℂ => σ.sign * (z.re - r)) (y : ℂ) := by fun_prop
    have c2 : ContinuousAt (fun z : ℂ => σ.sign * ((M z).re - r')) (y : ℂ) := continuousAt_const.mul (cre.sub continuousAt_const)
    exact (c1.eventually (lt_mem_nhds hr)).and (c2.eventually (lt_mem_nhds hr'))
  have e6 : ∀ᶠ z : ℂ in 𝓝 (y : ℂ), (z.re ∈ bA.changes → z.re = y) ∧ ((M z).re ∈ bB.changes → (M z).re = (M y).re) := by
    have h1 : ∀ (b : Finset ℝ) (x : ℝ), ((b : Set ℝ) \ {x})ᶜ ∈ 𝓝 x := fun b x =>
      ((b.finite_toSet.subset sdiff_subset).isClosed).isOpen_compl.mem_nhds (by simp)
    have c1 : ContinuousAt (fun z : ℂ => z.re) (y : ℂ) := by fun_prop
    filter_upwards [c1.eventually (h1 bA.changes y), cre.eventually (h1 bB.changes (M y).re)] with z hz hz'
    exact ⟨fun h2 => by by_contra hn; exact hz ⟨h2, hn⟩, fun h2 => by by_contra hn; exact hz' ⟨h2, hn⟩⟩
  have e7 : ∀ᶠ z : ℂ in 𝓝 (y : ℂ), M z ∈ ball (((M y).re : ℝ) : ℂ) 1 := by
    have := hMc.eventually (isOpen_ball.mem_nhds (mem_ball_self (x := M y) one_pos))
    rwa [hMy] at this
  obtain ⟨ρ₀, hρ₀, hb⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and e7))))))
  set ρ₁ := min ρ₀ ρ with hρ₁
  have hρ₁0 : 0 < ρ₁ := lt_min hρ₀ hρ
  have hle : ρ₁ ≤ ρ := min_le_right _ _
  replace hb := fun z (hz : z ∈ ball (y : ℂ) ρ₁) => hb z (ball_subset_ball (min_le_left _ _) hz)
  -- times close to `t`
  have e8 : ∀ᶠ s in 𝓝 t, A.run s ∈ (fun z => pt z) '' ball (y : ℂ) ρ₁ := by
    refine (N17_2Window.continuous_run A).continuousAt.eventually ?_
    rw [hy]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem _ (mem_ball_self hρ₁0))
  obtain ⟨δ, hδ, hb'⟩ := Metric.eventually_nhds_iff_ball.1 e8
  obtain ⟨u, hu, e, he, x, hue, hcase, RA, RB⟩ := h (max a₀ (t - δ)) (max_lt ha₀.2 (by linarith))
  refine mov_go hk hC hA hB ht hv ha₀ hb₀ (hM.small hle) (gl.small hle) hm hy (fun z hz => (hb z hz).2.2.2.2.2.2) (hg.small hM hle) (fun z hz => ?_) (fun w hw => ?_)
    (fun w hw => ?_) ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩ he hue (fun s hs => ?_) (hcase.imp id fun h => ⟨h, fun h1 => h (hch.2 h1)⟩) hq hp RA RB
  · obtain ⟨h1, h2, h3, h4, -⟩ := hb z hz
    exact ⟨⟨h1, h3⟩, h2, h4⟩
  · obtain ⟨-, -, -, -, h5, -⟩ := hb w hw
    exact h5
  · obtain ⟨-, -, -, -, -, h6, -⟩ := hb w hw
    rintro (h7 | h7)
    · exact h6.1 h7
    · have h8 := h6.2 h7
      have hwb := ball_subset_ball hle hw
      by_contra hn
      rcases lt_or_gt_of_ne hn with h9 | h9
      · exact (hM.mono _ _ hwb hyb h9).ne h8
      · exact (hM.mono _ _ hyb hwb h9).ne h8.symm
  · obtain ⟨z, hz, h1⟩ := hb' s (by
      rw [mem_ball, Real.dist_eq, abs_lt]
      have := (le_max_right a₀ (t - δ)).trans_lt hu.1
      constructor <;> linarith [hs.1, hs.2])
    exact ⟨z, hz, h1.symm⟩

/-- Seen in the first plane. -/
theorem MeetF.meet {κ : ℝ → ℝ} (h : MeetF Ψ A B t v) (gc : Continuous Ψ) (gi : Function.Injective Ψ) (hκ : Pcl Ψ B κ) (hB : B.Simple) (hv : v ≤ 1) : Meet A (B.map Ψ) t (κ v) := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  have hb1 : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1, hb.2.le.trans hv⟩
  exact ⟨a, ha, κ b, ⟨(hκ.mem hb1).1, hκ.mono hb1 ⟨hb.1.trans hb.2.le, hv⟩ hb.2⟩, h.trans (hκ.part gc gi hB hb.1 hb.2 hv).symm⟩

theorem lands_back {κ : ℝ → ℝ} (gl : Glo M Ψ y ρ) (hM : Mov M η y ρ) (hκ : Pcl Ψ B κ) (hB : B.Simple) (hv : v ∈ Icc (0 : ℝ) 1)
    (hz : ∃ z ∈ ball (y : ℂ) ρ, Ψ (B.run v) = pt z) (h : LandsAt (B.map Ψ) (κ v)) : LandsAt B v := by
  obtain ⟨a, ha, h1⟩ := (landsAt_iff (N67_1Fin.simple_map hB gl.cont gl.inj) (hκ.mem hv).2).1 h
  obtain ⟨a', ha', rfl⟩ := Param.surj hκ (t := a) ⟨ha.1, ha.2.le.trans (hκ.mem hv).2⟩
  have hlt := (hκ.mono.lt_iff_lt ha' hv).1 ha.2
  obtain ⟨z₀, hz₀, hz₁⟩ := hz
  have h2 : ∀ᶠ r in 𝓝 v, Ψ (B.run r) ∈ (fun z : ℂ => pt z) '' ball (y : ℂ) ρ := by
    refine (gl.cont.comp (N17_2Window.continuous_run B)).continuousAt.eventually ?_
    show _ ∈ 𝓝 (Ψ (B.run v))
    rw [hz₁]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem _ hz₀)
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  refine (landsAt_iff hB hv.2).2 ⟨max a' (v - δ / 2), ⟨ha'.1.trans (le_max_left _ _), max_lt hlt (by linarith)⟩, fun r hr => ?_⟩
  have g1 := (le_max_left a' (v - δ / 2)).trans_lt hr.1
  have g2 := (le_max_right a' (v - δ / 2)).trans_lt hr.1
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨ha'.1.trans g1.le, hr.2.le.trans hv.2⟩
  have h4 := h1 (κ r) ⟨hκ.mono ha' hr' g1, hκ.mono hr' hv hr.2⟩
  rw [hκ.run r hr'] at h4
  obtain ⟨z, hz, h5⟩ := h3 r (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.2])
  obtain ⟨z', hz', h6⟩ := h4
  have h7 : z' = z := OnePoint.coe_injective (h6.trans h5.symm)
  rw [h7] at hz'
  exact ⟨M z, hM.up z hz hz', (gl.inj (h5.symm.trans (gl.back z hz).symm)).symm⟩

/-- **Landings correspond.** -/
theorem landsF (gl : Glo M Ψ y ρ) (hM : Mov M η y ρ) (hρ : 0 < ρ) (hA : A.Simple) (hB : B.Simple) (ht : t ≤ 1) (hv : v ∈ Icc (0 : ℝ) 1) (h : MeetF Ψ A B t v)
    (hy : A.run t = realPt y) (hl : LandsAt A t) : LandsAt B v := by
  obtain ⟨κ, hκ⟩ := exists_pcl gl.cont gl.inj hB
  exact lands_back gl hM hκ hB hv ⟨y, mem_ball_self hρ, (runF h gl.cont).symm.trans hy⟩
    (lands_of_meet hA (N67_1Fin.simple_map hB gl.cont gl.inj) ht (hκ.mem hv).2 (h.meet gl.cont gl.inj hκ hB hv.2) hl)

/-- **Close common landings** when real points accumulate. -/
theorem accF_common (gl : Glo M Ψ y ρ) (hM : Mov M η y ρ) (hρ : 0 < ρ) (hA : A.Simple) (hB : B.Simple) (ht : t ≤ 1) (hv : v ∈ Ioc (0 : ℝ) 1) (h : MeetF Ψ A B t v)
    (hy : A.run t = realPt y) (hl : AccAt A t) : ∀ a₀ < t, ∀ b₀ < v, ∃ u ∈ Ioo a₀ t, ∃ e ∈ Ioo b₀ v, 0 < e ∧ A.part u t = (B.part e v).map Ψ ∧ LandsAt A u ∧
      LandsAt B e ∧ ∃ x : ℝ, A.run u = realPt x ∧ B.run e = realPt (M x).re := by
  intro a₀ ha₀ b₀ hb₀
  obtain ⟨κ, hκ⟩ := exists_pcl gl.cont gl.inj hB
  have hv1 : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
  have h1 : ∀ᶠ s in 𝓝 t, A.run s ∈ (fun z : ℂ => pt z) '' ball (y : ℂ) ρ := by
    refine (N17_2Window.continuous_run A).continuousAt.eventually ?_
    rw [hy]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem _ (mem_ball_self hρ))
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hb₁ : max b₀ 0 ∈ Icc (0 : ℝ) 1 := ⟨le_max_right _ _, (max_lt hb₀ hv.1).le.trans hv.2⟩
  obtain ⟨u, hu, e', he', -, he0, h3, -, h4, h5, x, hx⟩ := acc_of_meet hA (N67_1Fin.simple_map hB gl.cont gl.inj) ht (hκ.mem hv1).2
    (h.meet gl.cont gl.inj hκ hB hv.2) hl (max a₀ (t - δ)) (max_lt ha₀ (by linarith)) (κ (max b₀ 0)) (hκ.mono hb₁ hv1 (max_lt hb₀ hv.1))
  obtain ⟨e, he, rfl⟩ := Param.surj hκ (t := e') ⟨he0.le, he'.2.le.trans (hκ.mem hv1).2⟩
  have g1 : max b₀ 0 < e := (hκ.mono.lt_iff_lt hb₁ he).1 he'.1
  have g2 : e < v := (hκ.mono.lt_iff_lt he hv1).1 he'.2
  have g3 := (arc_run h3).1
  rw [hκ.run e he] at g3
  have hxb : (x : ℂ) ∈ ball (y : ℂ) ρ := by
    obtain ⟨z, hz, h6⟩ := h2 u (by
      rw [mem_ball, Real.dist_eq, abs_lt]; have := (le_max_right a₀ (t - δ)).trans_lt hu.1; constructor <;> linarith [hu.2])
    rwa [show (x : ℂ) = z from OnePoint.coe_injective (hx.symm.trans h6.symm)]
  exact ⟨u, ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩, e, ⟨(le_max_left _ _).trans_lt g1, g2⟩, (le_max_right _ _).trans_lt g1,
    h3.trans (hκ.part gl.cont gl.inj hB he.1 g2 hv.2), h4, lands_back gl hM hκ hB he ⟨x, hxb, g3.symm.trans hx⟩ h5, x, hx, gl.real hM hxb (g3.symm.trans hx)⟩

end IGBlueprint.Lib.N69_2Fin
