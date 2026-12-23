import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1GwgCrv
import IGBlueprint.Lib.N79_1GwgArm
import IGBlueprint.Lib.N79_1GwgOut
import IGBlueprint.Lib.N80_3FinGrwTop

/-!
# Node 79.1: `GrowGrow`

A growth `J'` of `I` along the line of `I`, later than the growth `J`, is a growth of `J` along the line of `J`.
All three stubs lie on one ray. The map of the strip of `J'` into the strip of `J` is the lifted inverse transition of the ray. The two
arms: a point of the new inner edge in the wrong arm would give a whole interval read into both arms of `I`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N79_1Gwg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N80_3Fin IGBlueprint.Lib.N80_3Fin.Grw
open IGBlueprint.Lib.N80_3Fin.Clk IGBlueprint.Lib.N80_3Fin.Edg
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip radialCoverInv_spec)
open IGBlueprint.Root79Transport (GrowGrow GrownAt phys)

theorem part_sub {I : AnnularCut} {A : Curve} (hAt : A.trace ⊆ I.strip ∪ I.base) {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 1) :
    (A.part 0 T).trace ⊆ I.strip ∪ I.base := by
  rw [N60_4Fin.part_tr A le_rfl hT.1 hT.2]
  rintro _ ⟨u, hu, rfl⟩
  exact hAt ⟨u, ⟨hu.1, hu.2.trans hT.2⟩, rfl⟩

theorem growGrow : GrowGrow := by
  intro I J J' A B T T' T₂ hI hJ hJ' ho ho' gJ gJ' h1 h2 h3 hA hAs hAt hB hBs hBt _ hphys
  obtain ⟨hT, hs, Φ₁, a1, a2, a3, a4, a5, a6⟩ := gJ
  obtain ⟨hT', hs', Φ₂, b1, b2, b3, b4, b5, b6⟩ := gJ'
  have hTI : T ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hT
  have hTI' : T' ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hT'
  have hTs := part_sub hAt hTI
  have hTs' := part_sub hAt hTI'
  have s0 := (N60_4Fin.part_start A 0 T).trans hAs
  have s0' := (N60_4Fin.part_start A 0 T').trans hAs
  have hsim := N4_5B.simple_part hA le_rfl hT.1 hT.2.le
  have hπ := Real.two_pi_pos
  have h2π : fullTurn = 2 * π := rfl
  -- one ray
  obtain ⟨e, he, e3, tip3⟩ := hJ'.2.2.2.2.2.2.2.1
  obtain ⟨eI, gI, eI1, tipI⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨eJ, gJ, eJ1, tipJ⟩ := hJ.2.2.2.2.2.2.2.1
  have j1 := stub_meet hI hTs' s0'
  have hpJ : J.stub.Prefix J'.stub := by
    rw [hs, hs']
    refine join_nest (part_nest A hT.1.le h1.le hT'.2.le) (cont_read hI hTs') ?_
    rw [s0', ← hI.2.2.2.2.2.1]; rfl
  have e1' : eI.prefixTo I.time = e.prefixTo I.time := by
    obtain ⟨x, hx, h4, -⟩ := N60_4Fin.join_split j1
    refine (sub_ray gI he (t := J'.time) ⟨x, hx, ?_⟩).2
    rw [← eI1, ← e3, hs']; exact h4
  have e1 : I.stub = e.prefixTo I.time := eI1.trans e1'
  have e2' : eJ.prefixTo J.time = e.prefixTo J.time := by
    refine (sub_ray gJ he (t := J'.time) ?_).2
    rw [← eJ1, ← e3]; exact hpJ
  have e2 : J.stub = e.prefixTo J.time := eJ1.trans e2'
  have tip1 : I.readsTip e := by
    obtain ⟨-, i2, i3⟩ := same_end gI he e1'
    unfold AnnularCut.readsTip at tipI ⊢; rw [← i2, ← i3]; exact tipI
  have tip2 : J.readsTip e := by
    obtain ⟨-, i2, i3⟩ := same_end gJ he e2'
    unfold AnnularCut.readsTip at tipJ ⊢; rw [← i2, ← i3]; exact tipJ
  -- the piece of the second line
  obtain ⟨v, hv, hcut⟩ := cut_match hI hJ he e1 e2 hT.1 h1 h2 h3 hA hAs hAt hB hBt hs hphys
  have hs2 : J'.stub = J.stub.join ((B.part 0 v).map (J.logPoint ∘ value)) := by rw [← hcut]; exact hs'
  have hvs := part_sub hBt (Ioo_subset_Icc_self hv)
  have l1 : I.time < J.time := time_lt hI he e1 hsim hTs s0 (by rw [← e2, hs]; rfl)
  have l2 : J.time < J'.time := time_lt hJ he e2 (N4_5B.simple_part hB le_rfl hv.1 hv.2.le) hvs
    ((N60_4Fin.part_start B 0 v).trans hBs) (by rw [← e3, hs2])
  refine ⟨l2, ⟨hpJ, fun h => l2.ne (ray_eq he he (e2.symm.trans (h.trans e3))).1⟩, v, hv, hs2, ?_⟩
  obtain ⟨σ₁, P1, o1⟩ := piece_of hI he e1 e2 l1 hA hAs hAt hT hs
  obtain ⟨σ₂, P2, o2⟩ := piece_of hI he e1 e3 (l1.trans l2) hA hAs hAt hT' hs'
  obtain ⟨σ, P, o⟩ := piece_of hJ he e2 e3 l2 hB hBs hBt hv hs2
  -- the capacities
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : ℝ≥0, (t₁ : ℝ) = J.time - I.time := ⟨⟨_, (sub_pos.2 l1).le⟩, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = J'.time - J.time := ⟨⟨_, (sub_pos.2 l2).le⟩, rfl⟩
  have q1 : J.time = I.time + t₁ := by linarith
  have q : J'.time = J.time + t := by linarith
  have q2 : J'.time = I.time + (t₁ + t : ℝ≥0) := by push_cast; linarith
  have o1' : σ₁ 1 = t₁ := o1.trans ht₁.symm
  have o2' : σ₂ 1 = (t₁ + t : ℝ≥0) := by push_cast; linarith
  have o' : σ 1 = t := o.trans ht.symm
  obtain ⟨k, c1, c2, c3⟩ := cover_shift he I.time t₁
  rw [← q1] at c1 c2 c3
  -- the charts
  have hcis : cis ((e.inward J.time).W t) = cis (e.w J'.time) := by rw [N28_1Fin.cis_inward, cis_w, q]
  obtain ⟨Θ, θ, S, hθ⟩ := strip_chart_at hI he e1 tip1 (c := e.w I.time) rfl
  obtain ⟨Θ₁, θ₁, S₁, hθ₁⟩ := strip_chart_at hJ he e2 tip2 (c := e.w J.time) rfl
  obtain ⟨Θ₂, θ₂, S₂, hθ₂⟩ := strip_chart_at hJ' he e3 tip3 hcis
  have hθ₁' : θ₁ J.driver + k * (2 * π) = (e.inward I.time).W t₁ := by
    have := c1 0; rw [add_zero, N28_1Fin.inward_W0] at this; rw [hθ₁, this]
  have hθ₂' : θ₂ J'.driver + k * (2 * π) = (e.inward I.time).W (t₁ + t) := by rw [hθ₂, c1]
  obtain ⟨Φ, f1, f2, f3⟩ := chart_map hJ he e2 S₁ hJ' e3 S₂ (ho'.trans ho.symm) q
  have hsub : J'.openStrip ⊆ {w | w.re ∈ Ico 0 J'.modulus} := fun w hw => Ioo_subset_Ico_self hw
  have hm := hI.2.2.2.1
  have hm₁ := hJ.2.2.2.1
  have hm₂ := hJ'.2.2.2.1
  have g1 := glue hI he e1 S hJ (S₁.turn k) q1 hθ P1 o1' hθ₁' a1 a2 a4
  have g2 := glue hI he e1 S hJ' (S₂.turn k) q2 hθ P2 o2' hθ₂' b1 b2 b4
  have hA1 := N28_1Fin.inward_allGen he I.time
  -- the step from the third chart to the second one
  have step : ∀ w : ℂ, w.re ∈ Ico 0 J'.modulus → radialCoverInv (e.inward I.time).W (t₁ + t) (Θ₂ w + k * (2 * π)) =
      radialCoverInv (e.inward I.time).W t₁ (Θ₁ (Φ w) + k * (2 * π)) := fun w hw => by
    rw [c2 t _ (S₂.im w hw), (f2 w hw).2.1]
  have hcomp : ∀ w ∈ J'.openStrip, Φ₁ (Φ w) = Φ₂ w := fun w hw =>
    S.inj (Ioo_subset_Ico_self (a2 _ (f3 w hw)).1) (Ioo_subset_Ico_self (b2 w hw).1)
      ((g1 _ (f3 w hw)).symm.trans ((step w (hsub hw)).symm.trans (g2 w hw)))
  have hper : ∀ w ∈ J.openStrip, ∀ n : ℤ, Φ₁ (w + n * (2 * π * Complex.I)) = Φ₁ w + n * (2 * π * Complex.I) := fun w hw n => by
    have hw' : w + n * (2 * π * Complex.I) ∈ J.openStrip := by
      show (_ : ℂ).re ∈ Ioo 0 J.modulus
      rw [re_int]; exact hw
    have m1 : (Φ₁ w).re ∈ Ico 0 I.modulus := Ioo_subset_Ico_self (a2 w hw).1
    refine S.inj (Ioo_subset_Ico_self (a2 _ hw').1) (show (Φ₁ w + n * (2 * π * Complex.I)).re ∈ Ico 0 I.modulus by rw [re_int]; exact m1) ?_
    rw [per_int S m1, ← g1 _ hw', ← g1 _ hw]
    have h5 := per_int (S₁.turn k) (Ioo_subset_Ico_self hw) n
    have h6 := deck1 hA1 t₁ (Θ₁ w + k * (2 * π)) (-n)
    rw [h5, sub_eq_add_neg, show -((n : ℂ) * (2 * π)) = ((-n : ℤ) : ℂ) * (2 * π) by push_cast; ring, h6]
    push_cast; ring
  have hedge : ∀ y : ℝ, ((y : ℂ) * Complex.I).re ∈ Ico 0 J'.modulus := fun y => by simpa using hm₂
  have hlim : ∀ y : ℝ, Tendsto Φ (𝓝[J'.openStrip] (y * Complex.I)) (𝓝 (Φ (y * Complex.I))) := fun y => ((f1 _ (hedge y)).mono hsub).tendsto
  have hΘe : ∀ y : ℝ, Θ₁ (Φ (y * Complex.I)) = radialCoverInv (e.inward J.time).W t (θ₂ y : ℂ) := fun y => by
    rw [(f2 _ (hedge y)).2.1, S₂.edge]
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hdr : Φ (J'.driver * Complex.I) = value (B.part 0 v).finish := by
    refine S₁.inj (f2 _ (hedge _)).1 (P.mem hm₁ i1).1 ?_
    have h5 := P.lift_eq hJ he e2 S₁ hθ₁ i1
    rw [o', Real.toNNReal_coe] at h5
    rw [hΘe, hθ₂]; exact h5
  -- the readings in the first chart
  set R : ℝ → ℂ := fun y => radialCoverInv (e.inward I.time).W (t₁ + t) ((θ₂ y + k * (2 * π) : ℝ) : ℂ) with hR
  have hRΦ : ∀ y : ℝ, R y = radialCoverInv (e.inward I.time).W t₁ (Θ₁ (Φ (y * Complex.I)) + k * (2 * π)) := fun y => by
    rw [← step _ (hedge y), S₂.edge]; simp only [hR]; push_cast; rfl
  set Lf : ℝ → Prop := fun y => (∃ s ∈ Icc (θ I.force) (θ I.driver), R y = (s : ℂ)) ∨ ∃ u ∈ Icc (0 : ℝ) 1, R y = Θ (value ((A.part 0 T').run u)) with hLf
  set Rt : ℝ → Prop := fun y => (∃ s ∈ Icc (θ I.driver - 2 * π) (θ I.force), R y = (s : ℂ)) ∨
    ∃ u ∈ Icc (0 : ℝ) 1, R y = Θ (value ((A.part 0 T').run u)) - 2 * π with hRt
  have giveL : ∀ y ∈ Icc J'.driver J'.force, Lf y := fun y hy =>
    edge_left hI he e1 S hJ' (S₂.turn k) q2 hθ P2 o2' hθ₂' b1 b2 b4 (b5 y hy)
  have giveR : ∀ y ∈ Icc J'.force (J'.driver + fullTurn), Rt y := fun y hy =>
    edge_right hI he e1 S hJ' (S₂.turn k) q2 hθ P2 o2' hθ₂' b1 b2 b4 (b6 y hy)
  have noboth : ∀ F F' : ℝ, F < F' → (∀ y ∈ Icc F F', Lf y) → (∀ y ∈ Icc F F', Rt y) → False := fun F F' hF hl hr => by
    have hS := S₂.turn k
    have surj : ∀ u ∈ Icc (θ₂ F' + k * (2 * π)) (θ₂ F + k * (2 * π)), ∃ y ∈ Icc F F', θ₂ y + k * (2 * π) = u := fun u hu =>
      intermediate_value_Icc' hF.le hS.contθ.continuousOn hu
    refine no_interval hI he e1 S P2 (t₁ + t) (w := θ I.driver) (x := θ I.driver - θ I.force) (hS.anti hF) (fun u hu => ?_) fun u hu => ?_
    · obtain ⟨y, hy, rfl⟩ := surj u hu
      rw [sub_sub_cancel]; exact hl y hy
    · obtain ⟨y, hy, rfl⟩ := surj u hu
      rw [sub_sub_cancel]; exact hr y hy
  -- points of the second line and of the first pieces
  have fromB : ∀ u ∈ Icc (0 : ℝ) 1, ∃ u' ∈ Icc (0 : ℝ) 1, radialCoverInv (e.inward I.time).W t₁ (Θ₁ (value ((B.part 0 v).run u)) + k * (2 * π)) =
      Θ (value ((A.part 0 T').run u')) := fun u hu => by
    have h5 := P.lift_eq hJ he e2 S₁ hθ₁ hu
    have h6 : t₁ + (σ u).toNNReal ≤ t₁ + t := by
      gcongr
      rw [Real.toNNReal_le_iff_le_coe, ← o']; exact P.mono hu i1 hu.2
    have h7 : ((t₁ + (σ u).toNNReal : ℝ≥0) : ℝ) ∈ Icc (σ₂ 0) (σ₂ 1) := by
      rw [P2.zero, o2']; exact ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 h6⟩
    obtain ⟨u', hu', h8⟩ := intermediate_value_Icc zero_le_one P2.cont h7
    have h9 := P2.lift_eq hI he e1 S hθ hu'
    rw [h8, Real.toNNReal_coe] at h9
    exact ⟨u', hu', by rw [← h5, ← c3, h9]⟩
  have fromA : ∀ u ∈ Icc (0 : ℝ) 1, ∃ u' ∈ Icc (0 : ℝ) 1, (A.part 0 T).run u = (A.part 0 T').run u' := fun u hu => by
    have h5 : (A.part 0 T).run u ∈ (A.part 0 T).trace := ⟨u, hu, rfl⟩
    rw [N60_4Fin.part_tr A le_rfl hT.1.le hT.2.le] at h5
    have h6 : (A.part 0 T).run u ∈ (A.part 0 T').trace := by
      rw [N60_4Fin.part_tr A le_rfl hT'.1.le hT'.2.le]
      exact image_mono (Icc_subset_Icc le_rfl h1.le) h5
    obtain ⟨u', hu', h7⟩ := h6
    exact ⟨u', hu', h7.symm⟩
  have fromS : ∀ y s : ℝ, Φ (y * Complex.I) = s * Complex.I → R y = radialCoverInv (e.inward I.time).W t₁ ((θ₁ s + k * (2 * π) : ℝ) : ℂ) := fun y s h => by
    rw [hRΦ, h, S₁.edge]; push_cast; rfl
  have mkL : ∀ y s : ℝ, Φ (y * Complex.I) = s * Complex.I → s ∈ Icc J.driver J.force → Lf y := fun y s h hs => by
    rcases edge_left hI he e1 S hJ (S₁.turn k) q1 hθ P1 o1' hθ₁' a1 a2 a4 (a5 s hs) with ⟨x, hx, h5⟩ | ⟨u, hu, h5⟩
    · exact .inl ⟨x, hx, (fromS y s h).trans h5⟩
    · obtain ⟨u', hu', h6⟩ := fromA u hu
      exact .inr ⟨u', hu', (fromS y s h).trans (h5.trans (by rw [h6]))⟩
  have mkR : ∀ y s : ℝ, Φ (y * Complex.I) = s * Complex.I → s ∈ Icc J.force (J.driver + fullTurn) → Rt y := fun y s h hs => by
    rcases edge_right hI he e1 S hJ (S₁.turn k) q1 hθ P1 o1' hθ₁' a1 a2 a4 (a6 s hs) with ⟨x, hx, h5⟩ | ⟨u, hu, h5⟩
    · exact .inl ⟨x, hx, (fromS y s h).trans h5⟩
    · obtain ⟨u', hu', h6⟩ := fromA u hu
      exact .inr ⟨u', hu', (fromS y s h).trans (h5.trans (by rw [h6]))⟩
  have class' := fun (y : ℝ) hy => edge_class hJ he e2 S₁ S₂ hθ₁ P o' hθ₂ (f2 _ (hedge y)).1 (y := y) hy (hΘe y)
  have hPfin := fun u hu => (P.mem hm₁ (s := u) hu).2
  have hf₁ := hJ.2.2.2.2.2.2.1
  have hf₂ := hJ'.2.2.2.2.2.2.1
  have hcΦ : Continuous fun y : ℝ => Φ (y * Complex.I) := f1.comp_continuous (by fun_prop) hedge
  refine ⟨Φ, f1.mono hsub, fun w hw => ⟨f3 w hw, (f2 w (hsub hw)).2.2⟩,
    outer_lim hJ hJ' (ho'.trans ho.symm) (fun w hw => ⟨f3 w hw, (f2 w (hsub hw)).2.2⟩) hper hcomp a3 b3, hdr ▸ hlim J'.driver,
    fun y hy => ⟨_, ?_, hlim y⟩, fun y hy => ⟨_, ?_, hlim y⟩⟩
  · -- the arm below the mark
    by_contra hbad
    rcases hy.1.trans hy.2 |>.eq_or_lt with h5 | h5
    · obtain rfl : y = J'.driver := le_antisymm (hy.2.trans h5.ge) hy.1
      exact hbad (by rw [hdr]; exact mem_left P.start hPfin (.inr ⟨1, i1, rfl⟩))
    obtain ⟨F, F', hF, hFs, hFb⟩ := open_bad h5 hcΦ.continuousOn (closed_trace (J.pieces (B.part 0 v) true).1) hy hbad
    refine noboth F F' hF (fun x hx => giveL x (hFs hx)) fun x hx => ?_
    have hx' := hFs hx
    rcases class' x ⟨hx'.1, by linarith [hx'.2, hf₂.2]⟩ with ⟨u, hu, h6⟩ | ⟨u, hu, h6⟩ | ⟨s, hs, h6⟩
    · exact (hFb x hx (mem_left P.start hPfin (.inr ⟨u, hu, h6⟩))).elim
    · obtain ⟨u', hu', h7⟩ := fromB u hu
      refine .inr ⟨u', hu', ?_⟩
      have h8 := deck1 hA1 t₁ (Θ₁ (value ((B.part 0 v).run u)) + k * (2 * π)) (-1)
      rw [hRΦ, h6, S₁.per _ (P.mem hm₁ hu).1, ← h7]
      push_cast at h8
      rw [show Θ₁ (value ((B.part 0 v).run u)) - 2 * π + k * (2 * π) = Θ₁ (value ((B.part 0 v).run u)) + k * (2 * π) + -1 * (2 * π) by ring, h8]
      ring
    · refine mkR x s h6 ⟨?_, hs.2⟩
      by_contra h7
      exact hFb x hx (mem_left P.start hPfin (.inl ⟨s, ⟨hs.1, (not_le.1 h7).le⟩, h6⟩))
  · -- the arm above the mark
    by_contra hbad
    rcases hy.1.trans hy.2 |>.eq_or_lt with h5 | h5
    · obtain rfl : y = J'.driver + fullTurn := le_antisymm hy.2 (h5 ▸ hy.1)
      refine hbad (mem_right P.start hPfin (.inr ⟨1, i1, ?_⟩))
      refine S₁.inj (f2 _ (hedge _)).1 (by simpa using (P.mem hm₁ i1).1) ?_
      have h6 := deck1 (N28_1Fin.inward_allGen he J.time) t (θ₂ J'.driver) (-1)
      have h7 := hΘe J'.driver
      rw [hdr] at h7
      rw [S₁.per _ (P.mem hm₁ i1).1, hΘe, h2π, S₂.perθ, show (B.part 0 v).run 1 = (B.part 0 v).finish from rfl, h7]
      push_cast at h6 ⊢
      rw [show (θ₂ J'.driver : ℂ) - 2 * π = θ₂ J'.driver + -1 * (2 * π) by ring, h6]
      ring
    obtain ⟨F, F', hF, hFs, hFb⟩ := open_bad h5 hcΦ.continuousOn (closed_trace (J.pieces (B.part 0 v) true).2) hy hbad
    refine noboth F F' hF (fun x hx => ?_) fun x hx => giveR x (hFs hx)
    have hx' := hFs hx
    rcases class' x ⟨by linarith [hx'.1, hf₂.1], hx'.2⟩ with ⟨u, hu, h6⟩ | ⟨u, hu, h6⟩ | ⟨s, hs, h6⟩
    · obtain ⟨u', hu', h7⟩ := fromB u hu
      exact .inr ⟨u', hu', by rw [hRΦ, h6, h7]⟩
    · exact (hFb x hx (mem_right P.start hPfin (.inr ⟨u, hu, h6⟩))).elim
    · refine mkL x s h6 ⟨hs.1, ?_⟩
      by_contra h7
      exact hFb x hx (mem_right P.start hPfin (.inl ⟨s, ⟨(not_le.1 h7).le, hs.2⟩, h6⟩))

end IGBlueprint.Lib.N79_1Gwg

#print axioms IGBlueprint.Lib.N79_1Gwg.growGrow
