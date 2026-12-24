import IGBlueprint.Lib.N69_4FinSeeShr
import IGBlueprint.Lib.N5_3FinGap
import IGBlueprint.Lib.N47_2FinLawFit
import IGBlueprint.Lib.N56_7FinChord
import IGBlueprint.Lib.N69_2FinResA
import IGBlueprint.Lib.N69_2FinAsm
import IGBlueprint.Lib.N67_1FinClk
import IGBlueprint.Lib.N69_4FinPth

/-!
# Node 69.4, `SeedStep`: the line of the plane is on the strand

`branch_on`: a point of the branch in a pocket is on the curve. `one_pt`: in an early chamber the points of the line of the plane are images of points of the strand.
`all_pt`: hence the whole line near the target is on the image of the strand.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N69_1Fin
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N28_4Fin (sd)
open IGBlueprint.Lib.N69_2Fin (gapV chtV ofV Rm Unfold)
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

variable {u : ℂ} {Z : BankPair} {X : Curve} {m n : ℤ} {b T T' r α K s θ t₀ l₀ : ℝ} {κ : Side → ℝ → ℝ} {C : Chamber} {l e : Side → ℝ}
  {Θ Ψ : SphereMap} {a : Arrival} {S L E' : Curve} {σR σL : ℝ → ℝ} {V : Window} {g' : HField} {G Gc : HField → Curve} {E : Set HField} {v : Word}
  {x : WPField (sd (dual K)).r} {k : ℝ}

/-- A point of the branch in a pocket is on the curve. -/
theorem branch_on {A B : Curve} {p : Pocket} (hp : p.ofChord A) (hB : Pasted A B p.side) {q : Sph} (hq : q ∈ (p.branch B).trace) : p.chart q ∈ B.trace := by
  have h1 : p.chart q ∈ p.chart '' (p.branch B).trace := mem_image_of_mem _ hq
  have h2 := hB.2.2.2.1 p hp rfl
  rw [(N6_6Branch.branch_geometry hp hB.2.1 h2).2.2.2.2] at h1
  exact N56_7Fin.between_sub h2.1 h1

theorem Up.dil (h : Up Θ) {y : ℝ} (hy : 0 < y) : Up (Θ ∘ dilation y) := by
  have hm : MapsTo (dilation y) (closure half) (closure half) := (N17_2Rev.continuous_dilation hy).closure_preimage_subset half |> fun _ => by
    refine (show MapsTo (dilation y) half half from ?_).closure (N17_2Rev.continuous_dilation hy)
    rintro _ ⟨z, hz, rfl⟩; exact ⟨_, dil_maps hy hz, rfl⟩
  refine ⟨h.cont.comp (N17_2Rev.continuous_dilation hy).continuousOn hm, h.inj.comp (dil_inj hy).injOn hm, fun z hz => ?_⟩
  have hz' := dil_maps hy hz
  obtain ⟨h1, h2⟩ := h.hol _ hz'
  exact ⟨h1, h2.comp z (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => (y : ℂ) * z) z)⟩

/-- **A point of the line in an early chamber.** -/
theorem one_pt (hK : 4 < K) (hG : Eqv k v G E) (P : Pg K u (Ts K s Gc G E) Gc θ x) (M : Grm u Z X (trn n (lo K x)) (trn n (up K x)) m b T T' κ)
    (hs : ∀ s, (Z s).Simple) (ho : ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z .left).precedes x y ↔ (Z .right).precedes x y)
    (hC : Erl Z C T l e) (hV : ∀ ζ : ℂ, ζ.re < b → ctr u + Complex.exp ζ ∈ points V) (hA : Agr (sd (dual K)).r (ctr u) t₀ V a.h x.rep)
    (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a 0 ≠ 0) (hU : Unfold u a S l₀ Ψ) (hk : a.k = dual K)
    (hΘ : Up (chtV a 0 Ψ ∘ exchange)) (N : Nr Z (chtV a 0 Ψ ∘ exchange) L T σR σL) (hL : N5_3Fin.Good L)
    (hAg : N65_1Fin.Agr (ball 0 r) (ofV a 0) g')
    (hin : ∀ z : ℂ, z ∈ H → (chtV a 0 Ψ ∘ exchange) (pt z) ∈ C.U → ‖z‖ < r)
    (hW : ∀ c : ℚ, ∀ hc : (0:ℝ) < c, Wo (dual K) G E (L.map (dilation c)) (E'.map (dilation c)) (dilField hc (shift g' (α * chi (dual K)))))
    {t : ℝ} (hO : deck n (md K θ x t) ∈ Om u) (ht : Fi u (deck n (md K θ x t)) ∈ C.U) :
    ∃ q ∈ E'.trace, (chtV a 0 Ψ ∘ exchange) q = Fi u (deck n (md K θ x t)) := by
  set Θ := chtV a 0 Ψ ∘ exchange with hΘe
  -- a rational mark
  have lI : l .right ∈ Icc 0 T := sub_T hC _ ⟨le_rfl, (hC.le _).le⟩
  have eI : e .right ∈ Icc 0 T := sub_T hC _ ⟨(hC.le _).le, le_rfl⟩
  have hlt := N.mR lI eI (hC.le .right)
  have h0 : 0 ≤ σR (l .right) := by
    have := N.mR.monotoneOn ⟨le_rfl, N.T0.le⟩ lI lI.1; rwa [N.zR] at this
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  obtain ⟨t₁, ht₁, et₁⟩ := intermediate_value_Ioo (hC.le .right).le (N.cR.mono fun t ht => sub_T hC _ ht) ⟨hq1, hq2⟩
  have hq0 : (0:ℝ) < q := h0.trans_lt hq1
  have hc0 : (0:ℝ) < ((q⁻¹ : ℚ) : ℝ) := by push_cast; exact inv_pos.2 hq0
  obtain ⟨gA, gB, hpa, p, p1, p2, p3, p4, p5⟩ := hW q⁻¹ hc0
  have ec : ((q⁻¹ : ℚ) : ℝ) = (q : ℝ)⁻¹ := by push_cast; rfl
  have ed : dilField hc0 (shift g' (α * chi (dual K))) = dilField (inv_pos.2 hq0) (shift g' (α * chi (dual K))) := dilField_congr _ _ ec _
  rw [ed] at p4 p5
  rw [ec] at p1 gA hpa p5
  obtain ⟨σL', N'⟩ := N.dil hL.1 hq0
  have hf : Z.fits C ((Θ ∘ dilation q) ∘ p.chart) := pocket_fits (hΘ.dil hq0) hs ho gA N' hC p1 p2 p3
    ⟨t₁, ht₁, by show σR t₁ / q = 1; rw [et₁, div_self hq0.ne']⟩
  have hUe : C.U = ((Θ ∘ dilation q) ∘ p.chart) '' half := (N38_1Fin.frontier_strip hf.1).2.2
  -- a point of the list
  have hpl : ∃ z ∈ H, ((Θ ∘ dilation q) ∘ p.chart) (pt z) = pt (planeList (sInf {i | pt (planeList i) ∈ C.U})) := by
    have hUo : IsOpen C.U := hf.1.1.1.1.2.1.1
    have h1 := N47_2FinLaw.first_mem hUo ⟨_, ht⟩ fun hp => by
      have h2 := hp
      rw [hUe] at h2
      obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := h2
      rw [(M.chr hC.disk hf hz).2.1] at e
      exact OnePoint.coe_ne_infty _ e
    obtain ⟨i, hi⟩ : ∃ i, i = sInf {i | pt (planeList i) ∈ C.U} := ⟨_, rfl⟩
    rw [← hi] at h1 ⊢
    rw [hUe] at h1
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := h1
    exact ⟨z, hz, e⟩
  -- small points
  have hsm : ∀ z ∈ H, sc q p z ∈ ball (0:ℂ) r := fun z hz => by
    have h1 : p.chart (pt z) = pt (localCoord p.chart z) := by
      obtain ⟨w, -, hw⟩ := p1.2.2.2.2.1.1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
      show _ = pt (value (p.chart (pt z)))
      rw [← hw]; rfl
    refine mem_ball_zero_iff.2 (hin _ ((sc_conf hq0 p1).maps hz) ?_)
    rw [hUe]; refine ⟨pt z, ⟨z, hz, rfl⟩, ?_⟩
    show Θ (dilation q (p.chart (pt z))) = _
    rw [h1]; rfl
  have hfp := pocket_field hz hg hk hq0 p1 hAg hsm α
  rw [hfp] at p4 p5
  have key := cmp hK hG P M hC hf hpl (Qp_lift hz hg hq0 p1) (fun z hz' => Qp_eq hz hg hU hq0 p1 hz') p4 hV hA
  have ht' := ht
  rw [hUe] at ht'
  obtain ⟨_, ⟨w, hw, rfl⟩, ew⟩ := ht'
  have h2 : Lc u ((Θ ∘ dilation q) ∘ p.chart) w = deck n (md K θ x t) := by
    show lg u (value (((Θ ∘ dilation q) ∘ p.chart) (pt w))) = _
    rw [ew]; exact (lg_mm M.hu hO).2
  have h3 := key w hw t h2
  rw [← p5] at h3
  have h4 := branch_on p1 (p2.symm ▸ hpa) h3
  have hdc : Continuous (dilation (q : ℝ)⁻¹) := N17_2Rev.continuous_dilation (inv_pos.2 hq0)
  rw [N54_1Fin.trace_map_on hdc.continuousOn] at h4
  obtain ⟨y, hy, ey⟩ := h4
  refine ⟨y, hy, ?_⟩
  rw [← ew]
  show Θ y = Θ (dilation q (p.chart (pt w)))
  rw [← ey, dil_inv hq0]

/-- **The whole line near the target** is on the image of a curve which begins as the strand. -/
theorem line_on (hK : 4 < K) (hG : Eqv k v G E) (P : Pg K u (Ts K s Gc G E) Gc θ x) (hla : ProperLine (lo K x).pos) (hlc : ProperLine (up K x).pos)
    (M : Grm u Z X (trn n (lo K x)) (trn n (up K x)) m b T T' κ) (hX : X.finish = pt 0)
    (hs : ∀ s, (Z s).Simple) (ho : ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, (Z .left).precedes x y ↔ (Z .right).precedes x y)
    (hV : ∀ ζ : ℂ, ζ.re < b → ctr u + Complex.exp ζ ∈ points V) (hA : Agr (sd (dual K)).r (ctr u) t₀ V a.h x.rep)
    (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hg : gapV a 0 ≠ 0) (hU : Unfold u a S l₀ Ψ) (hk : a.k = dual K)
    (hΘ : Up (chtV a 0 Ψ ∘ exchange)) (h0 : (chtV a 0 Ψ ∘ exchange) (pt 0) = pt 0) {T₂ : ℝ} (N : Nr Z (chtV a 0 Ψ ∘ exchange) L T₂ σR σL) (hL : N5_3Fin.Good L)
    (hr : 0 < r) (hAg : N65_1Fin.Agr (ball 0 r) (ofV a 0) g') (hE : N5_3Fin.Good E')
    (hW : ∀ c : ℚ, ∀ hc : (0:ℝ) < c, Wo (dual K) G E (L.map (dilation c)) (E'.map (dilation c)) (dilField hc (shift g' (α * chi (dual K)))))
    {Y : Curve} (hYc : Y.trace ⊆ closure half) {ε : ℝ} (hε : 0 < ε) (hY : ∀ v ∈ Icc 0 ε, E'.run v ∈ Y.trace) (R₀ : ℝ) :
    ∃ R < R₀, (∀ t ≤ R, deck n (md K θ x t) ∈ Om u) ∧ ∀ t ≤ R, Fi u (deck n (md K θ x t)) ∈ (chtV a 0 Ψ ∘ exchange) '' Y.trace := by
  set Θ := chtV a 0 Ψ ∘ exchange with hΘe
  obtain ⟨δ, hδ, hsm⟩ := small hE.1 hE.2.1 hε
  obtain ⟨B, hB⟩ := early_small M.hu hΘ h0 (lt_min hδ hr)
  obtain ⟨T₁, hT₁, -, M'⟩ := shrink M (min_le_left b B) N.T0
  have N' := N.mono hT₁.1 hT₁.2
  have hMid := P.mid.trn hla hlc n
  obtain ⟨R, hR, hO, hfr⟩ := free_in M' hX hMid R₀
  -- the free points
  have k1 : ∀ t ≤ R, deck n (md K θ x t) ∉ range (trn n (lo K x)).pos → deck n (md K θ x t) ∉ range (trn n (up K x)).pos → Fi u (deck n (md K θ x t)) ∈ Θ '' Y.trace :=
    fun t ht n1 n2 => by
    obtain ⟨C, l, e, hC, hm⟩ := hfr t ht n1 n2
    obtain ⟨f, hf⟩ := disk_strip hC.disk
    have hUe : C.U = f '' half := (N38_1Fin.frontier_strip hf.1).2.2
    have near : ∀ q ∈ closure half, Θ q ∈ C.U → ∃ z : ℂ, q = pt z ∧ ‖z‖ < min δ r := fun q hq h1 => by
      rw [hUe] at h1
      obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := h1
      obtain ⟨g1, g2, -⟩ := M'.chr hC.disk hf hw
      refine hB (Lc u f w) ?_ q hq ?_
      · have := M'.ear hC hf hw
        exact this.trans_le (min_le_right _ _)
      · rw [← e, g2]; show _ = pt (Mm u (lg u (localCoord f w))); rw [(mm_lg M.hu g1).2]
    obtain ⟨q, ⟨v, hv, rfl⟩, e⟩ := one_pt hK hG P M' hs ho hC (fun ζ hζ => hV ζ (hζ.trans_le (min_le_left _ _))) hA hz hg hU hk hΘ N' hL hAg
      (fun z hz h1 => by
        obtain ⟨w, e1, e2⟩ := near (pt z) (subset_closure ⟨z, hz, rfl⟩) h1
        rw [OnePoint.coe_injective e1]; exact e2.trans_le (min_le_right _ _)) hW (hO t ht) hm
    obtain ⟨w, e1, e2⟩ := near (E'.run v) (hE.2.2.2 ⟨v, hv, rfl⟩) (Eq.mpr (congrArg (· ∈ C.U) e) hm)
    exact ⟨_, hY v ⟨hv.1, hsm v hv w e1 (e2.trans_le (min_le_left _ _))⟩, e⟩
  -- they are dense
  have hcl : IsClosed (Θ '' Y.trace) := ((N4_1.isCompact_trace Y).image_of_continuousOn (hΘ.cont.mono hYc)).isClosed
  have hcf : ContinuousOn (fun t => Fi u (deck n (md K θ x t))) (Iic R) := (fi_cont M.hu).comp hMid.lk.cont.continuousOn fun t ht => hO t ht
  refine ⟨R - 1, by linarith, fun t ht => hO t (by linarith), fun t ht => ?_⟩
  have ht' : t < R := by linarith
  by_contra hn
  have h1 : ∀ᶠ y in 𝓝 t, Fi u (deck n (md K θ x y)) ∉ Θ '' Y.trace :=
    (hcf.continuousAt (Iic_mem_nhds ht')).preimage_mem_nhds (hcl.isOpen_compl.mem_nhds hn)
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨y, hy, n1, n2⟩ := hMid.fr t (min (t + η) R) (lt_min (by linarith) ht')
  exact h2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, min_le_left (t + η) R]) (k1 y (hy.2.le.trans (min_le_right _ _)) n1 n2)

/-- **A curve through a beginning of the line** begins as the line. -/
theorem agree_line {ϑ : ℝ → ℂ} {R : ℝ} {O : Curve} (hu : u ∈ H) (hl : ProperLine ϑ) (hO : ∀ t ≤ R, ϑ t ∈ Om u) (hΘ : Up Θ) (h0 : Θ (pt 0) = pt 0) {F : SphereMap}
    (hF : ∀ q ∈ closure half, coverDisk u (Θ q) = F q) (hFc : ContinuousOn F (closure half)) {Y : Curve} (hY : Y.Simple) (hY0 : Y.start = pt 0)
    (hYc : Y.trace ⊆ closure half) (hon : ∀ t ≤ R, Fi u (ϑ t) ∈ Θ '' Y.trace) (hpre : ((crvB u ϑ R).map (coverDisk u)).Prefix O)
    (hdc : ContinuousOn (coverDisk u) (crvB u ϑ R).trace) : (Y.map F).initialAgreement O := by
  set c := crvB u ϑ R with hc
  have hcs : c.Simple := crvB_simple hu hl hO
  have hc0 : c.run 0 = pt 0 := (crvB_ends hu hl hO).1
  have hYs : (Y.map Θ).Simple := N59_2Fin.simple_map' isClosed_closure.isCompact hY hYc hΘ.cont hΘ.inj
  obtain ⟨m1, -, m3⟩ := N59_2Fin.map_facts' (N4_1.isCompact_trace _) subset_rfl (hΘ.cont.mono hYc)
  have hsub : c.trace ⊆ (Y.map Θ).trace := by
    rw [m3, hc, crvB_trace hu hl hO]
    rintro _ (h | ⟨t, ht, rfl⟩)
    · rw [show _ = pt 0 from h]
      exact ⟨pt 0, by rw [← hY0]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, h0⟩
    · exact hon t ht
  obtain ⟨T, hT, σ, s1, s2, s3, s4, s5⟩ := arc_param hYs one_pos (crv_cont c).continuousOn hcs (fun y hy => hsub ⟨y, hy, rfl⟩)
    (by rw [hc0]; refine Eq.trans ?_ m1.symm; rw [hY0, h0])
  have ht : T / 2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hT.1], by linarith [hT.1, hT.2]⟩
  have hsub2 : Icc 0 (T/2) ⊆ Icc 0 T := Icc_subset_Icc_right (by linarith [hT.1])
  have hmap : (Y.map Θ).map (coverDisk u) = Y.map F := by
    rw [N67_1Fin.map_map' (hΘ.cont.mono hYc) (N69_2Fin.down_cont (G := coverDisk u) (H' := F) (N4_1.isCompact_trace _) (hΘ.cont.mono hYc) (hFc.mono hYc) fun q hq => hF q (hYc hq))]
    exact N17_2Chart.map_congr hYc fun q hq => hF q hq
  have key := N69_2Fin.agree_clock (c₁ := Y.map Θ) (c₂ := c) (F₁ := coverDisk u) (F₂ := coverDisk u) (by
      rw [m3]; exact N69_2Fin.down_cont (N4_1.isCompact_trace _) (hΘ.cont.mono hYc) (hFc.mono hYc) fun q hq => hF q (hYc hq)) hdc ht s2 (s3.mono hsub2) (s1.mono hsub2)
    (fun t ht' => by
      have h1 : σ 0 ≤ σ t := s1.monotoneOn ⟨le_rfl, hT.1.le⟩ (hsub2 ht') ht'.1
      have h2 : σ t < σ T := s1 (hsub2 ht') ⟨hT.1.le, le_rfl⟩ (by linarith [ht'.2, hT.1])
      rw [s2] at h1; rw [s4] at h2; exact ⟨h1, h2⟩)
    (fun t ht' => by rw [s5 t (hsub2 ht')]) (by
      rw [← s5 _ (hsub2 ⟨ht.1.le, le_rfl⟩), ← s5 0 ⟨le_rfl, hT.1.le⟩, s2, hc0]
      intro h1
      have h2 : σ (T/2) ∈ Icc (0:ℝ) 1 := by
        have h3 := s1 ⟨le_rfl, hT.1.le⟩ (hsub2 ⟨ht.1.le, le_rfl⟩) ht.1
        have h4 := s1 (hsub2 ⟨ht.1.le, le_rfl⟩) ⟨hT.1.le, le_rfl⟩ (by linarith [hT.1])
        rw [s2] at h3; rw [s4] at h4; exact ⟨h3.le, h4.le⟩
      have h3 : c.run (σ (T/2)) ∈ c.trace := ⟨_, h2, rfl⟩
      rw [hc, crvB_trace hu hl hO] at h3
      rcases h3 with h3 | ⟨t, ht, h3⟩
      · have h4 := hcs h2 ⟨le_rfl, zero_le_one⟩ (h3.trans hc0.symm)
        have h5 := s1 ⟨le_rfl, hT.1.le⟩ (hsub2 ⟨ht.1.le, le_rfl⟩) ht.1
        rw [s2, h4] at h5; exact lt_irrefl _ h5
      · rw [← h3] at h1
        have h4 : coverOut u (Fi u (ϑ t)) = coverOut u (pt 0) := congrArg (toOut u) h1
        rw [show Fi u (ϑ t) = pt (Mm u (ϑ t)) from rfl, over_mm hu (hO t ht), cov_ctr hu] at h4
        have h5 := OnePoint.coe_injective h4
        exact Complex.exp_ne_zero (ϑ t) (by simpa using h5))
  rw [hmap] at key
  obtain ⟨b, h1, h2, h3⟩ := key
  exact ⟨b, h1, h2, pre_trans h3 hpre⟩

end IGBlueprint.Lib.N69_4Fin
