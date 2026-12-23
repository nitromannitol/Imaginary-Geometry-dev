import IGBlueprint.Lib.N72_8FinGmxTip
import IGBlueprint.Lib.N72_8FinGorTwH
import IGBlueprint.Lib.N66_1FinRWal

/-!
# Node 72.8, `GoMixed`: the comparison of the flow lines

`self_look`: the walk of a corner in its own plane. `mix_go`: a bank at a corner and a seen bank with the same past, whose walks both go on as paths of samples, go on together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N72_8Fin.Gmx

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Ahead Loaded seen seen_iff Tip upWin real_of real_mem H_sub arc_run trans_mem)
open IGBlueprint.Lib.N59_2Fin (isOpen_uh)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest openingWord diskRadiiNest_valid buffered_common_launch)
open IGBlueprint.Lib.N72_5Fin (WalkTests)
open IGBlueprint.Lib.N72_7Fin
open QuantumZipper (Hbar)

variable {C : Set Sample} {T : WalkTests} {k h θ : ℝ} {Φ : SphereMap} {X R : Curve} {t v₀ w : ℝ} {G G' : HField} {κ : ℝ → ℝ} {b : Steps}

/-- The points of the walk of a corner until the corner. -/
theorem Edge.seen (E : Edge T k h Φ X t G G' R v₀ w κ) : ∀ z ∈ N59_1Fin.seen stem0 R v₀, z = 0 ∨ ∃ u ∈ Icc (-1 : ℝ) 0, z = u := by
  intro z hz
  rcases (seen_iff E.hv.1.le E.hv.2.le).1 hz with h1 | ⟨s, hs, h1⟩
  · exact Or.inl (stem_zero h1)
  · obtain ⟨u, hu, h2⟩ := E.past.2 s hs
    exact Or.inr ⟨u, hu, OnePoint.coe_injective (h1.symm.trans h2)⟩

/-- **The walk of a corner in its own plane.** -/
theorem self_look (E : Edge T k h Φ X t G G' R v₀ w κ) (hH : Hit C k θ b (shift G' (θ * chi k)) R .left v₀ (-1)) :
    ∃ g : Fld (win (H ∩ ball (((-1 : ℝ)) : ℂ) 2)), ∃ ε, v₀ + ε ≤ w ∧ Look C k θ b.value g R .left v₀ (-1) R b G' (fun z => z) (fun _ => 0) v₀ (-1) 2 ε fun s => s := by
  have h1 := E.hv.1
  have h2 := E.hw.1
  set ε := min v₀ (w - v₀) / 2 with hε
  have e0 : 0 < min v₀ (w - v₀) := lt_min h1 (by linarith)
  have e1 := min_le_left v₀ (w - v₀)
  have e2 := min_le_right v₀ (w - v₀)
  have tm : Icc (v₀ - ε) (v₀ + ε) ⊆ Ioo 0 1 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2, E.hw.2]⟩
  set W := win (H ∩ ball (((-1 : ℝ)) : ℂ) 2) with hW
  have pW : points W = H ∩ ball (((-1 : ℝ)) : ℂ) 2 := N61_3Fin.pts isOpen_ball
  have wh : W ≤ hWin := N61_3Fin.win_sub isOpen_ball
  refine ⟨restrictField W G', ε, by linarith, ⟨E.simple, E.half.1, E.half.2.2, by simp [Side.sign], hH, two_pos, E.corner, differentiableOn_id, fun z _ w _ e => e, fun _ _ => rfl,
    fun z hz hz' => ⟨hz', by rw [pW]; exact ⟨hz', hz⟩⟩, fun x _ y _ hxy => by simpa using hxy, rfl, ⟨continuousOn_const, fun z _ => ?_⟩, tendsto_const_nhds, ?_,
    Eventually.of_forall fun w => by simp, half_pos e0, tm, continuousOn_id, fun x _ y _ hxy => hxy, tm, rfl, fun s hs => ?_⟩⟩
  · rw [deriv_id'']; exact ⟨one_ne_zero, by unfold cis; simp⟩
  · have c0 : ContinuousOn (fun z : ℂ => -chi k * (fun _ : ℂ => (0 : ℝ)) z) (points hWin) := continuousOn_const
    have e3 := N21_2.restrictField_pullAdd (U := hWin) (f := fun z : ℂ => z) wh differentiableOn_id (fun z _ w _ e => e) (fun z hz => hz) c0 G'
    have e4 := N25_6Fin.pullAdd_restr (U := hWin) (W := W) (V := W) (f := fun z : ℂ => z) differentiableOn_id (fun z _ w _ e => e) (fun z hz => hz) wh (c0.mono wh) G'
    have e5 : pullAdd hWin (fun z : ℂ => z) (fun z : ℂ => -chi k * (fun _ : ℂ => (0 : ℝ)) z) G' = G' := N66_1Fin.plate_field (chi k) G'
    rw [e5] at e3
    exact e3.trans e4.symm
  · have hs1 := tm hs
    have h3 : R.run s = pt (value (R.run s)) := (N17_2Chart.pt_value (chord_fin E.simple E.half ⟨hs1.1.le, hs1.2⟩)).symm
    refine ⟨value (R.run s), ?_, h3, h3⟩
    rcases le_total s v₀ with h4 | h4
    · obtain ⟨u, hu, h5⟩ := E.past.2 s ⟨hs1.1.le, h4⟩
      rw [h5]
      show (u : ℂ) ∈ _
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    · have h5 := E.disc s ⟨h4, by linarith [hs.2]⟩
      rw [mem_ball, dist_eq_norm]; push_cast; rw [sub_neg_eq_add]; linarith

variable {GG : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
  {S₀ : ∀ i : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E₀ : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}
  {Y : Curve} {v t₀ δ₀ : ℝ} {A' : Curve} {b' : Steps} {G₂ : HField} {φ' : ℂ → ℂ} {a' : ℂ → ℝ} {o' y' ρ' ε' : ℝ} {κ' : ℝ → ℝ}
  {p : ConeProfile} {S : WalkTests} {x : DiskPair} {U : Region} {a : ℂ → ℝ}

/-- **The two flow lines go on together.** -/
theorem mix_go (hk : 0 < dual p.K) (hL : Loaded (dual p.K) C GG S₀ E₀) (hC : Corner p S x X t t₀ Φ U a h G) (E : Edge T (dual p.K) h Φ X t G G' R v₀ w κ)
    (hX : X.Simple) (hXh : halfChord X) (hY : Y.Simple) (ht1 : t ∈ Ioo (0 : ℝ) 1) (et : X.run t = realPt t₀) (h0 : t₀ < 0) (hm : X.part 0 t = Y.part 0 v)
    (hi : InjOn (localCoord coneProjection) (H ∩ ball (t₀ : ℂ) δ₀))
    (L' : Look C (dual p.K) θ p.coverHeight (base p x (win (H ∩ ball (t₀ : ℂ) δ₀))) Y .left v t₀ A' b' G₂ φ' a' o' y' ρ' ε' κ')
    (hH : Hit C (dual p.K) θ b (shift G' (θ * chi (dual p.K))) R .left v₀ (-1)) {q q' : ℝ} (hq : q ∈ Ioc v₀ 1) (hq' : q' ∈ Ioc o' 1)
    (RA : Rst C (dual p.K) b (shift G' (θ * chi (dual p.K))) R .left v₀ (-1) q) (RB : Rst C (dual p.K) b' (shift G₂ (θ * chi (dual p.K))) A' .left o' y' q') : Ahead X Y t v := by
  obtain ⟨fA, θA, wA, c₁, k₁, F₁, s₁, tA, mA, eA, sA, trA, FA, cA, iA, hs₁, pA, -⟩ := RA
  obtain ⟨fB, θB, wB, c₂, k₂, F₂, s₂, tB, mB, eB, sB, trB, FB, cB, iB, hs₂, pB, -⟩ := RB
  obtain ⟨g, ε, hεw, L⟩ := self_look E hH
  obtain ⟨ω₁, τ₁, B₁, a1, a2, a3, a4, a5, a6, a7, a8, -, a9, -⟩ := side_of L ⟨by linarith [L.tpos], le_rfl⟩ hq tA sA trA FA cA iA hs₁ pA
  obtain ⟨ω₂, τ₂, B₂, b1, b2, b3, b4, b5, b6, b7, b8, -, b9, -⟩ := side_of L' ⟨by linarith [L'.tpos], le_rfl⟩ hq' tB sB trB FB cB iB hs₂ pB
  have t1 : τ₁ = 0 := a5.injOn ⟨a1, a2.le⟩ ⟨le_rfl, a1.trans a2.le⟩ (a7.trans a6.symm)
  have t2 : τ₂ = 0 := b5.injOn ⟨b1, b2.le⟩ ⟨le_rfl, b1.trans b2.le⟩ (b7.trans b6.symm)
  subst t1 t2
  -- the coordinate change
  obtain ⟨ψ, r, Q, val⟩ := cnr_of hC hX hXh hY ht1 et h0 hm L'
  obtain ⟨δ, Fo, hb⟩ := fol_of Q tA E.seen
  have hfl := cnr_fld hC L' hi Q val
  rw [← E.fld] at hfl
  have hff := fol_fld Q (c := θ * chi (dual p.K)) tA hb (fun z hz hz' => (Q.up z hz hz').1) hfl
  rw [← eA] at hff
  have hF := Fo.field tB hff
  rw [← eB] at hF
  have hO := Fo.over tB
  set U₀ := ball (0 : ℂ) δ with hU₀
  have hUo : IsOpen U₀ := isOpen_ball
  have h0U : (0 : ℂ) ∈ U₀ := Fo.zero_mem
  have h0U' : ((0 : ℝ) : ℂ) ∈ U₀ := by rwa [Complex.ofReal_zero]
  set P := N59_1Fin.trans (ψ ∘ fA) fB with hP
  have Pd : DifferentiableOn ℂ P U₀ := loc_trans_diff Fo.loc tB.plate hO
  have Pi : InjOn P U₀ := loc_trans_inj Fo.loc tB.plate hO
  have P0 : P 0 = 0 := Fo.zero tB
  have Pp : 0 < deriv P 0 := by have := loc_trans_deriv Fo.loc tB.plate hO h0U'; rwa [Complex.ofReal_zero] at this
  have Ps : ∀ z ∈ U₀, P (conj z) = conj (P z) := fun z hz => loc_trans_conj Fo.loc tB.plate hO hz
  have Pu : ∀ z ∈ U₀, z ∈ H → P z ∈ H := fun z hz hz' => trans_mem hO hz hz'
  have Pe : ∀ z ∈ U₀, z ∈ Hbar → fB (P z) = ψ (fA z) := fun z hz hz' => loc_trans_eq Fo.loc tB.plate hO hz hz'
  have Pb : ∀ z ∈ U₀, z ∈ Hbar → P z ∈ Hbar := fun z hz hz' => by
    show (0 : ℝ) ≤ (P z).im
    by_contra hn
    have := (loc_im_sign Fo.loc tB.plate hO hz).2.2 (not_le.1 hn)
    exact absurd (show (0 : ℝ) ≤ z.im from hz') (not_le.2 this)
  set μ : ℂ → ℝ := fun z => (a (fA z + 1) - a' (ψ (fA z))) + θA z - θB (P z) with hμd
  have hμ : Lift (U₀ ∩ H) P μ := loc_trans_lift Fo.loc tB.plate hO
  have hG : ∀ V : Set ℂ, IsOpen V → (0 : ℂ) ∈ V → ∃ w : ℝ, (w : ℂ) ∈ V ∧ Tendsto μ (𝓝[H] (w : ℂ)) (𝓝 0) := by
    intro V hV h0V
    obtain ⟨u, hu, h1, h2⟩ := Fo.near (hV.mem_nhds h0V)
    exact ⟨u, h1, Fo.flat tB h2 hu⟩
  have hW : openingWord wA = openingWord wB := N67_1Fin.opening_cross hk hUo h0U Pd P0 (Complex.pos_iff.1 Pp).1 Ps (fun z hz => conj_ball0 hz) Pu Pi hμ hG
    (hL.reads _ mA) (hL.reads _ mB) hF
  -- the common launch
  have ret : ∀ c : Curve, c.start = pt 0 → (c.part 0 0).trace ⊆ pt '' {(0 : ℂ)} := fun c hc => by
    rw [N47_3Fin.trace_part c le_rfl le_rfl zero_le_one, Icc_self, image_singleton]
    rintro _ rfl
    exact ⟨0, rfl, hc.symm⟩
  obtain ⟨i, D₁, D₂, v1, v2, hSeg, -, -, hPP, av1, av2⟩ := buffered_common_launch (k := dual p.K) (K := {0}) isCompact_singleton isPreconnected_singleton rfl
    (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0).isPreconnected
    (by rintro _ rfl; simp) hUo (singleton_subset_iff.2 h0U) Pd Pi P0 Pp Ps (fun z hz => Pu z hz.1 hz.2) hμ
    (hL.ready _ mA) (hL.ready _ mB) (fun m _ hm => by simpa using hm) (fun m _ hm => by rw [image_singleton, P0] at hm; simpa using hm)
    (fun V hV h0V => by
      obtain ⟨w, hw, h3⟩ := hG V hV h0V
      exact ⟨w, hw, h3.mono_left (nhdsWithin_mono _ inter_subset_right)⟩)
    hF sA sB trA trB hW (hL.test _ mA) (hL.test _ mB) hL.code (t := 0) (u := 0) ⟨le_rfl, one_pos⟩ ⟨le_rfl, one_pos⟩ (ret c₁ sA)
    (by rw [image_singleton, P0]; exact ret c₂ sB)
  have hFl := corner_flat hC
  have bar1 : ∀ {w : ℂ}, w ∈ Hbar → w + 1 ∈ Hbar := fun {w} hw => by
    show (0 : ℝ) ≤ (w + 1).im; rw [Complex.add_im, Complex.one_im, add_zero]; exact hw
  have cφ : ContinuousOn (fun w => localCoord Φ (fA w + 1)) (U₀ ∩ Hbar) :=
    hFl.cont.comp ((tA.plate.cont.mono inter_subset_right).add continuousOn_const) fun w hw => bar1 (tA.plate.maps hw.2)
  have cφ' : ContinuousOn (fun w => φ' (fB w)) {w | w ∈ Hbar ∧ fB w ∈ ball (y' : ℂ) ρ'} :=
    L'.diff.continuousOn.comp (tB.plate.cont.mono fun w hw => hw.1) fun w hw => hw.2
  have mI : ∀ s ∈ Icc 0 B₁, ω₁ s ∈ Icc v₀ w := fun s hs => ⟨(a8 s hs).1, (a8 s hs).2.trans hεw⟩
  have mJ : ∀ s ∈ Icc 0 B₂, ω₂ s ∈ Icc (o' - ε') (o' + ε') := fun s hs => ⟨by linarith [(b8 s hs).1, L'.tpos], (b8 s hs).2⟩
  refine launch_ahead (diskRadiiNest_valid i) v1 v2 sA sB trA trB hSeg le_rfl le_rfl one_pos one_pos av1 av2 (F := sph fun w => localCoord Φ (fA w + 1)) (G := sph fun w => φ' (fB w))
    (sph_cont cφ ?_) (sph_cont cφ' ?_) ?_ hX hY a2 b2 (ξ := fun s => κ (ω₁ s)) (ζ := fun s => κ' (ω₂ s)) (E.cont.comp a4 mI)
    (fun s hs s' hs' h3 => E.mono (mI s hs) (mI s' hs') (a5 hs hs' h3)) (fun s hs => Ioo_subset_Icc_self (E.maps (mI s hs))) (L'.clk.comp b4 mJ)
    (fun s hs s' hs' h3 => L'.incr (mJ s hs) (mJ s' hs') (b5 hs hs' h3)) (fun s hs => Ioo_subset_Icc_self (L'.maps (mJ s hs))) (fun s hs => ?_) (fun s hs => ?_)
    (by show κ (ω₁ 0) = t; rw [a6, E.at_]) (by show κ' (ω₂ 0) = v; rw [b6, L'.mid]) (arc_run hm).2
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨w, hw, h3, -⟩ := hPP p hp
    exact ⟨w, hw, h3.symm⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨w, hw, -, h3⟩ := hPP p hp
    refine ⟨P w, ⟨Pb w hw.1 hw.2, ?_⟩, h3.symm⟩
    rw [Pe w hw.1 hw.2]; exact (val _ (hb w hw.1 hw.2) (tA.plate.maps hw.2)).1
  · intro p hp
    obtain ⟨w, hw, h3, h4⟩ := hPP p hp
    show sph (fun w => localCoord Φ (fA w + 1)) (D₁.embed p) = sph (fun w => φ' (fB w)) (D₂.embed p)
    rw [h3, h4]
    show pt (localCoord Φ (fA w + 1)) = pt (φ' (fB (P w)))
    rw [Pe w hw.1 hw.2, (val _ (hb w hw.1 hw.2) (tA.plate.maps hw.2)).2]
  · obtain ⟨ζ, -, h3, -, h4⟩ := a9 s hs
    rw [h3, E.run _ (mI s hs), ← h4]; rfl
  · obtain ⟨ζ, -, h3, -, h4⟩ := b9 s hs
    rw [h3]
    exact ((L'.push (mJ s hs) h4.symm).2).symm

end IGBlueprint.Lib.N72_8Fin.Gmx
